import NspFormalization.InactiveAlignment
import NspFormalization.RelativeFamilyPins

namespace NspFormalization.InactiveFamilyPins
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open InactiveSupportReadout InactiveOrbitCode InactiveAlignment RelativeSupportOrbits
open TernaryObstructionTransport
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {p : Word A} {Q : Projection p} {D : Cuts Q}
variable (htrans : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
variable (L : Pattern Q D)
local notation "pts" => (supportPoint L htrans hfree)
local notation "W" => (OwnerSiteCoarsening.action htrans hfree)
local notation "K" => (unrestrictedClone A)
local notation "O" => (Ordered L htrans hfree)
local notation "R" => (Reversed L htrans hfree)

/-- Agreement of actual typed support values is an ordered transport. -/
theorem ordered_of_agrees (x y : Q.Sites) (he : Agrees L x y) : O x y :=
  ⟨1,fun i => ((W).one_act _).trans ((agrees_iff_points L htrans hfree x y).mp he i)⟩

theorem reversed_of_points (x y : Q.Sites) (hn : L.size = 2)
    (he : ∀ i, pts x i = pts y (reverseIndex i)) : R x y :=
  ⟨hn,1,fun i => ((W).one_act _).trans (he i)⟩

/-- Two actual reversed transports compose to an ordered transport. -/
theorem reverse_compose (x y z : Q.Sites) (h : R x y) (k : R y z) : O x z := by
  obtain ⟨_,g,hs⟩ := h
  obtain ⟨_,f,ks⟩ := k
  exact ⟨f*g,fun i => by rw [(W).mul_act,hs i,ks (reverseIndex i),reverseIndex_involutive]⟩

/-- If the ordered orbit determines the bit, actual reversal flips it. -/
theorem reversed_opposite (x y : Q.Sites)
    (onto : Function.Surjective (Q.siteState K))
    (ord : ∀ u v : Q.Sites, O u v ↔ Q.siteState K u = Q.siteState K v)
    (rev : ∀ u v : Q.Sites, Q.siteState K u ≠ Q.siteState K v → R u v)
    (h : R x y) : Q.siteState K y = !(Q.siteState K x) := by
  obtain ⟨z,hz⟩ := onto (!(Q.siteState K x))
  have hne : Q.siteState K x ≠ Q.siteState K z := by
    rw [hz]; cases Q.siteState K x <;> decide
  have he := reverse_compose htrans hfree L y x z (InactiveOrbitCode.reversed_symm L htrans hfree x y h) (rev x z hne)
  exact ((ord y z).mp he).trans hz

/-- In the distinct-orbit case one projection realizes the majority rule
    throughout an aligned family, because all state words are equal or
    pointwise complementary. -/
theorem distinct_family (M : Finset (Triple p)) (t : Triple p)
    (align : FamilyAligned htrans hfree L M t)
    (onto : Function.Surjective (Q.siteState K))
    (ord : ∀ u v : Q.Sites, O u v ↔ Q.siteState K u = Q.siteState K v)
    (rev : ∀ u v : Q.Sites, Q.siteState K u ≠ Q.siteState K v → R u v) :
    Feasible p K BooleanTerms.majority M := by
  classical
  refine RelativeFamilyPins.projection_family K p BooleanTerms.majority BooleanTerms.majority_idempotent BooleanTerms.majority_selfDual M t ?_
  intro z hz
  rcases align z hz with he | ⟨hn,he⟩
  · left
    intro i
    exact ((ord _ _).mp (ordered_of_agrees htrans hfree L (Q.project (t i)) (Q.project (z i)) (he i))).symm
  · right
    intro i
    exact reversed_opposite htrans hfree L (Q.project (t i)) (Q.project (z i)) onto ord rev
      (reversed_of_points htrans hfree L _ _ hn (he i))

/-- Real preautomorphisms move the projected support by the original
    forest action, without changing its state. -/
theorem moved_read (g : Action K) (z : Domain p) (j : Fin L.size) :
    pts (Q.project (act K p g z)) j = (W).act g.val (pts (Q.project z) j) := by
  rw [← move_project Q g.val z,supportPoint_move]

/-- All three argument positions of the reference word can be moved
    independently to the chosen actual ordered tuple. -/
theorem reference_moves (orbit : ∀ x y : Q.Sites, O x y) (x : Q.Sites) (t : Triple p) :
    ∃ gs : Fin 3 → Action K, ∀ i j, pts (Q.project (act K p (gs i) (t i))) j = pts x j := by
  let ex (i : Fin 3) : ∃ g : Relabelling A, ∀ j, (W).act g (pts (Q.project (t i)) j) = pts x j := orbit _ _
  let gs (i : Fin 3) : Action K := ⟨Classical.choose (ex i),trivial⟩
  exact ⟨gs,fun i j => (moved_read htrans hfree L (gs i) (t i) j).trans (Classical.choose_spec (ex i) j)⟩

/-- The same preautomorphisms for all tests send every aligned test
    wholly to one reference tuple or wholly to its actual reversal. -/
theorem moved_fibres (x : Q.Sites) (t z : Triple p) (gs : Fin 3 → Action K)
    (hgs : ∀ i j, pts (Q.project (act K p (gs i) (t i))) j = pts x j)
    (he : AlignedInputs htrans hfree L (fun i => Q.project (t i)) (fun i => Q.project (z i))) :
    ∃ y : Q.Sites, (Agrees L x y ∨ (L.size = 2 ∧ ∀ j, pts x j = pts y (reverseIndex j))) ∧
      ∀ i, Agrees L y (Q.project (act K p (gs i) (z i))) := by
  rcases he with he | ⟨hn,he⟩
  · refine ⟨x,Or.inl (fun _ => rfl),?_⟩
    intro i
    apply (agrees_iff_points L htrans hfree x _).mpr
    intro j
    rw [← hgs i j,moved_read,moved_read,(agrees_iff_points L htrans hfree _ _).mp (he i) j]
  · have hh (i : Fin 3) (j : Fin L.size) :
        pts x j = pts (Q.project (act K p (gs i) (z i))) (reverseIndex j) := by
      rw [← hgs i j,moved_read,moved_read,he i j]
    let y := Q.project (act K p (gs 0) (z 0))
    refine ⟨y,Or.inr ⟨hn,hh 0⟩,?_⟩
    intro i
    apply (agrees_iff_points L htrans hfree y _).mpr
    intro j
    have eq := (hh 0 (reverseIndex j)).symm.trans (hh i (reverseIndex j))
    rwa [reverseIndex_involutive] at eq

/-- Realize an entire aligned family by the fixed actual reference rule
    and one independent precomposition in each argument position. -/
theorem common_family (orbit : ∀ x y : Q.Sites, O x y) (x : Q.Sites)
    (g : Operation X 3) (hg : ListPreserving A g) (b : BooleanTerms.Op (Fin 3))
    (rule : ∀ y : Q.Sites, (Agrees L x y ∨ (L.size = 2 ∧ ∀ j, pts x j = pts y (reverseIndex j))) →
      ∀ xs : Fin 3 → Domain p, (∀ i, Agrees L y (Q.project (xs i))) →
        state (FinitarySiteTransport.op (unrestrictedClone A) p g hg xs) = b (fun i => state (xs i)))
    (M : Finset (Triple p)) (t : Triple p)
    (align : FamilyAligned htrans hfree L M t) : Feasible p K b M := by
  obtain ⟨gs,hgs⟩ := reference_moves htrans hfree L orbit x t
  let f := RelativeFamilyPins.movedOp K g gs
  have hff : (unrestrictedClone A).allowed 3 f := RelativeFamilyPins.moved_allowed K hg gs
  refine ⟨f,hff,?_⟩
  intro z hz
  obtain ⟨y,hy,hz'⟩ := moved_fibres htrans hfree L x t z gs hgs (align z hz)
  apply (hits_iff p K b hff z).mpr
  have he : state (op K p f hff z) = state (op K p g hg (fun i => act K p (gs i) (z i))) :=
    congrArg state (RelativeFamilyPins.moved_output K p hg gs z)
  have he' := rule y hy (fun i => act K p (gs i) (z i)) hz'
  exact he.trans (he'.trans (congrArg b (funext fun i => act_state K p (gs i) (z i))))

end
end NspFormalization.InactiveFamilyPins

namespace NspFormalization.InactiveFamilyPins
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open InactiveSupportReadout InactiveCommonPattern InactiveOrbitCode InactiveAlignment
open NativeInactiveSites NativeBottomFamily NativeSiteRecurrence RelativeNativeTransport Cslib.Complexity
open TernaryObstructionTransport
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {p : Word A} {Q : Projection p} {D : Cuts Q}
variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : RecurrentRanks A)
local notation "K" => (unrestrictedClone A)
local notation "tr" => (full_edge_transitive hh)
local notation "free" => (StandardNonhard.obstructionFree hno hh)

include hn hre in
/-- The alignment of every minimal obstruction makes the finite pin
    problem feasible, provided aligned families realize the fixed rule. -/
theorem cyclic_of_aligned (L : Pattern Q D) (common : CommonKernel L) (red : ∀ x, IrredundantAt tr free L x)
    (hp : Nonempty (Test p)) (hs : Infinite (X p.s)) (ht : Infinite (X p.t))
    (rigid : ¬ MixedConstant K p) (b : BooleanTerms.Op (Fin 3))
    (hi : BooleanTerms.Idempotent b) (hc : BooleanTerms.Cyclic b)
    (hfeas : ∀ (M : Finset (Triple p)) (t : Triple p), FamilyAligned tr free L M t → Feasible p K b M) :
    CyclicTable K p := by
  classical
  let : Infinite (X p.s) := hs
  let : Infinite (X p.t) := ht
  obtain ⟨j,hj,_,hproj,_,hinj⟩ := InactiveNativeTransport.native_injection Q hh hno hre hp rigid
  obtain ⟨U,V,_⟩ := InactiveNativeTransport.native_transport Q hn hh hno hre hp rigid hs ht
  have sat (B : Finset (Triple p)) : Feasible p K b B := by
    by_contra hb
    obtain ⟨M,_,hM⟩ := exists_minimal p K b B hb
    obtain ⟨t,htM,_,_,_⟩ := minimal_has_pair p K b M hM hi
    have hal := InactiveAlignment.family_alignment tr free L hn hh hno common red (InactiveNativeTransport.ambient_trans hh)
      hp (full_recurrent hn hh hno hre p) U V hj hproj hinj b M hM t htM
    exact hM.bad (hfeas M t hal)
  obtain ⟨f,hf,hall⟩ := InactiveAlignment.global_hits p b hh sat
  exact ⟨f,hf,b,hi,hc,fun z => (hits_iff p K b hf z).mp (hall z)⟩

end
end NspFormalization.InactiveFamilyPins
