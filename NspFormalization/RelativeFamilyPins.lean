import NspFormalization.RelativeNativeSupportFibre
import NspFormalization.TernaryObstructionTransport

set_option maxHeartbeats 350000
set_option maxRecDepth 4000

namespace NspFormalization.RelativeFamilyPins
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport TransportQuotient
open TernaryObstructionTransport
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable (K : AmbientClone A) (p : Word A)

/-- Precompose a single allowed operation by independently chosen allowed
    automorphisms in its argument positions. -/
def movedOp {n : Nat} (f : Operation X n) (a : Fin n → Action K) : Operation X n :=
  compose f (fun i => postcompose (a i).val (projection i))

theorem moved_allowed {n : Nat} {f : Operation X n} (hf : K.allowed n f)
    (a : Fin n → Action K) : K.allowed n (movedOp K f a) :=
  K.compose n n f _ hf (fun i => K.post n (a i).val _ (a i).property (K.projections n i))

theorem moved_output {n : Nat} {f : Operation X n} (hf : K.allowed n f)
    (a : Fin n → Action K) (xs : Fin n → Domain p) :
    op K p (movedOp K f a) (moved_allowed K hf a) xs =
      op K p f hf (fun i => act K p (a i) (xs i)) := rfl

/-- A self-dual idempotent Boolean rule is realized on a family whose
    bit vectors agree with a reference vector up to total complement. -/
theorem projection_family (b : BooleanTerms.Op (Fin 3)) (hi : BooleanTerms.Idempotent b)
    (hd : BooleanTerms.SelfDual b) [DecidableEq (Triple p)] (M : Finset (Triple p))
    (t : Triple p) (h : ∀ z ∈ M, (∀ i, state (z i) = state (t i)) ∨
      (∀ i, state (z i) = !state (t i))) : Feasible p K b M := by
  obtain ⟨i,hi'⟩ := conservative_bit b hi (fun j => state (t j))
  refine ⟨projection i,K.projections 3 i,?_⟩
  intro z hz
  apply (hits_iff p K b (K.projections 3 i) z).mpr
  change state (z i) = b (fun j => state (z j))
  rcases h z hz with he | he
  · rw [show (fun j => state (z j)) = (fun j => state (t j)) from funext he,he i]
    exact hi'.symm
  · rw [show (fun j => state (z j)) = BooleanTerms.neg (fun j => state (t j)) from funext he,
      hd,he i,hi']

end
end NspFormalization.RelativeFamilyPins

namespace NspFormalization.RelativeFamilyPins
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern RelativeSupportAssembly NativeBottomFamily RelativeBottomSites RelativeLowerSlices
open RelativePatternPackaging RelativeSupportOrbits RelativeKernelGlobalization TransportQuotient
open RelativeNativeSupportFibre RelativeSiteRecurrence TernaryObstructionTransport
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : ∀ t, Data A t) (p : ExternalPair (D s)) (hi : Infinite (X s))
variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (href : Refines (D s).cut E)
variable (r : ParentRead D hi ht hf E hE href) (L : Pattern (D s) hi)
variable (a : X s)
local notation "H" => Data.higherCut (D s) E
local notation "o" => Coordinate.value (Data.coord (D s)) a
local notation "Q" => Data.coord (D s)
local notation "LC" => classClone (Data.coord (D s)) H o
local notation "word" => classWord H o (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "LS" => LocalSite H o (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "F" => RelativeKernelGlobalization.forget H o (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "OD" => OwnerDomain (D s) p
local notation "par" => parentValue D p hi ht hf E hE href r
local notation "pts" => supportPoint D p hi ht hf L
local notation "W" => OwnerSiteCoarsening.action ht hf
local notation "ACT" => globalAction (Data.coord (D s)) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "O" => OrderedOrbit D p hi ht hf E hE href r L
local notation "R" => ReversedOrbit D p hi ht hf E hE href r L

/-- Local sites have exactly the same actual parent. -/
theorem local_parent (x y : LS) : par (F x) = par (F y) :=
  (parentValue_kernel D p hi ht hf E hE href r (F x) (F y)).mpr
    ((H).iseqv.trans ((H).iseqv.symm x.val.1.property) y.val.1.property)

theorem ordered_of_agrees (x y : LS) (he : Agrees L p (F x) (F y)) : O (F x) (F y) := by
  refine ⟨1,?_,?_⟩
  · rw [(W).one_act]; exact local_parent D p hi ht hf E hE href r a x y
  · intro j
    rw [(W).one_act]
    exact (agrees_iff_points D p hi ht hf L _ _).mp he j

theorem reversed_of_points (x y : LS) (hn : L.size = 2)
    (he : ∀ j, pts (F x) j = pts (F y) (reverseIndex j)) : R (F x) (F y) := by
  refine ⟨hn,1,?_,?_⟩
  · rw [(W).one_act]; exact local_parent D p hi ht hf E hE href r a x y
  · intro j
    rw [(W).one_act]
    exact he j

/-- Two reversed orbit transports compose to an ordered transport. -/
theorem reverse_compose (x y z : OD) (h : R x y) (k : R y z) : O x z := by
  obtain ⟨_,g,hp,hs⟩ := h
  obtain ⟨_,f,kp,ks⟩ := k
  refine ⟨f*g,by rw [(W).mul_act,hp,kp],?_⟩
  intro j
  rw [(W).mul_act,hs j,ks (reverseIndex j),reverseIndex_involutive]

/-- In the distinct-orbit case an actual reversed tuple has the opposite bit. -/
theorem reversed_opposite (x y : OD)
    (other : ∃ z : OD, state z ≠ state x)
    (ord : ∀ u v : OD, O u v ↔ state u = state v)
    (rev : ∀ u v : OD, state u ≠ state v → R u v)
    (h : R x y) : state y = !state x := by
  obtain ⟨z,hz⟩ := other
  have he := reverse_compose D p hi ht hf E hE href r L y x z
    (reversed_symm D p hi ht hf E hE href r L x y h) (rev x z (Ne.symm hz))
  have hs := (ord y z).mp he
  cases hx : state x <;> cases hy : state y <;> cases hzz : state z <;> simp_all

/-- A test family admits one equality or one full reversal per test,
    simultaneously over all input positions. -/
def FamilyAligned (M : Finset (Triple word)) (t : Triple word) : Prop :=
  ∀ z ∈ M, (∀ i, Agrees L p (F (t i)) (F (z i))) ∨
    (L.size = 2 ∧ ∀ i j, pts (F (t i)) j = pts (F (z i)) (reverseIndex j))

theorem distinct_family (M : Finset (Triple word)) (t : Triple word)
    (align : FamilyAligned D p hi ht hf E L a M t)
    (other : ∀ x : OD, ∃ z : OD, state z ≠ state x)
    (ord : ∀ u v : OD, O u v ↔ state u = state v)
    (rev : ∀ u v : OD, state u ≠ state v → R u v) :
    Feasible word LC BooleanTerms.majority M := by
  classical
  refine projection_family LC word BooleanTerms.majority BooleanTerms.majority_idempotent BooleanTerms.majority_selfDual M t ?_
  intro z hz
  rcases align z hz with he | ⟨hn,he⟩
  · left
    intro i
    exact ((ord _ _).mp (ordered_of_agrees D p hi ht hf E hE href r L a (t i) (z i) (he i))).symm
  · right
    intro i
    exact reversed_opposite D p hi ht hf E hE href r L (F (t i)) (F (z i))
      (other _) ord rev (reversed_of_points D p hi ht hf E hE href r L a (t i) (z i) hn (he i))


local notation "inv" => Data.higherCut_invariant (D s) E href hE
local notation "G" => ClassStabilizer Q H inv o
local notation "move" => fun (g : G) (z : LS) => act LC word (classAction Q H inv o g) z

include href in
/-- An ordered orbit transport between two local sites belongs to the
    actual real parent stabilizer. -/
theorem ordered_class_move (x y : LS) (ho : O (F x) (F y)) :
    ∃ g : G, ∀ j, (W).act g.val (pts (F x) j) = pts (F y) j := by
  obtain ⟨g,hp,hs⟩ := ho
  have he : par ((ACT).act g (F x)) = par (F y) := (parentValue_move D p hi ht hf E hE href r g (F x)).trans hp
  have hr := (parentValue_kernel D p hi ht hf E hE href r _ _).mp he
  let PH := parentHom Q H inv (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
  have he' : PH ((ACT).act g (F x)) = PH (F y) := Quotient.sound hr
  rw [PH.equivariant, RelativeMatchedStabilizers.parent_forget Q H inv o _ _ _ x,
      RelativeMatchedStabilizers.parent_forget Q H inv o _ _ _ y] at he'
  exact ⟨⟨g,he'⟩,hs⟩

omit [∀ t r, Finite (A.Colour t r)] in
theorem moved_read (g : G) (z : LS) (j : Fin L.size) :
    pts (F (move g z)) j = (W).act g.val (pts (F z) j) := by
  rw [RelativeMatchedStabilizers.forget_classAction Q H inv o _ _ _, supportPoint_move]


local notation "SF" => SameFibre D p hi ht hf E hE href r L
local notation "RF" => ReverseFibre D p hi ht hf E hE href r L

/-- After normalization of a reference word, every aligned test lies
    wholly in the reference fibre or wholly in its reversed fibre. -/
theorem moved_fibres (x : LS) (t z : Triple word) (gs : Fin 3 → G)
    (hgs : ∀ i j, pts (F (move (gs i) (t i))) j = pts (F x) j)
    (he : (∀ i, Agrees L p (F (t i)) (F (z i))) ∨
      (L.size = 2 ∧ ∀ i j, pts (F (t i)) j = pts (F (z i)) (reverseIndex j))) :
    ∃ y : LS, (SF (F x) (F y) ∨ RF (F x) (F y)) ∧ ∀ i, SF (F y) (F (move (gs i) (z i))) := by
  rcases he with he | ⟨hn,he⟩
  · refine ⟨x,Or.inl ⟨rfl,fun _ => rfl⟩,?_⟩
    intro i
    refine ⟨local_parent D p hi ht hf E hE href r a _ _,?_⟩
    apply (agrees_iff_points D p hi ht hf L _ _).mpr
    intro j
    rw [← hgs i j,moved_read D p hi ht hf E hE href L a (gs i) (t i) j,
      moved_read D p hi ht hf E hE href L a (gs i) (z i) j,
      (agrees_iff_points D p hi ht hf L _ _).mp (he i) j]
  · have hh (i : Fin 3) (j : Fin L.size) :
        pts (F x) j = pts (F (move (gs i) (z i))) (reverseIndex j) := by
      rw [← hgs i j,moved_read D p hi ht hf E hE href L a (gs i) (t i) j,
        moved_read D p hi ht hf E hE href L a (gs i) (z i) (reverseIndex j),he i j]
    let y : LS := move (gs 0) (z 0)
    refine ⟨y,Or.inr ⟨local_parent D p hi ht hf E hE href r a _ _,hn,hh 0⟩,?_⟩
    intro i
    refine ⟨local_parent D p hi ht hf E hE href r a _ _,?_⟩
    apply (agrees_iff_points D p hi ht hf L _ _).mpr
    intro j
    have eq := (hh 0 (reverseIndex j)).symm.trans (hh i (reverseIndex j))
    rwa [reverseIndex_involutive] at eq


theorem reference_moves (orbit : ∀ x y : OD, O x y) (x : LS) (t : Triple word) :
    ∃ gs : Fin 3 → G, ∀ i j, pts (F (move (gs i) (t i))) j = pts (F x) j := by
  let ex (i : Fin 3) : ∃ g : G, ∀ j, (W).act g.val (pts (F (t i)) j) = pts (F x) j :=
    ordered_class_move D p hi ht hf E hE href r L a (t i) x (orbit (F (t i)) (F x))
  let gs (i : Fin 3) : G := Classical.choose (ex i)
  refine ⟨gs,?_⟩
  intro i j
  have he : (W).act (gs i).val (pts (F (t i)) j) = pts (F x) j := Classical.choose_spec (ex i) j
  exact (moved_read D p hi ht hf E hE href L a (gs i) (t i) j).trans he

/-- Realize an entire aligned family by one fixed fibre rule and one
    precomposition of its argument positions. -/
theorem common_family (orbit : ∀ x y : OD, O x y) (x : LS)
    (g : Operation (fun _ : Unit => CutClass H o) 3)
    (hg : (LC).allowed 3 g) (b : BooleanTerms.Op (Fin 3))
    (rule : ∀ y : LS, (SF (F x) (F y) ∨ RF (F x) (F y)) →
      ∀ xs : Fin 3 → LS, (∀ i, SF (F y) (F (xs i))) →
        state (op LC word g hg xs) = b (fun i => state (xs i)))
    (M : Finset (Triple word)) (t : Triple word)
    (align : FamilyAligned D p hi ht hf E L a M t) :
    Feasible word LC b M := by
  obtain ⟨gs,hgs⟩ := reference_moves D p hi ht hf E hE href r L a orbit x t
  let acts : Fin 3 → Action LC := fun i => classAction Q H inv o (gs i)
  let f := movedOp LC g acts
  have hff : (LC).allowed 3 f := moved_allowed LC hg acts
  refine ⟨f,hff,?_⟩
  intro z hz
  obtain ⟨y,hy,hz'⟩ := moved_fibres D p hi ht hf E hE href r L a x t z gs hgs (align z hz)
  apply (hits_iff word LC b hff z).mpr
  have he : state (op LC word f hff z) = state (op LC word g hg (fun i => act LC word (acts i) (z i))) :=
    congrArg state (moved_output LC word hg acts z)
  have he' : state (op LC word g hg (fun i => act LC word (acts i) (z i))) = b (fun i => state (act LC word (acts i) (z i))) :=
    rule y hy (fun i => move (gs i) (z i)) hz'
  exact he.trans (he'.trans (congrArg b (funext fun i => act_state LC word (acts i) (z i))))

variable [Countable S] [∀ t, Countable (X t)] [Finite S] [DecidableEq S]
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (within : ∀ z : FineDomain (D s) p, E.r z.val.1 z.val.2)
variable (common : CommonSupport D p hi ht hf E hE href r L)

include within common hh hno in
/-- Choose the Boolean rule before any finite test family is specified.
    Only the finite preautomorphisms depend on the aligned reference. -/
theorem common_rule (orbit : ∀ x y : OD, O x y) (x : LS) :
    ∃ b : BooleanTerms.Op (Fin 3), BooleanTerms.Idempotent b ∧ BooleanTerms.Cyclic b ∧
      ∀ (M : Finset (Triple word)) (t : Triple word),
        FamilyAligned D p hi ht hf E L a M t → Feasible word LC b M := by
  obtain ⟨g,b,hg,hi',hc,hr⟩ := native_fibre_term D p hi ht hf E hE href r L within common orbit hh hno a x
  exact ⟨b,hi',hc,fun M t hal => common_family D p hi ht hf E hE href r L a orbit x g hg b hr M t hal⟩

end
end NspFormalization.RelativeFamilyPins
