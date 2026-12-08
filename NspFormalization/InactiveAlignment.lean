import NspFormalization.InactiveCommonPattern
import NspFormalization.PacketPinAlignment
import NspFormalization.InactiveOrbitCode

namespace NspFormalization.InactiveAlignment
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open InactiveSupportReadout InactiveCommonPattern RelativeSupportOrbits
open CanonicalCutOperations TransportSupportCancellation TernaryObstructionTransport
open RelativeNativeTransport Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {p : Word A} {Q : Projection p} {D : Cuts Q}
variable (htrans : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
variable (L : Pattern Q D)
local notation "pts" => (supportPoint L htrans hfree)

/-- The complete input product at a typed support position. -/
def readWord {n : Nat} (xs : Fin n → Q.Sites) (i : Fin L.size) :
    Σ k : InfiniteKind A, Fin n → (pick k.val).Point :=
  ⟨(L.read i).kind,fun j => (L.read i).read (xs j)⟩

theorem support_op {n : Nat} {f : Operation X n} (hp : ListPreserving A f)
    (xs : Fin n → Q.Sites) (i : Fin L.size) :
    pts (siteOp Q f hp xs) i = Point.value (pack (fun k : InfiniteKind A => induced (pick k.val) f) (readWord L xs i)) := by
  change Point.value ⟨(L.read i).kind,(L.read i).read (siteOp Q f hp xs)⟩ = _
  rw [(L.read i).read_op htrans hp]
  rfl

/-- Output equality cancels every input, including equality across two
    potentially different canonical kinds. -/
theorem cancel_positions {n : Nat} {f : Operation X n} (hp : ListPreserving A f)
    (inj : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f))
    (xs ys : Fin n → Q.Sites) (i j : Fin L.size)
    (he : pts (siteOp Q f hp xs) i = pts (siteOp Q f hp ys) j) :
    ∀ a, pts (xs a) i = pts (ys a) j := by
  rw [support_op htrans hfree L hp, support_op htrans hfree L hp] at he
  have hw := pack_injective (fun k : InfiniteKind A => induced (pick k.val) f) inj (Point.value.inj he)
  intro a
  exact congrArg Point.value (congrArg (atArgument a) hw)

/-- A single permutation of the support positions works simultaneously
    in every input of both test words. -/
def AlignedInputs {n : Nat} (xs ys : Fin n → Q.Sites) : Prop :=
  (∀ a, Agrees L (xs a) (ys a)) ∨
    (L.size = 2 ∧ ∀ a i, pts (xs a) i = pts (ys a) (reverseIndex i))

theorem cancel_ordered {n : Nat} {f : Operation X n} (hp : ListPreserving A f)
    (inj : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f)) (xs ys : Fin n → Q.Sites)
    (h : Agrees L (siteOp Q f hp xs) (siteOp Q f hp ys) ∨
      (L.size = 2 ∧ ∀ i, pts (siteOp Q f hp xs) i = pts (siteOp Q f hp ys) (reverseIndex i))) :
    AlignedInputs htrans hfree L xs ys := by
  rcases h with ha | ⟨hs,hr⟩
  · left
    intro a
    apply (agrees_iff_points L htrans hfree _ _).mpr
    intro i
    exact cancel_positions htrans hfree L hp inj xs ys i i ((agrees_iff_points L htrans hfree _ _).mp ha i) a
  · right
    exact ⟨hs,fun a i => cancel_positions htrans hfree L hp inj xs ys i (reverseIndex i) (hr i) a⟩

/-- Alignment is stated on actual fine tests, with the original owner
    projection used only for the readouts. -/
def FamilyAligned (M : Finset (Triple p)) (t : Triple p) : Prop :=
  ∀ z ∈ M, AlignedInputs htrans hfree L (fun i => Q.project (t i)) (fun i => Q.project (z i))

/-- The matched stabilizer theorem on actual real outputs descends to
    exactly the largest kernel of the owner projection. -/
theorem matched_project (x y : Domain p)
    (hm : ∀ a : Action (unrestrictedClone A),
      (kernel (unrestrictedClone A) p).r (act (unrestrictedClone A) p a x) x ↔
      (kernel (unrestrictedClone A) p).r (act (unrestrictedClone A) p a y) y) :
    Matched (Q := Q) (Q.project x) (Q.project y) := by
  intro g
  rw [move_project,move_project,Q.kernel_pullback,Q.kernel_pullback]
  exact hm ⟨g,trivial⟩

variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
local notation "K" => (unrestrictedClone A)
include hn hh hno

/-- Every distinct pair of tests in a minimal bad family aligns, using
    an actual enhanced deletion witness and the common support kernel. -/
theorem pair_alignment (common : CommonKernel L) (red : ∀ x, IrredundantAt htrans hfree L x)
    (transitive : (binary K).EdgeTransitive) (hp : Nonempty (Test p)) (hr : Recurrent K p)
    (U : FinitaryImplications.Witness K p (opposite p)) (V : FinitaryImplications.Witness K (opposite p) p)
    {j : Operation X 2} (hj : ListPreserving A j) (hproj : FirstChoice K p j hj)
    (hinj : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) j))
    (b : BooleanTerms.Op (Fin 3)) [DecidableEq (Triple p)]
    (M : Finset (Triple p)) (hM : MinimalBad p K b M)
    (t u : Triple p) (htM : t ∈ M) (huM : u ∈ M) (hne : t ≠ u) :
    AlignedInputs htrans hfree L (fun i => Q.project (t i)) (fun i => Q.project (u i)) := by
  obtain ⟨f,hf,hfi,hrest⟩ := PacketPinAlignment.enhanced_deletion K p hj hproj hinj b M hM u huM
  change ListPreserving A f at hf
  have hm := matched_deletion p K b M hM t u htM huM hne transitive hp hr U V f hf hrest
  let x := Q.project (FinitarySiteTransport.op K p f hf t)
  let y := Q.project (FinitarySiteTransport.op K p f hf u)
  have hmatch : Matched x y := matched_project (Q := Q) _ _ hm
  have hout := InactiveCommonPattern.matched_ordered htrans hfree L hn hh hno common x y (red x) (red y) hmatch
  apply cancel_ordered htrans hfree L hf hfi
  rw [siteOp_project Q f hf t,siteOp_project Q f hf u]
  exact hout

/-- Choosing one reference aligns the entire minimal obstruction, with
    no condition on the prescribed output states of its tests. -/
theorem family_alignment (common : CommonKernel L) (red : ∀ x, IrredundantAt htrans hfree L x)
    (transitive : (binary K).EdgeTransitive) (hp : Nonempty (Test p)) (hr : Recurrent K p)
    (U : FinitaryImplications.Witness K p (opposite p)) (V : FinitaryImplications.Witness K (opposite p) p)
    {j : Operation X 2} (hj : ListPreserving A j) (hproj : FirstChoice K p j hj)
    (hinj : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) j))
    (b : BooleanTerms.Op (Fin 3)) [DecidableEq (Triple p)]
    (M : Finset (Triple p)) (hM : MinimalBad p K b M) (t : Triple p) (htM : t ∈ M) :
    FamilyAligned htrans hfree L M t := by
  intro u hu
  by_cases he : t = u
  · subst u
    exact Or.inl (fun _ _ => rfl)
  · exact pair_alignment htrans hfree L hn hh hno common red transitive hp hr U V hj hproj hinj b M hM t u htM hu he

end
end NspFormalization.InactiveAlignment

namespace NspFormalization.InactiveAlignment
noncomputable section
open BinaryExtraction RelativeOperations FinitarySiteTransport TernaryObstructionTransport
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable (p : Word A) (b : BooleanTerms.Op (Fin 3))

/-- A prescribed bit on an actual ternary fine test is an invariant
    two-evaluation finite condition on the original real structure. -/
def hitCondition (z : Triple p) : FiniteCondition A (Power X 3) where
  support := [⟨p.s,fun i => (z i).val.1⟩,⟨p.t,fun i => (z i).val.2⟩]
  test f := Hits p b f z
  invariant := by
    intro f g h hf
    exact (h p.s p.t (fun i => (z i).val.1) (fun i => (z i).val.2)
      (by simp) (by simp)).symm.trans hf

/-- Compactness in the ambient clone, with no stabilizer pins and with
    actual tests of any two (possibly different) real sorts. -/
theorem global_hits [Finite S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hsat : ∀ M : Finset (Triple p), Feasible p (unrestrictedClone A) b M) :
    ∃ (f : Operation X 3), ListPreserving A f ∧ ∀ z, Hits p b f z := by
  classical
  let C := hitCondition p b
  have sat (qs : List (Sum (EvalPair X 3) (Triple p))) :
      ∃ f : Operation X 3, Pins (emptyFrame X) f ∧ ∀ q ∈ qs, (operationCondition C q).test f := by
    let pick : Sum (EvalPair X 3) (Triple p) → Option (Triple p) := fun q => match q with
      | .inl _ => none
      | .inr z => some z
    let tests := (qs.filterMap pick).toFinset
    obtain ⟨f,hf,hout⟩ := hsat tests
    refine ⟨f,fun _ x => PEmpty.elim x,?_⟩
    intro q hq
    cases q with
    | inl z => exact hf z
    | inr z => exact hout z (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.inr z,hq,rfl⟩))
  obtain ⟨f,_,hf,ht⟩ := operation_compactness (emptyFrame X) ⟨[],fun ⟨_,x⟩ => PEmpty.elim x⟩ hh C sat
  exact ⟨f,hf,ht⟩

end
end NspFormalization.InactiveAlignment
