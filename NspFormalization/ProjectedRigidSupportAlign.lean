import NspFormalization.ProjectedRigidActualOrdered
import NspFormalization.ProjectedRigidActualTransport

set_option maxHeartbeats 2000000

namespace NspFormalization.ProjectedRigidSupportAlign
noncomputable section
open AgeExtensionSchedule BinaryExtraction FinitaryImplications FinitarySiteTransport
open RelativeOperations RelativeNativeTransport
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry Cslib.Complexity
open HierarchicalCopiedAge HierarchicalRankCoverage HierarchicalProjectionReadout
open ProjectedSupportComparisonWitness ProjectedSupportDescent ProjectedSupportOwnerAncestry
open ProjectedOwnerOnlySupport ProjectedMixedAlgebraicity ProjectedOwnerReadout ProjectedSupportProduct
open NativeSiteRecurrence SiteCyclicDiagram
open SafeBandProjectedAge (Scheme Copy copyLanguage copy_finite projected_finite)
universe v z
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
section Frame
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)
local notation "E" => Entry H P M ha

/-- The equality read in a slot is equivalent to fixing its literal entry. -/
theorem slot_fix {c : Copy P} (r : Slot H P c) (x : M.Point c)
    (g : Relabelling M.palette) :
    agrees H P M ha r (g.forward c x) x ↔
      ∀ a ∈ entries H P M ha r x, (entryAction H P M ha).act g a = a := by
  cases r with
  | omitted => simp [agrees,entries]
  | real =>
    change g.forward c x = x ↔ ∀ a ∈ [(Sum.inl ⟨c,x⟩ : E)], (entryAction H P M ha).act g a = a
    simp only [List.mem_singleton]
    constructor
    · rintro h a rfl
      exact congrArg (fun z : M.Point c => (Sum.inl ⟨c,z⟩ : E)) h
    · intro h
      have he := h _ rfl
      exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj he)).2
  | owner d hd =>
    change copyOwner H P M ha d c hd (g.forward c x) = copyOwner H P M ha d c hd x ↔
      ∀ a ∈ [(Sum.inr ⟨d,copyOwner H P M ha d c hd x⟩ : E)], (entryAction H P M ha).act g a = a
    simp only [List.mem_singleton]
    constructor
    · rintro h a rfl
      exact congrArg (fun z : Owner H P M ha d => (Sum.inr ⟨d,z⟩ : E)) h
    · intro h
      have he := h _ rfl
      exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj he)).2

variable {I : Type z} {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles H P (c i) (e i))) (i : I)
local notation "R" => Reads H P (roles H P (c i) (e i))
local notation "D" => Sites H P M ref i

/-- The stabilizer for an owner-only read is exactly the pointwise fixer
    of the actual generator frame. -/
theorem frame_fix (r : R) (hr : ∀ j, r j ≠ .real) (x : D)
    (g : Relabelling M.palette) :
    same H P M ha r (NativeSiteRecurrence.act g x).val x.val ↔
      (fixMixed H P M ha (generatorFrame H P M ha ref i r x)).mem g := by
  have he (j : Bool) : generatorEntries H P M ha ref i r x j = entries H P M ha (r j) (x.val j) := by
    unfold generatorEntries
    rw [generator_eq_of_no_real H P (r j) (hr j)]
  constructor
  · intro h a hm
    obtain ⟨j,hj⟩ := (mem_generatorFrame H P M ha ref i r x a).mp hm
    rw [he j] at hj
    exact (slot_fix H P M ha (r j) (x.val j) g).mp (h j) a hj
  · intro h j
    apply (slot_fix H P M ha (r j) (x.val j) g).mpr
    intro a hm
    exact h a (generator_mem_frame H P M ha ref i r x j a (by rwa [he j]))

/-- Every generator entry is an actual owner value. -/
theorem frame_owner (r : R) (x : D) (a : E)
    (hm : a ∈ generatorFrame H P M ha ref i r x) :
    ∃ (d : CutIndex A) (y : Owner H P M ha d), a = .inr ⟨d,y⟩ := by
  obtain ⟨j,hj⟩ := (mem_generatorFrame H P M ha ref i r x a).mp hm
  obtain ⟨d,hc,_,hy⟩ := generator_entry_owner H P M ha (r j) (x.val j) a hj
  exact ⟨d,_,hy⟩

variable (hroot : Finite H.RootType) (hproper : ∀ p, Finite (H.ProperType p))
variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)

include hroot hproper homM in
/-- Fixing all entries of a second frame entails actual unary coverage of
    each owner entry of that frame by the first. -/
theorem covered_of_fix (L K : List E)
    (hf : ∀ g, (fixMixed H P M ha L).mem g → (fixMixed H P M ha K).mem g)
    (d : CutIndex A) (y : Owner H P M ha d) (hm : (.inr ⟨d,y⟩ : E) ∈ K) :
    Covered H P M ha L (.inr ⟨d,y⟩) := by
  have hi := ProjectedComparisonAmalgamation.cut_infinite (hom := hom) (nonhard := nonhard) d
  have hfin : Finite ((ownerAction H P M ha d).Orbit (fixMixed H P M ha L) y) := by
    apply Finite.of_injective (fun _ : (ownerAction H P M ha d).Orbit (fixMixed H P M ha L) y => ())
    intro a b _
    have he (z : (ownerAction H P M ha d).Orbit (fixMixed H P M ha L) y) : z.val = y := by
      obtain ⟨g,hg,hz⟩ := z.property
      have he' := hf g hg _ hm
      have he'' : (ownerAction H P M ha d).act g y = y := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj he')).2
      exact hz.symm.trans he''
    exact Subtype.ext ((he a).trans (he b).symm)
  exact (mixed_frame_iff H P M ha hroot hproper homM d hi L y).mp hfin

variable (ref' : (i : I) → Site M.Point (roles H P (c i) (e i)))

include hroot hproper homM in
/-- Actual owner frames with equal pointwise stabilizers cover the same
    ancestor entries. -/
theorem frame_coverage (r s : R) (x : D) (y : Sites H P M ref' i)
    (hf : ∀ g, (fixMixed H P M ha (generatorFrame H P M ha ref i r x)).mem g ↔
      (fixMixed H P M ha (generatorFrame H P M ha ref' i s y)).mem g) (a : E) :
    Covered H P M ha (generatorFrame H P M ha ref i r x) a ↔
      Covered H P M ha (generatorFrame H P M ha ref' i s y) a := by
  constructor
  · rintro ⟨b,hb,hba⟩
    obtain ⟨d,z,rfl⟩ := frame_owner H P M ha ref i r x b hb
    exact covered_trans H P M ha _ (covered_of_fix H P M ha hroot hproper homM _ _ (fun g => (hf g).mpr) d z hb) hba
  · rintro ⟨b,hb,hba⟩
    obtain ⟨d,z,rfl⟩ := frame_owner H P M ha ref' i s y b hb
    exact covered_trans H P M ha _ (covered_of_fix H P M ha hroot hproper homM _ _ (fun g => (hf g).mp) d z hb) hba

include hroot hproper homM in
/-- The irredundant frames of distinct actual state orbits have unique
    mutually determining matches, without identifying equivalent cut indices. -/
theorem frame_match (r s : R) (x : D) (y : Sites H P M ref' i)
    (hx : Irredundant H P M ha ref i r x) (hy : Irredundant H P M ha ref' i s y)
    (hf : ∀ g, (fixMixed H P M ha (generatorFrame H P M ha ref i r x)).mem g ↔
      (fixMixed H P M ha (generatorFrame H P M ha ref' i s y)).mem g)
    (b : E) (hb : b ∈ generatorFrame H P M ha ref' i s y) :
    ∃! a, a ∈ generatorFrame H P M ha ref i r x ∧
      Determines H P M ha a b ∧ Determines H P M ha b a := by
  have hc := frame_coverage H P M ha ref i hroot hproper homM ref' r s x y hf
  obtain ⟨a,ha',hab⟩ := (hc b).mpr ⟨b,hb,fun _ h => h⟩
  obtain ⟨d,hd,hda⟩ := (hc a).mp ⟨a,ha',fun _ h => h⟩
  have he := irredundant_determines_eq H P M ha ref' i s y hy d b hd hb (determines_trans H P M ha hda hab)
  subst d
  refine ⟨a,⟨ha',hab,hda⟩,?_⟩
  rintro a' ⟨ha'',hab',hba'⟩
  exact irredundant_determines_eq H P M ha ref i r x hx a' a ha'' ha'
    (determines_trans H P M ha hab' hda)

end Frame
end
end NspFormalization.ProjectedRigidSupportAlign
