import NspFormalization.ProjectedPacketUniformMinority
import NspFormalization.ProjectedRigidBottomKernel
import NspFormalization.ProjectedVisibleAncestorPair
import NspFormalization.ProjectedVisibleCopyLaws

namespace NspFormalization.ProjectedVisibleSeedReduction

open AgeExtensionSchedule BinaryExtraction Cslib.Complexity HierarchicalCopiedAge
open HierarchicalRankCoverage NativeBottomFamily NativeInactiveSites ProjectedComparisonMasks
open ProjectedVisibleCopyLaws RelativeNativeTransport RelativeOperations
open SafeBandProjectedAge (Scheme Copy copyLanguage copy_finite projected_finite)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable {n : (allHierarchy hom normal nonhard).Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable (ha : ExactAge (allHierarchy hom normal nonhard) P M)
variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)
variable [∀ c, Countable (M.Point c)]

local instance copiedSortFinite : Finite (Copy P) := copy_finite P
local instance copiedColourFinite (c e : Copy P) : Finite (M.palette.Colour c e) := projected_finite c.1 e.1

local notation "H" => allHierarchy hom normal nonhard
local notation "K" => unrestrictedClone M.palette
local notation "hnoM" => HierarchicalListReduction.projected_nonhard H P M ha
local notation "D" => fun c => chooseData c homM hnoM

include ha homM in
/-- A realized copied pair without a cyclic seed has infinite endpoints,
    two inactive colours and no uniform binary semilattice. -/
theorem inactive_rigid_of_no_seed (p : Word M.palette) (hp : Nonempty (Test p))
    (hn : ¬ CyclicTable K p) :
    Infinite (M.Point p.s) ∧ Infinite (M.Point p.t) ∧
      (Inactive D p.first ∧ Inactive D p.second) ∧ ¬ MixedConstant K p := by
  classical
  have hs : Infinite (M.Point p.s) := by
    apply not_finite_iff_infinite.mp
    intro hs
    by_cases ht : Finite (M.Point p.t)
    · exact hn (RecurrentPairTables.finite_cyclic homM hnoM p hp hs ht)
    · exact RecurrentPairTables.mixed_no_test_converse homM hnoM p hp hs (not_finite_iff_infinite.mp ht)
  have ht : Infinite (M.Point p.t) := not_finite_iff_infinite.mp
    (fun ht => RecurrentPairTables.mixed_no_test homM hnoM p hp hs ht)
  refine ⟨hs,ht,?_,fun hm => hn (cyclic_of_mixed K p hm)⟩
  by_contra hact
  exact hn (ProjectedPacketUniformMinority.cyclic_of_active P M ha homM p hp hs ht (not_and_or.mp hact))

include ha homM in
/-- For the actual visible table it suffices to treat the infinite inactive
    rigid words whose fine representatives induce the same comparison masks. -/
theorem of_infinite_inactive_rigid
    (seeds : ∀ (s t : Copy P) (a b : Colour P M (s,t)) (h : a ≠ b),
      let p := wordOf P M a b h
      Infinite (M.Point s) → Infinite (M.Point t) →
      (Inactive D p.first ∧ Inactive D p.second) → ¬ MixedConstant K p →
      (∀ (u w : Site H P s t), u.label = p.first → w.label = p.second →
        ∀ i j x, Mask H P u i j x ↔ Mask H P w i j x) →
      CyclicTable K p) :
    ∃ f : HierarchicalIndexTable.RawCopyOp (A := A) H P,
      HierarchicalIndexTable.CopyLaws H M f := by
  classical
  apply of_cyclic_seeds P M ha homM
  intro s t a b h
  let p := wordOf P M a b h
  change CyclicTable K p
  by_contra hn
  have hp := wordOf_realized P M a b h
  obtain ⟨hs,ht,hi,hr⟩ := inactive_rigid_of_no_seed P M ha homM p hp hn
  obtain ⟨test⟩ := hp
  exact hn (seeds s t a b h hs ht hi hr (fun u w hu hw i j x =>
    ProjectedVisibleAncestorPair.same_masks P M ha homM p test u w hu hw hn i j x))

section Double
open ProjectedDuplicatedCopies ProjectedRigidBottomKernel

local notation "Q" => doubled P
local notation "N" => ProjectedDuplicatedCopies.model P (fold P) M
local notation "haN" => exact_age H P (fold P) M ha
local notation "homN" => homogeneous P (fold P) M homM
local notation "hnoN" => HierarchicalListReduction.projected_nonhard H Q N haN
local notation "DN" => fun c => chooseData c homN hnoN

/-- On the doubled actual palette only distinct-copy words are needed.
    List preservation synchronizes the two copies of every point. -/
theorem of_distinct_copy_infinite_inactive_rigid
    (seeds : ∀ (s t : Copy Q) (a b : Colour Q N (s,t)) (h : a ≠ b),
      let p := wordOf Q N a b h
      s ≠ t → Infinite ((N).Point s) → Infinite ((N).Point t) →
      (Inactive DN p.first ∧ Inactive DN p.second) → ¬ MixedConstant (unrestrictedClone (N).palette) p →
      (∀ (u w : Site H Q s t), u.label = p.first → w.label = p.second →
        ∀ i j x, Mask H Q u i j x ↔ Mask H Q w i j x) →
      CyclicTable (unrestrictedClone (N).palette) p) :
    ∃ f : HierarchicalIndexTable.RawCopyOp (A := A) H P,
      HierarchicalIndexTable.CopyLaws H M f := by
  classical
  apply of_cyclic_seeds P M ha homM
  intro s t a b h
  let p := wordOf P M a b h
  apply cyclic_of_double P M p
  let : ∀ c : Copy Q, Countable ((N).Point c) := fun c =>
    inferInstanceAs (Countable (M.Point (forget P (fold P) c)))
  let q := doubleWord P M p
  change CyclicTable (unrestrictedClone (N).palette) q
  by_contra hn
  obtain ⟨test⟩ := doubleWord_realized P M p (wordOf_realized P M a b h)
  let a' : Colour Q N (q.s,q.t) := ⟨a.val,⟨test.first.1,test.first.2,test.first_colour⟩⟩
  let b' : Colour Q N (q.s,q.t) := ⟨b.val,⟨test.second.1,test.second.2,test.second_colour⟩⟩
  have h' : a' ≠ b' := fun he =>
    h (Subtype.ext (congrArg (fun c : Colour Q N (q.s,q.t) => c.val) he))
  obtain ⟨hs,ht,hi,hr⟩ := inactive_rigid_of_no_seed Q N haN homN q ⟨test⟩ hn
  exact hn (seeds q.s q.t a' b' h' (doubleWord_distinct P M p) hs ht hi hr
    (fun u w hu hw i j x => ProjectedVisibleAncestorPair.same_masks Q N haN homN q test u w hu hw hn i j x))

end Double
end NspFormalization.ProjectedVisibleSeedReduction
