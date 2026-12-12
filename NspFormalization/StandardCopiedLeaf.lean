import NspFormalization.StandardCopiedLeafInterface
import NspFormalization.HierarchicalAgeLimit
import NspFormalization.ProjectedVisibleSeedReduction
import NspFormalization.ProjectedVisibleBottomActivity
import NspFormalization.ProjectedRigidReferenceCyclic

namespace NspFormalization.StandardCopiedLeaf

open AgeExtensionSchedule BinaryExtraction Cslib.Complexity
open HierarchicalRankCoverage HierarchicalCopiedAge
open SafeBandProjectedAge (Scheme Copy copyLanguage)
open ProjectedVisibleCopyLaws ProjectedVisibleSeedReduction
open ProjectedDuplicatedCopies RelativeNativeTransport RelativeOperations

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

local notation "H" => allHierarchy hom normal nonhard

/-- The actual hierarchy supplies the finite copied-age leaf operations. -/
theorem copies_available :
    StandardGroupedSearch.CopiesAvailable hom normal nonhard := by
  intro n _
  let : Finite (H).Rank := all_rank_finite hom normal nonhard
  let P := HierarchicalCopiedAge.nativeScheme H n
  obtain ⟨M,hcount,_,homM,ha⟩ := HierarchicalAgeLimit.native_limit H
    (all_root_finite hom normal nonhard) (all_proper_finite hom normal nonhard) n
  let : Countable (Sigma M.Point) := hcount
  let : ∀ c, Countable (M.Point c) := fun c =>
    Function.Injective.countable (f := fun t => (⟨c,t⟩ : Sigma M.Point))
      (fun x y h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  refine ⟨M,ha,?_⟩
  apply of_distinct_copy_infinite_inactive_rigid P M ha homM
  intro s t a b h
  dsimp only
  intro hst hs ht _ _ _
  let Q := doubled P
  let N := ProjectedDuplicatedCopies.model P (fold P) M
  have ha' := exact_age H P (fold P) M ha
  have ho' := homogeneous P (fold P) M homM
  let : ∀ c : Copy Q, Countable (N.Point c) := fun c =>
    inferInstanceAs (Countable (M.Point (forget P (fold P) c)))
  have hs' : Infinite (X s.1) := not_finite_iff_infinite.mp (fun hfin =>
    (not_finite_iff_infinite.mpr hs) ((ProjectedVisibleBottomActivity.finite_iff H Q N ha' s).mp hfin))
  have ht' : Infinite (X t.1) := not_finite_iff_infinite.mp (fun hfin =>
    (not_finite_iff_infinite.mpr ht) ((ProjectedVisibleBottomActivity.finite_iff H Q N ha' t).mp hfin))
  exact ProjectedRigidReferenceCyclic.actual_cyclic Q N ha' ho' (wordOf Q N a b h) (wordOf_realized Q N a b h) hs' ht' hst ⟨⟨a.val,rfl⟩,⟨b.val,rfl⟩⟩

end NspFormalization.StandardCopiedLeaf
