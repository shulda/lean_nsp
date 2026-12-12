import NspFormalization.StandardNativeRootProduct
import NspFormalization.StandardNativeProperProduct
import NspFormalization.StandardNativeOrientedProductEndpoint

namespace NspFormalization.StandardNativeProductSchedule

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open Cslib.Complexity BinaryExtraction HierarchicalProjectionReadout
open StandardNativeOrientedDisplayContracts (ProductRules)
open StandardNativeOrientedProductEndpoint (ScheduledProductRules)
open StandardNativeOrientedAssembly (rawOrders)
open StandardNativeRowFamily (assembly)
open StandardParentQueries
open StandardProtectedOracle (HardOK)
open StandardProtectedLevelMotion (config)
open StandardWindowAudit (Protected ProtectedRel)
open StandardSearchRecursion (flat)
open StandardGroupedSearch (processed prefix_mem processed_append processed_injective processed_image)
open StandardRowStateSize (ChildState)
open Cslib.Logic.PL (Constraint)

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable [∀ s, Nonempty (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

local notation "H" => HierarchicalRankCoverage.allHierarchy hom normal nonhard
local instance rootFinite : Finite (H).RootType :=
  HierarchicalRankCoverage.all_root_finite hom normal nonhard
local instance properFinite (k : ActualCutForest.CutIndex.Kind A) : Finite ((H).ProperType k) :=
  HierarchicalRankCoverage.all_proper_finite hom normal nonhard k

theorem scheduled_product
    (L : List (Level (A := A))) (ho : L.Pairwise Before) (hall : ∀ q, q ∈ L) :
    ScheduledProductRules H L := by
  intro done todo p hL P hP hp
  let ls := processed L done.length
  have hd : done.Nodup := (List.nodup_append.mp (hL ▸ schedule_nodup L ho)).1
  have hinj : Function.Injective ls := by
    change Function.Injective (processed L done.length)
    rw [hL,processed_append]
    exact processed_injective done hd
  have hprefix (q : Level (A := A)) : StandardPrefixCopyScheme.keep ls q ↔ q ∈ done := by
    change StandardPrefixCopyScheme.keep (processed L done.length) q ↔ q ∈ done
    rw [hL,processed_append]
    exact processed_image done q
  have hmem (i : Fin done.length) : ls i ∈ done := (hprefix _).mp ⟨i,rfl⟩
  have hbefore (q : Level (A := A)) (hq : q ∈ done) : Before q p :=
    (List.pairwise_append.mp (hL ▸ ho)).2.2 q hq p List.mem_cons_self
  have compiled (extra : Input A) (hc : valid done.length (relaxed (levelScope H p) P ++ extra) = true)
      (he : ∀ a ∈ tags extra, a ∈ tags (original P))
      (hExtra : ∀ e ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) e) :
      ProductRules H p ls (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) := by
    intro I hs hI os _ o hvo hbase
    have hraw := (StandardNativeOrientedAssembly.valid_iff H p ls I o).mp hvo
    cases p with
    | none =>
      exact StandardNativeRootProduct.product_rule H ls I hI P hp extra hc he hs (rawOrders H none I o)
        hinj hraw done hbefore hmem hP hExtra hbase
    | some k =>
      have hk := (H).repKind k
      have ha := StandardPrefixCopyScheme.keepsAncestors_of_schedule H ls done todo ((H).rep k)
        (by rw [hk]; exact hL ▸ ho) (by rw [hk]; exact fun q => hL ▸ hall q) hprefix
      exact StandardNativeProperProduct.product_rule k ls I hI P hp extra hc he hs (rawOrders H (some k) I o)
        hinj ha hraw done hbefore hmem hP hExtra hbase
  refine ⟨compiled [] (by simpa using relaxed_valid (levelScope H p) done.length P hp)
    (by simp [tags]) (by simp),?_⟩
  intro q hq
  have hpair := (StandardParentPartitionState.pairs_iff (config H p).scope P q).mp hq
  have hx := ((StandardParentPartitionState.selected_iff (config H p).scope P q.1).mp hpair.1).1
  have hy := ((StandardParentPartitionState.selected_iff (config H p).scope P q.2).mp hpair.2).1
  let scope := levelScope H p
  let c := testC scope false q.1 q.2
  have hperm : (relaxed scope P ++ [c]).Perm (separated scope P q.1 q.2) := by
    simpa only [separated,List.append_nil] using (List.perm_middle (a := c) (l₁ := relaxed scope P) (l₂ := []))
  have hc := (StandardDisplayPacket.valid_perm done.length _ _ hperm).mpr (separated_valid scope _ P q.1 q.2 hx hy hp)
  have he : ∀ a ∈ tags [c], a ∈ tags (original P) := by
    intro a ha
    apply (mem_tags_separated scope P q.1 q.2 a hx hy).mp
    change a ∈ tagsC c ++ tags (relaxed scope P)
    exact List.mem_append_left _ (by simpa [tags] using ha)
  have hExtra : ∀ e ∈ [c].map Constraint.rel, ProtectedRel ((p :: done).map (config H)) e := by
    intro e he
    have hec : e = c.rel := by simpa using he
    subst e
    exact ⟨config H p,by simp,false,q.1.1,q.2.1,rfl⟩
  exact compiled [c] hc he hExtra


section Dichotomy

open StandardFiniteDetachmentEndgame (Side sidePalette)

include hom normal in
/-- The native complexity dichotomy with the finite tractability theorem as
    its only additional input. The ordered hierarchy is discharged. -/
theorem dichotomy_of_finite (hfinite : FineWNUCertificate.FiniteWNUTractability) :
    StandardNetwork.problem A ∈ Cslib.Complexity.P (StandardNetwork.encoding A) ∨
      NPComplete (StandardNetwork.encoding A) (StandardNetwork.problem A) := by
  apply StandardNativeOrientedProductEndpoint.dichotomy_of_product normal hom hfinite
  intro hom' normal' nonhard' _
  obtain ⟨L,hall,ho,_⟩ := StandardHierarchyPrefix.exists_schedule (A := sidePalette A false)
  exact ⟨L,ho,hall,scheduled_product hom' normal' nonhard' L ho hall⟩

end Dichotomy

end NspFormalization.StandardNativeProductSchedule
