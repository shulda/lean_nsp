import NspFormalization.StandardNativeRootProduct
import NspFormalization.StandardNativeProperProduct
import NspFormalization.StandardNativeOrientedProductEndpoint

namespace NspFormalization.StandardNativeProductSchedule

open StandardIndexEncoding StandardHierarchyPrefix
open Cslib.Complexity BinaryExtraction HierarchicalProjectionReadout
open StandardNativeOrientedDisplayContracts (PlacementRules ProductRules)
open StandardNativeOrientedProductEndpoint (ScheduledProductRules)
open StandardNativeOrientedAssembly (rawOrders)
open StandardParentQueries
open StandardProtectedOracle (HardOK)
open StandardProtectedLevelMotion (config)
open StandardWindowAudit (ProtectedRel)
open StandardSearchRecursion (flat)
open StandardGroupedSearch (processed prefix_mem processed_append processed_injective processed_image)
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

/-- The placement and product arguments allow any list of protected
constraints on the original variables. -/
theorem scheduled_extra
    (L : List (Level (A := A))) (ho : L.Pairwise Before) (hall : ∀ q, q ∈ L)
    (done todo : List (Level (A := A))) (p : Level (A := A)) (hL : L = done ++ p :: todo)
    (P : Packet A) (hP : HardOK (ProtectedRel (done.map (config H))) P)
    (hp : valid (done.length + 1) (flat P) = true)
    (extra : Input A) (hc : valid done.length (relaxed (levelScope H p) P ++ extra) = true)
    (he : ∀ a ∈ tags extra, a ∈ tags (original P))
    (hExtra : ∀ e ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) e) :
    let ls := processed L done.length
    let J := StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra
    PlacementRules H p ls J ∧ ProductRules H p ls J := by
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
  constructor
  · intro I hI _ d c ha
    exact StandardNativeOrientedWeakPlacement.weak_placement H p ls I P hp extra hc he hI
      done hbefore hmem hP hExtra d c ha
  · intro I hs hI os _ o hvo hbase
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

theorem scheduled_product
    (L : List (Level (A := A))) (ho : L.Pairwise Before) (hall : ∀ q, q ∈ L) :
    ScheduledProductRules H L := by
  intro done todo p hL P hP hp
  have compiled (extra : Input A) (hc : valid done.length (relaxed (levelScope H p) P ++ extra) = true)
      (he : ∀ a ∈ tags extra, a ∈ tags (original P))
      (hExtra : ∀ e ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) e) :
      ProductRules H p (processed L done.length)
        (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) :=
    (scheduled_extra hom normal nonhard L ho hall done todo p hL P hP hp extra hc he hExtra).2
  refine ⟨compiled [] (by simpa using relaxed_valid (levelScope H p) done.length P hp)
    (by simp [tags]) (by simp),?_⟩
  intro q hq
  have hpair := (StandardParentPartitionState.pairs_iff (config H p).scope P q).mp hq
  have hx := ((StandardParentPartitionState.selected_iff (config H p).scope P q.1).mp hpair.1).1
  have hy := ((StandardParentPartitionState.selected_iff (config H p).scope P q.2).mp hpair.2).1
  let c := testC (levelScope H p) false q.1 q.2
  obtain ⟨_,hc,he,hExtra⟩ := StandardNativeInitialAssembly.separation_extra H p P done q.1 q.2 hx hy hp
  exact compiled [c] hc he hExtra


section Dichotomy

/-- The hierarchy itself supplies one schedule and all its oriented rules. -/
theorem schedule : StandardNativeOrientedDichotomy.Schedule hom normal nonhard := by
  obtain ⟨L,hall,ho,_⟩ := exists_schedule (A := A)
  exact ⟨L,ho,hall,StandardNativeOrientedProductEndpoint.scheduled_rules H L ho
    (scheduled_product hom normal nonhard L ho hall)⟩

include hom normal in
/-- The native complexity dichotomy with the finite tractability theorem as
    its only additional input. The ordered hierarchy is discharged. -/
theorem dichotomy_of_finite (hfinite : FineWNUCertificate.FiniteWNUTractability) :
    StandardNetwork.problem A ∈ Cslib.Complexity.P (StandardNetwork.encoding A) ∨
      NPComplete (StandardNetwork.encoding A) (StandardNetwork.problem A) :=
  StandardNativeOrientedDichotomy.dichotomy_of_rules normal hom hfinite
    fun hom' normal' nonhard' _ => schedule hom' normal' nonhard'

end Dichotomy

end NspFormalization.StandardNativeProductSchedule
