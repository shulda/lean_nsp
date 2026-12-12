import NspFormalization.StandardNativeOrientedDichotomy
import NspFormalization.StandardNativeOrientedWeakPlacement

namespace NspFormalization.StandardNativeOrientedProductEndpoint

open StandardIndexEncoding StandardIndexedCertificate StandardParentQueries StandardHierarchyPrefix
open Cslib.Complexity BinaryExtraction HierarchicalProjectionReadout
open StandardNativeOrientedDisplayContracts (PlacementRules ProductRules ScheduledRules)
open StandardProtectedOracle (HardOK)
open StandardProtectedLevelMotion (config)
open StandardWindowAudit (Protected ProtectedRel)
open StandardSearchRecursion (flat)
open StandardGroupedSearch (processed prefix_mem)
open Cslib.Logic.PL (Constraint)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable {n : Nat} (ls : Fin n → Level (A := A))

variable (P : Packet A) (hv : valid (n+1) (flat P) = true)
variable (done : List (Level (A := A))) (hb : ∀ q ∈ done, Before q p) (hprefix : ∀ i, ls i ∈ done)
variable (hP : Protected (done.map (config H)) P)

include hv hb hprefix hP in
private theorem placement_base :
    PlacementRules H p ls (StandardDisplayPacket.base (levelScope H p) (levelComponent H p) P) := by
  intro I hs _ d c ha
  apply StandardNativeOrientedWeakPlacement.weak_placement H p ls I P hv [] _ _ hs done hb hprefix hP _ d c ha
  · simpa using relaxed_valid (levelScope H p) n P hv
  · simp [tags]
  · simp

include hv hb hprefix hP in
private theorem placement_separation (a b : Tag S) (ha : a ∈ occurrences P) (hab : b ∈ occurrences P) :
    PlacementRules H p ls (StandardDisplayPacket.separation (levelScope H p) (levelComponent H p) P a b) := by
  let R := levelScope H p
  let c := testC R false a b
  have hperm : (relaxed R P ++ [c]).Perm (separated R P a b) := by
    simpa only [separated,List.append_nil] using
      (List.perm_middle (a := c) (l₁ := relaxed R P) (l₂ := []))
  have hc := (StandardDisplayPacket.valid_perm n _ _ hperm).mpr (separated_valid R n P a b ha hab hv)
  have he : ∀ q ∈ tags [c], q ∈ tags (original P) := by
    intro q hq
    apply (mem_tags_separated R P a b q ha hab).mp
    change q ∈ tagsC c ++ tags (relaxed R P)
    exact List.mem_append_left _ (by simpa [tags] using hq)
  have hE : ∀ l ∈ [c].map Constraint.rel, ProtectedRel ((p :: done).map (config H)) l := by
    intro l hl
    have hlc : l = c.rel := by simpa using hl
    subst l
    exact ⟨config H p, by simp, false, a.1, b.1, rfl⟩
  intro I hs _ d x hx
  exact StandardNativeOrientedWeakPlacement.weak_placement H p ls I P hv [c] hc he hs done hb hprefix hP hE d x hx

/-- The guarded strict product rules for precisely the literal display
    queries made on the protected domain of the schedule. -/
def ScheduledProductRules (L : List (Level (A := A))) : Prop :=
  ∀ (done todo : List (Level (A := A))) (p : Level (A := A)), L = done ++ p :: todo →
    ∀ I : Packet A, HardOK (ProtectedRel (done.map (config H))) I →
      valid (done.length + 1) (flat I) = true →
    let ls := processed L done.length
    let r := config H p
    ProductRules H p ls (StandardDisplayPacket.base r.scope r.component I) ∧
      ∀ q ∈ StandardParentPartitionState.pairs r.scope I,
        ProductRules H p ls (StandardDisplayPacket.separation r.scope r.component I q.1 q.2)

theorem scheduled_rules (L : List (Level (A := A))) (ho : L.Pairwise Before)
    (hproduct : ScheduledProductRules H L) : ScheduledRules H L := by
  intro done todo p he I hI hv
  have hb (q : Level (A := A)) (hq : q ∈ done) : Before q p :=
    (List.pairwise_append.mp (he ▸ ho)).2.2 q hq p List.mem_cons_self
  have hprefix (i : Fin done.length) : processed L done.length i ∈ done := by
    rw [he]
    exact prefix_mem done (p :: todo) i
  have hd := hproduct done todo p he I hI hv
  refine ⟨⟨placement_base H p _ I hv done hb hprefix hI,hd.1⟩,?_⟩
  intro q hq
  have hpair := (StandardParentPartitionState.pairs_iff (config H p).scope I q).mp hq
  have ha := ((StandardParentPartitionState.selected_iff (config H p).scope I q.1).mp hpair.1).1
  have hb' := ((StandardParentPartitionState.selected_iff (config H p).scope I q.2).mp hpair.2).1
  exact ⟨placement_separation H p _ I hv done hb hprefix hI _ _ ha hb',hd.2 q hq⟩

section Dichotomy

open HierarchicalRankCoverage
open StandardFiniteDetachmentEndgame (Side sidePalette)

variable [∀ s, Nonempty (X s)]

local instance actualRootFinite
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (normal : ∀ F : S → Type v, TriangleNormal A F)
    (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    Finite (allHierarchy hom normal nonhard).RootType := all_root_finite hom normal nonhard

local instance actualProperFinite
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (normal : ∀ F : S → Type v, TriangleNormal A F)
    (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (k : ActualCutForest.CutIndex.Kind A) :
    Finite ((allHierarchy hom normal nonhard).ProperType k) := all_proper_finite hom normal nonhard k

/-- The oriented endpoint needs the finite tractability theorem and the
    scheduled strict product obligation on the actual infinite restriction. -/
theorem dichotomy_of_product
    (normal : ∀ F : S → Type v, TriangleNormal A F)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (hfinite : FineWNUCertificate.FiniteWNUTractability)
    (hproduct :
      ∀ (hom' : ∀ F : Side X false → Type v, ExtendsFiniteIsomorphisms (sidePalette A false) F)
        (normal' : ∀ F : Side X false → Type v, TriangleNormal (sidePalette A false) F)
        (nonhard' : ¬ NPHard (StandardNetwork.encoding (sidePalette A false))
          (StandardNetwork.problem (sidePalette A false))),
        Nonempty (allHierarchy hom' normal' nonhard').Rank →
        ∃ L : List (Level (A := sidePalette A false)), L.Pairwise Before ∧ (∀ p, p ∈ L) ∧
          ScheduledProductRules (allHierarchy hom' normal' nonhard') L) :
    StandardNetwork.problem A ∈ Cslib.Complexity.P (StandardNetwork.encoding A) ∨
    NPComplete (StandardNetwork.encoding A) (StandardNetwork.problem A) := by
  apply StandardNativeOrientedDichotomy.dichotomy_of_rules normal hom hfinite
  intro hom' normal' nonhard' hr
  obtain ⟨L,ho,hall,hproduct⟩ := hproduct hom' normal' nonhard' hr
  exact ⟨L,ho,hall,scheduled_rules (allHierarchy hom' normal' nonhard') L ho hproduct⟩

end Dichotomy

end NspFormalization.StandardNativeOrientedProductEndpoint
