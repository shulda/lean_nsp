import NspFormalization.StandardAsymmetricDichotomy
import NspFormalization.StandardNativeOrientedDisplayContracts

namespace NspFormalization.StandardNativeOrientedDichotomy

open BinaryExtraction Cslib.Complexity
open HierarchicalRankCoverage
open StandardFiniteDetachmentEndgame (Side sidePalette)
open StandardHierarchyPrefix (Level Before)
open StandardNativeOrientedDisplayContracts (ScheduledRules display_step_of_rules)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable [∀ s, Nonempty (X s)]

variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

local notation "Hactual" => allHierarchy hom normal nonhard
local instance actualRootFinite : Finite (Hactual).RootType := all_root_finite hom normal nonhard
local instance actualProperFinite (k : ActualCutForest.CutIndex.Kind A) :
    Finite ((Hactual).ProperType k) := all_proper_finite hom normal nonhard k

/-- The nonzero-rank branch uses a complete ancestor-first schedule satisfying
    the two remaining local rules for the oriented runtime. -/
def Schedule : Prop :=
  ∃ L : List (Level (A := A)), L.Pairwise Before ∧ (∀ p, p ∈ L) ∧ ScheduledRules Hactual L

theorem native_mem_P (hp : Nonempty (Sigma X)) (hfinite : FineWNUCertificate.FiniteWNUTractability)
    (hrules : Nonempty (Hactual).Rank → Schedule hom normal nonhard) :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) := by
  by_cases hr : Nonempty (Hactual).Rank
  · let _ := hp
    obtain ⟨L,ho,hall,hs⟩ := hrules hr
    exact StandardNativeOrientedGroupedSearch.actual_mem_P hom normal nonhard hp L ho hall
      (display_step_of_rules Hactual L ho hs) hfinite (StandardCopiedLeaf.copies_available hom normal nonhard)
  · exact FineWNUCertificate.native_mem_P normal hom
      (ZeroRankSiggers.recurrent_of_no_ranks hom normal nonhard hr) hfinite nonhard

/-- The original encoded problem has the complexity dichotomy whenever
    the finite CSP theorem and the scheduled oriented row rules hold. -/
theorem dichotomy_of_rules
    (normal : ∀ F : S → Type v, TriangleNormal A F)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (hfinite : FineWNUCertificate.FiniteWNUTractability)
    (hrules :
      ∀ (hom' : ∀ F : Side X false → Type v, ExtendsFiniteIsomorphisms (sidePalette A false) F)
        (normal' : ∀ F : Side X false → Type v, TriangleNormal (sidePalette A false) F)
        (nonhard' : ¬ NPHard (StandardNetwork.encoding (sidePalette A false))
          (StandardNetwork.problem (sidePalette A false))),
        Nonempty (allHierarchy hom' normal' nonhard').Rank → Schedule hom' normal' nonhard') :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) ∨
    NPComplete (StandardNetwork.encoding A) (StandardNetwork.problem A) := by
  apply StandardFiniteDetachmentEndgame.dichotomy_of_infinite normal hom
  intro hne _ normal' hom' nonhard'
  obtain ⟨s⟩ := hne
  exact native_mem_P hom' normal' nonhard' ⟨⟨s, Classical.choice (inferInstance : Nonempty (X s.val))⟩⟩
    hfinite (hrules hom' normal' nonhard')

end NspFormalization.StandardNativeOrientedDichotomy
