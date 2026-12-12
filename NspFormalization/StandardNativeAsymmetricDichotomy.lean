import NspFormalization.StandardNativeProductSchedule
import NspFormalization.FiniteCSPPackedFinal

namespace NspFormalization.StandardNativeProductSchedule

open Cslib.Complexity BinaryExtraction HierarchicalProjectionReadout
open HierarchicalRankCoverage (allHierarchy)
open StandardAsymmetricDichotomy (HasFineSiggers fine_siggers_iff_no_ranks)

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable [∀ s, Nonempty (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)

include hom normal in
/-- The native network problem of a countable homogeneous triangle-normal
    palette with finitely many sorts and colours is in P or NP-complete. -/
theorem dichotomy :
    StandardNetwork.problem A ∈ Cslib.Complexity.P (StandardNetwork.encoding A) ∨
      NPComplete (StandardNetwork.encoding A) (StandardNetwork.problem A) :=
  dichotomy_of_finite hom normal FiniteCSPPackedSolver.finiteWNUTractability

include hom normal in
/-- The complexity dichotomy together with the classification of the
    nonhard branch. An ordered rank comes with the schedule used by the
    verified recursive comparison algorithm. -/
theorem dichotomy_and_nonhard_cases :
    (StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) ∨
      NPComplete (StandardNetwork.encoding A) (StandardNetwork.problem A)) ∧
    ∀ nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A),
      HasFineSiggers A ∨
        (Nonempty (allHierarchy hom normal nonhard).Rank ∧ ¬ HasFineSiggers A ∧
          StandardNativeOrientedDichotomy.Schedule hom normal nonhard) := by
  classical
  refine ⟨dichotomy hom normal, fun nonhard => ?_⟩
  have hSiggers := fine_siggers_iff_no_ranks hom normal nonhard
  by_cases hRank : Nonempty (allHierarchy hom normal nonhard).Rank
  · refine Or.inr ⟨hRank, fun h => hSiggers.mp h hRank, ?_⟩
    let : Finite (allHierarchy hom normal nonhard).RootType :=
      HierarchicalRankCoverage.all_root_finite hom normal nonhard
    let (k : ActualCutForest.CutIndex.Kind A) :
        Finite ((allHierarchy hom normal nonhard).ProperType k) :=
      HierarchicalRankCoverage.all_proper_finite hom normal nonhard k
    obtain ⟨L, hall, ho, _⟩ := StandardHierarchyPrefix.exists_schedule (A := A)
    exact ⟨L, ho, hall, StandardNativeOrientedProductEndpoint.scheduled_rules
      (allHierarchy hom normal nonhard) L ho (scheduled_product hom normal nonhard L ho hall)⟩
  · exact Or.inl (hSiggers.mpr hRank)

end NspFormalization.StandardNativeProductSchedule
