import NspFormalization.StandardNativeStrictBatchRank
import NspFormalization.StandardStrictChildCallBounds
import NspFormalization.StandardParentBatchTrace
import NspFormalization.StandardBatchVariableBounds
import NspFormalization.StandardBatchCallBudget

namespace NspFormalization.StandardNativeStrictBatchBounds

open BinaryExtraction Cslib.Complexity HierarchicalProjectionReadout
open StandardIndexEncoding StandardParentQueries StandardHierarchyPrefix
open StandardNativeDisplayUniformOrientation (sortDirection)
open StandardNativeOrientedQueries (orientedNext)
open StandardNativeStrictBatchRank (rankRun answer)
open StandardParentBatchTrace (Request solveTrace traceWeight)
open StandardBatchCallBudget
open StandardBatchVariableBounds (variableCount)

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

local notation "H" => HierarchicalRankCoverage.allHierarchy hom normal nonhard

local instance rootFinite : Finite (H).RootType :=
  HierarchicalRankCoverage.all_root_finite hom normal nonhard
local instance properFinite (k : ActualCutForest.CutIndex.Kind A) : Finite ((H).ProperType k) :=
  HierarchicalRankCoverage.all_proper_finite hom normal nonhard k

noncomputable def childCalls (p : Level (A := A)) (n : Nat) (next : Packet A → Bool)
    (I : Packet A) (E : StandardParentBatch.Tests S) : Nat :=
  let raw := StandardParentBatch.compile (levelScope H p) (levelComponent H p) I E
  StandardStrictChildController.runCalls n (orientedNext (sortDirection H p) raw next)
    ((StandardRowQueries.occurrences raw).length+1) (StandardChildController.start raw)

/-- Sum the upper charges for next-level invocations over the parent
    controller’s actual display queries. -/
noncomputable def rankCalls (p : Level (A := A)) (n : Nat) (next : Packet A → Bool) (J : Packet A) : Nat :=
  traceWeight (childCalls hom normal nonhard p n next)
    (solveTrace (levelScope H p) n (answer hom normal nonhard p n next) J).2

/-- Counted version of the native rank. Its decision is the original
    first projection of the batched strict-row rank. -/
noncomputable def countedRank (p : Level (A := A)) (n : Nat) (next : Packet A → Bool)
    (J : Packet A) : Bool × Nat :=
  ((solveTrace (levelScope H p) n (answer hom normal nonhard p n next) J).1,
    rankCalls hom normal nonhard p n next J)

theorem countedRank_result (p : Level (A := A)) (n : Nat) (next : Packet A → Bool) (J : Packet A) :
    (countedRank hom normal nonhard p n next J).1 = (rankRun hom normal nonhard p n next J).1 := by
  simpa only [countedRank, rankRun] using congrArg (fun r : Bool × Nat => r.1)
    (StandardParentBatchTrace.solveTrace_eq (levelScope H p) n (answer hom normal nonhard p n next) J)

/-- The product bound is in distinct input variables, including when
    the same variable occurs in many lists. -/
theorem rankCalls_le (p : Level (A := A)) (n : Nat) (next : Packet A → Bool) (J : Packet A) :
    rankCalls hom normal nonhard p n next J ≤ parentBudget (variableCount J)*childBudget (variableCount J) := by
  let R := levelScope H p
  let oracle := answer hom normal nonhard p n next
  by_cases hv : valid n (J.1 ++ J.2) = true
  · have hb := StandardBatchVariableBounds.parent_initial_le R J hv
    apply (StandardParentBatchTrace.solveTrace_weight_le R n oracle J
      (childCalls hom normal nonhard p n next) (childBudget (variableCount J)) ?_).trans
      (Nat.mul_le_mul_right _ (parentBudget_mono hb))
    intro req hreq
    obtain ⟨hreq_valid,hreq_tests⟩ := StandardParentBatchTrace.solveTrace_valid R n oracle J req hreq
    let raw := StandardParentBatch.compile R (levelComponent H p) req.1 req.2
    have hr_valid : valid (n+1) (raw.1 ++ raw.2) = true :=
      StandardParentBatch.compile_valid R _ hreq_tests hreq_valid
    have hb_raw := StandardBatchVariableBounds.child_initial_le raw hr_valid
    have hb_req : variableCount raw ≤ variableCount J := by
      have hh := StandardBatchVariableBounds.compiled_le R (levelComponent H p) req.1 req.2 hreq_valid hreq_tests
      rw [StandardParentBatchTrace.solveTrace_original R n oracle J req hreq] at hh
      exact hh
    exact (StandardStrictChildController.solve_calls_bound n
      (orientedNext (sortDirection H p) raw next) raw).trans (childBudget_mono (hb_raw.trans hb_req))
  · simp [rankCalls, solveTrace, hv, traceWeight]

/-- Fourth-degree times logarithmic bound on the charges for next-level
    invocations at one rank of the native strict-row batched solver. -/
theorem countedRank_calls (p : Level (A := A)) (n : Nat) (next : Packet A → Bool) (J : Packet A) :
    (countedRank hom normal nonhard p n next J).2 ≤
      4*(variableCount J+1)^4*(StandardParentBatch.budget (variableCount J+1)+1) :=
  (rankCalls_le hom normal nonhard p n next J).trans (rank_budget_bound (variableCount J))

end NspFormalization.StandardNativeStrictBatchBounds
