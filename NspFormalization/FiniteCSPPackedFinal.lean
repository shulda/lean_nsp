import NspFormalization.FiniteCSPNativeEndpoint
import NspFormalization.FiniteCSPPackedSolver
import NspFormalization.FiniteGMMBaseRelabel
import NspFormalization.FiniteCSPPackedAdvanceRelabel
import NspFormalization.FiniteCSPPackedMarotiStepRelabel
import NspFormalization.FiniteCSPPackedStrandStepRelabel

namespace NspFormalization.FiniteCSPPackedSolver

open FiniteCSPPackedDriver FiniteCSPPackedAdvance FiniteCSPPackedMarotiStep
open FiniteCSPNativeEndpoint
open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3)

variable {A : Type} [Fintype A] [DecidableEq A] [Inhabited A]

/-- The packed solver gives the same answer after an injective change of
    variable names, at every recursive depth. -/
theorem solve_relabelInvariant (eA : A ↪ List Bool) (alphabet : List A) {w : A → A → A → A}
    (hc : Term.Conservative w) (hw : WNU3 w) (bound : Nat) :
    ∀ depth, RelabelInvariant (solve eA alphabet hc hw bound depth) := by
  apply solveRank_relabelInvariant alphabet _
  refine advance_relabelInvariant alphabet default w _
    (FiniteGMMBaseState.solve_relabelInvariant eA hc hw bound) _ ?_ ?_
  · intro lower hlower V W _ _ g s
    exact compactAdvance_relabel w alphabet default lower hlower g s
  · intro lower hlower V W _ _ g chosen s
    exact FiniteCSPPackedStrandStep.advanceStrands_relabel default lower hlower g chosen s

/-- Every fixed finite template with a conservative ternary WNU operation
    has a native CSP decision algorithm of polynomial bit complexity. -/
theorem finiteWNUTractability : FineWNUCertificate.FiniteWNUTractability := by
  apply finiteWNUTractability_of_oracles
  intro B _ _ _ w hc hw eB bound hbound
  let alphabet := (Finset.univ : Finset B).toList
  have hA (a : B) : a ∈ alphabet := by simp [alphabet]
  let depth := 2 * Fintype.card B + 2
  exact ⟨solve eB alphabet hc hw bound depth, solve_correct eB alphabet hA hc hw bound hbound depth,
    solve_time eB alphabet hA hc hw bound depth, solve_relabelInvariant eB alphabet hc hw bound depth⟩

end NspFormalization.FiniteCSPPackedSolver
