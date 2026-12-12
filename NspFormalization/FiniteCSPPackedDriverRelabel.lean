import NspFormalization.FiniteCSPPackedDriverNaturality
import NspFormalization.FiniteCSPNativeEndpoint

namespace NspFormalization.FiniteCSPPackedDriver

open FiniteCSPNativeEndpoint
open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3)

/-- Compose a correct, polynomial, relabel-invariant strategy with the
    native finite CSP endpoint. -/
theorem finiteWNUTractability_of_advance
    (provide : ∀ (B : Type) [Fintype B] [DecidableEq B] [Inhabited B]
      (w : B → B → B → B), Term.Conservative w → WNU3 w →
      ∀ (alphabet : List B), (∀ a, a ∈ alphabet) →
      ∀ (eB : B ↪ List Bool) (bound : Nat), 3 ≤ bound →
        ∃ advance : Advance B,
          AdvanceCorrect w bound advance ∧ AdvancePolynomial eB advance ∧ AdvanceRelabelInvariant advance) :
    FineWNUCertificate.FiniteWNUTractability := by
  apply finiteWNUTractability_of_oracles
  intro B _ _ _ w hc hw eB bound hbound
  let alphabet := (Finset.univ : Finset B).toList
  have hA (a : B) : a ∈ alphabet := by simp [alphabet]
  obtain ⟨advance, hcorrect, htime, hrename⟩ := provide B w hc hw alphabet hA eB bound hbound
  let depth := 2 * Fintype.card B + 2
  exact ⟨solveRank alphabet advance depth, solveRank_correct alphabet hA w bound advance hcorrect depth,
    solveRank_time eB alphabet advance htime depth, solveRank_relabelInvariant alphabet advance hrename depth⟩

end NspFormalization.FiniteCSPPackedDriver
