import NspFormalization.FiniteCSPPackedAdvance
import NspFormalization.FiniteCSPPackedMarotiAdvance

namespace NspFormalization.FiniteCSPPackedSolver

open FiniteCSPPackedDriver FiniteCSPPackedAdvance FiniteCSPPackedMarotiStep
open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3)

variable {A : Type} [Fintype A] [DecidableEq A] [Inhabited A]

/-- The same packed program is used at every finite recursion depth,
    including calls on expanded variable labels. -/
noncomputable def solve (eA : A ↪ List Bool) (alphabet : List A) {w : A → A → A → A}
    (hc : Term.Conservative w) (hw : WNU3 w) (bound depth : Nat) : Oracle A :=
  solveRank alphabet
    (advance alphabet default w (gmmBase eA hc hw bound) (compactAdvance w alphabet default)) depth

theorem solve_correct (eA : A ↪ List Bool) (alphabet : List A) (hA : ∀ a, a ∈ alphabet)
    {w : A → A → A → A} (hc : Term.Conservative w) (hw : WNU3 w) (bound : Nat) (hbound : 3 ≤ bound) :
    ∀ depth, OracleCorrectBelow w bound depth (solve eA alphabet hc hw bound depth) := by
  apply solveRank_correct alphabet hA w bound _
  refine advance_correct alphabet hA default eA hc hw bound hbound _ ?_
  intro depth lower horacle V _ _ K _ _ scope D rows state hd hb hsize hp _ hlevel hconn hrank
  exact compactAdvance_correct w hc hw alphabet hA default ((by decide : 1 ≤ 3).trans hbound)
    lower horacle D rows state hd hb hsize hp hlevel hconn hrank

theorem solve_time (eA : A ↪ List Bool) (alphabet : List A) (hA : ∀ a, a ∈ alphabet)
    {w : A → A → A → A} (hc : Term.Conservative w) (hw : WNU3 w) (bound : Nat) :
    ∀ depth, OraclePolynomial eA (solve eA alphabet hc hw bound depth) := by
  apply solveRank_time eA alphabet _
  refine advance_time eA alphabet hA default hc hw bound _ ?_
  intro lower hlower V _ eV
  exact compactAdvance_time w alphabet default lower eV eA (hlower V eV)
    (hlower (V × A) (Cslib.Encoding.encProd eV eA))

end NspFormalization.FiniteCSPPackedSolver
