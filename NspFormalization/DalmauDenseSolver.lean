import NspFormalization.DalmauSolver
import NspFormalization.DalmauDenseUpdate

namespace NspFormalization.DalmauSolver

open Cslib.Logic.PL Cslib.Complexity FiniteGMM DalmauDenseUpdate DalmauInitial
open StandardLeafTable (indexed)

variable {A R : Type} [Inhabited A] [DecidableEq A] [Fintype A]

def denseSearchForScope (w : A → A → A → A) : DenseSearch A :=
  fun rows scope accept =>
    DalmauNonempty.denseSearch w ((Fintype.card A) ^ scope.length) rows scope accept

theorem denseSearchForScope_conjugates (w : A → A → A → A) (n : Nat) :
    SearchConjugates (n := n) (DalmauNonempty.search w) (denseSearchForScope w) := by
  intro rows scope accept
  simpa only [denseSearchForScope, List.length_map, DalmauNonempty.search] using
    DalmauNonempty.denseSearch_on_rows w ((Fintype.card A) ^ scope.length) rows scope accept

def denseCompact (n : Nat) (w : A → A → A → A) (dense : DenseSearch A) (alphabet : List A) (d : A)
    (sem : R → List A → Bool) (F : CSP R Nat) : List (List A) :=
  F.foldl (fun rows c => denseNextBeta n w dense alphabet rows c.scope (sem c.rel))
    (denseInitial alphabet d n)

theorem denseCompact_eq {n : Nat} (w : A → A → A → A) (alphabet : List A) (d : A)
    (sem : R → List A → Bool) (F : CSP R (Fin n)) :
    denseCompact n w (denseSearchForScope w) alphabet d sem (CSP.relabel Fin.val F) =
      (compact w alphabet d sem F).map List.ofFn := by
  have h (rows : List (Fin n → A)) :
      (CSP.relabel Fin.val F).foldl
        (fun U c => denseNextBeta n w (denseSearchForScope w) alphabet U c.scope (sem c.rel))
        (rows.map List.ofFn) =
      (F.foldl (fun U c => DalmauNextBeta.nextBeta w (DalmauNonempty.search w) alphabet
        U c.scope (sem c.rel)) rows).map List.ofFn := by
    induction F generalizing rows with
    | nil => rfl
    | cons c F ih =>
      change (CSP.relabel Fin.val F).foldl _ (denseNextBeta n w (denseSearchForScope w)
        alphabet (rows.map List.ofFn) (c.scope.map Fin.val) (sem c.rel)) = _
      rw [denseNextBeta_ofFn (denseSearchForScope_conjugates w n)]
      exact ih _
  simpa only [denseCompact, denseInitial_eq, compact] using h (initial alphabet d)

/-- Dense executable solver on the native CSP input, including malformed arity rejection. -/
def denseSolveNative (w : A → A → A → A) (alphabet : List A) (d : A) (arity : R → Nat)
    (sem : R → List A → Bool) (F : CSP R Nat) : Bool :=
  if F.all (fun c => decide (c.scope.length = arity c.rel)) then
    !(denseCompact (F.distinctVars.length + 1) w (denseSearchForScope w) alphabet d sem F.denseRelabel).isEmpty
  else false

theorem denseSolveNative_eq (w : A → A → A → A) (alphabet : List A) (d : A) (arity : R → Nat)
    (sem : R → List A → Bool) (F : CSP R Nat) :
    denseSolveNative w alphabet d arity sem F = solveNative w alphabet d arity sem F := by
  have hc : denseCompact (F.distinctVars.length + 1) w (denseSearchForScope w) alphabet d sem F.denseRelabel =
      (compact w alphabet d sem (finRelabel F)).map List.ofFn := by
    rw [← finRelabel_val F, denseCompact_eq]
  have htest :
      (finRelabel F).all (fun c => decide (c.scope.length = arity c.rel)) =
      F.all (fun c => decide (c.scope.length = arity c.rel)) := by
    simp [finRelabel, CSP.relabel, Constraint.relabel, List.all_map, Function.comp_def]
  simp [denseSolveNative, solveNative, solve, htest, hc]

theorem denseSolveNative_correct {w : A → A → A → A} (hw : IsGMM w)
    (alphabet : List A) (hall : ∀ a, a ∈ alphabet) (d : A) (arity : R → Nat)
    (sem : R → List A → Bool) (hpoly : CSP.HasPolymorphism arity sem (indexed w))
    (F : CSP R Nat) :
    denseSolveNative w alphabet d arity sem F = true ↔ F ∈ ExactCSPSAT A arity sem := by
  rw [denseSolveNative_eq, solveNative_correct hw alphabet hall d arity sem hpoly]

end NspFormalization.DalmauSolver
