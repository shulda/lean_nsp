import NspFormalization.DalmauSearchFuel
import NspFormalization.DalmauDenseBounds
import NspFormalization.FiniteCSPRelationTable

namespace NspFormalization.DalmauSolver

open Cslib.Complexity Cslib.Logic.PL FiniteGMM DalmauDenseUpdate
open StandardLeafTable (indexed)

variable {A R : Type} [Inhabited A] [DecidableEq A] [Fintype A]

theorem denseCompact_fixed_eq (n bound : Nat) (w : A → A → A → A) (alphabet : List A) (d : A)
    (sem : R → List A → Bool) (F : CSP R Nat)
    (hwidth : ∀ c ∈ F, max 3 (c.scope.length + 2) ≤ bound) :
    denseCompact n w (DalmauNonempty.denseSearch w ((Fintype.card A) ^ bound)) alphabet d sem F =
      denseCompact n w (denseSearchForScope w) alphabet d sem F := by
  have h (U : List (List A)) :
      F.foldl
        (fun rows c => denseNextBeta n w (DalmauNonempty.denseSearch w ((Fintype.card A) ^ bound))
          alphabet rows c.scope (sem c.rel)) U =
      F.foldl (fun rows c => denseNextBeta n w (denseSearchForScope w)
        alphabet rows c.scope (sem c.rel)) U := by
    induction F generalizing U with
    | nil => rfl
    | cons c F ih =>
      have hc := hwidth c List.mem_cons_self
      have ht : ∀ t ∈ F, max 3 (t.scope.length + 2) ≤ bound :=
        fun t ht => hwidth t (List.mem_cons_of_mem _ ht)
      rw [List.foldl_cons, List.foldl_cons]
      rw [denseNextBeta_congr n w alphabet U c.scope (sem c.rel)
        (fun rows scope accept hsc => DalmauNonempty.denseSearch_at_scope_bound w bound
          rows scope accept (hsc.trans hc))]
      exact ih ht _
  exact h _

/-- On well-formed instances only the fixed domain and relation language
determine the number of saturation rounds per query. -/
def solveFixed (bound : Nat) (w : A → A → A → A) (alphabet : List A) (d : A)
    (arity : R → Nat) (test : R → List A → Bool) (F : CSP R Nat) : Bool :=
  if F.all (fun c => decide (c.scope.length = arity c.rel)) then
    !(denseCompact (F.distinctVars.length + 1) w (DalmauNonempty.denseSearch w ((Fintype.card A) ^ bound))
      alphabet d test F.denseRelabel).isEmpty
  else false

theorem solveFixed_correct {w : A → A → A → A} (hw : IsGMM w)
    (alphabet : List A) (hall : ∀ a, a ∈ alphabet) (d : A)
    (arity : R → Nat) (sem : R → List A → Bool) (hpoly : CSP.HasPolymorphism arity sem (indexed w))
    (bound : Nat) (hbound : ∀ r, max 3 (arity r + 2) ≤ bound) (F : CSP R Nat) :
    solveFixed bound w alphabet d arity (FiniteCSPRelationTable.accepts arity sem) F = true ↔
      F ∈ ExactCSPSAT A arity sem := by
  let test := FiniteCSPRelationTable.accepts arity sem
  have he (r : R) (t : List A) (hlen : t.length = arity r) : test r t = sem r t := by
    have hh := FiniteCSPRelationTable.accepts_iff arity sem r t
    cases h₁ : test r t <;> cases h₂ : sem r t <;> simp_all [test]
  have hpoly' : CSP.HasPolymorphism arity test (indexed w) := by
    intro r a ha
    change test r (List.ofFn (fun j => indexed w (fun i => a i j))) = true
    rw [he _ _ List.length_ofFn]
    exact hpoly r a (fun i => by
      have hi := ha i
      change test r (List.ofFn (a i)) = true at hi
      rwa [he _ _ List.length_ofFn] at hi)
  have heval (a : Nat → A) (hF : CSP.WellFormed arity F) :
      CSP.eval test a F = CSP.eval sem a F := by
    apply Bool.eq_iff_iff.mpr
    simp only [CSP.eval, List.all_eq_true]
    constructor <;> intro h c hc
    · change sem c.rel (c.scope.map a) = true
      rw [← he c.rel (c.scope.map a) (by simpa using hF c hc)]
      exact h c hc
    · change test c.rel (c.scope.map a) = true
      rw [he c.rel (c.scope.map a) (by simpa using hF c hc)]
      exact h c hc
  have hproblem : F ∈ ExactCSPSAT A arity test ↔ F ∈ ExactCSPSAT A arity sem := by
    constructor <;> rintro ⟨hF, a, ha⟩ <;> exact ⟨hF, a, by simpa only [heval a hF] using ha⟩
  rw [← hproblem, ← denseSolveNative_correct hw alphabet hall d arity test hpoly']
  unfold solveFixed denseSolveNative
  split
  · rename_i htest
    have hF : CSP.WellFormed arity F := by
      simpa [CSP.WellFormed, List.all_eq_true] using htest
    have hF' : ∀ c ∈ F.denseRelabel, max 3 (c.scope.length + 2) ≤ bound := by
      intro c hc
      obtain ⟨e, he', rfl⟩ := List.mem_map.mp hc
      simpa [Constraint.relabel, hF e he'] using hbound e.rel
    rw [denseCompact_fixed_eq _ _ _ _ _ _ _ hF']
  · rfl

end NspFormalization.DalmauSolver
