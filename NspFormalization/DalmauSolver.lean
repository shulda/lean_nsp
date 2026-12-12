import NspFormalization.DalmauDenseSearch
import NspFormalization.DalmauInitial
import NspFormalization.DalmauNextBeta

namespace NspFormalization.DalmauSolver

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity FiniteGMM
open DalmauFixValues DalmauNextBeta
open StandardLeafTable (indexed)

universe u v
variable {A : Type u} {Rel : Type v} {n : Nat}
variable [DecidableEq A] [Fintype A]

theorem searchSpec (w : A → A → A → A) : SearchSpec (n := n) w (DalmauNonempty.search w) := by
  constructor
  · intro rows scope accept t ht
    exact DalmauNonempty.search_sound ht
  · intro rows scope accept h
    obtain ⟨t, ht, ha⟩ := h
    have hs := DalmauNonempty.search_complete ht ha
    cases he : DalmauNonempty.search w rows scope accept with
    | none => simp [he] at hs
    | some r => exact ⟨r, rfl⟩

/-- Process the constraints one at a time, retaining a compact representation at each step. -/
def compact (w : A → A → A → A) (alphabet : List A) (d : A) (sem : Rel → List A → Bool)
    (F : CSP Rel (Fin n)) : List (Row A n) :=
  F.foldl (fun rows c => nextBeta w (DalmauNonempty.search w) alphabet rows c.scope (sem c.rel))
    (DalmauInitial.initial alphabet d)

private theorem fold_represents {w : A → A → A → A} (hw : IsGMM w)
    (alphabet : List A) (hall : ∀ a, a ∈ alphabet) (arity : Rel → Nat) (sem : Rel → List A → Bool)
    (hpoly : CSP.HasPolymorphism arity sem (indexed w)) (F : CSP Rel (Fin n))
    (hF : CSP.WellFormed arity F) (R : Set (Row A n)) (rows : List (Row A n))
    (hR : IsPolymorphism (indexed w) R) (hrep : Represents w R {t | t ∈ rows}) :
    Represents w {t ∈ R | CSP.eval sem t F = true}
      {t | t ∈ F.foldl (fun U c =>
        nextBeta w (DalmauNonempty.search w) alphabet U c.scope (sem c.rel)) rows} := by
  induction F generalizing R rows with
  | nil => simpa [CSP.eval] using hrep
  | cons c F ih =>
    have hlen := hF c List.mem_cons_self
    have hS : IsPolymorphism (indexed w) {t : Fin c.scope.length → A | sem c.rel (List.ofFn t) = true} := by
      rw [hlen]
      exact hpoly c.rel
    have hlocal := scopeSlice_preserved hR c.scope (sem c.rel) hS
    have hupdate := nextBeta_represents hw (searchSpec (n := n) w) alphabet hall hrep hR c.scope (sem c.rel) hlocal
    have htail : CSP.WellFormed arity F := fun t ht => hF t (List.mem_cons_of_mem _ ht)
    have hrest := ih htail _ _ hlocal hupdate
    have he : {t ∈ R | CSP.eval sem t (c :: F) = true} =
        {t ∈ scopeSlice R c.scope (sem c.rel) | CSP.eval sem t F = true} := by
      ext t
      simp [scopeSlice, CSP.eval, Constraint.eval, Bool.and_eq_true, and_assoc]
    rw [he]
    exact hrest

theorem compact_represents {w : A → A → A → A} (hw : IsGMM w)
    (alphabet : List A) (hall : ∀ a, a ∈ alphabet) (d : A) (arity : Rel → Nat)
    (sem : Rel → List A → Bool) (hpoly : CSP.HasPolymorphism arity sem (indexed w))
    (F : CSP Rel (Fin n)) (hF : CSP.WellFormed arity F) :
    Represents w {t | CSP.eval sem t F = true} {t | t ∈ compact w alphabet d sem F} := by
  simpa [compact] using fold_represents hw alphabet hall arity sem hpoly F hF Set.univ
    (DalmauInitial.initial alphabet d) (fun _ _ => Set.mem_univ _)
    (DalmauInitial.initial_represents alphabet d w hall)

def solve (w : A → A → A → A) (alphabet : List A) (d : A) (arity : Rel → Nat)
    (sem : Rel → List A → Bool) (F : CSP Rel (Fin n)) : Bool :=
  if F.all (fun c => decide (c.scope.length = arity c.rel)) then !(compact w alphabet d sem F).isEmpty
  else false

/-- The Boolean solver checks exact arities and decides satisfiability on the finite tuples. -/
theorem solve_correct {w : A → A → A → A} (hw : IsGMM w)
    (alphabet : List A) (hall : ∀ a, a ∈ alphabet) (d : A) (arity : Rel → Nat)
    (sem : Rel → List A → Bool) (hpoly : CSP.HasPolymorphism arity sem (indexed w))
    (F : CSP Rel (Fin n)) :
    solve w alphabet d arity sem F = true ↔ CSP.WellFormed arity F ∧ CSP.Satisfiable sem F := by
  have hwf : F.all (fun c => decide (c.scope.length = arity c.rel)) = true ↔ CSP.WellFormed arity F := by
    simp [CSP.WellFormed, List.all_eq_true]
  by_cases hF : CSP.WellFormed arity F
  · have hrep := compact_represents hw alphabet hall d arity sem hpoly F hF
    have hF' := hwf.mpr hF
    simp only [solve, hF', ite_eq_left, hF, true_and, CSP.Satisfiable]
    constructor
    · intro h
      cases he : compact w alphabet d sem F with
      | nil => simp [he] at h
      | cons t ts =>
        exact ⟨t, hrep.subset (by simp [he])⟩
    · rintro ⟨t, ht⟩
      obtain ⟨r, hr, _⟩ := hrep.small t ht ∅ (by simp)
      change r ∈ compact w alphabet d sem F at hr
      cases he : compact w alphabet d sem F with
      | nil => simp [he] at hr
      | cons t ts => simp
  · have hF' : F.all (fun c => decide (c.scope.length = arity c.rel)) = false := by
      simpa using fun h => hF (hwf.mp h)
    simp [solve, hF', hF]

section Native

variable {R : Type}

private def index (F : CSP R Nat) (x : Nat) : Fin (F.distinctVars.length + 1) :=
  ⟨F.distinctVars.idxOf x, Nat.lt_succ_of_le List.idxOf_le_length⟩

/-- View the native dense labels as finite indices. The extra slot gives a
total variable map also for an instance consisting only of nullary constraints. -/
def finRelabel (F : CSP R Nat) : CSP R (Fin (F.distinctVars.length + 1)) :=
  CSP.relabel (index F) F

theorem finRelabel_val (F : CSP R Nat) : CSP.relabel Fin.val (finRelabel F) = CSP.denseRelabel F := by
  simp [finRelabel, CSP.relabel, CSP.denseRelabel, Constraint.relabel, List.map_map,
    Function.comp_def, index]

theorem finRelabel_wellFormed (arity : R → Nat) (F : CSP R Nat) :
    CSP.WellFormed arity (finRelabel F) ↔ CSP.WellFormed arity F := by
  simp [finRelabel, CSP.WellFormed, CSP.relabel, Constraint.relabel]

omit [DecidableEq A] [Fintype A] in
theorem finRelabel_satisfiable (sem : R → List A → Bool) (F : CSP R Nat) :
    CSP.Satisfiable sem (finRelabel F) ↔ CSP.Satisfiable sem F := by
  constructor
  · rintro ⟨row, hr⟩
    exact ⟨row ∘ index F, (CSP.eval_relabel sem (index F) row F).symm ▸ hr⟩
  · rintro ⟨a, ha⟩
    let row : Fin (F.distinctVars.length + 1) → A := fun j => a (F.distinctVars.getD j.val 0)
    refine ⟨row, ?_⟩
    change CSP.eval sem row (CSP.relabel (index F) F) = true
    rw [CSP.eval_relabel]
    apply List.all_eq_true.mpr
    intro c hc
    have hc' := List.all_eq_true.mp ha c hc
    show sem c.rel (c.scope.map (row ∘ index F)) = true
    rw [List.map_congr_left (g := a) (fun j hj => ?_)]
    · exact hc'
    · have hvar : j ∈ F.distinctVars := CSP.mem_distinctVars.mpr
        (show j ∈ F.vars from List.mem_flatMap.mpr ⟨c, hc, hj⟩)
      change a (F.distinctVars.getD (F.distinctVars.idxOf j) 0) = a j
      rw [List.getD_idxOf hvar]

/-- Boolean solver for the exact-arity native CSP on numeric variable labels. -/
def solveNative (w : A → A → A → A) (alphabet : List A) (d : A) (arity : R → Nat)
    (sem : R → List A → Bool) (F : CSP R Nat) : Bool :=
  solve w alphabet d arity sem (finRelabel F)

theorem solveNative_correct {w : A → A → A → A} (hw : IsGMM w)
    (alphabet : List A) (hall : ∀ a, a ∈ alphabet) (d : A) (arity : R → Nat)
    (sem : R → List A → Bool) (hpoly : CSP.HasPolymorphism arity sem (indexed w))
    (F : CSP R Nat) :
    solveNative w alphabet d arity sem F = true ↔ F ∈ ExactCSPSAT A arity sem := by
  change solve w alphabet d arity sem (finRelabel F) = true ↔
    CSP.WellFormed arity F ∧ CSP.Satisfiable sem F
  rw [solve_correct hw alphabet hall d arity sem hpoly, finRelabel_wellFormed, finRelabel_satisfiable]

end Native

end NspFormalization.DalmauSolver
