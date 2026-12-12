import NspFormalization.DalmauDenseSolver
import NspFormalization.DalmauDenseSearchTime

namespace NspFormalization.DalmauSolver

open Cslib.Complexity Cslib.Encoding Cslib.Logic.PL Turing.MultiTapeTM FiniteGMM

variable {A R : Type} [Inhabited A] [DecidableEq A] [Fintype A]

/-- A common row budget for the initial product and every refreshed representation. -/
def rowBudget (n q : Nat) : Nat :=
  (1 + n * q + (n * q)^2) + (2 * (n * (q * q)) + (n * (q * (n * q + 1)) + 1))

omit [Inhabited A] in
theorem compact_length {n : Nat} (w : A → A → A → A) (alphabet : List A) (d : A)
    (sem : R → List A → Bool) (F : CSP R (Fin n)) :
    (compact w alphabet d sem F).length ≤ rowBudget n alphabet.length := by
  let k := alphabet.length
  have hn : (DalmauInitial.initial (n := n) alphabet d).length = 1 + n * k + (n * k)^2 := by
    simp [DalmauInitial.initial, DalmauInitial.seedRows_length, k]
  have h (rows : List (Fin n → A)) (hrows : rows.length ≤ rowBudget n k) :
      (F.foldl (fun U c =>
        DalmauNextBeta.nextBeta w (FiniteGMM.DalmauNonempty.search w) alphabet U c.scope (sem c.rel))
        rows).length ≤ rowBudget n k := by
    induction F generalizing rows with
    | nil => exact hrows
    | cons c F ih =>
      apply ih
      have hs := DalmauNextBeta.nextBeta_length w (FiniteGMM.DalmauNonempty.search w)
        alphabet rows c.scope (sem c.rel)
      rw [DalmauFixValues.forkQueries_length, DalmauFixValues.smallQueries_length] at hs
      unfold rowBudget
      change _ ≤ (1 + n * k + (n * k)^2) + (2 * (n * (k * k)) + (n * (k * (n * k + 1)) + 1))
      exact hs.trans (by simp only [k, Nat.mul_comm _ 2]; omega)
  exact h _ (by rw [hn]; unfold rowBudget; omega)

theorem denseCompact_row_bounds {n : Nat} (w : A → A → A → A) (alphabet : List A) (d : A)
    (sem : R → List A → Bool) (F : CSP R (Fin n)) :
    let rows := denseCompact n w (denseSearchForScope w) alphabet d sem (CSP.relabel Fin.val F)
    rows.length ≤ rowBudget n alphabet.length ∧ ∀ r ∈ rows, r.length = n := by
  dsimp only
  rw [denseCompact_eq]
  refine ⟨by simpa using compact_length w alphabet d sem F, ?_⟩
  intro r hr
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
  exact List.length_ofFn

theorem rowBudget_polyBounded {X : Type} {size width : X → Nat} (h : PolyBounded size width) (q : Nat) :
    PolyBounded size (fun x => rowBudget (width x) q) := by
  simp only [rowBudget, pow_two]
  exact ((PolyBounded.const 1).add (h.mul (PolyBounded.const q))).add
      ((h.mul (PolyBounded.const q)).mul (h.mul (PolyBounded.const q))) |>.add
    (((PolyBounded.const 2).mul (h.mul (PolyBounded.const (q * q)))).add
      ((h.mul ((PolyBounded.const q).mul ((h.mul (PolyBounded.const q)).add (PolyBounded.const 1)))).add
        (PolyBounded.const 1)))

omit [Inhabited A] [DecidableEq A] [Fintype A] in
/-- The measured state of the dense fold is polynomially bounded in its row width. -/
theorem denseState_encoding_length {n : Nat} (eA : A ↪ List Bool) (q m : Nat)
    (hm : ∀ a, (eA a).length ≤ m) (rows : List (List A))
    (hcount : rows.length ≤ rowBudget n q) (hwidth : ∀ r ∈ rows, r.length = n) :
    ((encList (encList eA)) rows).length ≤ rowBudget n q * (2 * (n * (2 * m + 1)) + 1) := by
  refine (Turing.MultiTapeTM.length_encList_le (encList eA) rows ?_).trans
    (Nat.mul_le_mul_right _ hcount)
  intro r hr
  rw [← hwidth r hr]
  exact Turing.MultiTapeTM.length_encList_le eA r (fun a _ => hm a)

end NspFormalization.DalmauSolver
