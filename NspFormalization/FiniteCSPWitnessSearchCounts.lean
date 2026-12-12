import NspFormalization.FiniteCSPWitnessSearch

namespace NspFormalization.FiniteCSPWitnessSearch

universe u v
variable {A : Type u} {V : Type v}

/-- Try the possible values in order, counting one oracle call per value tried. -/
private def tryValues (ask : Pins V A → Bool) (x : V) (pins : Pins V A) :
    List A → Option A × Nat
  | [] => (none, 0)
  | b :: bs =>
    if ask ((x, b) :: pins) then (some b, 1) else
      let r := tryValues ask x pins bs
      (r.1, r.2 + 1)

private theorem tryValues_result (ask : Pins V A → Bool) (x : V) (pins : Pins V A)
    (values : List A) : (tryValues ask x pins values).1 =
      values.find? (fun b => ask ((x, b) :: pins)) := by
  induction values with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : ask ((x, b) :: pins) = true
    · simp [tryValues, h]
    · have hFalse := Bool.eq_false_iff.mpr h
      simp [tryValues, hFalse, ih]

private theorem tryValues_calls (ask : Pins V A → Bool) (x : V) (pins : Pins V A)
    (values : List A) : (tryValues ask x pins values).2 ≤ values.length := by
  induction values with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    by_cases h : ask ((x, b) :: pins) = true
    · simp [tryValues, h]
    · simpa only [tryValues, ite_eq_right h, List.length_cons] using Nat.succ_le_succ ih

/-- The witness search records the number of feasibility queries. It charges
    the final query once, including when the supplied variable list is empty. -/
def searchCounted (ask : Pins V A → Bool) (domain : V → List A) :
    List V → Pins V A → Option (Pins V A) × Nat
  | [], pins => (if ask pins then some pins else none, 1)
  | x :: xs, pins =>
    let r := tryValues ask x pins (domain x)
    match r.1 with
    | none => (none, r.2)
    | some b =>
      let tail := searchCounted ask domain xs ((x, b) :: pins)
      (tail.1, r.2 + tail.2)

theorem searchCounted_result (ask : Pins V A → Bool) (domain : V → List A)
    (xs : List V) (pins : Pins V A) : (searchCounted ask domain xs pins).1 =
      search ask domain xs pins := by
  induction xs generalizing pins with
  | nil => rfl
  | cons x xs ih =>
    cases h : (domain x).find? (fun b => ask ((x, b) :: pins)) <;>
      simp [searchCounted, search, tryValues_result, h, ih]

/-- One mixed-list scan for every requested pin and at most one final query. -/
theorem searchCounted_calls (ask : Pins V A → Bool) (domain : V → List A)
    (xs : List V) (pins : Pins V A) : (searchCounted ask domain xs pins).2 ≤
      (xs.map (fun x => (domain x).length)).sum + 1 := by
  induction xs generalizing pins with
  | nil => simp [searchCounted]
  | cons x xs ih =>
    have hc := tryValues_calls ask x pins (domain x)
    cases h : (tryValues ask x pins (domain x)).1 with
    | none =>
      simp only [searchCounted, h, List.map_cons, List.sum_cons]
      exact Nat.le_trans (Nat.le_trans hc (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
    | some b =>
      have ht := ih ((x, b) :: pins)
      simp only [searchCounted, h, List.map_cons, List.sum_cons]
      simpa only [← Nat.add_assoc] using Nat.add_le_add hc ht

theorem searchCounted_calls_const (ask : Pins V A → Bool) (values : List A)
    (xs : List V) (pins : Pins V A) : (searchCounted ask (fun _ => values) xs pins).2 ≤
      xs.length * values.length + 1 := by
  have h : (xs.map (fun _ => values.length)).sum = xs.length * values.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul, ih]
      exact Nat.add_comm _ _
  simpa only [h] using searchCounted_calls ask (fun _ => values) xs pins

end NspFormalization.FiniteCSPWitnessSearch
