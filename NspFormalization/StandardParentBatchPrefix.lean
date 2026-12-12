import Lean.Elab.Tactic.Omega

namespace NspFormalization.StandardParentBatch

universe u
/-- Search between a passing prefix of length `lo` and a failing prefix of
length `hi`. The output is the upper endpoint and the number of probes. -/
def bisect (test : Nat → Bool) : Nat → Nat → Nat → Nat × Nat
  | 0, _, hi => (hi, 0)
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then (hi, 0) else
      let mid := lo + (hi - lo) / 2
      let res := if test mid then bisect test fuel mid hi else bisect test fuel lo mid
      (res.1, res.2 + 1)

/-- An interval of width at most `2^fuel` needs at most `fuel` midpoint
probes. The returned prefix fails, and its immediate predecessor passes. -/
theorem bisect_spec (test : Nat → Bool) (fuel lo hi : Nat) (hlt : lo < hi)
    (hwidth : hi - lo ≤ 2 ^ fuel) (hlo : test lo = true) (hhi : test hi = false) :
    let r := bisect test fuel lo hi
    lo < r.1 ∧ r.1 ≤ hi ∧ test (r.1 - 1) = true ∧ test r.1 = false ∧ r.2 ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [Nat.pow_zero] at hwidth
    have e : hi - 1 = lo := by omega
    simpa [bisect, e] using And.intro hlt (And.intro hlo hhi)
  | succ fuel ih =>
    by_cases h : hi ≤ lo + 1
    · have e : hi - 1 = lo := by omega
      simp [bisect, h, hlt, e, hlo, hhi]
    · let mid := lo + (hi - lo) / 2
      have hlm : lo < mid := by dsimp [mid]; omega
      have hmh : mid < hi := by dsimp [mid]; omega
      rw [Nat.pow_succ] at hwidth
      by_cases hm : test mid = true
      · have hb : hi - mid ≤ 2 ^ fuel := by dsimp [mid]; omega
        obtain ⟨hl, hh, hp, hf, hc⟩ := ih mid hi hmh hb hm hhi
        have hresult : bisect test (fuel + 1) lo hi =
            ((bisect test fuel mid hi).1, (bisect test fuel mid hi).2 + 1) := by
          have hm' : test (lo + (hi - lo) / 2) = true := hm
          simp [bisect, h, hm', mid]
        rw [hresult]
        exact ⟨Nat.lt_trans hlm hl, hh, hp, hf, by omega⟩
      · have hb : mid - lo ≤ 2 ^ fuel := by dsimp [mid]; omega
        have hm' : test (lo + (hi - lo) / 2) = false := by
          change test mid = false
          cases hv : test mid <;> simp_all
        obtain ⟨hl, hh, hp, hf, hc⟩ := ih lo mid hlm hb hlo hm'
        have hresult : bisect test (fuel + 1) lo hi =
            ((bisect test fuel lo mid).1, (bisect test fuel lo mid).2 + 1) := by
          simp [bisect, h, hm', mid]
        rw [hresult]
        exact ⟨hl, by omega, hp, hf, by omega⟩

theorem bisect_calls (test : Nat → Bool) (fuel lo hi : Nat) :
    (bisect test fuel lo hi).2 ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    rw [bisect]
    split
    · exact Nat.zero_le _
    · dsimp only
      split <;> exact Nat.succ_le_succ (ih _ _)

/-- Find an individually impossible test in a failing batch whenever one
fixed witness decides the success of all conjunctive queries. -/
theorem first_failed_test {T : Type u} (tests : List T) (test : List T → Bool)
    (holds : T → Prop) (h : ∀ L ⊆ tests, test L = true ↔ ∀ t ∈ L, holds t)
    (fuel : Nat) (hsize : tests.length ≤ 2 ^ fuel) (hbad : test tests = false) :
    let r := bisect (fun i => test (tests.take i)) fuel 0 tests.length
    ∃ hi : r.1 - 1 < tests.length, ¬ holds tests[r.1 - 1] ∧ r.2 ≤ fuel := by
  let f := fun i => test (tests.take i)
  have he : f 0 = true := (h [] (by simp)).mpr (by simp)
  have hn : f tests.length = false := by simpa [f] using hbad
  have hp : 0 < tests.length := by
    by_cases hz : tests.length = 0
    · rw [hz,he] at hn
      cases hn
    · omega
  let r := bisect f fuel 0 tests.length
  have hs := bisect_spec f fuel 0 tests.length hp (by simpa using hsize) he hn
  change 0 < r.1 ∧ r.1 ≤ tests.length ∧ f (r.1 - 1) = true ∧ f r.1 = false ∧ r.2 ≤ fuel at hs
  obtain ⟨hl,hu,hgood,hfail,hcalls⟩ := hs
  have hi : r.1 - 1 < tests.length := by omega
  refine ⟨hi,?_,hcalls⟩
  intro hi'
  have hex : tests.take r.1 = tests.take (r.1 - 1) ++ [tests[r.1 - 1]] := by
    have e : r.1 - 1 + 1 = r.1 := by omega
    calc
      tests.take r.1 = tests.take (r.1 - 1 + 1) := congrArg (fun k => tests.take k) e.symm
      _ = tests.take (r.1 - 1) ++ [tests[r.1 - 1]] := List.take_succ_eq_append_getElem hi
  have ht : f r.1 = true := by
    apply (h _ (List.take_subset _ _)).mpr
    rw [hex]
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact (h _ (List.take_subset _ _)).mp hgood _ ht
    · obtain rfl := List.mem_singleton.mp ht
      exact hi'
  rw [hfail] at ht
  contradiction

/-- The ceiling of the binary logarithm, with budget zero for widths zero
and one. This counts halvings of the maximum possible interval width. -/
def budget (width : Nat) : Nat :=
  if width ≤ 1 then 0 else budget ((width+1)/2) + 1
termination_by width
decreasing_by omega

theorem width_le_budget_power (width : Nat) : width ≤ 2 ^ budget width := by
  rw [budget]
  split
  · simpa only [Nat.pow_zero]
  · have h := width_le_budget_power ((width+1)/2)
    rw [Nat.pow_succ]
    omega
termination_by width
decreasing_by omega

theorem budget_le (width k : Nat) (h : width ≤ 2 ^ k) : budget width ≤ k := by
  induction k generalizing width with
  | zero =>
    simp only [Nat.pow_zero] at h
    simp [budget,h]
  | succ k ih =>
    rw [budget]
    split
    · exact Nat.zero_le _
    · rw [Nat.pow_succ] at h
      exact Nat.succ_le_succ (ih ((width+1)/2) (by omega))

end NspFormalization.StandardParentBatch
