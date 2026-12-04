import NspFormalization.ParentOracle

namespace NspFormalization.RowSearch

variable {B : Type*} [DecidableEq B]

def drop (x : B) (xs : List B) : List B := xs.filter fun y => decide (y ≠ x)

theorem mem_drop (x y : B) (xs : List B) : y ∈ drop x xs ↔ y ∈ xs ∧ y ≠ x := by
  simp [drop,List.mem_filter]

theorem drop_subset (x : B) (xs : List B) : drop x xs ⊆ xs := fun _ h => (mem_drop _ _ _).mp h |>.1

theorem drop_mono (x : B) {xs ys : List B} (h : xs ⊆ ys) : drop x xs ⊆ drop x ys := by
  intro z hz
  obtain ⟨hz,hn⟩ := (mem_drop _ _ _).mp hz
  exact (mem_drop _ _ _).mpr ⟨h hz,hn⟩

/-- One deletion scan. Each element of `todo` triggers exactly one test,
    and failed deletions replace the current set. -/
def shrinkScan (oracle : List B → Bool) : List B → List B → List B
  | [], current => current
  | x::xs, current =>
    let trial := drop x current
    if oracle trial then shrinkScan oracle xs current else shrinkScan oracle xs trial

theorem shrink_subset (oracle : List B → Bool) (todo current : List B) :
    shrinkScan oracle todo current ⊆ current := by
  induction todo generalizing current with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    by_cases h : oracle (drop x current) = true
    · simpa [shrinkScan,h] using ih current
    · have h' := ih (drop x current)
      simp only [shrinkScan,h]
      exact fun _ hz => drop_subset x current (h' hz)

/-- Feasibility is downward monotone. After scanning, a failed set is still
    failed; deleting any retained scanned element now succeeds. -/
theorem shrink_spec (oracle : List B → Bool)
    (mono : ∀ {xs ys : List B}, xs ⊆ ys → oracle ys = true → oracle xs = true)
    (todo current : List B) (hfail : oracle current = false) :
    oracle (shrinkScan oracle todo current) = false ∧
      ∀ x ∈ todo, x ∈ shrinkScan oracle todo current → oracle (drop x (shrinkScan oracle todo current)) = true := by
  induction todo generalizing current with
  | nil => exact ⟨hfail,by simp⟩
  | cons x xs ih =>
    by_cases h : oracle (drop x current) = true
    · obtain ⟨hf,hm⟩ := ih current hfail
      simp only [shrinkScan,h,↓reduceIte]
      refine ⟨hf,?_⟩
      intro y hy hyn
      rcases List.mem_cons.mp hy with rfl | hy
      · exact mono (drop_mono y (shrink_subset oracle xs current)) h
      · exact hm y hy hyn
    · obtain ⟨hf,hm⟩ := ih (drop x current) (Bool.eq_false_iff.mpr h)
      simp only [shrinkScan,h]
      refine ⟨hf,?_⟩
      intro y hy hyn
      rcases List.mem_cons.mp hy with rfl | hy
      · have hx := (mem_drop y y current).mp (shrink_subset oracle xs (drop y current) hyn)
        exact (hx.2 rfl).elim
      · exact hm y hy hyn

def minimalFailed (oracle : List B → Bool) (xs : List B) : List B := shrinkScan oracle xs xs

theorem minimalFailed_spec (oracle : List B → Bool)
    (mono : ∀ {xs ys : List B}, xs ⊆ ys → oracle ys = true → oracle xs = true)
    (xs : List B) (hfail : oracle xs = false) :
    minimalFailed oracle xs ⊆ xs ∧ oracle (minimalFailed oracle xs) = false ∧
      ∀ x ∈ minimalFailed oracle xs, oracle (drop x (minimalFailed oracle xs)) = true := by
  have hsub := shrink_subset oracle xs xs
  have h := shrink_spec oracle mono xs xs hfail
  exact ⟨hsub,h.1,fun x hx => h.2 x (hsub hx) hx⟩

end NspFormalization.RowSearch
