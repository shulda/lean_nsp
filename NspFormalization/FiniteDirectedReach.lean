import NspFormalization.DirectedPath
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Push

namespace NspFormalization.FiniteDirectedReach

open DirectedWalks
open TransportReturns (Reach)

universe u
variable {A : Type u} [DecidableEq A]

/-- Read the next reached set in the original enumeration, retaining its
    occurrence order and never creating additional occurrences. -/
def expand (vertices : List A) (edge : A → A → Bool) (seen : List A) : List A :=
  vertices.filter fun y => seen.contains y || seen.any (fun x => edge x y)

theorem mem_expand (vertices : List A) (edge : A → A → Bool) (seen : List A) (y : A) :
    y ∈ expand vertices edge seen ↔
      y ∈ vertices ∧ (y ∈ seen ∨ ∃ x ∈ seen, edge x y = true) := by
  simp [expand, List.any_eq_true]

private theorem expand_active (vertices : List A) (edge : A → A → Bool) (seen : List A) :
    expand vertices edge seen ⊆ vertices := fun x hx => ((mem_expand vertices edge seen x).mp hx).1

private theorem sub_expand {vertices seen : List A} (edge : A → A → Bool) (h : seen ⊆ vertices) :
    seen ⊆ expand vertices edge seen :=
  fun x hx => (mem_expand vertices edge seen x).mpr ⟨h hx, Or.inl hx⟩

private def unseen (vertices seen : List A) : List A := vertices.filter fun y => !seen.contains y

private theorem mem_unseen {vertices seen : List A} {x : A} :
    x ∈ unseen vertices seen ↔ x ∈ vertices ∧ x ∉ seen := by simp [unseen]

private theorem unseen_lt {vertices D E : List A} (h : D ⊆ E) {x : A}
    (hx : x ∈ vertices) (hD : x ∉ D) (hE : x ∈ E) :
    (unseen vertices E).length < (unseen vertices D).length := by
  have eq : unseen vertices E = (unseen vertices D).filter (fun y => !E.contains y) := by
    simp only [unseen, List.filter_filter]
    congr 1
    funext y
    by_cases hdy : y ∈ D <;> by_cases hey : y ∈ E <;> simp_all
    exact (hey (h hdy)).elim
  rw [eq]
  apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
  intro he
  have htrue := List.length_filter_eq_length_iff.mp he x (mem_unseen.mpr ⟨hx, hD⟩)
  simp [hE] at htrue

private def Stable (edge : A → A → Bool) (seen : List A) : Prop :=
  ∀ x ∈ seen, ∀ y, edge x y = true → y ∈ seen

private theorem stable_expand {vertices seen : List A} {edge : A → A → Bool}
    (cover : ∀ x, x ∈ vertices) (h : Stable edge seen) : Stable edge (expand vertices edge seen) := by
  have hsub : expand vertices edge seen ⊆ seen := by
    intro y hy
    rcases ((mem_expand vertices edge seen y).mp hy).2 with hs | ⟨x, hx, hxy⟩
    · exact hs
    · exact h x hx y hxy
  intro x hx y hxy
  exact (mem_expand vertices edge seen y).mpr ⟨cover y, Or.inr ⟨x,hsub hx,hxy⟩⟩

private theorem iterate_stable {vertices : List A} {edge : A → A → Bool} (cover : ∀ x, x ∈ vertices)
    (n : Nat) (seen : List A) (h : Stable edge seen) :
    Stable edge ((expand vertices edge)^[n] seen) := by
  induction n generalizing seen with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (stable_expand cover h)

private theorem iterate_stabilizes {vertices : List A} {edge : A → A → Bool} (cover : ∀ x, x ∈ vertices)
    (n : Nat) (seen : List A) (hlen : (unseen vertices seen).length < n) :
    Stable edge ((expand vertices edge)^[n] seen) := by
  induction n generalizing seen with
  | zero => omega
  | succ n ih =>
    by_cases h : Stable edge seen
    · exact iterate_stable cover _ _ h
    · unfold Stable at h
      push Not at h
      obtain ⟨x, hx, y, hxy, hy⟩ := h
      have hy' := (mem_expand vertices edge seen y).mpr ⟨cover y, Or.inr ⟨x, hx, hxy⟩⟩
      have hlt := unseen_lt (sub_expand edge (fun x _ => cover x)) (cover y) hy hy'
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

/-- The active enumeration may contain repeats and need not be sorted. -/
def reachable (vertices : List A) (edge : A → A → Bool) (x : A) : List A :=
  (expand vertices edge)^[vertices.length] [x]

private theorem iterate_contains {vertices : List A} (edge : A → A → Bool)
    (n : Nat) (seen : List A) (h : seen ⊆ vertices) : seen ⊆ (expand vertices edge)^[n] seen := by
  induction n generalizing seen with
  | zero => exact fun _ h => h
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact fun _ hx => ih _ (expand_active _ _ _) (sub_expand edge h hx)

private theorem iterate_sound (vertices : List A) (edge : A → A → Bool) (root : A)
    (n : Nat) (seen : List A) (h : ∀ x ∈ seen, Reach (fun a b => edge a b = true) root x) :
    ∀ x ∈ (expand vertices edge)^[n] seen, Reach (fun a b => edge a b = true) root x := by
  induction n generalizing seen with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    intro x hx
    rcases ((mem_expand vertices edge seen x).mp hx).2 with hx | ⟨a, ha, hax⟩
    · exact h x hx
    · exact TransportReturns.reach_trans (h a ha) ⟨1, Directed.edge hax⟩

theorem reachable_length_le (vertices : List A) (edge : A → A → Bool) {x : A} (hx : x ∈ vertices) :
    (reachable vertices edge x).length ≤ vertices.length := by
  have hpos : 0 < vertices.length := List.length_pos_iff.mpr (fun h => by simp [h] at hx)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [reachable, hn, Function.iterate_succ_apply']
  unfold expand
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq hn)

/-- The enumerated search computes the existing directed reachability predicate. -/
theorem mem_reachable_iff (vertices : List A) (edge : A → A → Bool) (cover : ∀ x, x ∈ vertices)
    (x y : A) : y ∈ reachable vertices edge x ↔ Reach (fun a b => edge a b = true) x y := by
  constructor
  · intro hy
    exact iterate_sound vertices edge x _ [x]
      (fun a ha => (List.mem_singleton.mp ha).symm ▸ TransportReturns.reach_refl x) y hy
  · rintro ⟨n, hn⟩
    have hlen : (unseen vertices [x]).length < vertices.length := by
      have h := unseen_lt (vertices := vertices) (D := []) (E := [x])
        (by simp) (cover x) (by simp) (by simp)
      have hnil : unseen vertices [] = vertices := by simp [unseen]
      rwa [hnil] at h
    have hstable : Stable edge (reachable vertices edge x) := iterate_stabilizes cover _ _ hlen
    have hstart : x ∈ reachable vertices edge x := iterate_contains edge _ [x]
      (by simpa using cover x) (by simp)
    have along {a b : A} {m : Nat} (path : Directed (fun p q => edge p q = true) a m b)
        (ha : a ∈ reachable vertices edge x) : b ∈ reachable vertices edge x := by
      induction path with
      | nil => exact ha
      | cons h _ ih => exact ih (hstable _ ha _ h)
    exact along hn hstart

end NspFormalization.FiniteDirectedReach
