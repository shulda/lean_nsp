import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic

namespace NspFormalization

universe u

/-- A common bound for finitely many natural-number bounds. -/
theorem list_uniform_bound {α : Type u} (xs : List α) (P : α → Nat → Prop)
    (h : ∀ a ∈ xs, ∃ k, ∀ m, k ≤ m → ¬ P a m) :
    ∃ k, ∀ a ∈ xs, ∀ m, k ≤ m → ¬ P a m := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons a xs ih =>
    obtain ⟨ka, ha⟩ := h a (by simp)
    obtain ⟨ks, hs⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨max ka ks, ?_⟩
    intro b hb m hm
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha m (le_trans (Nat.le_max_left _ _) hm)
    · exact hs b hb m (le_trans (Nat.le_max_right _ _) hm)

/-- If a finite collection of predicates has witnesses at arbitrarily late
    levels, one of the predicates has witnesses at arbitrarily late levels. -/
theorem finite_unbounded {α : Type u} [Finite α] (P : α → Nat → Prop)
    (h : ∀ k, ∃ m, k ≤ m ∧ ∃ a, P a m) :
    ∃ a, ∀ k, ∃ m, k ≤ m ∧ P a m := by
  classical
  by_contra hn
  let : Fintype α := Fintype.ofFinite α
  have hbounded : ∀ a : α, ∃ k, ∀ m, k ≤ m → ¬ P a m := by
    intro a
    by_contra ha
    apply hn
    refine ⟨a, ?_⟩
    intro k
    by_contra hk
    apply ha
    exact ⟨k, fun m hm hp => hk ⟨m, hm, hp⟩⟩
  obtain ⟨k, hk⟩ := list_uniform_bound (Finset.univ : Finset α).toList P
    (fun a _ => hbounded a)
  obtain ⟨m, hm, a, ha⟩ := h k
  exact hk a (by simp) m hm ha

/-- An inverse system indexed by the natural numbers. -/
structure InverseSystem where
  Node : Nat → Type u
  restrict : ∀ {n m}, n ≤ m → Node m → Node n
  restrict_self : ∀ n (x : Node n), restrict (Nat.le_refl n) x = x
  restrict_trans : ∀ {n m k} (h : n ≤ m) (g : m ≤ k) (x : Node k),
    restrict h (restrict g x) = restrict (le_trans h g) x

namespace InverseSystem

variable (T : InverseSystem.{u})

def Viable (n : Nat) (x : T.Node n) : Prop :=
  ∀ k, ∃ m, ∃ h : n ≤ m, k ≤ m ∧ ∃ y : T.Node m, T.restrict h y = x

theorem viable_root [Finite (T.Node 0)] (hne : ∀ n, Nonempty (T.Node n)) :
    ∃ x : T.Node 0, T.Viable 0 x := by
  have h : ∀ k, ∃ m, k ≤ m ∧ ∃ x : T.Node 0,
      ∃ h : 0 ≤ m, ∃ y : T.Node m, T.restrict h y = x := by
    intro k
    obtain ⟨y⟩ := hne k
    exact ⟨k, le_refl _, T.restrict (Nat.zero_le k) y, Nat.zero_le k, y, rfl⟩
  obtain ⟨x, hx⟩ := finite_unbounded _ h
  exact ⟨x, fun k => by
    obtain ⟨m, hm, h0, y, hy⟩ := hx k
    exact ⟨m, h0, hm, y, hy⟩⟩

theorem viable_child {n : Nat} [Finite (T.Node (n+1))]
    {x : T.Node n} (hx : T.Viable n x) :
    ∃ y : T.Node (n+1), T.restrict (Nat.le_succ n) y = x ∧ T.Viable (n+1) y := by
  let P (y : T.Node (n+1)) (m : Nat) :=
    T.restrict (Nat.le_succ n) y = x ∧ ∃ h : n+1 ≤ m, ∃ z : T.Node m, T.restrict h z = y
  have h : ∀ k, ∃ m, k ≤ m ∧ ∃ y, P y m := by
    intro k
    obtain ⟨m, _, hm, z, hz⟩ := hx (max k (n+1))
    have hnm : n+1 ≤ m := le_trans (Nat.le_max_right _ _) hm
    refine ⟨m, le_trans (Nat.le_max_left _ _) hm, T.restrict hnm z, ?_, hnm, z, rfl⟩
    exact (T.restrict_trans (Nat.le_succ n) hnm z).trans hz
  obtain ⟨y, hy⟩ := finite_unbounded P h
  obtain ⟨_, _, hxy, _⟩ := hy 0
  refine ⟨y, hxy, ?_⟩
  intro k
  obtain ⟨m, hm, _, hnm, z, hz⟩ := hy k
  exact ⟨m, hnm, hm, z, hz⟩

/-- Nonempty finite levels have a compatible infinite branch. No surjectivity
    of the restriction maps is required. -/
theorem exists_branch [∀ n, Finite (T.Node n)] (hne : ∀ n, Nonempty (T.Node n)) :
    ∃ f : ∀ n, T.Node n, ∀ n m (h : n ≤ m), T.restrict h (f m) = f n := by
  classical
  let start : {x : T.Node 0 // T.Viable 0 x} :=
    ⟨Classical.choose (T.viable_root hne), Classical.choose_spec (T.viable_root hne)⟩
  let step (n : Nat) (x : {x : T.Node n // T.Viable n x}) :
      {y : T.Node (n+1) // T.Viable (n+1) y} :=
    ⟨Classical.choose (T.viable_child x.property), (Classical.choose_spec (T.viable_child x.property)).2⟩
  let path : ∀ n, {x : T.Node n // T.Viable n x} := Nat.rec start step
  have hstep (n : Nat) : T.restrict (Nat.le_succ n) (path (n+1)).val = (path n).val :=
    (Classical.choose_spec (T.viable_child (path n).property)).1
  refine ⟨fun n => (path n).val, ?_⟩
  intro n m h
  induction m, h using Nat.le_induction with
  | base => exact T.restrict_self n _
  | succ m hm ih =>
    rw [← T.restrict_trans hm (Nat.le_succ m), hstep, ih]

end InverseSystem
end NspFormalization
