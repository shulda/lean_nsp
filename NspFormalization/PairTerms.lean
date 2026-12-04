import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic

namespace NspFormalization.PairTerms

universe u v w z

/-- A typed relational table, presented by its relations and typed argument positions. -/
structure Table (S : Type u) (D : S → Type v) where
  Relation : Type w
  Position : Relation → Type z
  sort : (r : Relation) → Position r → S
  holds : (r : Relation) → ((i : Position r) → D (sort r i)) → Prop

variable {S : Type u} {D : S → Type v}

abbrev Op3 (D : S → Type v) := (s : S) → D s → D s → D s → D s

def Conservative (f : Op3 D) : Prop :=
  ∀ s a b c, f s a b c = a ∨ f s a b c = b ∨ f s a b c = c

def Preserves (T : Table.{u,v,w,z} S D) (f : Op3 D) : Prop :=
  ∀ r x y z, T.holds r x → T.holds r y → T.holds r z →
    T.holds r (fun i => f (T.sort r i) (x i) (y i) (z i))

def CyclicOn (f : Op3 D) (s : S) (a b : D s) : Prop :=
  ∀ x y z, (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) →
    f s x y z = f s y z x

def WNU (f : Op3 D) : Prop :=
  ∀ s a b, f s a a a = a ∧ f s a a b = f s a b a ∧ f s a b a = f s b a a

structure Poly (T : Table.{u,v,w,z} S D) where
  op : Op3 D
  conservative : Conservative op
  preserves : Preserves T op

variable {T : Table.{u,v,w,z} S D}

theorem Conservative.idempotent {f : Op3 D} (h : Conservative f) (s : S) (a : D s) :
    f s a a a = a := by
  rcases h s a a a with h | h | h <;> exact h

/-- All unary predicates are preserved exactly by conservative operations. -/
theorem conservative_iff_unary (f : Op3 D) : Conservative f ↔
    ∀ s (P : D s → Prop) a b c, P a → P b → P c → P (f s a b c) := by
  constructor
  · intro h s P a b c ha hb hc
    rcases h s a b c with h | h | h
    · simpa only [h] using ha
    · simpa only [h] using hb
    · simpa only [h] using hc
  · intro h s a b c
    exact h s (fun x => x = a ∨ x = b ∨ x = c) a b c
      (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))

def first (T : Table.{u,v,w,z} S D) : Poly T where
  op := fun _ a _ _ => a
  conservative := fun _ _ _ _ => Or.inl rfl
  preserves := fun _ _ _ _ hx _ _ => hx

def combine (p q : Poly T) : Poly T where
  op := fun s x y z => p.op s (q.op s x y z) (q.op s y z x) (q.op s z x y)
  conservative := by
    intro s x y z
    dsimp only
    rcases p.conservative s (q.op s x y z) (q.op s y z x) (q.op s z x y) with h | h | h
    · rw [h]; exact q.conservative s x y z
    · rw [h]
      rcases q.conservative s y z x with h' | h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
      · exact Or.inl h'
    · rw [h]
      rcases q.conservative s z x y with h' | h' | h'
      · exact Or.inr (Or.inr h')
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
  preserves := by
    intro r x y z hx hy hz
    exact p.preserves r _ _ _ (q.preserves r x y z hx hy hz)
      (q.preserves r y z x hy hz hx) (q.preserves r z x y hz hx hy)

theorem Conservative.inPair {f : Op3 D} (h : Conservative f) (s : S) (a b x y z : D s)
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    f s x y z = a ∨ f s x y z = b := by
  rcases h s x y z with h | h | h
  · simpa only [h] using hx
  · simpa only [h] using hy
  · simpa only [h] using hz

theorem combine_cyclic_left (p q : Poly T) (s : S) (a b : D s)
    (hp : CyclicOn p.op s a b) : CyclicOn (combine p q).op s a b := by
  intro x y z hx hy hz
  exact hp _ _ _ (q.conservative.inPair s a b x y z hx hy hz)
    (q.conservative.inPair s a b y z x hy hz hx)
    (q.conservative.inPair s a b z x y hz hx hy)

theorem combine_cyclic_right (p q : Poly T) (s : S) (a b : D s)
    (hq : CyclicOn q.op s a b) : CyclicOn (combine p q).op s a b := by
  intro x y z hx hy hz
  have h₁ := hq x y z hx hy hz
  have h₂ := hq y z x hy hz hx
  change p.op s (q.op s x y z) (q.op s y z x) (q.op s z x y) =
    p.op s (q.op s y z x) (q.op s z x y) (q.op s x y z)
  rw [← h₂, ← h₁]

abbrev Pair (D : S → Type v) := Sigma (fun s => D s × D s)

def CyclicAt (p : Poly T) (e : Pair D) : Prop := CyclicOn p.op e.1 e.2.1 e.2.2

/-- Combine witnesses on any finite list of typed pairs. -/
theorem combine_pairs (es : List (Pair D)) (h : ∀ e ∈ es, ∃ p : Poly T, CyclicAt p e) :
    ∃ p : Poly T, ∀ e ∈ es, CyclicAt p e := by
  induction es with
  | nil => exact ⟨first T, by simp⟩
  | cons e es ih =>
    obtain ⟨q, hq⟩ := h e (by simp)
    obtain ⟨p, hp⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    refine ⟨combine p q, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a
      exact combine_cyclic_right p q e.1 e.2.1 e.2.2 hq
    · exact combine_cyclic_left p q a.1 a.2.1 a.2.2 (hp a h)

theorem wnu_of_cyclic (p : Poly T) (h : ∀ s a b, CyclicOn p.op s a b) : WNU p.op := by
  intro s a b
  exact ⟨p.conservative.idempotent s a,
    h s a b a a b (Or.inl rfl) (Or.inl rfl) (Or.inr rfl),
    h s a b a b a (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)⟩

/-- The diagonal pair needs no hypothesis, even if a sort is a singleton. -/
theorem cyclicOn_self (p : Poly T) (s : S) (a : D s) : CyclicOn p.op s a a := by
  intro x y z hx hy hz
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;> simp only [hx, hy, hz]

/-- Finite typed conservative pair witnesses yield a single WNU polymorphism. -/
theorem common_wnu [Fintype S] [∀ s, Fintype (D s)]
    (h : ∀ s (a b : D s), a ≠ b → ∃ p : Poly T, CyclicOn p.op s a b) :
    ∃ p : Poly T, WNU p.op := by
  classical
  let es : List (Pair D) := (Finset.univ : Finset S).toList.flatMap fun s =>
    (Finset.univ : Finset (D s)).toList.flatMap fun a =>
      (Finset.univ : Finset (D s)).toList.map fun b => ⟨s, a, b⟩
  have covers (e : Pair D) : e ∈ es := by
    obtain ⟨s, a, b⟩ := e
    apply List.mem_flatMap.mpr
    refine ⟨s, by simp, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨a, by simp, ?_⟩
    exact List.mem_map.mpr ⟨b, by simp, rfl⟩
  obtain ⟨p, hp⟩ := combine_pairs (T := T) es (by
    intro e _
    by_cases he : e.2.1 = e.2.2
    · refine ⟨first T, ?_⟩
      change CyclicOn (first T).op e.1 e.2.1 e.2.2
      rw [← he]
      exact cyclicOn_self (first T) e.1 e.2.1
    · exact h e.1 e.2.1 e.2.2 he)
  exact ⟨p, wnu_of_cyclic p (fun s a b => hp ⟨s, a, b⟩ (covers ⟨s, a, b⟩))⟩

end NspFormalization.PairTerms
