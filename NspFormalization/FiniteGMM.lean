import NspFormalization.BulatovPairTerms

namespace NspFormalization.FiniteGMM

open BulatovPairTerms
open Cslib.Logic
open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3 indexed)

universe u v i

variable {A : Type u} {V : Type v}

/-- Restriction of an operation to a pair, with the Boolean table read in the order `a,b`. -/
def OnPair (w : A → A → A → A) (a b : A) (k : PairKind) : Prop :=
  ∀ x y z, w (pairValue a b x) (pairValue a b y) (pairValue a b z) =
    pairValue a b (pairOp k x y z)

/-- The ternary case of a generalized majority-minority operation. -/
def IsGMM (w : A → A → A → A) : Prop :=
  ∀ a b, OnPair w a b .majority ∨ OnPair w a b .minority

def Cooccurs (dom : V → Set A) (a b : A) : Prop :=
  ∃ x, a ∈ dom x ∧ b ∈ dom x

/-- In the semilattice-free stage, active pairs cannot use either semilattice table. -/
def SemilatticeFree (dom : V → Set A) (w : A → A → A → A) : Prop :=
  ∀ a b, a ≠ b → Cooccurs dom a b → ¬ OnPair w a b .meet ∧ ¬ OnPair w a b .join

/-- Use majority on two-element inputs whose two entries never share a variable domain. -/
noncomputable def complete (dom : V → Set A) (w : A → A → A → A) (a b c : A) : A := by
  classical
  exact if (a = b ∧ ¬ Cooccurs dom a c) ∨ (a = c ∧ ¬ Cooccurs dom a b) then a
    else if b = c ∧ ¬ Cooccurs dom b a then b else w a b c

/-- Completion agrees with the original operation on each present variable domain. -/
theorem complete_eq_of_mem (dom : V → Set A) (w : A → A → A → A) {x : V} {a b c : A}
    (ha : a ∈ dom x) (hb : b ∈ dom x) (hc : c ∈ dom x) :
    complete dom w a b c = w a b c := by
  classical
  simp [complete, show Cooccurs dom a c from ⟨x, ha, hc⟩,
    show Cooccurs dom a b from ⟨x, ha, hb⟩, show Cooccurs dom b a from ⟨x, hb, ha⟩]

theorem complete_conservative (dom : V → Set A) {w : A → A → A → A}
    (hc : Term.Conservative w) : Term.Conservative (complete dom w) := by
  classical
  intro a b c
  unfold complete
  split
  · exact Or.inl rfl
  split
  · exact Or.inr (Or.inl rfl)
  exact hc a b c

theorem complete_isGMM (dom : V → Set A) {w : A → A → A → A}
    (hc : Term.Conservative w) (hw : WNU3 w) (hf : SemilatticeFree dom w) :
    IsGMM (complete dom w) := by
  classical
  intro a b
  by_cases hab : a = b
  · subst b
    left
    intro x y z
    have hid : w a a a = a := (hw a a).1
    by_cases h : Cooccurs dom a a <;> simp [pairValue, complete, hid, h]
  by_cases h : Cooccurs dom a b
  · obtain ⟨x, ha, hb⟩ := h
    have he (k : PairKind) : OnPair w a b k → OnPair (complete dom w) a b k := by
      intro hk p q r
      have hm (i : Bool) : pairValue a b i ∈ dom x := by cases i <;> assumption
      rw [complete_eq_of_mem dom w (hm p) (hm q) (hm r)]
      exact hk p q r
    obtain ⟨k, hk⟩ := pairKind hc hw a b
    cases k with
    | meet => exact False.elim ((hf a b hab ⟨x, ha, hb⟩).1 hk)
    | join => exact False.elim ((hf a b hab ⟨x, ha, hb⟩).2 hk)
    | majority => exact Or.inl (he .majority hk)
    | minority => exact Or.inr (he .minority hk)
  · left
    intro x y z
    have h' : ¬ Cooccurs dom b a := fun ⟨i, hb, ha⟩ => h ⟨i, ha, hb⟩
    have haa : w a a a = a := (hw a a).1
    have hbb : w b b b = b := (hw b b).1
    cases x <;> cases y <;> cases z <;>
      simp [complete, pairValue, pairOp, hab, Ne.symm hab, h, h', haa, hbb]

/-- Every relation preserved by the original operation remains preserved after restriction
to the current variable domains, with any scope and repeated variables allowed. -/
theorem complete_preserves_restricted {I : Type i} (dom : V → Set A) {w : A → A → A → A}
    (hc : Term.Conservative w) {R : Set (I → A)} (hw : IsPolymorphism (indexed w) R)
    (scope : I → V) :
    IsPolymorphism (indexed (complete dom w)) {t ∈ R | ∀ i, t i ∈ dom (scope i)} := by
  intro rows hs
  have he : (fun i => indexed (complete dom w) (fun j => rows j i)) =
      (fun i => indexed w (fun j => rows j i)) := by
    funext i
    exact complete_eq_of_mem dom w ((hs 0).2 i) ((hs 1).2 i) ((hs 2).2 i)
  rw [he]
  refine ⟨hw rows (fun j => (hs j).1), ?_⟩
  intro i
  change w (rows 0 i) (rows 1 i) (rows 2 i) ∈ dom (scope i)
  rcases hc (rows 0 i) (rows 1 i) (rows 2 i) with h | h | h
  · rw [h]
    exact (hs 0).2 i
  · rw [h]
    exact (hs 1).2 i
  · rw [h]
    exact (hs 2).2 i

end NspFormalization.FiniteGMM
