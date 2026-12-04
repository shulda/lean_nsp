import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

namespace NspFormalization.FiniteRamsey

universe u v

section Pigeonhole
variable {α : Type u} {C : Type v} [DecidableEq C]

/-- A cardinal bound obtained by partitioning into finitely many fibres. -/
theorem card_le_of_fibres (colors : Finset C) (s : Finset α) (f : α → C) (k : Nat)
    (hrange : ∀ x ∈ s, f x ∈ colors)
    (hfib : ∀ c ∈ colors, (s.filter fun x => f x = c).card ≤ k) :
    s.card ≤ colors.card * k := by
  induction colors using Finset.induction_on generalizing s with
  | empty =>
    have he : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      simpa using hrange x hx
    simp [he]
  | @insert c colors hc ih =>
    let t := s.filter fun x => ¬ f x = c
    have ht : ∀ x ∈ t, f x ∈ colors := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      rcases Finset.mem_insert.mp (hrange x hx'.1) with he | hm
      · exact False.elim (hx'.2 he)
      · exact hm
    have htFib : ∀ d ∈ colors, (t.filter fun x => f x = d).card ≤ k := by
      intro d hd
      apply le_trans (Finset.card_le_card ?_) (hfib d (Finset.mem_insert_of_mem hd))
      intro x hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
        (Finset.mem_filter.mp hx).2⟩
    have h₁ := ih t ht htFib
    have h₂ := hfib c (Finset.mem_insert_self _ _)
    have hsum := Finset.card_filter_add_card_filter_not (s := s) (fun x => f x = c)
    change (s.filter fun x => f x = c).card + t.card = s.card at hsum
    rw [Finset.card_insert_of_notMem hc, Nat.add_mul]
    omega

/-- A uniform finite pigeonhole bound, including the vacuous target size zero. -/
theorem pigeonhole [Fintype C] [Nonempty C] (s : Finset α) (f : α → C) (m : Nat)
    (hs : Fintype.card C * m + 1 ≤ s.card) :
    ∃ t ⊆ s, t.card = m ∧ ∃ c : C, ∀ x ∈ t, f x = c := by
  classical
  have hex : ∃ c : C, m ≤ (s.filter fun x => f x = c).card := by
    by_contra hn
    have hb : ∀ c : C, (s.filter fun x => f x = c).card ≤ m := by
      intro c
      exact Nat.le_of_lt (Nat.lt_of_not_ge (fun h => hn ⟨c, h⟩))
    have h := card_le_of_fibres (Finset.univ : Finset C) s f m
      (fun _ _ => Finset.mem_univ _) (fun c _ => hb c)
    rw [Finset.card_univ] at h
    omega
  obtain ⟨c, hc⟩ := hex
  obtain ⟨t, hsub, hcard⟩ := Finset.exists_subset_card_eq hc
  exact ⟨t, hsub.trans (Finset.filter_subset _ _), hcard, c,
    fun x hx => (Finset.mem_filter.mp (hsub hx)).2⟩

end Pigeonhole

/-- One bound works for every finite ground set, not just for a fixed carrier. -/
def Bound (C : Type v) (r m N : Nat) : Prop :=
  ∀ (α : Type u) [DecidableEq α] (s : Finset α), N ≤ s.card →
    ∀ χ : Finset α → C, ∃ t ⊆ s, t.card = m ∧
      ∃ c : C, ∀ p ⊆ t, p.card = r → χ p = c

variable {C : Type v} [Nonempty C]

/-- Focusing on successive points. Each edge in the selected set has the
    colour assigned to at least one of its own vertices. -/
theorem exists_focus_bound (r : Nat)
    (hr : ∀ m, ∃ N, Bound.{u,v} C r m N) :
    ∀ L : Nat, ∃ N : Nat, ∀ (α : Type u) [DecidableEq α] (s : Finset α),
      N ≤ s.card → ∀ χ : Finset α → C,
      ∃ t ⊆ s, t.card = L ∧ ∃ f : α → C,
        ∀ p ⊆ t, p.card = r+1 → ∃ a ∈ p, χ p = f a := by
  intro L
  induction L with
  | zero =>
    refine ⟨0, ?_⟩
    intro α _ s _ χ
    refine ⟨∅, Finset.empty_subset _, by simp, fun _ => Classical.choice inferInstance, ?_⟩
    intro p hp hcard
    have := Finset.card_le_card hp
    rw [Finset.card_empty] at this
    omega
  | succ L ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := hr N
    refine ⟨M+1, ?_⟩
    intro α _ s hs χ
    have hspos : 0 < s.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hspos
    have htail : M ≤ (s.erase a).card := by
      rw [Finset.card_erase_of_mem ha]
      omega
    obtain ⟨w, hw, hwcard, c, hc⟩ := hM α (s.erase a) htail (fun p => χ (insert a p))
    obtain ⟨t, ht, htcard, f, hf⟩ := hN α w (by omega) χ
    have hnota : a ∉ t := fun h => (Finset.mem_erase.mp (hw (ht h))).1 rfl
    let g : α → C := fun x => if x = a then c else f x
    refine ⟨insert a t, ?_, by rw [Finset.card_insert_of_notMem hnota, htcard], g, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · exact (Finset.erase_subset _ _) (hw (ht hx))
    · intro p hp hpcard
      by_cases hap : a ∈ p
      · have hsub : p.erase a ⊆ w := by
          intro x hx
          obtain ⟨hne, hxp⟩ := Finset.mem_erase.mp hx
          rcases Finset.mem_insert.mp (hp hxp) with he | hm
          · exact False.elim (hne he)
          · exact ht hm
        have hcard : (p.erase a).card = r := by rw [Finset.card_erase_of_mem hap, hpcard]; omega
        refine ⟨a, hap, ?_⟩
        have h := hc (p.erase a) hsub hcard
        rw [Finset.insert_erase hap] at h
        simpa [g] using h
      · have hsub : p ⊆ t := by
          intro x hx
          rcases Finset.mem_insert.mp (hp hx) with he | hm
          · exact False.elim (hap (he ▸ hx))
          · exact hm
        obtain ⟨b, hb, h⟩ := hf p hsub hpcard
        have hne : b ≠ a := fun e => hap (e ▸ hb)
        exact ⟨b, hb, by simpa [g, hne] using h⟩

/-- Finite Ramsey by induction on arity and the focusing lemma. -/
theorem exists_bound [Fintype C] [DecidableEq C] (r m : Nat) :
    ∃ N, Bound.{u,v} C r m N := by
  induction r generalizing m with
  | zero =>
    refine ⟨m, ?_⟩
    intro α _ s hs χ
    obtain ⟨t, ht, hc⟩ := Finset.exists_subset_card_eq hs
    refine ⟨t, ht, hc, χ ∅, ?_⟩
    intro p _ hp
    rw [Finset.card_eq_zero.mp hp]
  | succ r ih =>
    let L := Fintype.card C * m + 1
    obtain ⟨N, hN⟩ := exists_focus_bound (C := C) r ih L
    refine ⟨N, ?_⟩
    intro α _ s hs χ
    obtain ⟨t, ht, hcard, f, hf⟩ := hN α s hs χ
    obtain ⟨w, hw, hwcard, c, hc⟩ := pigeonhole t f m (by rw [hcard])
    refine ⟨w, hw.trans ht, hwcard, c, ?_⟩
    intro p hp hpcard
    obtain ⟨a, ha, he⟩ := hf p (hp.trans hw) hpcard
    exact he.trans (hc a (hp ha))

omit [Nonempty C] in
/-- Increasing the available size preserves a Ramsey bound. -/
theorem Bound.mono {r m N M : Nat} (h : Bound.{u,v} C r m N) (hNM : N ≤ M) :
    Bound.{u,v} C r m M := by
  intro α _ s hs χ
  exact h α s (hNM.trans hs) χ

/-- The palette need only be finite; no computable colour enumeration is needed. -/
theorem exists_finite_bound [Finite C] (r m : Nat) : ∃ N, Bound.{u,v} C r m N := by
  classical
  let : Fintype C := Fintype.ofFinite C
  exact exists_bound r m

/-- Colourings defined just on the specified arity, rather than on all subsets. -/
theorem Bound.restricted {r m N : Nat} (h : Bound.{u,v} C r m N)
    {α : Type u} [DecidableEq α] (s : Finset α) (hs : N ≤ s.card)
    (χ : {p : Finset α // p.card = r} → C) :
    ∃ t ⊆ s, t.card = m ∧ ∃ c : C,
      ∀ p : {p : Finset α // p.card = r}, p.val ⊆ t → χ p = c := by
  let χ' (p : Finset α) : C :=
    if hp : p.card = r then χ ⟨p, hp⟩ else Classical.choice inferInstance
  obtain ⟨t, ht, hm, c, hc⟩ := h α s hs χ'
  exact ⟨t, ht, hm, c, fun p hp => by
    have he := hc p.val hp p.property
    simpa [χ', p.property] using he⟩

/-- One finite position set suffices for arbitrary finite palettes of records. -/
theorem exists_position_bound [Finite C] (r m : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∀ χ : {p : Finset (Fin n) // p.card = r} → C,
        ∃ t : Finset (Fin n), t.card = m ∧ ∃ c : C,
          ∀ p : {p : Finset (Fin n) // p.card = r}, p.val ⊆ t → χ p = c := by
  obtain ⟨N, hN⟩ := exists_finite_bound (C := C) r m
  refine ⟨N, ?_⟩
  intro n hn χ
  obtain ⟨t, _, hm, c, hc⟩ := hN.restricted (Finset.univ : Finset (Fin n))
    (by simpa using hn) χ
  exact ⟨t, hm, c, hc⟩

end NspFormalization.FiniteRamsey
