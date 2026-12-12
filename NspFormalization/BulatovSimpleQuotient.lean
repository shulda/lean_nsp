import NspFormalization.BulatovSimpleComponents

namespace NspFormalization.BulatovComponents

open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3)
open DirectedWalks

universe u
variable {A : Type u}

private def ProperCongruence (w : A → A → A → A) (E : Set (A × A)) : Prop :=
  Equivalence (fun a b => (a, b) ∈ E) ∧
  (∀ ⦃a a' b b' c c'⦄, (a, a') ∈ E → (b, b') ∈ E → (c, c') ∈ E →
    (w a b c, w a' b' c') ∈ E) ∧
  (∃ a b, a ≠ b ∧ (a, b) ∈ E) ∧ ∃ a b, (a, b) ∉ E

private theorem nonsimple_has_congruence {w : A → A → A → A} (hns : ¬OperationSimple w) :
    ∃ E, ProperCongruence w E := by
  classical
  by_contra hnone
  apply hns
  intro E hE hW
  by_cases he : ∀ ⦃a b⦄, E a b → a = b
  · exact Or.inl he
  · by_cases hf : ∀ a b, E a b
    · exact Or.inr hf
    · push Not at he hf
      obtain ⟨a, b, hab, hne⟩ := he
      exact (hnone ⟨{x | E x.1 x.2}, hE, hW, ⟨a, b, hne, hab⟩, hf⟩).elim

/-- A non-simple finite conservative WNU algebra maps onto a smaller, nontrivial
    simple conservative WNU algebra. -/
theorem exists_simple_quotient [Finite A] {w : A → A → A → A}
    (hcon : Term.Conservative w) (hwnu : WNU3 w) (hns : ¬OperationSimple w) :
    ∃ (B : Type u) (g : B → B → B → B) (p : A → B),
      Finite B ∧ Nat.card B < Nat.card A ∧ Function.Surjective p ∧
      (∃ a b : B, a ≠ b) ∧ (∀ a b c, p (w a b c) = g (p a) (p b) (p c)) ∧
      Term.Conservative g ∧ WNU3 g ∧ OperationSimple g := by
  classical
  obtain ⟨seed, hseed⟩ := nonsimple_has_congruence hns
  let C := {E : Set (A × A) // ProperCongruence w E}
  let : Nonempty C := ⟨⟨seed, hseed⟩⟩
  obtain ⟨E, hmax⟩ := Finite.exists_max (fun E : C => E.val.ncard)
  rcases E.property with ⟨hEq, hW, hsome, hsep⟩
  let K : Setoid A := ⟨fun a b => (a, b) ∈ E.val, hEq⟩
  let B := Quotient K
  let p : A → B := Quotient.mk K
  have hp : Function.Surjective p := Quotient.mk_surjective
  have hmatch (a b : A) : p a = p b ↔ (a, b) ∈ E.val := by
    change Quotient.mk K a = Quotient.mk K b ↔ K.r a b
    exact ⟨Quotient.exact, Quotient.sound⟩
  let g (a b c : B) : B := p (w a.out b.out c.out)
  have hom (a b c : A) : p (w a b c) = g (p a) (p b) (p c) := by
    apply (hmatch _ _).mpr
    exact hW ((hmatch _ _).mp (Quotient.out_eq (p a)).symm)
      ((hmatch _ _).mp (Quotient.out_eq (p b)).symm)
      ((hmatch _ _).mp (Quotient.out_eq (p c)).symm)
  let : Finite B := Finite.of_surjective p hp
  have hlt : Nat.card B < Nat.card A := by
    let : Fintype A := Fintype.ofFinite A
    let : Fintype B := Fintype.ofFinite B
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    apply Fintype.card_lt_of_surjective_not_injective p hp
    intro hi
    obtain ⟨a, b, hne, hab⟩ := hsome
    exact hne (hi ((hmatch a b).mpr hab))
  have hbig : ∃ a b : B, a ≠ b := by
    obtain ⟨a, b, hab⟩ := hsep
    exact ⟨p a, p b, fun h => hab ((hmatch a b).mp h)⟩
  refine ⟨B, g, p, inferInstance, hlt, hp, hbig, hom, ?_, ?_, ?_⟩
  · intro a b c
    obtain ⟨x, rfl⟩ := hp a
    obtain ⟨y, rfl⟩ := hp b
    obtain ⟨z, rfl⟩ := hp c
    rw [← hom]
    rcases hcon x y z with h | h | h
    · exact Or.inl (congrArg p h)
    · exact Or.inr (Or.inl (congrArg p h))
    · exact Or.inr (Or.inr (congrArg p h))
  · intro a b
    obtain ⟨x, rfl⟩ := hp a
    obtain ⟨y, rfl⟩ := hp b
    rcases hwnu x y with ⟨h₁, h₂, h₃⟩
    simp only [← hom]
    exact ⟨congrArg p h₁, congrArg p h₂, congrArg p h₃⟩
  · intro F hF hG
    by_cases he : ∀ ⦃a b⦄, F a b → a = b
    · exact Or.inl he
    · by_cases hf : ∀ a b, F a b
      · exact Or.inr hf
      · push Not at he hf
        obtain ⟨d, e, hde, hdiff⟩ := he
        obtain ⟨a, ha⟩ := hp d
        obtain ⟨b, hb⟩ := hp e
        obtain ⟨d', e', hfail⟩ := hf
        obtain ⟨a', ha'⟩ := hp d'
        obtain ⟨b', hb'⟩ := hp e'
        let T : Set (A × A) := {x | F (p x.1) (p x.2)}
        have hsub : E.val ⊆ T := by
          intro x hx
          change F (p x.1) (p x.2)
          rw [(hmatch x.1 x.2).mpr hx]
          exact hF.refl _
        have hab : (a, b) ∈ T := by simpa [T, ha, hb] using hde
        have hnot : (a, b) ∉ E.val := fun h => hdiff (ha ▸ hb ▸ (hmatch a b).mpr h)
        have hT : ProperCongruence w T := by
          refine ⟨⟨fun a => hF.refl _, fun h => hF.symm h, fun h h' => hF.trans h h'⟩, ?_, ?_, ?_⟩
          · intro a a' b b' c c' hx hy hz
            change F (p (w a b c)) (p (w a' b' c'))
            rw [hom, hom]
            exact hG hx hy hz
          · exact ⟨a, b, fun h => hnot (h ▸ hEq.refl a), hab⟩
          · exact ⟨a', b', by simpa [T, ha', hb'] using hfail⟩
        have hproper : E.val ⊂ T := Set.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun h => hnot (h.symm ▸ hab)⟩
        exact (not_lt_of_ge (hmax ⟨T, hT⟩) (Set.ncard_lt_ncard hproper)).elim

end NspFormalization.BulatovComponents
