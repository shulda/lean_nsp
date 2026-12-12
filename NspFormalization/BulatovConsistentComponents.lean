import NspFormalization.BulatovSingletonMix

namespace NspFormalization.BulatovComponents

open StandardLeafTable (WNU3)
open FiniteTermTheorem (Term)

universe i u
variable {I : Type i} {A : I → Type u}
variable {w : ∀ j, A j → A j → A j → A j}
variable {R : Set (∀ j, A j)} {C : ∀ j, Set (A j)}

private theorem repeated_mem {B : Type u} {f : B → B → B → B} {D : Set B}
    (hc : Term.Conservative f) (hD : IsTerminalComponent f D) (a : B) {b : B} (hb : b ∈ D) :
    f a b b ∈ D := by
  rcases hc a b b with h | h | h
  · rw [h]
    exact hD.forward_closed hb h
  · rw [h]
    exact hb
  · rw [h]
    exact hb

/-- The nonempty restriction of a projection to terminal components is
    still surjective on each of its chosen components. -/
private theorem align_on (hw : ∀ j, Laws (w j))
    (hR : Closed (fun a b c j => w j (a j) (b j) (c j)) R)
    (hproj : ∀ j (a : A j), ∃ x ∈ R, x j = a)
    (hC : ∀ j, IsTerminalComponent (w j) (C j))
    (s : Finset I) {a : ∀ j, A j} (ha : a ∈ R) (haC : ∀ j ∈ s, a j ∈ C j)
    {i : I} (hi : i ∈ s) (b : A i) (hb : b ∈ C i) :
    ∃ x ∈ R, (∀ j ∈ s, x j ∈ C j) ∧ x i = b := by
  let J : Set I := ↑s
  obtain ⟨z,hz,hzC,hzb⟩ := restrict_product_subdirect (I := J)
    (fun j => hw j.val) (projectRows_closed hR J) (projectRows_subdirect J hproj)
    (fun j => hC j.val) ⟨fun j => a j.val,⟨a,ha,rfl⟩,fun j => haC j.val j.property⟩
    ⟨i,hi⟩ b hb
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨x,hx,fun j hj => hzC ⟨j,hj⟩,hzb⟩

/-- Pair-supported terminal choices meet all prescribed coordinates, using
    singleton mixing in projected relations. This is the induction of
    Bulatov 4.4. The three exceptional coordinates use only the identities
    of the original WNU and the closure of the chosen components. -/
theorem pair_supported_meets [Finite I] [∀ j, Finite (A j)]
    (hc : ∀ j, Term.Conservative (w j)) (hw : ∀ j, WNU3 (w j))
    (hR : Closed (fun a b c j => w j (a j) (b j) (c j)) R)
    (hproj : ∀ j (a : A j), ∃ x ∈ R, x j = a)
    (hC : ∀ j, IsTerminalComponent (w j) (C j)) (hne : R.Nonempty)
    (s : Finset I) (hpair : ∀ i ∈ s, ∀ j ∈ s, ∃ x ∈ R, x i ∈ C i ∧ x j ∈ C j) :
    ∃ x ∈ R, ∀ j ∈ s, x j ∈ C j := by
  classical
  have laws (j : I) := laws_of_wnu (hc j) (hw j)
  revert hpair
  refine Finset.strongInductionOn s ?_
  intro s ih hpair
  by_cases hcard : 2 < s.card
  · obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp hcard
    have off (l : I) (hl : l ∈ s) : ∃ x ∈ R, ∀ t ∈ s.erase l, x t ∈ C t :=
      ih _ (Finset.erase_ssubset hl) (fun u hu v hv =>
        hpair u (Finset.mem_erase.mp hu).2 v (Finset.mem_erase.mp hv).2)
    obtain ⟨a,ha,haC⟩ := off i hi
    by_cases hai : a i ∈ C i
    · refine ⟨a,ha,fun l hl => ?_⟩
      by_cases h : l = i
      · subst l
        exact hai
      · exact haC l (Finset.mem_erase.mpr ⟨h,hl⟩)
    have haj : a j ∈ C j := haC j (Finset.mem_erase.mpr ⟨hij.symm,hj⟩)
    have hak : a k ∈ C k := haC k (Finset.mem_erase.mpr ⟨hik.symm,hk⟩)
    obtain ⟨b,hb,hbC⟩ := off j hj
    obtain ⟨b,hb,hbC,hbk⟩ := align_on laws hR hproj hC (s.erase j) hb hbC
      (Finset.mem_erase.mpr ⟨hjk.symm,hk⟩) (a k) hak
    obtain ⟨c,hcR,hcC⟩ := off k hk
    obtain ⟨c,hcR,hcC,hcj⟩ := align_on laws hR hproj hC (s.erase k) hcR hcC
      (Finset.mem_erase.mpr ⟨hjk,hj⟩) (a j) haj
    have hci : c i ∈ C i := hcC i (Finset.mem_erase.mpr ⟨hik,hi⟩)
    obtain ⟨z,hz,hzi,hzeq⟩ := replace_singleton_on hc hw hR hproj hC
      (↑(s.erase j) : Set I) i (Finset.mem_erase.mpr ⟨hij,hi⟩)
      b hb hbC a ha (fun l hl hli => haC l (Finset.mem_erase.mpr ⟨hli,(Finset.mem_erase.mp hl).2⟩))
      hai (c i) hci
    have hzk : z k = a k := (hzeq k (Finset.mem_erase.mpr ⟨hjk.symm,hk⟩) hik.symm).trans hbk
    refine ⟨fun l => w l (a l) (z l) (c l),hR ha hz hcR,?_⟩
    intro l hl
    change w l (a l) (z l) (c l) ∈ C l
    by_cases hli : l = i
    · subst l
      rw [hzi]
      exact repeated_mem (hc i) (hC i) (a i) hci
    by_cases hlj : l = j
    · subst l
      rw [hcj,(hw j (a j) (z j)).2.2]
      exact repeated_mem (hc j) (hC j) (z j) haj
    by_cases hlk : l = k
    · subst l
      rw [hzk,(hw k (a k) (c k)).2.1,(hw k (a k) (c k)).2.2]
      exact repeated_mem (hc k) (hC k) (c k) hak
    rcases hc l (a l) (z l) (c l) with he | he | he
    · rw [he]
      exact haC l (Finset.mem_erase.mpr ⟨hli,hl⟩)
    · rw [he,hzeq l (Finset.mem_erase.mpr ⟨hlj,hl⟩) hli]
      exact hbC l (Finset.mem_erase.mpr ⟨hlj,hl⟩)
    · rw [he]
      exact hcC l (Finset.mem_erase.mpr ⟨hlk,hl⟩)
  · have hsmall : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    rcases hsmall with hs | hs | hs
    · obtain ⟨x,hx⟩ := hne
      exact ⟨x,hx,by simp [Finset.card_eq_zero.mp hs]⟩
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
      obtain ⟨x,hx,hi,_⟩ := hpair i (by simp) i (by simp)
      exact ⟨x,hx,by simpa using hi⟩
    · obtain ⟨i,j,_,rfl⟩ := Finset.card_eq_two.mp hs
      obtain ⟨x,hx,hi,hj⟩ := hpair i (by simp) j (by simp)
      refine ⟨x,hx,fun l hl => ?_⟩
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact hi
      · have he := Finset.mem_singleton.mp hl
        exact he.symm ▸ hj

/-- Bulatov 4.5 on an arbitrary subset of prescribed coordinates. First
    meet the chosen components in the projection, then keep those values
    while moving the remaining coordinates into terminal components. -/
theorem pair_supported_extends [Finite I] [∀ j, Finite (A j)]
    (hc : ∀ j, Term.Conservative (w j)) (hw : ∀ j, WNU3 (w j))
    (hR : Closed (fun a b c j => w j (a j) (b j) (c j)) R)
    (hproj : ∀ j (a : A j), ∃ x ∈ R, x j = a) (hne : R.Nonempty)
    (J : Set I) (chosen : ∀ j : J, Set (A j.val))
    (hC : ∀ j : J, IsTerminalComponent (w j.val) (chosen j))
    (hpair : ∀ i j : J, ∃ x ∈ R, x i.val ∈ chosen i ∧ x j.val ∈ chosen j) :
    ∃ x : R, (∀ j : J, x.val j.val ∈ chosen j) ∧
      ∀ j, ∃ D : Set (A j), IsTerminalComponent (w j) D ∧ x.val j ∈ D := by
  classical
  let _ := Fintype.ofFinite J
  have hneJ : (projectRows J R).Nonempty := hne.image _
  have hpairJ (i j : J) : ∃ x ∈ projectRows J R, x i ∈ chosen i ∧ x j ∈ chosen j := by
    obtain ⟨x,hx,hi,hj⟩ := hpair i j
    exact ⟨fun l => x l.val,⟨x,hx,rfl⟩,hi,hj⟩
  obtain ⟨a,ha,haC⟩ := pair_supported_meets (fun j : J => hc j.val) (fun j : J => hw j.val)
    (projectRows_closed hR J) (projectRows_subdirect J hproj) hC hneJ Finset.univ
    (fun i _ j _ => hpairJ i j)
  obtain ⟨x,hx,rfl⟩ := ha
  have hxC (j : J) : x j.val ∈ chosen j := haC j (Finset.mem_univ _)
  obtain ⟨z,hzeq,hz⟩ := extends_terminal_coordinates_of_wnu hc hw hR hproj J hC ⟨x,hx⟩ hxC
  exact ⟨z,fun j => (hzeq j).symm ▸ hxC j,hz⟩

end NspFormalization.BulatovComponents
