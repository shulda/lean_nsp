import NspFormalization.ChildContraction

namespace NspFormalization.RowSearch.Family

universe b w

variable {B : Type b} {W : Type w} (F : Family B W) [DecidableEq B]

/-- A strict query fixes its centre and selected spokes throughout the search. -/
def StrictPass (x : B) (targets : List B) : Prop := (F.row x).Sat [] targets

/-- After a strict query succeeds, one can place any specified untested
    targets before its centre while retaining the same strict query. -/
def StrictPlacement : Prop := ∀ x ∈ F.active, ∀ T U : List B,
  F.StrictPass x T → (∀ y ∈ U, y ∈ (F.row x).targets ∧ y ∉ T) →
  ∃ g, (F.row x).Test [] T g ∧ ∀ y ∈ U, (F.row x).sign g y = .gt

def Stalled (D : List B) : Prop :=
  D ≠ [] ∧ D ⊆ F.active ∧ ∀ x ∈ D, ¬ F.StrictPass x (drop x D)

omit [DecidableEq B] in
theorem strictPass_mono {x : B} {S T : List B} (h : S ⊆ T) :
    F.StrictPass x T → F.StrictPass x S := (F.row x).sat_mono h

omit [DecidableEq B] in
theorem strictPass_nil (x : B) (g : W) (hg : (F.row x).base g) :
    F.StrictPass x [] := ⟨⟨by simp, by simp, by simp⟩, g, hg, by simp, by simp⟩

omit [DecidableEq B] in
theorem sign_lt_of_le_of_not_le (g : W) (x y : B)
    (hxy : F.le g x y) (hyx : ¬ F.le g y x) : (F.row x).sign g y = .lt := by
  have hnotgt := (F.sign_weak x g y).mpr hxy
  have hnottied : (F.row x).sign g y ≠ .eq :=
    fun h => hyx ((F.sign_tie x g y).mp h).2
  cases hsign : (F.row x).sign g y <;> simp_all

/-- The minimum layer of a stalled set in any full witness is stalled. -/
theorem stalled_minima (place : F.StrictPlacement)
    (combine : ∀ x ∈ F.active, (F.row x).Combination)
    {D H : List B} (hD : F.Stalled D) {g : W} (hg : F.full g)
    (hH : ∀ x, x ∈ H ↔ F.Minimum g D x) :
    F.Stalled H := by
  obtain ⟨m,hm⟩ := F.exists_minimum g D hD.1
  have hs : H ⊆ D := fun x hx => ((hH x).mp hx).1
  refine ⟨fun h => by simpa [h] using (hH m).mpr hm, fun x hx => hD.2.1 (hs hx), ?_⟩
  intro x hx hpass
  obtain ⟨hxD,hxMin⟩ := (hH x).mp hx
  have hxA := hD.2.1 hxD
  let U := D.filter (fun y => decide (y ∉ H))
  have hU (y : B) : y ∈ U ↔ y ∈ D ∧ y ∉ H := by simp [U]
  obtain ⟨d,hd,hgt⟩ := place x hxA (drop x H) U hpass (by
    intro y hy
    obtain ⟨hyD,hyH⟩ := (hU y).mp hy
    have hne : y ≠ x := fun h => hyH (h ▸ hx)
    exact ⟨(F.targets_iff x hxA y).mpr ⟨hD.2.1 hyD,hne⟩,
      fun h => hyH ((mem_drop x y H).mp h).1⟩)
  obtain ⟨z,hz,hcomb⟩ := combine x hxA g d (F.full_base g hg x hxA) hd.1
  have htar : drop x D ⊆ (F.row x).targets := by
    intro y hy
    obtain ⟨hyD,hne⟩ := (mem_drop x y D).mp hy
    exact (F.targets_iff x hxA y).mpr ⟨hD.2.1 hyD,hne⟩
  apply hD.2.2 x hxD
  refine ⟨⟨by simp,htar,by simp⟩,z,hz,by simp,?_⟩
  intro y hy
  obtain ⟨hyD,hne⟩ := (mem_drop x y D).mp hy
  have hlist := F.full_list g hg x hxA y (htar hy)
  obtain ⟨hsg,hl⟩ := hcomb y (htar hy)
  by_cases hyH : y ∈ H
  · have htie := (F.sign_tie x g y).mpr ⟨hxMin y hyD,((hH y).mp hyH).2 x hxD⟩
    have ht := hd.2.2 y ((mem_drop x y H).mpr ⟨hyH,hne⟩)
    exact ⟨hl (Or.inl ⟨hlist,ht.1⟩), by simpa [htie,ht.2] using hsg⟩
  · have hgt' := hgt y ((hU y).mpr ⟨hyD,hyH⟩)
    have hlt : (F.row x).sign g y = .lt := F.sign_lt_of_le_of_not_le g x y (hxMin y hyD) (by
      intro hyx
      exact hyH ((hH y).mpr ⟨hyD,fun t ht => F.le_trans g y x t hyx (hxMin t ht)⟩))
    exact ⟨hl (Or.inr ⟨hlt,hgt',hlist⟩), by simpa [hlt] using hsg⟩

theorem pivot_minimum (place : F.StrictPlacement)
    (combine : ∀ x ∈ F.active, (F.row x).Combination)
    {D : List B} (hD : F.Stalled D) (x : B)
    (hno : ∀ E : List B, E ⊆ drop x D → ¬ F.Stalled E)
    {g : W} (hg : F.full g) : F.Minimum g D x := by
  classical
  by_contra hn
  let H := D.filter (fun y => decide (∀ z ∈ D, F.le g y z))
  have hh (y : B) : y ∈ H ↔ F.Minimum g D y := by simp [H,Minimum]
  apply hno H _ (F.stalled_minima place combine hD hg hh)
  intro y hy
  exact (mem_drop x y D).mpr ⟨((hh y).mp hy).1,fun h => hn (h ▸ (hh y).mp hy)⟩

/-- A failed extension of a successful pivot row forces a tie. The
    minimality of the pivot in every full witness is supplied separately. -/
theorem failed_extension_ties (place : F.StrictPlacement)
    (combine : ∀ x ∈ F.active, (F.row x).Combination)
    {D S : List B} {x y : B} (hD : D ⊆ F.active) (hx : x ∈ D)
    (hS : S ⊆ drop x D) (hy : y ∈ drop x D)
    (hpass : F.StrictPass x S) (hfail : ¬ F.StrictPass x (y::S))
    {g : W} (hg : F.full g) (hmin : F.Minimum g D x) :
    (F.row x).sign g y = .eq := by
  have hxA := hD hx
  have htarg : drop x D ⊆ (F.row x).targets := by
    intro u hu
    obtain ⟨huD,hne⟩ := (mem_drop x u D).mp hu
    exact (F.targets_iff x hxA u).mpr ⟨hD huD,hne⟩
  have hyS : y ∉ S := fun h => hfail (F.strictPass_mono
    (fun z hz => (List.mem_cons.mp hz).elim (fun h' => h' ▸ h) id) hpass)
  obtain ⟨d,hd,hgt⟩ := place x hxA S [y] hpass (by simpa using And.intro (htarg hy) hyS)
  by_contra hne
  have hxy := hmin.2 y (drop_subset _ _ hy)
  have hyx : ¬ F.le g y x := fun hh => hne ((F.sign_tie x g y).mpr ⟨hxy,hh⟩)
  have hlt := F.sign_lt_of_le_of_not_le g x y hxy hyx
  obtain ⟨z,hz,hcomb⟩ := combine x hxA g d (F.full_base g hg x hxA) hd.1
  have hall : y::S ⊆ (F.row x).targets := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact htarg hy
    · exact htarg (hS ht)
  apply hfail
  refine ⟨⟨by simp,hall,by simp⟩,z,hz,by simp,?_⟩
  intro t ht
  obtain ⟨hsg,hl⟩ := hcomb t (hall ht)
  have hlist := F.full_list g hg x hxA t (hall ht)
  rcases List.mem_cons.mp ht with rfl | ht
  · exact ⟨hl (Or.inr ⟨hlt,hgt _ List.mem_cons_self,hlist⟩),by simpa [hlt] using hsg⟩
  · have hd' := hd.2.2 t ht
    have hweak := (F.sign_weak x g t).mpr (hmin.2 t (drop_subset _ _ (hS ht)))
    refine ⟨hl (Or.inl ⟨hlist,hd'.1⟩),?_⟩
    rw [hsg]
    cases hh : (F.row x).sign g t <;> simp_all

end NspFormalization.RowSearch.Family
