import NspFormalization.OrderPlacement

namespace NspFormalization.OrderPlacement

universe b a w
variable {B : Type b} {α : Type a} {W : Type w} [LinearOrder α]

namespace DisplayTest
variable (J : DisplayTest B α W)

/-- The two copies have private witnesses. Only the displayed comparisons
    are imposed between them and the three reference terminals. -/
def Guard (x y z : B) (u v₁ v₂ : α) : Prop :=
  ∃ w₁ w₂, J.valid w₁ ∧ J.valid w₂ ∧
    u < J.pos w₁ z ∧ u < J.pos w₂ z ∧ J.pos w₁ y < v₁ ∧ J.pos w₂ y < v₂ ∧
    ∀ t, t ≠ x → J.pos w₁ x < J.pos w₂ t ∧ J.pos w₂ x < J.pos w₁ t

theorem guard_swap (x y z : B) (u v₁ v₂ : α) : J.Guard x y z u v₁ v₂ ↔ J.Guard x y z u v₂ v₁ := by
  constructor <;> rintro ⟨a,b,ha,hb,haz,hbz,hay,hby,hcross⟩ <;>
    exact ⟨b,a,hb,ha,hbz,haz,hby,hay,fun t ht => ⟨(hcross t ht).2,(hcross t ht).1⟩⟩

/-- The earlier copy of the centre must be first in its own display.
    Since the two isolated demands are incompatible, its y,z are reversed. -/
theorem guard_sound {x y z : B} (hyz : y ≠ z)
    (hbad : ∀ w, J.valid w → J.First w x → ¬ J.pos w y < J.pos w z)
    {u v₁ v₂ : α} (h : J.Guard x y z u v₁ v₂) : u < v₁ ∨ u < v₂ := by
  obtain ⟨a,b,ha,hb,haz,hbz,hay,hby,hcross⟩ := h
  have flip (w : W) (hw : J.valid w) (hf : J.First w x) : J.pos w z < J.pos w y := by
    rcases lt_or_eq_of_le (le_of_not_gt (hbad w hw hf)) with h | he
    · exact h
    · exact (hyz (J.distinct w hw he.symm)).elim
  rcases le_total (J.pos a x) (J.pos b x) with h | h
  · have hf : J.First a x := fun t ht => lt_of_le_of_lt h (hcross t ht).2
    exact Or.inl (lt_trans haz (lt_trans (flip a ha hf) hay))
  · have hf : J.First b x := fun t ht => lt_of_le_of_lt h (hcross t ht).1
    exact Or.inr (lt_trans hbz (lt_trans (flip b hb hf) hby))

/-- Place the separately attainable y<z copy below the first copy, except
    that the first copy's centre lies below both. Works with mixed dense
    images: only open intervals, not exact values, are prescribed. -/
theorem guard_complete_left [Finite B] [DenselyOrdered α] [NoMinOrder α]
    {x y z : B} (hy : y ≠ x) (hz : z ≠ x)
    (hfirst : ∃ w, J.valid w ∧ J.First w x)
    (hcomp : ∃ w, J.valid w ∧ J.pos w y < J.pos w z)
    {u v₁ v₂ : α} (hu : u < v₁) : J.Guard x y z u v₁ v₂ := by
  classical
  obtain ⟨a,ha,hax⟩ := hfirst
  obtain ⟨b,hb,hbyz⟩ := hcomp
  obtain ⟨c,huc,hcv⟩ := exists_between hu
  obtain ⟨l,hl⟩ := exists_lt (min u v₂)
  obtain ⟨k,hk⟩ := exists_lt l
  let loB (t : B) := if J.pos b t < J.pos b z then l else u
  let hiB (t : B) := if J.pos b t < J.pos b z then min u v₂ else c
  have hB : ∀ t, loB t < hiB t := by
    intro t; by_cases h : J.pos b t < J.pos b z <;> simp [loB,hiB,h,hl,huc]
  have monoB : ∀ i j, J.pos b i < J.pos b j → hiB i ≤ hiB j := by
    intro i j hij
    by_cases hj : J.pos b j < J.pos b z
    · simp [hiB,hj,lt_trans hij hj]
    · by_cases hi : J.pos b i < J.pos b z
      · simpa [hiB,hi,hj] using le_trans (min_le_left u v₂) (le_of_lt huc)
      · simp [hiB,hi,hj]
  obtain ⟨b',hb',hbpos⟩ := J.macro_place b hb loB hiB hB monoB
  have bAbove (t : B) : l < J.pos b' t := by
    by_cases h : J.pos b t < J.pos b z
    · simpa [loB,h] using (hbpos t).1
    · exact lt_trans (lt_of_lt_of_le hl (min_le_left _ _)) (by simpa [loB,h] using (hbpos t).1)
  have bBelow (t : B) : J.pos b' t < c := by
    by_cases h : J.pos b t < J.pos b z
    · exact lt_trans (by simpa [hiB,h] using (hbpos t).2) (lt_of_le_of_lt (min_le_left _ _) huc)
    · simpa [hiB,h] using (hbpos t).2
  have bZ : u < J.pos b' z := by simpa [loB] using (hbpos z).1
  have bY : J.pos b' y < v₂ := lt_of_lt_of_le (by simpa [hiB,hbyz] using (hbpos y).2) (min_le_right _ _)
  let loA (t : B) := if t = x then k else c
  let hiA (t : B) := if t = x then l else v₁
  have hA : ∀ t, loA t < hiA t := by
    intro t; by_cases h : t = x <;> simp [loA,hiA,h,hk,hcv]
  have monoA : ∀ i j, J.pos a i < J.pos a j → hiA i ≤ hiA j := by
    intro i j hij
    by_cases hj : j = x
    · subst j
      have hi : i ≠ x := fun he => (lt_irrefl _) (he ▸ hij)
      exact (lt_asymm hij (hax i hi)).elim
    · by_cases hi : i = x
      · simpa [hiA,hi,hj] using le_of_lt (lt_trans (lt_of_lt_of_le hl (min_le_left _ _)) hu)
      · simp [hiA,hi,hj]
  obtain ⟨a',ha',hapos⟩ := J.macro_place a ha loA hiA hA monoA
  have ax : J.pos a' x < l := by simpa [hiA] using (hapos x).2
  have aRest (t : B) (ht : t ≠ x) : c < J.pos a' t := by simpa [loA,ht] using (hapos t).1
  have az : u < J.pos a' z := lt_trans huc (aRest z hz)
  have ay : J.pos a' y < v₁ := by simpa [hiA,hy] using (hapos y).2
  exact ⟨a',b',ha',hb',az,bZ,ay,bY,fun t ht => ⟨lt_trans ax (bAbove t),lt_trans (bBelow x) (aRest t ht)⟩⟩

/-- The exact two-copy relation from a failed first-element rule. -/
theorem guard_iff [Finite B] [DenselyOrdered α] [NoMinOrder α]
    {x y z : B} (hy : y ≠ x) (hz : z ≠ x) (hyz : y ≠ z)
    (hfirst : ∃ w, J.valid w ∧ J.First w x)
    (hcomp : ∃ w, J.valid w ∧ J.pos w y < J.pos w z)
    (hbad : ∀ w, J.valid w → J.First w x → ¬ J.pos w y < J.pos w z)
    (u v₁ v₂ : α) : J.Guard x y z u v₁ v₂ ↔ u < v₁ ∨ u < v₂ := by
  constructor
  · exact J.guard_sound hyz hbad
  · rintro (h | h)
    · exact J.guard_complete_left hy hz hfirst hcomp h
    · exact (J.guard_swap x y z u v₁ v₂).mpr (J.guard_complete_left hy hz hfirst hcomp h)

/-- A failure of prepending supplies the two-copy max gadget after adding
    a finite set of ordinary order constraints to the original test. -/
theorem failed_prepend_guard [Finite B] [DenselyOrdered α] [NoMinOrder α]
    (x : B) (cs : List (B × B))
    (hcs : ∀ c ∈ cs, c.1 ≠ x ∧ c.2 ≠ x)
    (hfirst : ∃ w, J.valid w ∧ J.First w x)
    (horder : ∃ w, (J.restrict cs).valid w)
    (hfail : ¬ ∃ w, (J.restrict cs).valid w ∧ J.First w x) :
    ∃ pre : List (B × B), ∃ c ∈ cs, ∀ u v₁ v₂ : α,
      (J.restrict pre).Guard x c.1 c.2 u v₁ v₂ ↔ u < v₁ ∨ u < v₂ := by
  obtain ⟨pre,c,hc,hf,ho,hb⟩ := J.isolate_failure x cs hfirst horder hfail
  have hne : c.1 ≠ c.2 := by
    obtain ⟨w,_,hw⟩ := ho
    intro h
    change J.pos w c.1 < J.pos w c.2 at hw
    rw [h] at hw
    exact (lt_irrefl _) hw
  exact ⟨pre,c,hc,fun u v₁ v₂ => (J.restrict pre).guard_iff (hcs c hc).1 (hcs c hc).2 hne hf ho hb u v₁ v₂⟩

/-- Reverse the order without changing any real witness or position. -/
def reverse : DisplayTest B αᵒᵈ W where
  valid := J.valid
  pos := J.pos
  distinct := J.distinct
  place w hw lo hi hn hs := by
    obtain ⟨w',hw',h⟩ := J.place w hw hi lo hn (fun i j hij => hs j i hij)
    exact ⟨w',hw',fun i => ⟨(h i).2,(h i).1⟩⟩

end DisplayTest
end NspFormalization.OrderPlacement
