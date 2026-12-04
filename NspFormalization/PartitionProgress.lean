import NspFormalization.ParentRelaxation

namespace NspFormalization.ParentSearch

/-- Count the last occurrences of equivalence classes in a covering list.
    Repetitions in the list are harmless. -/
def classCount {D : Type*} (p : D → D → Bool) : List D → Nat
  | [] => 0
  | x::xs => (if xs.any (p x) then 0 else 1) + classCount p xs

theorem classCount_bound {D : Type*} (p : D → D → Bool) (xs : List D) : classCount p xs ≤ xs.length := by
  induction xs with
  | nil => simp [classCount]
  | cons x xs ih =>
    by_cases h : xs.any (p x) = true <;> simp [classCount,h] <;> omega

theorem classCount_mono {D : Type*} (p q : D → D → Bool) (xs : List D)
    (h : ∀ x y, p x y = true → q x y = true) : classCount q xs ≤ classCount p xs := by
  induction xs with
  | nil => simp [classCount]
  | cons x xs ih =>
    by_cases hp : xs.any (p x) = true
    · obtain ⟨y,hy,hy'⟩ := List.any_eq_true.mp hp
      have hq : xs.any (q x) = true := List.any_eq_true.mpr ⟨y,hy,h x y hy'⟩
      simpa [classCount,hp,hq] using ih
    · by_cases hq : xs.any (q x) = true <;> simp [classCount,hp,hq] <;> omega

theorem classCount_strict {D : Type*} (p q : D → D → Bool) (xs : List D)
    (hp : Equivalence (fun x y => p x y = true)) (hq : Equivalence (fun x y => q x y = true))
    (h : ∀ x y, p x y = true → q x y = true)
    (strict : ∃ x ∈ xs, ∃ y ∈ xs, p x y = false ∧ q x y = true) : classCount q xs < classCount p xs := by
  induction xs with
  | nil => simp at strict
  | cons a xs ih =>
    have hmono := classCount_mono p q xs h
    by_cases hpa : xs.any (p a) = true
    · obtain ⟨b,hb,hab⟩ := List.any_eq_true.mp hpa
      have hqa := List.any_eq_true.mpr ⟨b,hb,h a b hab⟩
      have replace (x : D) (hx : x ∈ a::xs) : ∃ z ∈ xs, p x z = true := by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b,hb,hab⟩
        · exact ⟨x,hx,hp.refl x⟩
      obtain ⟨x,hx,y,hy,hxy,hqxy⟩ := strict
      obtain ⟨z,hz,hxz⟩ := replace x hx
      obtain ⟨t,ht,hyt⟩ := replace y hy
      have hzt : p z t = false := by
        by_cases hzt : p z t = true
        · have hf := hp.trans hxz (hp.trans hzt (hp.symm hyt))
          simp [hxy] at hf
        · exact Bool.eq_false_iff.mpr hzt
      have hqzt := hq.trans (hq.symm (h x z hxz)) (hq.trans hqxy (h y t hyt))
      simpa [classCount,hpa,hqa] using ih ⟨z,hz,t,ht,hzt,hqzt⟩
    · by_cases hqa : xs.any (q a) = true
      · simp [classCount,hpa,hqa]; omega
      · obtain ⟨x,hx,y,hy,hxy,hqxy⟩ := strict
        have hx' : x ∈ xs := by
          rcases List.mem_cons.mp hx with rfl | hx
          · rcases List.mem_cons.mp hy with rfl | hy
            · have := hp.refl y; simp [hxy] at this
            · exact (hqa (List.any_eq_true.mpr ⟨y,hy,hqxy⟩)).elim
          · exact hx
        have hy' : y ∈ xs := by
          rcases List.mem_cons.mp hy with rfl | hy
          · exact (hqa (List.any_eq_true.mpr ⟨x,hx',hq.symm hqxy⟩)).elim
          · exact hy
        have ht := ih ⟨x,hx',y,hy',hxy,hqxy⟩
        simpa [classCount,hpa,hqa] using ht

end NspFormalization.ParentSearch
