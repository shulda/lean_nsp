import NspFormalization.MinimalFailedTest

namespace NspFormalization.RowSearch

universe u v w

variable {D : Type u} {C : Type v} {W : Type w} [DecidableEq C]

/-- A failed finite product has two separately feasible comparisons in distinct
    factors, over one common list of retained comparisons. -/
theorem failed_product_corner (factor : C → D) (base : W → Prop) (holds : W → C → Prop)
    (ds : List C) (hbase : ∃ w, base w)
    (hfactor : ∀ c ∈ ds, ∃ w, base w ∧ ∀ d ∈ ds, factor d = factor c → holds w d)
    (hfail : ¬ ∃ w, base w ∧ ∀ c ∈ ds, holds w c) :
    ∃ pre : List C, ∃ c ∈ ds, ∃ d ∈ ds, pre ⊆ ds ∧ factor c ≠ factor d ∧
      (∃ w, base w ∧ (∀ t ∈ pre, holds w t) ∧ holds w c) ∧
      (∃ w, base w ∧ (∀ t ∈ pre, holds w t) ∧ holds w d) ∧
      ¬ ∃ w, base w ∧ (∀ t ∈ pre, holds w t) ∧ holds w c ∧ holds w d := by
  classical
  let sat (xs : List C) := ∃ w, base w ∧ ∀ c ∈ xs, holds w c
  let oracle (xs : List C) : Bool := decide (sat xs)
  have mono {xs ys} (hsub : xs ⊆ ys) (hy : oracle ys = true) : oracle xs = true := by
    obtain ⟨w,hw,hws⟩ : sat ys := of_decide_eq_true hy
    exact decide_eq_true (show sat xs from ⟨w,hw,fun c hc => hws c (hsub hc)⟩)
  let bad := minimalFailed oracle ds
  obtain ⟨hsub,hbad,hdel⟩ := minimalFailed_spec oracle (fun h => mono h) ds (decide_eq_false hfail)
  have fail : ¬ sat bad := of_decide_eq_false hbad
  have rem (c : C) (hc : c ∈ bad) : sat (drop c bad) := of_decide_eq_true (hdel c hc)
  have hnonempty : ∃ c, c ∈ bad := by
    by_contra h
    obtain ⟨w,hw⟩ := hbase
    exact fail ⟨w,hw,fun c hc => (h ⟨c,hc⟩).elim⟩
  obtain ⟨c,hc⟩ := hnonempty
  have other : ∃ d ∈ bad, factor c ≠ factor d := by
    by_contra h
    obtain ⟨w,hw,hws⟩ := hfactor c (hsub hc)
    exact fail ⟨w,hw,fun d hd => hws d (hsub hd) (by
      by_contra hn
      exact h ⟨d,hd,Ne.symm hn⟩)⟩
  obtain ⟨d,hd,hne⟩ := other
  have hcne : c ≠ d := fun he => hne (congrArg factor he)
  let pre := drop c (drop d bad)
  obtain ⟨w,hw,hwc⟩ := rem d hd
  obtain ⟨z,hz,hzd⟩ := rem c hc
  refine ⟨pre,c,hsub hc,d,hsub hd,fun t ht => hsub (drop_subset _ _ (drop_subset _ _ ht)),hne,?_,?_,?_⟩
  · exact ⟨w,hw,fun t ht => hwc t (drop_subset _ _ ht),hwc c ((mem_drop _ _ _).mpr ⟨hc,hcne⟩)⟩
  · exact ⟨z,hz,fun t ht => hzd t
      ((mem_drop _ _ _).mpr ⟨drop_subset _ _ (drop_subset _ _ ht),((mem_drop _ _ _).mp ht).2⟩),
      hzd d ((mem_drop _ _ _).mpr ⟨hd,hcne.symm⟩)⟩
  · rintro ⟨u,hu,hus,huc,hud⟩
    apply fail ⟨u,hu,?_⟩
    intro t ht
    rcases eq_or_ne t c with rfl | htc
    · exact huc
    rcases eq_or_ne t d with rfl | htd
    · exact hud
    exact hus t ((mem_drop _ _ _).mpr ⟨(mem_drop _ _ _).mpr ⟨ht,htd⟩,htc⟩)

end NspFormalization.RowSearch
