import NspFormalization.BulatovComponents

namespace NspFormalization.BulatovComponents

open DirectedWalks

universe i u
variable {I : Type i} {A : I → Type u}

/-- Restriction to one terminal component per coordinate preserves all
    coordinate projections as soon as the restriction contains a tuple. -/
theorem restrict_product_subdirect {w : ∀ i, A i → A i → A i → A i}
    (hw : ∀ i, Laws (w i)) {R : Set (∀ i, A i)}
    (hR : Closed (fun a b c i => w i (a i) (b i) (c i)) R)
    (hprojection : ∀ i (a : A i), ∃ x ∈ R, x i = a) {C : ∀ i, Set (A i)}
    (hC : ∀ i, IsTerminalComponent (w i) (C i))
    (hmeet : ∃ x ∈ R, ∀ i, x i ∈ C i) :
    ∀ i (a : A i), a ∈ C i → ∃ x ∈ R, (∀ j, x j ∈ C j) ∧ x i = a := by
  obtain ⟨x,hx,hxc⟩ := hmeet
  intro i a ha
  have forward {b b' : A i} (h : Step (w i) b b')
      (hb : ∃ y ∈ R, (∀ j, y j ∈ C j) ∧ y i = b) :
      ∃ y ∈ R, (∀ j, y j ∈ C j) ∧ y i = b' := by
    obtain ⟨y,hy,hyc,hyb⟩ := hb
    obtain ⟨z,hz,hzb⟩ := hprojection i b'
    let update (j : I) := select (w j) (z j) (y j)
    refine ⟨update,hR hz hy hy,fun j => (hC j).forward_closed (hyc j) ((hw j).select_step (y j) (z j)),?_⟩
    change select (w i) (z i) (y i) = b'
    rw [hzb,hyb]
    exact h
  obtain ⟨n,hpath⟩ := (hC i).connected (hxc i) ha
  have along {b b' : A i} {m : Nat} (path : Directed (Step (w i)) b m b')
      (start : ∃ y ∈ R, (∀ j, y j ∈ C j) ∧ y i = b) :
      ∃ y ∈ R, (∀ j, y j ∈ C j) ∧ y i = b' := by
    induction path with
    | nil => exact start
    | cons h _ ih => exact ih (forward h start)
  exact along hpath ⟨x,hx,hxc,rfl⟩

end NspFormalization.BulatovComponents
