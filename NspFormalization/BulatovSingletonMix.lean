import NspFormalization.BulatovStrandCut

namespace NspFormalization.BulatovComponents

open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3)

universe i u
variable {I : Type i} {D : I → Type u}

/-- In a projected terminal box, an escape at just one coordinate lets us
    prescribe that coordinate and retain all the other projected entries. -/
theorem replace_singleton_on [Finite I] [∀ i, Finite (D i)]
    {w : ∀ i, D i → D i → D i → D i} (hc : ∀ i, Term.Conservative (w i))
    (hw : ∀ i, WNU3 (w i)) {R : Set (∀ i, D i)}
    (hR : Closed (fun a b c i => w i (a i) (b i) (c i)) R)
    (hproj : ∀ i (a : D i), ∃ x ∈ R, x i = a) {C : ∀ i, Set (D i)}
    (hC : ∀ i, IsTerminalComponent (w i) (C i))
    (s : Set I) (i : I) (hi : i ∈ s)
    (x : ∀ j, D j) (hx : x ∈ R) (hxC : ∀ j ∈ s, x j ∈ C j)
    (y : ∀ j, D j) (hy : y ∈ R) (hyC : ∀ j ∈ s, j ≠ i → y j ∈ C j)
    (hyi : y i ∉ C i) (d : D i) (hd : d ∈ C i) :
    ∃ z ∈ R, z i = d ∧ ∀ j ∈ s, j ≠ i → z j = x j := by
  let X (j : s) := x j.val
  let Y (j : s) := y j.val
  have hX : X ∈ projectRows s R := ⟨x,hx,rfl⟩
  have hY : Y ∈ projectRows s R := ⟨y,hy,rfl⟩
  have hS := projectRows_closed hR s
  have hpr := projectRows_subdirect s hproj
  have hL (j : s) := laws_of_wnu (hc j.val) (hw j.val)
  obtain ⟨b,hb,hbC,hbi⟩ := restrict_product_subdirect hL hS hpr (fun j : s => hC j.val)
    ⟨X,hX,fun j => hxC j.val j.property⟩ ⟨i,hi⟩ d hd
  have hmix : mixEscape (fun j : s => C j.val) Y X b ∈ projectRows s R :=
    mix_escape_mem (fun j : s => hc j.val) (fun j : s => hw j.val) hS hpr (fun j : s => hC j.val)
      hY hX hb (fun j => hxC j.val j.property) hbC
  obtain ⟨z,hz,hz'⟩ := hmix
  refine ⟨z,hz,?_,?_⟩
  · have h := congrFun hz' ⟨i,hi⟩
    exact h.trans ((mixEscape_of_notMem (e := Y) (j := ⟨i,hi⟩) hyi).trans hbi)
  · intro j hj hji
    have h := congrFun hz' ⟨j,hj⟩
    exact h.trans (mixEscape_of_mem (e := Y) (j := ⟨j,hj⟩) (hyC j hj hji))

end NspFormalization.BulatovComponents
