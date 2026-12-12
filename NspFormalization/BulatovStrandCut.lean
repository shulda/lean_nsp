import NspFormalization.BulatovFiniteComponents
import NspFormalization.BulatovStrandSplit
import NspFormalization.BulatovTerminalExtension

namespace NspFormalization.BulatovComponents

open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3)

universe i u
variable {I : Type i} {D : I → Type u}

/-- Use the second row exactly at the coordinates where an escape row is
    outside the chosen components. -/
noncomputable def mixEscape (C : ∀ i, Set (D i)) (e a b : ∀ i, D i) (j : I) : D j :=
  @ite (D j) (e j ∈ C j) (Classical.propDecidable _) (a j) (b j)

@[simp] theorem mixEscape_of_mem {C : ∀ i, Set (D i)} {e a b : ∀ i, D i} {j : I}
    (h : e j ∈ C j) : mixEscape C e a b j = a j := ite_eq_left h

@[simp] theorem mixEscape_of_notMem {C : ∀ i, Set (D i)} {e a b : ∀ i, D i} {j : I}
    (h : e j ∉ C j) : mixEscape C e a b j = b j := ite_eq_right h

/-- Any escape row supplies a cut across which the chosen terminal box
    of the relation is rectangular. -/
theorem mix_escape_mem [Finite I] [∀ i, Finite (D i)]
    {w : ∀ i, D i → D i → D i → D i} (hc : ∀ i, Term.Conservative (w i))
    (hw : ∀ i, WNU3 (w i)) {R : Set (∀ i, D i)}
    (hR : Closed (fun a b c i => w i (a i) (b i) (c i)) R)
    (hproj : ∀ i (a : D i), ∃ x ∈ R, x i = a) {C : ∀ i, Set (D i)}
    (hC : ∀ i, IsTerminalComponent (w i) (C i))
    {e a b : ∀ i, D i} (he : e ∈ R) (ha : a ∈ R) (hb : b ∈ R)
    (haC : ∀ i, a i ∈ C i) (hbC : ∀ i, b i ∈ C i) : mixEscape C e a b ∈ R := by
  let J : Set I := {i | e i ∈ C i}
  let K : Set I := {i | e i ∉ C i}
  let L := projectRows J R
  let M := projectRows K R
  let wJ (j : J) := w j.val
  let wK (k : K) := w k.val
  have hL := projectRows_closed hR J
  have hM := projectRows_closed hR K
  let f := restrictOp hL
  let g := restrictOp hM
  let left (x : R) : L := ⟨fun j => x.val j.val, x.val, x.property, rfl⟩
  let right (x : R) : M := ⟨fun k => x.val k.val, x.val, x.property, rfl⟩
  let T (u : L) (v : M) := ∃ x : R, left x = u ∧ right x = v
  have hT : Compatible f g T := by
    rintro _ _ _ _ _ _ ⟨x, rfl, rfl⟩ ⟨y, rfl, rfl⟩ ⟨z, rfl, rfl⟩
    exact ⟨restrictOp hR x y z, rfl, rfl⟩
  have hleft (u : L) : ∃ v, T u v := by
    obtain ⟨x, hx, hx'⟩ := u.property
    exact ⟨right ⟨x,hx⟩, ⟨x,hx⟩, Subtype.ext hx', rfl⟩
  have hright (v : M) : ∃ u, T u v := by
    obtain ⟨x, hx, hx'⟩ := v.property
    exact ⟨left ⟨x,hx⟩, ⟨x,hx⟩, rfl, Subtype.ext hx'⟩
  let C₁ : Set L := {u | ∀ j : J, u.val j ∈ C j.val}
  let C₂ : Set M := {v | ∀ k : K, v.val k ∈ C k.val}
  have hC₁ : IsTerminalComponent f C₁ :=
    restrict_product_terminal (fun j : J => hc j.val) (fun j : J => hw j.val)
      hL (projectRows_subdirect J hproj) (fun j : J => hC j.val)
      ⟨(left ⟨a,ha⟩).val, (left ⟨a,ha⟩).property, fun j => haC j.val⟩
  have hC₂ : IsTerminalComponent g C₂ :=
    restrict_product_terminal (fun k : K => hc k.val) (fun k : K => hw k.val)
      hM (projectRows_subdirect K hproj) (fun k : K => hC k.val)
      ⟨(right ⟨a,ha⟩).val, (right ⟨a,ha⟩).property, fun k => haC k.val⟩
  have hmeet : ∃ u ∈ C₁, ∃ v ∈ C₂, T u v :=
    ⟨left ⟨a,ha⟩, fun j => haC j.val, right ⟨a,ha⟩, fun k => haC k.val, ⟨⟨a,ha⟩, rfl,rfl⟩⟩
  have heC : left ⟨e,he⟩ ∈ C₁ := fun j => j.property
  have heT : T (left ⟨e,he⟩) (right ⟨e,he⟩) := ⟨⟨e,he⟩, rfl, rfl⟩
  have hoff (v : M) (hv : v ∈ C₂) : select g (right ⟨e,he⟩) v = v := by
    apply Subtype.ext
    exact select_outside_terminal_box (w := wK) (fun k : K => laws_of_wnu (hc k.val) (hw k.val))
      (fun k : K => hc k.val) (fun k : K => hC k.val) (fun k => k.property) hv
  have hfull := rectangle_of_escape
    ((Laws.pi (ws := wJ) (fun j : J => laws_of_wnu (hc j.val) (hw j.val))).restrict hL)
    ((Laws.pi (ws := wK) (fun k : K => laws_of_wnu (hc k.val) (hw k.val))).restrict hM)
    hT hleft hright hC₁ hC₂ hmeet heC heT hoff
  obtain ⟨x, hxa, hxb⟩ := hfull (left ⟨a,ha⟩) (fun j => haC j.val)
    (right ⟨b,hb⟩) (fun k => hbC k.val)
  have hx : x.val = mixEscape C e a b := by
    classical
    funext j
    by_cases hj : e j ∈ C j
    · rw [mixEscape_of_mem hj]
      exact congrArg (fun u : L => u.val ⟨j,hj⟩) hxa
    · rw [mixEscape_of_notMem hj]
      exact congrArg (fun v : M => v.val ⟨j,hj⟩) hxb
  exact hx ▸ x.property

end NspFormalization.BulatovComponents
