import NspFormalization.BulatovSimpleComponents

namespace NspFormalization.BulatovComponents

open DirectedWalks
open TransportReturns (Reach)

universe i u v
variable {A : Type u} {B : Type v}
variable {f : A → A → A → A} {g : B → B → B → B} {R : A → B → Prop}

private theorem link_edge {a : A} {b c : B} (hab : R a b) (hac : R a c) :
    RightLink R b c := ⟨1, Directed.edge ⟨a, hab, hac⟩⟩

/-- An outside tuple which fixes the chosen component under the selector
    forces that component into any link class containing both witnesses. -/
theorem terminal_subset_rightLink_of_selector (hR : Compatible f g R)
    (hright : ∀ b, ∃ a, R a b) {D : Set B} (hD : IsTerminalComponent g D)
    {b e : B} (hb : b ∈ D) (hlink : RightLink R b e)
    (hfix : ∀ d ∈ D, select g e d = d) : ∀ d ∈ D, RightLink R b d := by
  have hrefl := (rightLink_equivalence (R := R)).refl
  have hsymm {x y : B} (h : RightLink R x y) : RightLink R y x :=
    (rightLink_equivalence (R := R)).symm h
  have htrans {x y z : B} (h : RightLink R x y) (h' : RightLink R y z) : RightLink R x z :=
    (rightLink_equivalence (R := R)).trans h h'
  have along {x y : B} {n : Nat} (p : Directed (Step g) x n y) (hx : x ∈ D)
      (hy : RightLink R b y) : RightLink R b x := by
    induction p with
    | nil => exact hy
    | @cons x y _ n he _ ih =>
      have hy' := ih (hD.forward_closed hx he) hy
      have hs := rightLink_preserves hR hright (htrans (hsymm hlink) hy') (hrefl x) (hrefl x)
      change RightLink R (select g e x) (select g y x) at hs
      rw [hfix x hx, he] at hs
      exact htrans hy' (hsymm hs)
  intro d hd
  obtain ⟨n,p⟩ := hD.connected hd hb
  exact along p hd (hrefl b)

private theorem terminal_in_restriction {X : Type*} {w : X → X → X → X}
    {S C : Set X} (hS : Closed w S) (hC : IsTerminalComponent w C) (hsub : C ⊆ S) :
    IsTerminalComponent (restrictOp hS) {x : S | x.val ∈ C} := by
  obtain ⟨a,ha⟩ := hC.nonempty
  refine ⟨⟨⟨a,hsub ha⟩,ha⟩,?_,?_⟩
  · intro a b ha hb
    obtain ⟨n,hw⟩ := hC.connected ha hb
    have along {x y : X} {m : Nat} (p : Directed (Step w) x m y)
        (hx : x ∈ C) (hy : y ∈ C) :
        Directed (Step (restrictOp hS)) ⟨x,hsub hx⟩ m ⟨y,hsub hy⟩ := by
      induction p with
      | nil => exact .nil _
      | cons he _ ih =>
        exact .cons ((step_restrict hS _ _).mpr he) (ih (hC.forward_closed hx he) hy)
    exact ⟨n, along hw ha hb⟩
  · intro a b ha he
    exact hC.forward_closed ha ((step_restrict hS _ _).mp he)

/-- If the right component sits inside a link class, restrict both factors
    to the associated linked block and apply the linked rectangle lemma. -/
theorem rectangle_of_rightLink_class [Finite A] [Finite B] (hf : Laws f) (hg : Laws g)
    (hR : Compatible f g R) (hleft : ∀ a, ∃ b, R a b) (hright : ∀ b, ∃ a, R a b)
    {C : Set A} {D : Set B} (hC : IsTerminalComponent f C) (hD : IsTerminalComponent g D)
    (hmeet : ∃ a ∈ C, ∃ b ∈ D, R a b) {b : B} (hclass : ∀ d ∈ D, RightLink R b d) :
    ∀ a ∈ C, ∀ b ∈ D, R a b := by
  let E := RightLink R
  let Y : Set B := {d | E b d}
  let X : Set A := {a | ∃ d ∈ Y, R a d}
  let T (a : X) (d : Y) := R a.val d.val
  have hy : Closed g Y := by
    intro d e k hd he hk
    change E b (g d e k)
    have hp := rightLink_preserves hR hright hd he hk
    simpa only [hg.idem] using hp
  have hx : Closed f X := by
    rintro a b c ⟨d,hd,had⟩ ⟨e,he,hbe⟩ ⟨k,hk,hck⟩
    exact ⟨_,hy hd he hk,hR had hbe hck⟩
  have hT : Compatible (restrictOp hx) (restrictOp hy) T := by
    intro _ _ _ _ _ _ ha hb hc
    exact hR ha hb hc
  have hTX (a : X) : ∃ d, T a d := by
    obtain ⟨d,hd,had⟩ := a.property
    exact ⟨⟨d,hd⟩,had⟩
  have hTY (d : Y) : ∃ a, T a d := by
    obtain ⟨a,ha⟩ := hright d.val
    exact ⟨⟨a,d.val,d.property,ha⟩,ha⟩
  have hlink : Linked T := by
    apply linked_of_rightLink hTX
    intro d e
    have hsymm {x y : B} (h : RightLink R x y) : RightLink R y x :=
      (rightLink_equivalence (R := R)).symm h
    have htrans {x y z : B} (h : RightLink R x y) (h' : RightLink R y z) : RightLink R x z :=
      (rightLink_equivalence (R := R)).trans h h'
    obtain ⟨n,p⟩ := htrans (hsymm d.property) e.property
    have along {x y : B} {m : Nat} (p : Directed (CommonRight (fun b a => R a b)) x m y)
        (hx : x ∈ Y) (hy : y ∈ Y) :
        Directed (CommonRight (fun b a => T a b)) ⟨x,hx⟩ m ⟨y,hy⟩ := by
      induction p with
      | nil => exact .nil _
      | @cons x y _ m he _ ih =>
        obtain ⟨a,ha,ha'⟩ := he
        have hy' : y ∈ Y := htrans hx (link_edge ha ha')
        exact .cons ⟨⟨a,x,hx,ha⟩,ha,ha'⟩ (ih hy' hy)
    exact ⟨n,along p d.property e.property⟩
  have hsubY : D ⊆ Y := hclass
  have hsubX : C ⊆ X := by
    intro a ha
    obtain ⟨d,hd,had⟩ := (restrict_subdirect hf hg hR hleft hright hC hD hmeet).1 a ha
    exact ⟨d,hsubY hd,had⟩
  have hmeet' : ∃ (a : X), a.val ∈ C ∧ ∃ (d : Y), d.val ∈ D ∧ T a d := by
    obtain ⟨a,ha,d,hd,had⟩ := hmeet
    exact ⟨⟨a,hsubX ha⟩,ha,⟨d,hsubY hd⟩,hd,had⟩
  have full := linked_rectangle (hf.restrict hx) (hg.restrict hy) hT hTX hTY hlink
    (terminal_in_restriction hx hC hsubX) (terminal_in_restriction hy hD hsubY) hmeet'
  intro a ha d hd
  exact full ⟨a,hsubX ha⟩ ha ⟨d,hsubY hd⟩ hd

/-- A common row for an inside witness and an outside witness whose
    selector fixes the component gives rectangularity across the cut. -/
theorem rectangle_of_same_fibre_escape [Finite A] [Finite B] (hf : Laws f) (hg : Laws g)
    (hR : Compatible f g R) (hleft : ∀ a, ∃ b, R a b) (hright : ∀ b, ∃ a, R a b)
    {C : Set A} {D : Set B} (hC : IsTerminalComponent f C) (hD : IsTerminalComponent g D)
    (hmeet : ∃ a ∈ C, ∃ b ∈ D, R a b) {a : A} {b e : B} (hab : R a b) (hae : R a e)
    (hb : b ∈ D) (hfix : ∀ d ∈ D, select g e d = d) : ∀ a ∈ C, ∀ b ∈ D, R a b :=
  rectangle_of_rightLink_class hf hg hR hleft hright hC hD hmeet
    (terminal_subset_rightLink_of_selector hR hright hD hb (link_edge hab hae) hfix)

/-- An outside witness at a row in the left component suffices: the
    component projection lemma supplies the inside witness at that row. -/
theorem rectangle_of_escape [Finite A] [Finite B] (hf : Laws f) (hg : Laws g)
    (hR : Compatible f g R) (hleft : ∀ a, ∃ b, R a b) (hright : ∀ b, ∃ a, R a b)
    {C : Set A} {D : Set B} (hC : IsTerminalComponent f C) (hD : IsTerminalComponent g D)
    (hmeet : ∃ a ∈ C, ∃ b ∈ D, R a b) {a : A} {e : B} (ha : a ∈ C) (hae : R a e)
    (hfix : ∀ d ∈ D, select g e d = d) : ∀ a ∈ C, ∀ b ∈ D, R a b := by
  obtain ⟨b,hb,hab⟩ := (restrict_subdirect hf hg hR hleft hright hC hD hmeet).1 a ha
  exact rectangle_of_same_fibre_escape hf hg hR hleft hright hC hD hmeet hab hae hb hfix

/-- A tuple outside the component at every coordinate fixes every inside
    tuple when it is offered to the selector. -/
theorem select_outside_terminal_box {I : Type i} {D : I → Type v}
    {w : ∀ i, D i → D i → D i → D i} (hw : ∀ i, Laws (w i))
    (hc : ∀ i, FiniteTermTheorem.Term.Conservative (w i)) {C : ∀ i, Set (D i)}
    (hC : ∀ i, IsTerminalComponent (w i) (C i)) {e x : ∀ i, D i}
    (he : ∀ i, e i ∉ C i) (hx : ∀ i, x i ∈ C i) :
    select (fun a b c i => w i (a i) (b i) (c i)) e x = x := by
  funext j
  change select (w j) (e j) (x j) = x j
  have hmem := (hC j).forward_closed (hx j) ((hw j).select_step (x j) (e j))
  rcases hc j (e j) (x j) (x j) with ho | hi | hi
  · change select (w j) (e j) (x j) = e j at ho
    exact (he j (ho ▸ hmem)).elim
  · exact hi
  · exact hi

end NspFormalization.BulatovComponents
