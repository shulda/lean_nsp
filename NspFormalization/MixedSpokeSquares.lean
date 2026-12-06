import NspFormalization.CoordinateCombination
import NspFormalization.RootedGrid

namespace NspFormalization.MixedSpokeSquares
open BinaryExtraction RootedGrid CoordinateCharts
universe u v w y
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {s t : S}

/-- Actual external menus at the source and target of parallel spokes. -/
def Out (C : A.Colour s s → Prop) (p q : A.Colour s t) (r : A.Colour s s) : Prop :=
  C r ∧ ∃ x y : X s, ∃ z : X t, A.colour s s x y = r ∧ A.colour s t x z = p ∧ A.colour s t y z = q

def In (D : A.Colour t t → Prop) (p q : A.Colour s t) (r : A.Colour t t) : Prop :=
  D r ∧ ∃ x y : X t, ∃ z : X s, A.colour t t x y = r ∧ A.colour s t z x = p ∧ A.colour s t z y = q

def Occurs (p : A.Colour s t) : Prop := ∃ x y, A.colour s t x y = p

def Selects (f : Operation X 2) (p q d : A.Colour s t) : Prop :=
  ∀ (x y : X s) (a b : X t), A.colour s t x a = p → A.colour s t y b = q →
    A.colour s t (combine f s x y) (combine f t a b) = d

theorem selects_one {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)
    {p q : A.Colour s t} (hp : Occurs p) (hq : Occurs q) : Selects f p q p ∨ Selects f p q q := by
  obtain ⟨x,a,hx⟩ := hp
  obtain ⟨y,b,hy⟩ := hq
  rcases output_choice hf (x,a) (y,b) with h | h
  · left
    intro x' y' a' b' hx' hy'
    exact (hc s t (x',a') (y',b') (x,a) (y,b) (hx'.trans hx.symm) (hy'.trans hy.symm)).trans (h.trans hx)
  · right
    intro x' y' a' b' hx' hy'
    exact (hc s t (x',a') (y',b') (x,a) (y,b) (hx'.trans hx.symm) (hy'.trans hy.symm)).trans (h.trans hy)

theorem selects_same {f : Operation X 2} (hf : ListPreserving A f) (p : A.Colour s t) : Selects f p p p := by
  intro x y a b hx hy
  exact (output_choice hf (x,a) (y,b)).elim (fun h => h.trans hx) (fun h => h.trans hy)

/-- Copying an external edge against a diagonal preserves its fine colour.
    This is weaker than injectivity on real representatives. -/
structure Copies (f : Operation X 2) (C : A.Colour s s → Prop) : Prop where
  left : ∀ x y z : X s, C (A.colour s s x y) →
    A.colour s s (combine f s x z) (combine f s y z) = A.colour s s x y
  right : ∀ x y z : X s, C (A.colour s s x y) →
    A.colour s s (combine f s z x) (combine f s z y) = A.colour s s x y

theorem coordinate_copies {α : Type y} {B : Palette Unit (fun _ => α)} (Q : Coordinate A s B)
    {f : Operation X 2} (hf : ListPreserving A f) (hi : Function.Injective (Q.induced f ())) :
    Copies f (fun c => Q.read c ≠ B.identity ()) := by
  constructor
  · intro x y z h
    have hs : Q.Separated (x,y) := h
    have hout := Q.separated_output hf hi (x,y) (z,z) (Or.inl hs)
    rcases output_choice hf (x,y) (z,z) with h' | h'
    · exact h'
    · exact (hout (by
        change Q.read (colour A (applyEdge f (x,y) (z,z))) = B.identity ()
        rw [h']; exact (Q.reads z z).symm.trans ((B.identity_iff () _ _).mpr rfl))).elim
  · intro x y z h
    have hs : Q.Separated (x,y) := h
    have hout := Q.separated_output hf hi (z,z) (x,y) (Or.inr hs)
    rcases output_choice hf (z,z) (x,y) with h' | h'
    · exact (hout (by
        change Q.read (colour A (applyEdge f (z,z) (x,y))) = B.identity ()
        rw [h']; exact (Q.reads z z).symm.trans ((B.identity_iff () _ _).mpr rfl))).elim
    · exact h'

variable {f : Operation X 2} {C : A.Colour s s → Prop} {D : A.Colour t t → Prop}
variable (hf : ListPreserving A f) (hs : Copies f C) (ht : Copies f D)

/-- The selected spoke dominates both external squares of either input.
    The mixed menus in both directions also lie in its repeated squares. -/
structure Dominates (C : A.Colour s s → Prop) (D : A.Colour t t → Prop)
    (p q : A.Colour s t) : Prop where
  out : ∀ r, Out C q q r → Out C p p r
  inn : ∀ r, In D q q r → In D p p r

structure Absorbs (C : A.Colour s s → Prop) (D : A.Colour t t → Prop)
    (d p q : A.Colour s t) : Prop where
  out : ∀ r, Out C p q r → Out C d d r
  inn : ∀ r, In D p q r → In D d d r

include hs ht in
theorem dominates_left {p q : A.Colour s t} (hp : Occurs p) (hsel : Selects f p q p) : Dominates C D p q := by
  obtain ⟨a,b,hab⟩ := hp
  constructor
  · rintro r ⟨hr,x,y,z,hxy,hxz,hyz⟩
    refine ⟨hr,combine f s a x,combine f s a y,combine f t b z,?_,hsel _ _ _ _ hab hxz,hsel _ _ _ _ hab hyz⟩
    exact (hs.right x y a (hxy ▸ hr)).trans hxy
  · rintro r ⟨hr,x,y,z,hxy,hzx,hzy⟩
    refine ⟨hr,combine f t b x,combine f t b y,combine f s a z,?_,hsel _ _ _ _ hab hzx,hsel _ _ _ _ hab hzy⟩
    exact (ht.right x y b (hxy ▸ hr)).trans hxy

include hs ht in
theorem dominates_right {p q : A.Colour s t} (hq : Occurs q) (hsel : Selects f p q q) : Dominates C D q p := by
  obtain ⟨a,b,hab⟩ := hq
  constructor
  · rintro r ⟨hr,x,y,z,hxy,hxz,hyz⟩
    refine ⟨hr,combine f s x a,combine f s y a,combine f t z b,?_,hsel _ _ _ _ hxz hab,hsel _ _ _ _ hyz hab⟩
    exact (hs.left x y a (hxy ▸ hr)).trans hxy
  · rintro r ⟨hr,x,y,z,hxy,hzx,hzy⟩
    refine ⟨hr,combine f t x b,combine f t y b,combine f s z a,?_,hsel _ _ _ _ hzx hab,hsel _ _ _ _ hzy hab⟩
    exact (ht.left x y b (hxy ▸ hr)).trans hxy

include hf hs ht in
theorem absorbs_left {p q : A.Colour s t} (hsel : Selects f p q p) : Absorbs C D p p q := by
  constructor
  · rintro r ⟨hr,x,y,z,hxy,hxz,hyz⟩
    refine ⟨hr,combine f s x x,combine f s x y,combine f t z z,?_,selects_same hf p _ _ _ _ hxz hxz,hsel _ _ _ _ hxz hyz⟩
    exact (hs.right x y x (hxy ▸ hr)).trans hxy
  · rintro r ⟨hr,x,y,z,hxy,hzx,hzy⟩
    refine ⟨hr,combine f t x x,combine f t x y,combine f s z z,?_,selects_same hf p _ _ _ _ hzx hzx,hsel _ _ _ _ hzx hzy⟩
    exact (ht.right x y x (hxy ▸ hr)).trans hxy

include hf hs ht in
theorem absorbs_right {p q : A.Colour s t} (hsel : Selects f p q q) : Absorbs C D q p q := by
  constructor
  · rintro r ⟨hr,x,y,z,hxy,hxz,hyz⟩
    refine ⟨hr,combine f s x y,combine f s y y,combine f t z z,?_,hsel _ _ _ _ hxz hyz,selects_same hf q _ _ _ _ hyz hyz⟩
    exact (hs.left x y y (hxy ▸ hr)).trans hxy
  · rintro r ⟨hr,x,y,z,hxy,hzx,hzy⟩
    refine ⟨hr,combine f t x y,combine f t y y,combine f s z z,?_,hsel _ _ _ _ hzx hzy,selects_same hf q _ _ _ _ hzy hzy⟩
    exact (ht.left x y y (hxy ▸ hr)).trans hxy

include hf hs ht in
theorem absorbs_left_rev {p q : A.Colour s t} (hsel : Selects f p q p) : Absorbs C D p q p := by
  constructor
  · rintro r ⟨hr,x,y,z,hxy,hxz,hyz⟩
    refine ⟨hr,combine f s y x,combine f s y y,combine f t z z,?_,hsel _ _ _ _ hyz hxz,selects_same hf p _ _ _ _ hyz hyz⟩
    exact (hs.right x y y (hxy ▸ hr)).trans hxy
  · rintro r ⟨hr,x,y,z,hxy,hzx,hzy⟩
    refine ⟨hr,combine f t y x,combine f t y y,combine f s z z,?_,hsel _ _ _ _ hzy hzx,selects_same hf p _ _ _ _ hzy hzy⟩
    exact (ht.right x y y (hxy ▸ hr)).trans hxy

include hf hs ht in
theorem absorbs_right_rev {p q : A.Colour s t} (hsel : Selects f p q q) : Absorbs C D q q p := by
  constructor
  · rintro r ⟨hr,x,y,z,hxy,hxz,hyz⟩
    refine ⟨hr,combine f s x x,combine f s y x,combine f t z z,?_,selects_same hf q _ _ _ _ hxz hxz,hsel _ _ _ _ hyz hxz⟩
    exact (hs.left x y x (hxy ▸ hr)).trans hxy
  · rintro r ⟨hr,x,y,z,hxy,hzx,hzy⟩
    refine ⟨hr,combine f t x x,combine f t y x,combine f s z z,?_,selects_same hf q _ _ _ _ hzx hzx,hsel _ _ _ _ hzy hzx⟩
    exact (ht.left x y x (hxy ▸ hr)).trans hxy

theorem dominates_refl (p : A.Colour s t) : Dominates C D p p := ⟨fun _ h => h,fun _ h => h⟩

theorem dominates_trans {p q r : A.Colour s t} (hp : Dominates C D p q) (hq : Dominates C D q r) : Dominates C D p r :=
  ⟨fun a h => hp.out a (hq.out a h),fun a h => hp.inn a (hq.inn a h)⟩

include hf hs ht in
theorem dominates_total (hc : Canonical A f) {p q : A.Colour s t} (hp : Occurs p) (hq : Occurs q) :
    Dominates C D p q ∨ Dominates C D q p := by
  rcases selects_one hf hc hp hq with h | h
  · exact Or.inl (dominates_left hs ht hp h)
  · exact Or.inr (dominates_right hs ht hq h)

include hf hs ht in
theorem list_dominant (hc : Canonical A f) (L : List (A.Colour s t)) (hne : L ≠ [])
    (hreal : ∀ p ∈ L, Occurs p) : ∃ p ∈ L, ∀ q ∈ L, Dominates C D p q := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons p L ih =>
    by_cases h : L = []
    · subst L
      refine ⟨p,by simp,?_⟩
      intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      subst q
      exact dominates_refl p
    · obtain ⟨q,hq,hmax⟩ := ih h (fun r hr => hreal r (List.mem_cons_of_mem _ hr))
      rcases dominates_total hf hs ht hc (hreal p (by simp)) (hreal q (List.mem_cons_of_mem _ hq)) with hd | hd
      · refine ⟨p,by simp,?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact dominates_refl _
        · exact dominates_trans hd (hmax _ hr)
      · refine ⟨q,List.mem_cons_of_mem _ hq,?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hd
        · exact hmax _ hr

include hf hs ht in
/-- A maximum of the two repeated-square vectors absorbs every mixed menu
    in the list, even if a different tied maximum is selected on that word. -/
theorem list_exact (hc : Canonical A f) {L : List (A.Colour s t)}
    (hreal : ∀ p ∈ L, Occurs p) {d : A.Colour s t} (hd : d ∈ L)
    (hmax : ∀ p ∈ L, Dominates C D d p) :
    (∀ r, (∃ p ∈ L, ∃ q ∈ L, Out C p q r) ↔ Out C d d r) ∧
    (∀ r, (∃ p ∈ L, ∃ q ∈ L, In D p q r) ↔ In D d d r) := by
  constructor
  · intro r
    constructor
    · rintro ⟨p,hp,q,hq,h⟩
      rcases selects_one hf hc (hreal p hp) (hreal q hq) with hsel | hsel
      · exact (hmax p hp).out r ((absorbs_left hf hs ht hsel).out r h)
      · exact (hmax q hq).out r ((absorbs_right hf hs ht hsel).out r h)
    · intro h
      exact ⟨d,hd,d,hd,h⟩
  · intro r
    constructor
    · rintro ⟨p,hp,q,hq,h⟩
      rcases selects_one hf hc (hreal p hp) (hreal q hq) with hsel | hsel
      · exact (hmax p hp).inn r ((absorbs_left hf hs ht hsel).inn r h)
      · exact (hmax q hq).inn r ((absorbs_right hf hs ht hsel).inn r h)
    · intro h
      exact ⟨d,hd,d,hd,h⟩

include hf hs ht in
/-- A fold with a maximum lift keeps maximality, even when it selects the
    other input. This permits simultaneous tests at many real anchors. -/
theorem selected_maximum {L : List (A.Colour s t)} {p q d : A.Colour s t}
    (hp : p ∈ L) (hq : q ∈ L) (hreal : ∀ a ∈ L, Occurs a)
    (hmax : ∀ a ∈ L, Dominates C D p a) (hsel : Selects f p q d) :
    d ∈ L ∧ ∀ a ∈ L, Dominates C D d a := by
  obtain ⟨x,y,hxy⟩ := hreal p hp
  obtain ⟨z,w,hzw⟩ := hreal q hq
  rcases output_choice hf (x,y) (z,w) with h | h
  · have eq : d = p := (hsel _ _ _ _ hxy hzw).symm.trans (h.trans hxy)
    subst d
    exact ⟨hp,hmax⟩
  · have eq : d = q := (hsel _ _ _ _ hxy hzw).symm.trans (h.trans hzw)
    subst d
    exact ⟨hq,fun a ha => dominates_trans (dominates_right hs ht (hreal q hq) hsel) (hmax a ha)⟩

/-- The two bottom coordinate maps may have different carriers and
    different colour readouts; no real injection is required at either end. -/
theorem coordinate_list_exact {α β : Type y}
    {B : Palette Unit (fun _ => α)} {B' : Palette Unit (fun _ => β)}
    (Q : Coordinate A s B) (R : Coordinate A t B')
    (hf : ListPreserving A f) (hc : Canonical A f)
    (hi : Function.Injective (Q.induced f ())) (hj : Function.Injective (R.induced f ()))
    (L : List (A.Colour s t)) (hne : L ≠ []) (hreal : ∀ p ∈ L, Occurs p) :
    ∃ d ∈ L,
      (∀ r, (∃ p ∈ L, ∃ q ∈ L, Out (fun c => Q.read c ≠ B.identity ()) p q r) ↔
        Out (fun c => Q.read c ≠ B.identity ()) d d r) ∧
      (∀ r, (∃ p ∈ L, ∃ q ∈ L, In (fun c => R.read c ≠ B'.identity ()) p q r) ↔
        In (fun c => R.read c ≠ B'.identity ()) d d r) := by
  have hQ := coordinate_copies Q hf hi
  have hR := coordinate_copies R hf hj
  obtain ⟨d,hd,hmax⟩ := list_dominant hf hQ hR hc L hne hreal
  exact ⟨d,hd,list_exact hf hQ hR hc hreal hd hmax⟩

end NspFormalization.MixedSpokeSquares
