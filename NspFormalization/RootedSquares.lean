import NspFormalization.OwnerQuotient
import NspFormalization.DiagramGlue

namespace NspFormalization.RootedSquares
open OrderPlacement OwnerQuotient
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {J : S → Type v} (g : Assignment J X)

/-- The complete one-point diagram over the actual real frame. Converse
    determines the reverse spokes. No distinctness of the frame is required. -/
def SameRoot {s : S} (x y : X s) : Prop :=
  ∀ r j, A.colour r s (g r j) x = A.colour r s (g r j) y

/-- The exact diagram test is the actual orbit of the pointwise frame stabilizer. -/
theorem sameRoot_iff_orbit (hJ : FiniteFamily J)
    (hh : ∀ I : S → Type v, Relocates A I) {s : S} (x y : X s) :
    SameRoot (A := A) g x y ↔ ∃ a : Relabelling A,
      (∀ r j, a.forward r (g r j) = g r j) ∧ a.forward s x = y := by
  constructor
  · intro hs
    let f := unaryAssignment x
    let f' := unaryAssignment y
    have he : frameDiagram A g f = frameDiagram A g f' := by
      funext a b i j
      rcases i with i|i <;> rcases j with j|j
      · rfl
      · rcases j with ⟨⟨hj⟩⟩
        subst b
        exact hs a i
      · rcases i with ⟨⟨hi⟩⟩
        subst a
        change A.colour s b x (g b j) = A.colour s b y (g b j)
        rw [A.colour_converse b s (g b j) x,A.colour_converse b s (g b j) y,hs b j]
      · rcases i with ⟨⟨hi⟩⟩
        rcases j with ⟨⟨hj⟩⟩
        subst a; subst b
        exact ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)
    obtain ⟨a,ha,hmove⟩ := align_frame_tuple g hJ (refSlot_finite s) (hh _) he
    exact ⟨a,ha,hmove s ⟨⟨rfl⟩⟩⟩
  · rintro ⟨a,ha,hy⟩ r j
    calc
      _ = A.colour r s (a.forward r (g r j)) (a.forward s x) := (a.preserves r s _ _).symm
      _ = _ := by rw [ha r j,hy]

private abbrev Two := ULift.{v} Bool

private def pick {s : S} (x x' : X s) (i : Two.{v}) : X s :=
  if i.down then x' else x

private theorem pick_root {s : S} {x x' o : X s}
    (hx : SameRoot (A := A) g x o) (hx' : SameRoot (A := A) g x' o) (i : Two.{v}) :
    SameRoot (A := A) g (pick x x' i) o := by
  rcases i with ⟨b⟩
  cases b <;> first | simpa [pick] using hx | simpa [pick] using hx'

private theorem two_finite (s : S) : FiniteFamily (Only s Two.{v}) := by
  apply only_finite (I := fun _ : Unit => Two.{v})
  refine ⟨[⟨(),⟨false⟩⟩,⟨(),⟨true⟩⟩],?_⟩
  rintro ⟨r,⟨b⟩⟩
  cases r; cases b <;> simp

private def cross {s t : S} (c : A.Colour t s) :
    ∀ a b, RefSlot.{u,v} t a → Only s Two.{v} b → A.Colour a b := by
  rintro a b ⟨⟨ha⟩⟩ ⟨i,⟨⟨hb⟩⟩⟩
  subst a; subst b
  exact c

/-- A common neighbour in a specified adjacent rooted type can be found
    whenever the two left points have a common neighbour globally. The
    right-to-left orientation is used for the move operation. -/
theorem common_neighbour (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {s t : S} {c : A.Colour t s} {o x x' : X s} {b : X t}
    (hx : SameRoot (A := A) g x o) (hx' : SameRoot (A := A) g x' o)
    (hb : A.colour t s b o = c)
    (global : ∃ z : X t, A.colour t s z x = c ∧ A.colour t s z x' = c) :
    ∃ z : X t, SameRoot (A := A) g z b ∧ A.colour t s z x = c ∧ A.colour t s z x' = c := by
  obtain ⟨z,hz,hz'⟩ := global
  let p := unaryAssignment b
  let q := onlyAssignment (pick x x')
  have real : ∀ a d (i : RefSlot.{u,v} t a) (j : Only s Two.{v} d),
      ∃ y w, A.colour a d y w = cross c a d i j := by
    rintro a d ⟨⟨ha⟩⟩ ⟨i,⟨⟨hd⟩⟩⟩
    subst a; subst d
    exact ⟨b,o,hb⟩
  have hzpick (i : Two.{v}) : A.colour t s z (pick x x' i) = c := by
    rcases i with ⟨i⟩
    cases i <;> first | simpa [pick] using hz | simpa [pick] using hz'
  have hm : DiagramGlue.MixedTriangles (A := A) g p q (cross c) := by
    constructor
    · rintro r a d j ⟨⟨ha⟩⟩ ⟨i,⟨⟨hd⟩⟩⟩
      subst a; subst d
      change Triangle A r t s (A.colour r t (g r j) b) c (A.colour r s (g r j) (pick x x' i))
      exact ⟨g r j,b,o,rfl,hb,(pick_root g hx hx' i r j).symm⟩
    constructor
    · rintro a d r ⟨⟨ha⟩⟩ ⟨⟨hd⟩⟩ ⟨i,⟨⟨hr⟩⟩⟩
      subst a; subst d; subst r
      change Triangle A t t s (A.colour t t b b) c c
      exact ⟨b,b,o,rfl,hb,hb⟩
    · rintro a d r ⟨⟨ha⟩⟩ ⟨i,⟨⟨hd⟩⟩⟩ ⟨j,⟨⟨hr⟩⟩⟩
      subst a; subst d; subst r
      change Triangle A t s s c (A.colour s s (pick x x' i) (pick x x' j)) c
      exact ⟨z,pick x x' i,pick x x' j,hzpick i,rfl,hzpick j⟩
  obtain ⟨a,ha,hc⟩ := DiagramGlue.move (g := g) (p := p) (q := q) (cross := cross c)
    hJ (refSlot_finite t) (two_finite s) hn hh real hm
  refine ⟨a.forward t b,?_,?_,?_⟩
  · intro r j
    calc
      _ = A.colour r t (a.forward r (g r j)) (a.forward t b) :=
        congrArg (fun w => A.colour r t w (a.forward t b)) (ha r j).symm
      _ = _ := a.preserves r t _ _
  · have he := hc t s ⟨⟨rfl⟩⟩ (slot Two.{v} ⟨false⟩)
    exact he
  · have he := hc t s ⟨⟨rfl⟩⟩ (slot Two.{v} ⟨true⟩)
    exact he

/-- Equality of the rooted right-to-left square and the restricted global
    square, as relations on the actual rooted left type. -/
theorem restricted_square_reverse (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {s t : S} {c : A.Colour t s} {o x x' : X s} {b : X t}
    (hx : SameRoot (A := A) g x o) (hx' : SameRoot (A := A) g x' o)
    (hb : A.colour t s b o = c) :
    (∃ z : X t, SameRoot (A := A) g z b ∧ A.colour t s z x = c ∧ A.colour t s z x' = c) ↔
    (∃ z : X t, A.colour t s z x = c ∧ A.colour t s z x' = c) :=
  ⟨fun ⟨z,_,h,h'⟩ => ⟨z,h,h'⟩,common_neighbour g hJ hn hh hx hx' hb⟩

/-- The converse orientation gives exactly the forward-orbital square. -/
theorem restricted_square (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {s t : S} {p : A.Colour s t} {o x x' : X s} {b : X t}
    (hx : SameRoot (A := A) g x o) (hx' : SameRoot (A := A) g x' o)
    (hb : A.colour s t o b = p) :
    (∃ z : X t, SameRoot (A := A) g z b ∧ A.colour s t x z = p ∧ A.colour s t x' z = p) ↔
    (∃ z : X t, A.colour s t x z = p ∧ A.colour s t x' z = p) := by
  constructor
  · rintro ⟨z,_,h,h'⟩; exact ⟨z,h,h'⟩
  · rintro ⟨z,h,h'⟩
    have rev (a : X s) (y : X t) (e : A.colour s t a y = p) :
        A.colour t s y a = A.converse s t p := by rw [A.colour_converse,e]
    have back (a : X s) (y : X t) (e : A.colour t s y a = A.converse s t p) :
        A.colour s t a y = p := by
      rw [A.colour_converse,e,DiagramGlue.converse_twice ⟨o,b,hb⟩]
    obtain ⟨y,hy,h₁,h₂⟩ := common_neighbour g hJ hn hh hx hx' (rev o b hb) ⟨z,rev x z h,rev x' z h'⟩
    exact ⟨y,hy,back x y h₁,back x' y h₂⟩

/-- Actual points of the rooted one-point type. -/
abbrev Root {s : S} (o : X s) := {x : X s // SameRoot (A := A) g x o}

private theorem root_of_fix (a : Relabelling A)
    (ha : ∀ r j, a.forward r (g r j) = g r j) {s : S} (o : X s) :
    SameRoot (A := A) g (a.forward s o) o := by
  intro r j
  calc
    _ = A.colour r s (a.forward r (g r j)) (a.forward s o) :=
      congrArg (fun w => A.colour r s w (a.forward s o)) (ha r j).symm
    _ = _ := a.preserves r s _ _

/-- Every point of either adjacent rooted type has a neighbour in the
    other rooted type, by actual frame-preserving relabelling. -/
theorem rooted_total (hJ : FiniteFamily J)
    (hh : ∀ I : S → Type v, Relocates A I)
    {s t : S} {p : A.Colour s t} {o : X s} {b : X t}
    (hb : A.colour s t o b = p) :
    (∀ x : Root (A := A) g o, ∃ y : Root (A := A) g b, A.colour s t x.val y.val = p) ∧
    (∀ y : Root (A := A) g b, ∃ x : Root (A := A) g o, A.colour s t x.val y.val = p) := by
  constructor
  · intro x
    obtain ⟨a,ha,hx⟩ := (sameRoot_iff_orbit g hJ hh o x.val).mp
      (fun r j => (x.property r j).symm)
    refine ⟨⟨a.forward t b,root_of_fix g a ha b⟩,?_⟩
    change A.colour s t x.val (a.forward t b) = p
    rw [← hx,a.preserves,hb]
  · intro y
    obtain ⟨a,ha,hy⟩ := (sameRoot_iff_orbit g hJ hh b y.val).mp
      (fun r j => (y.property r j).symm)
    refine ⟨⟨a.forward s o,root_of_fix g a ha o⟩,?_⟩
    change A.colour s t (a.forward s o) y.val = p
    rw [← hy,a.preserves,hb]

/-- The two equalities of squares on actual rooted types, in the form
    used to transport alternating walks with rooted witnesses. -/
theorem rooted_squares (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {s t : S} {p : A.Colour s t} {o : X s} {b : X t}
    (hb : A.colour s t o b = p) :
    (∀ x x' : Root (A := A) g o,
      (∃ y : Root (A := A) g b, A.colour s t x.val y.val = p ∧ A.colour s t x'.val y.val = p) ↔
      (∃ y : X t, A.colour s t x.val y = p ∧ A.colour s t x'.val y = p)) ∧
    (∀ y y' : Root (A := A) g b,
      (∃ x : Root (A := A) g o, A.colour s t x.val y.val = p ∧ A.colour s t x.val y'.val = p) ↔
      (∃ x : X s, A.colour s t x y.val = p ∧ A.colour s t x y'.val = p)) := by
  constructor
  · intro x x'
    constructor
    · rintro ⟨y,h,h'⟩; exact ⟨y.val,h,h'⟩
    · intro he
      obtain ⟨y,hy,h,h'⟩ := (restricted_square g hJ hn hh x.property x'.property hb).mpr he
      exact ⟨⟨y,hy⟩,h,h'⟩
  · intro y y'
    constructor
    · rintro ⟨x,h,h'⟩; exact ⟨x.val,h,h'⟩
    · intro he
      obtain ⟨x,hx,h,h'⟩ := (restricted_square_reverse g hJ hn hh y.property y'.property hb).mpr he
      exact ⟨⟨x,hx⟩,h,h'⟩

end NspFormalization.RootedSquares
