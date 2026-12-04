import NspFormalization.FinitePower

namespace NspFormalization
universe u v w i j k
variable {S : Type u} {X : S → Type v} {A : Palette S X}

/-- A triangle of three typed fine colours, witnessed by actual points. -/
def Triangle (A : Palette S X) (s t r : S) (p : A.Colour s t) (q : A.Colour t r)
    (d : A.Colour s r) : Prop :=
  ∃ (x : X s) (y : X t) (z : X r), A.colour s t x y = p ∧ A.colour t r y z = q ∧ A.colour s r x z = d

namespace Triangle
variable {s t r : S} {p : A.Colour s t} {q : A.Colour t r} {d : A.Colour s r}

theorem swap12 (h : Triangle A s t r p q d) : Triangle A t s r (A.converse s t p) d q := by
  obtain ⟨x,y,z,hp,hq,hd⟩ := h
  exact ⟨y,x,z,(A.colour_converse s t x y).trans (congrArg (A.converse s t) hp),hd,hq⟩

theorem swap23 (h : Triangle A s t r p q d) : Triangle A s r t d (A.converse t r q) p := by
  obtain ⟨x,y,z,hp,hq,hd⟩ := h
  exact ⟨x,z,y,hd,(A.colour_converse t r y z).trans (congrArg (A.converse t r) hq),hp⟩

end Triangle

namespace DiagramGlue
variable {J : S → Type j} {P : S → Type i} {Q : S → Type k}
variable (g : Assignment J X) (p : Assignment P X) (q : Assignment Q X)
variable (cross : ∀ s t, P s → Q t → A.Colour s t)

abbrev All (J : S → Type j) (P : S → Type i) (Q : S → Type k) := FrameAnd J (FrameAnd P Q)

/-- Keep the two diagrams over the same frame and prescribe only the
    cross edges. This does not claim that arbitrary cross edges are legal. -/
def labels : Labels A (All J P Q) := fun s t x y =>
  match x,y with
  | .inl x,.inl y => A.colour s t (g s x) (g t y)
  | .inl x,.inr (.inl y) => A.colour s t (g s x) (p t y)
  | .inl x,.inr (.inr y) => A.colour s t (g s x) (q t y)
  | .inr (.inl x),.inl y => A.colour s t (p s x) (g t y)
  | .inr (.inr x),.inl y => A.colour s t (q s x) (g t y)
  | .inr (.inl x),.inr (.inl y) => A.colour s t (p s x) (p t y)
  | .inr (.inr x),.inr (.inr y) => A.colour s t (q s x) (q t y)
  | .inr (.inl x),.inr (.inr y) => cross s t x y
  | .inr (.inr x),.inr (.inl y) => A.converse t s (cross t s y x)

variable {g p q cross}

def MixedTriangles (g : Assignment J X) (p : Assignment P X) (q : Assignment Q X)
    (cross : ∀ s t, P s → Q t → A.Colour s t) : Prop :=
  (∀ s t r (x : J s) (y : P t) (z : Q r),
    Triangle A s t r (A.colour s t (g s x) (p t y)) (cross t r y z) (A.colour s r (g s x) (q r z))) ∧
  (∀ s t r (x : P s) (y : P t) (z : Q r),
    Triangle A s t r (A.colour s t (p s x) (p t y)) (cross t r y z) (cross s r x z)) ∧
  (∀ s t r (x : P s) (y : Q t) (z : Q r),
    Triangle A s t r (cross s t x y) (A.colour t r (q t y) (q r z)) (cross s r x z))

/-- The converse map is involutive on every realized colour. -/
theorem converse_twice {s t : S} {c : A.Colour s t} (h : ∃ x y, A.colour s t x y = c) :
    A.converse t s (A.converse s t c) = c := by
  obtain ⟨x,y,rfl⟩ := h
  rw [← A.colour_converse s t x y,← A.colour_converse t s y x]

/-- Only three mixed kinds of triangles need checking; all other triangles
    come from one of the two supplied actual diagrams. -/
theorem admissible (hcross : ∀ s t x y, ∃ a b, A.colour s t a b = cross s t x y)
    (hm : MixedTriangles (A := A) g p q cross) : Admissible A (labels (A := A) g p q cross) := by
  let d := labels (A := A) g p q cross
  have conv : ∀ s t x y, d t s y x = A.converse s t (d s t x y) := by
    intro s t x y
    rcases x with x | (x | x) <;> rcases y with y | (y | y) <;>
      first | exact A.colour_converse _ _ _ _ | rfl | exact (converse_twice (hcross _ _ _ _)).symm
  let T (s t r : S) (x : All J P Q s) (y : All J P Q t) (z : All J P Q r) :=
    Triangle A s t r (d s t x y) (d t r y z) (d s r x z)
  have swap₁ : ∀ {s t r} {x : All J P Q s} {y : All J P Q t} {z : All J P Q r}, T s t r x y z → T t s r y x z := by
    intro s t r x y z h
    unfold T at *
    rw [conv s t x y]
    exact Triangle.swap12 h
  have swap₂ : ∀ {s t r} {x : All J P Q s} {y : All J P Q t} {z : All J P Q r}, T s t r x y z → T s r t x z y := by
    intro s t r x y z h
    unfold T at *
    rw [conv t r y z]
    exact Triangle.swap23 h
  have hpq : ∀ s t r (x : J s) (y : P t) (z : Q r), T s t r (.inl x) (.inr (.inl y)) (.inr (.inr z)) := hm.1
  have hppq : ∀ s t r (x : P s) (y : P t) (z : Q r), T s t r (.inr (.inl x)) (.inr (.inl y)) (.inr (.inr z)) := hm.2.1
  have hpqq : ∀ s t r (x : P s) (y : Q t) (z : Q r), T s t r (.inr (.inl x)) (.inr (.inr y)) (.inr (.inr z)) := hm.2.2
  refine ⟨?_,conv,?_⟩
  · intro s x
    rcases x with x | (x | x) <;> exact (A.identity_iff _ _ _).mpr rfl
  · intro s t r x y z
    change T s t r x y z
    rcases x with x | (x | x) <;> rcases y with y | (y | y) <;> rcases z with z | (z | z)
    all_goals first
      | exact hpq _ _ _ _ _ _
      | exact hppq _ _ _ _ _ _
      | exact hpqq _ _ _ _ _ _
      | exact swap₁ (hpq _ _ _ _ _ _)
      | exact swap₂ (hpq _ _ _ _ _ _)
      | exact swap₁ (swap₂ (hpq _ _ _ _ _ _))
      | exact swap₂ (swap₁ (hpq _ _ _ _ _ _))
      | exact swap₁ (swap₂ (swap₁ (hpq _ _ _ _ _ _)))
      | exact swap₂ (hppq _ _ _ _ _ _)
      | exact swap₁ (swap₂ (hppq _ _ _ _ _ _))
      | exact swap₁ (hpqq _ _ _ _ _ _)
      | exact swap₂ (swap₁ (hpqq _ _ _ _ _ _))
      | exact ⟨g _ x,g _ y,g _ z,rfl,rfl,rfl⟩
      | exact ⟨g _ x,g _ y,p _ z,rfl,rfl,rfl⟩
      | exact ⟨g _ x,g _ y,q _ z,rfl,rfl,rfl⟩
      | exact ⟨g _ x,p _ y,g _ z,rfl,rfl,rfl⟩
      | exact ⟨g _ x,q _ y,g _ z,rfl,rfl,rfl⟩
      | exact ⟨g _ x,p _ y,p _ z,rfl,rfl,rfl⟩
      | exact ⟨g _ x,q _ y,q _ z,rfl,rfl,rfl⟩
      | exact ⟨p _ x,g _ y,g _ z,rfl,rfl,rfl⟩
      | exact ⟨p _ x,g _ y,p _ z,rfl,rfl,rfl⟩
      | exact ⟨p _ x,p _ y,g _ z,rfl,rfl,rfl⟩
      | exact ⟨p _ x,p _ y,p _ z,rfl,rfl,rfl⟩
      | exact ⟨q _ x,g _ y,g _ z,rfl,rfl,rfl⟩
      | exact ⟨q _ x,g _ y,q _ z,rfl,rfl,rfl⟩
      | exact ⟨q _ x,q _ y,g _ z,rfl,rfl,rfl⟩
      | exact ⟨q _ x,q _ y,q _ z,rfl,rfl,rfl⟩

/-- Actual prescribed bounds can be held fixed while moving the other
    tuple by a single automorphism over the original frame. -/
theorem move {J P Q : S → Type v} {g : Assignment J X} {p : Assignment P X} {q : Assignment Q X}
    {cross : ∀ s t, P s → Q t → A.Colour s t}
    (hj : FiniteFamily J) (hp : FiniteFamily P) (hq : FiniteFamily Q)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hcross : ∀ s t x y, ∃ a b, A.colour s t a b = cross s t x y)
    (hm : MixedTriangles (A := A) g p q cross) :
    ∃ a : Relabelling A, (∀ s x, a.forward s (g s x) = g s x) ∧
      ∀ s t x y, A.colour s t (a.forward s (p s x)) (q t y) = cross s t x y := by
  let d := labels (A := A) g p q cross
  have hd := admissible hcross hm
  let idx (s : S) (x : FrameAnd J Q s) : All J P Q s := match x with
    | .inl x => .inl x
    | .inr x => .inr (.inr x)
  have hagree : ∀ s t x y, A.colour s t (withFrame g q s x) (withFrame g q t y) = d s t (idx s x) (idx t y) := by
    intro s t x y
    cases x <;> cases y <;> rfl
  obtain ⟨f,hf,hfix⟩ := realize_over_frame hd (hj.sum (hp.sum hq)) (hn _) (relocates_of_homogeneous hh) (hj.sum hq) idx (withFrame g q) hagree
  let new (s : S) (x : FrameAnd J P s) : X s := match x with
    | .inl x => f s (.inl x)
    | .inr x => f s (.inr (.inl x))
  have hsame : ∀ s t x y, A.colour s t (withFrame g p s x) (withFrame g p t y) = A.colour s t (new s x) (new t y) := by
    intro s t x y
    cases x with
    | inl x =>
      cases y with
      | inl y => exact (hf s t (.inl x) (.inl y)).symm
      | inr y => exact (hf s t (.inl x) (.inr (.inl y))).symm
    | inr x =>
      cases y with
      | inl y => exact (hf s t (.inr (.inl x)) (.inl y)).symm
      | inr y => exact (hf s t (.inr (.inl x)) (.inr (.inl y))).symm
  obtain ⟨a,ha⟩ := (relocates_of_homogeneous hh : Relocates A (FrameAnd J P)) (hj.sum hp) (withFrame g p) new hsame
  refine ⟨a,fun s x => (ha s (.inl x)).trans (hfix s (.inl x)),?_⟩
  intro s t x y
  have h₁ : a.forward s (p s x) = f s (.inr (.inl x)) := ha s (.inr x)
  have h₂ : f t (.inr (.inr y)) = q t y := hfix t (.inr y)
  rw [h₁,← h₂]
  exact hf s t _ _

end DiagramGlue
end NspFormalization
