import NspFormalization.TwoBlockRepair

namespace NspFormalization.ComponentRepair

open OrderPlacement TwoBlockRepair
universe u v w a l
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {J : S → Type v} {g : Assignment J X} {α : Type a} [LinearOrder α]
variable {L : Type l} {R : ExteriorProfiles.Rule A L} {level : L}
variable {C : LocalOrder A g α}
variable {E : S → Type v} {B : Type v} [LinearOrder B] {V : B → S → Type v}

abbrev Vertices (V : B → S → Type v) (s : S) := Σ i : B, V i s
abbrev All (E : S → Type v) (V : B → S → Type v) := FrameAnd E (Vertices V)

/-- The order on the block indices is the desired new order; the old
    actual child values need not have this order. -/
structure Component (C : LocalOrder A g α) (R : ExteriorProfiles.Rule A L) (level : L)
    (E : S → Type v) (B : Type v) [LinearOrder B] (V : B → S → Type v) where
  frame : Assignment E X
  point : ∀ i, Assignment (V i) X
  finiteFrame : FiniteFamily E
  finiteBlocks : ∀ i, FiniteFamily (V i)
  finiteVertices : FiniteFamily (Vertices V)
  nonemptyBlock : ∀ i, Nonempty (Sigma (V i))
  value : B → α
  distinct : Function.Injective value
  domain : ∀ i s x, C.Domain s (point i s x)
  same : ∀ i s x, C.value s (point i s x) = value i
  exterior : ∀ s x, ¬ C.Domain s (frame s x)
  outside_iff : ∀ i j, i ≠ j → ∀ s t r (x : V i s) (y : V j t) (z : X r),
    R.outside level s t (ExteriorProfiles.Rule.spokes (A := A) (point i s x) (point j t y) z) ↔ ¬ C.Domain r z

namespace Component
variable (D : Component C R level E B V)

/-- The actual two-block input is a restriction of the component. -/
def pair (i j : B) (h : i ≠ j) : BlockPair C R level E (V i) (V j) where
  frame := D.frame
  left := D.point i
  right := D.point j
  frameFinite := D.finiteFrame
  leftFinite := D.finiteBlocks i
  rightFinite := D.finiteBlocks j
  leftNonempty := D.nonemptyBlock i
  rightNonempty := D.nonemptyBlock j
  leftValue := D.value i
  rightValue := D.value j
  distinct := fun he => h (D.distinct he)
  leftDom := D.domain i
  rightDom := D.domain j
  leftSame := D.same i
  rightSame := D.same j
  exterior := D.exterior
  outside_iff := D.outside_iff i j h

/-- A prepared pair consists of actual representatives in the original
    model, with the old exterior fixed and the selected strict sign. -/
structure PairChart (D : Component C R level E B V) (i j : B) where
  left : Assignment (V i) X
  right : Assignment (V j) X
  internalLeft : ∀ s t x y, A.colour s t (left s x) (left t y) = A.colour s t (D.point i s x) (D.point i t y)
  internalRight : ∀ s t x y, A.colour s t (right s x) (right t y) = A.colour s t (D.point j s x) (D.point j t y)
  frameLeft : ∀ s t x z, A.colour s t (left s x) (D.frame t z) = A.colour s t (D.point i s x) (D.frame t z)
  frameRight : ∀ s t x z, A.colour s t (right s x) (D.frame t z) = A.colour s t (D.point j s x) (D.frame t z)
  domainLeft : ∀ s x, C.Domain s (left s x)
  domainRight : ∀ s x, C.Domain s (right s x)
  sign : ∀ s t x y, C.value s (left s x) < C.value t (right t y)
  profiles : ∀ s t x y, R.Includes level (A.colour s t (D.point i s x) (D.point j t y))
    (A.colour s t (left s x) (right t y))

variable {i j : B}

/-- Keep the old pair when it has the selected sign. -/
def originalChart (h : D.value i < D.value j) : D.PairChart i j where
  left := D.point i
  right := D.point j
  internalLeft := fun _ _ _ _ => rfl
  internalRight := fun _ _ _ _ => rfl
  frameLeft := fun _ _ _ _ => rfl
  frameRight := fun _ _ _ _ => rfl
  domainLeft := D.domain i
  domainRight := D.domain j
  sign := by intro s t x y; rw [D.same,D.same]; exact h
  profiles := fun _ _ _ _ => R.includes_refl level _

/-- A checked two-block replacement gives an actual pair chart. -/
def chartOfRepair {P₀ Q₀ : S → Type v} (hij : i < j)
    (T : (D.pair i j (ne_of_lt hij)).Prescription P₀ Q₀ true)
    (m : Relabelling A) (hm : (D.pair i j (ne_of_lt hij)).Repaired T m) : D.PairChart i j where
  left := fun s x => m.forward s (D.point i s x)
  right := D.point j
  internalLeft := ((D.pair i j (ne_of_lt hij)).repaired_internal T hm).1
  internalRight := fun _ _ _ _ => rfl
  frameLeft := ((D.pair i j (ne_of_lt hij)).repaired_internal T hm).2
  frameRight := fun _ _ _ _ => rfl
  domainLeft := hm.2.1
  domainRight := D.domain j
  sign := by
    obtain ⟨z,hz,hzj⟩ := hm.2.2.1
    intro s t x y
    change (∀ s x, C.value s (m.forward s (D.point i s x)) = z) at hz
    rw [hz s x,D.same]
    exact hzj
  profiles := hm.2.2.2.2

@[simp] theorem chartOfRepair_prescribed {P₀ Q₀ : S → Type v} (hij : i < j)
    (T : (D.pair i j (ne_of_lt hij)).Prescription P₀ Q₀ true)
    (m : Relabelling A) (hm : (D.pair i j (ne_of_lt hij)).Repaired T m)
    (s t : S) (x : P₀ s) (y : Q₀ t) :
    A.colour s t ((D.chartOfRepair hij T m hm).left s (T.leftIndex s x))
      ((D.chartOfRepair hij T m hm).right t (T.rightIndex t y)) = T.cross s t x y := hm.2.2.2.1 s t x y

/-- No common choices of positions for independently prepared pairs are
    assumed. Only their fine colours and the common block order matter. -/
abbrev Charts := ∀ i j : B, i < j → D.PairChart i j

variable (charts : D.Charts)

def blockColour (s t : S) (x : Vertices V s) (y : Vertices V t) : A.Colour s t :=
  if h : x.1 < y.1 then A.colour s t ((charts x.1 y.1 h).left s x.2) ((charts x.1 y.1 h).right t y.2)
  else if h' : y.1 < x.1 then A.colour s t ((charts y.1 x.1 h').right s x.2) ((charts y.1 x.1 h').left t y.2)
  else A.colour s t (D.point x.1 s x.2) (D.point y.1 t y.2)

@[simp] theorem blockColour_forward (s t : S) (x : V i s) (y : V j t) (hij : i < j) :
    D.blockColour charts s t ⟨i,x⟩ ⟨j,y⟩ = A.colour s t ((charts i j hij).left s x) ((charts i j hij).right t y) := by
  simp [blockColour,hij]

@[simp] theorem blockColour_backward (s t : S) (x : V j s) (y : V i t) (hij : i < j) :
    D.blockColour charts s t ⟨j,x⟩ ⟨i,y⟩ = A.colour s t ((charts i j hij).right s x) ((charts i j hij).left t y) := by
  simp [blockColour,hij,not_lt_of_ge (le_of_lt hij)]

@[simp] theorem blockColour_same (s t : S) (x : V i s) (y : V i t) :
    D.blockColour charts s t ⟨i,x⟩ ⟨i,y⟩ = A.colour s t (D.point i s x) (D.point i t y) := by
  simp [blockColour]

theorem blockColour_converse (s t : S) (x : Vertices V s) (y : Vertices V t) :
    D.blockColour charts t s y x = A.converse s t (D.blockColour charts s t x y) := by
  rcases x with ⟨i,x⟩; rcases y with ⟨j,y⟩
  rcases lt_trichotomy i j with h | h | h
  · rw [D.blockColour_forward charts _ _ _ _ h,D.blockColour_backward charts _ _ _ _ h,A.colour_converse]
  · subst j; rw [D.blockColour_same,D.blockColour_same,A.colour_converse]
  · rw [D.blockColour_backward charts _ _ _ _ h,D.blockColour_forward charts _ _ _ _ h,A.colour_converse]

/-- Assembled labels, with exact original labels on every frame edge. -/
def labels : Labels A (All E V) := fun s t x y => match x,y with
  | .inl x,.inl y => A.colour s t (D.frame s x) (D.frame t y)
  | .inl x,.inr y => A.colour s t (D.frame s x) (D.point y.1 t y.2)
  | .inr x,.inl y => A.colour s t (D.point x.1 s x.2) (D.frame t y)
  | .inr x,.inr y => D.blockColour charts s t x y

theorem labels_converse (s t : S) (x : All E V s) (y : All E V t) :
    D.labels charts t s y x = A.converse s t (D.labels charts s t x y) := by
  cases x <;> cases y
  all_goals first | exact A.colour_converse _ _ _ _ | exact D.blockColour_converse charts _ _ _ _

/-- All three pair types in a strict triangle are genuinely realized
    with the indicated sign in the same ordered component. -/
def MixedFreedom : Prop := ∀ s t r (c : A.Colour s t) (d : A.Colour t r) (e : A.Colour s r),
  C.MixedForward s t c → C.MixedForward t r d → C.MixedForward s r e → Triangle A s t r c d e

theorem forward_colour (s t : S) (x : V i s) (y : V j t) (hij : i < j) :
    C.MixedForward s t (D.blockColour charts s t ⟨i,x⟩ ⟨j,y⟩) := by
  rw [D.blockColour_forward charts s t x y hij]
  exact ⟨_,_,(charts i j hij).domainLeft s x,(charts i j hij).domainRight t y,(charts i j hij).sign s t x y,rfl⟩

/-- Triangles with three block vertices, listed in nondecreasing order. -/
theorem sorted_triangle (hf : MixedFreedom (C := C)) {i j k : B} (hij : i ≤ j) (hjk : j ≤ k)
    (s t r : S) (x : V i s) (y : V j t) (z : V k r) :
    Triangle A s t r (D.blockColour charts s t ⟨i,x⟩ ⟨j,y⟩)
      (D.blockColour charts t r ⟨j,y⟩ ⟨k,z⟩) (D.blockColour charts s r ⟨i,x⟩ ⟨k,z⟩) := by
  rcases lt_or_eq_of_le hij with h₁ | h₁
  · rcases lt_or_eq_of_le hjk with h₂ | h₂
    · exact hf _ _ _ _ _ _ (D.forward_colour charts s t x y h₁) (D.forward_colour charts t r y z h₂)
        (D.forward_colour charts s r x z (h₁.trans h₂))
    · subst k
      rw [D.blockColour_forward charts s t x y h₁,D.blockColour_same,D.blockColour_forward charts s r x z h₁]
      exact ⟨_,_,_,rfl,(charts i j h₁).internalRight t r y z,rfl⟩
  · subst j
    rcases lt_or_eq_of_le hjk with h₂ | h₂
    · rw [D.blockColour_same,D.blockColour_forward charts t r y z h₂,D.blockColour_forward charts s r x z h₂]
      exact ⟨_,_,_,(charts i k h₂).internalLeft s t x y,rfl,rfl⟩
    · subst k
      rw [D.blockColour_same,D.blockColour_same,D.blockColour_same]
      exact ⟨_,_,_,rfl,rfl,rfl⟩

/-- A triangle over one exterior point and two block vertices comes from
    the old block or its independently prepared pair. -/
theorem frame_triangle (s t r : S) (z : E s) (x : V i t) (y : V j r) :
    Triangle A s t r (A.colour s t (D.frame s z) (D.point i t x))
      (D.blockColour charts t r ⟨i,x⟩ ⟨j,y⟩) (A.colour s r (D.frame s z) (D.point j r y)) := by
  have conv {a b : S} {p q : X a} {z : X b} (h : A.colour a b p z = A.colour a b q z) :
      A.colour b a z p = A.colour b a z q := by rw [A.colour_converse a b p z,A.colour_converse a b q z,h]
  rcases lt_trichotomy i j with h | h | h
  · rw [D.blockColour_forward charts t r x y h]
    exact ⟨D.frame s z,_,_,conv ((charts i j h).frameLeft t s x z),rfl,conv ((charts i j h).frameRight r s y z)⟩
  · subst j; rw [D.blockColour_same]; exact ⟨_,_,_,rfl,rfl,rfl⟩
  · rw [D.blockColour_backward charts t r x y h]
    exact ⟨D.frame s z,_,_,conv ((charts j i h).frameRight t s x z),rfl,conv ((charts j i h).frameLeft r s y z)⟩

/-- All triangle cases in the assembled diagram. -/
theorem admissible (hf : MixedFreedom (C := C)) : Admissible A (D.labels charts) := by
  let d := D.labels charts
  let T (s t r : S) (x : All E V s) (y : All E V t) (z : All E V r) :=
    Triangle A s t r (d s t x y) (d t r y z) (d s r x z)
  have swap₁ : ∀ {s t r} {x : All E V s} {y : All E V t} {z : All E V r}, T s t r x y z → T t s r y x z := by
    intro s t r x y z h
    dsimp only [T,d] at *
    rw [D.labels_converse charts s t x y]
    exact h.swap12
  have swap₂ : ∀ {s t r} {x : All E V s} {y : All E V t} {z : All E V r}, T s t r x y z → T s r t x z y := by
    intro s t r x y z h
    dsimp only [T,d] at *
    rw [D.labels_converse charts t r y z]
    exact h.swap23
  have frameT (s t r : S) (x : E s) (y : Vertices V t) (z : Vertices V r) :
      T s t r (.inl x) (.inr y) (.inr z) := D.frame_triangle charts s t r x y.2 z.2
  have sortedT (s t r : S) (x : Vertices V s) (y : Vertices V t) (z : Vertices V r)
      (h₁ : x.1 ≤ y.1) (h₂ : y.1 ≤ z.1) : T s t r (.inr x) (.inr y) (.inr z) :=
    D.sorted_triangle charts hf h₁ h₂ s t r x.2 y.2 z.2
  refine ⟨?_,D.labels_converse charts,?_⟩
  · intro s x
    cases x with
    | inl x => exact (A.identity_iff _ _ _).mpr rfl
    | inr x =>
      rcases x with ⟨i,x⟩
      change D.blockColour charts s s ⟨i,x⟩ ⟨i,x⟩ = A.identity s
      rw [D.blockColour_same]
      exact (A.identity_iff _ _ _).mpr rfl
  · intro s t r x y z
    change T s t r x y z
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact ⟨D.frame s x,D.frame t y,D.frame r z,rfl,rfl,rfl⟩
    · exact ⟨D.frame s x,D.frame t y,D.point z.1 r z.2,rfl,rfl,rfl⟩
    · exact ⟨D.frame s x,D.point y.1 t y.2,D.frame r z,rfl,rfl,rfl⟩
    · exact frameT _ _ _ x y z
    · exact ⟨D.point x.1 s x.2,D.frame t y,D.frame r z,rfl,rfl,rfl⟩
    · exact swap₁ (frameT _ _ _ y x z)
    · exact swap₂ (swap₁ (frameT _ _ _ z x y))
    · rcases le_total x.1 y.1 with hxy | hyx
      · rcases le_total y.1 z.1 with hyz | hzy
        · exact sortedT _ _ _ x y z hxy hyz
        · rcases le_total x.1 z.1 with hxz | hzx
          · exact swap₂ (sortedT _ _ _ x z y hxz hzy)
          · exact swap₂ (swap₁ (sortedT _ _ _ z x y hzx hxy))
      · rcases le_total x.1 z.1 with hxz | hzx
        · exact swap₁ (sortedT _ _ _ y x z hyx hxz)
        · rcases le_total y.1 z.1 with hyz | hzy
          · exact swap₁ (swap₂ (sortedT _ _ _ y z x hyz hzx))
          · exact swap₁ (swap₂ (swap₁ (sortedT _ _ _ z y x hzy hyx)))

/-- Mixed triangle freedom follows from the actual reference geometry
    and the previously checked mixed three-value theorem. -/
theorem mixedFreedom_of_reference [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    {ref : S} (link : C.FibreLink ref)
    (hn : ∀ F : S → Type v, TriangleNormal A F)
    (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (htri : C.TriangleFreedom ref) (d : A.Colour ref ref) (hd : C.Forward d)
    (dense : ∀ l r : α, l < r → ∃ x, C.Domain ref x ∧ l < C.value ref x ∧ C.value ref x < r)
    (hJ : FiniteFamily J) (hpre : (C.reference ref dense).PrependRule)
    (hspoke : ∀ s t (z : X s), C.Domain s z → ∀ c : A.Colour s t, C.MixedForward s t c → C.AboveSpoke z c)
    (hcofinal : ∀ s b, (∃ x, C.Domain s x) → ∃ z, C.Domain s z ∧ b < C.value s z) :
    MixedFreedom (C := C) := by
  intro s t r p q e hp hq he
  exact C.mixed_triangles_of_reference link hn hh htri d hd dense hJ hpre hspoke hcofinal hp hq he

/-- Every block colour, including the same-child case and the reverse
    orientation, has actual representatives in the same component. -/
theorem colour_in_fibre (s t : S) (x : V i s) (y : V j t) :
    ∃ a b, C.Domain s a ∧ C.Domain t b ∧ A.colour s t a b = D.blockColour charts s t ⟨i,x⟩ ⟨j,y⟩ := by
  rcases lt_trichotomy i j with h | h | h
  · rw [D.blockColour_forward charts s t x y h]
    exact ⟨_,_,(charts i j h).domainLeft s x,(charts i j h).domainRight t y,rfl⟩
  · subst j; rw [D.blockColour_same]
    exact ⟨_,_,D.domain i s x,D.domain i t y,rfl⟩
  · rw [D.blockColour_backward charts s t x y h]
    exact ⟨_,_,(charts j i h).domainRight s x,(charts j i h).domainLeft t y,rfl⟩

theorem profiles_assembled (s t : S) (x : V i s) (y : V j t) (hne : i ≠ j) :
    R.Includes level (A.colour s t (D.point i s x) (D.point j t y))
      (D.blockColour charts s t ⟨i,x⟩ ⟨j,y⟩) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [D.blockColour_forward charts s t x y h]
    exact (charts i j h).profiles s t x y
  · rw [D.blockColour_backward charts s t x y h,
      A.colour_converse t s (D.point j t y) (D.point i s x),
      A.colour_converse t s ((charts j i h).left t y) ((charts j i h).right s x)]
    exact R.includes_converse level ⟨_,_,rfl⟩ ((charts j i h).profiles t s y x)

/-- Realizing the assembled diagram inside the original component,
    with one actual anchor block when the component is nonempty. -/
structure Assembly (D : Component C R level E B V) (charts : D.Charts) where
  actual : Assignment (All E V) X
  realizes : Realizes A (D.labels charts) actual
  frameFixed : ∀ s x, actual s (.inl x) = D.frame s x
  values : B → α
  ordered : StrictMono values
  domain : ∀ i s (x : V i s), C.Domain s (actual s (.inr ⟨i,x⟩))
  same : ∀ i s (x : V i s), C.value s (actual s (.inr ⟨i,x⟩)) = values i

namespace Assembly
variable {D charts}

theorem internal (F : D.Assembly charts) (i : B) (s t : S) (x : V i s) (y : V i t) :
    A.colour s t (F.actual s (.inr ⟨i,x⟩)) (F.actual t (.inr ⟨i,y⟩)) =
      A.colour s t (D.point i s x) (D.point i t y) :=
  (F.realizes s t _ _).trans (D.blockColour_same charts s t x y)

theorem exterior_exact (F : D.Assembly charts) (i : B) (s t : S) (x : V i s) (y : E t) :
    A.colour s t (F.actual s (.inr ⟨i,x⟩)) (D.frame t y) =
      A.colour s t (D.point i s x) (D.frame t y) := by
  rw [← F.frameFixed t y]
  calc
    _ = D.labels charts s t (.inr ⟨i,x⟩) (.inl y) := F.realizes s t _ _
    _ = _ := congrArg (A.colour s t (D.point i s x)) (F.frameFixed t y).symm

theorem profile_inclusion (F : D.Assembly charts) (s t : S) (x : V i s) (y : V j t) (hne : i ≠ j) :
    R.Includes level (A.colour s t (D.point i s x) (D.point j t y))
      (A.colour s t (F.actual s (.inr ⟨i,x⟩)) (F.actual t (.inr ⟨j,y⟩))) := by
  rw [F.realizes s t (.inr ⟨i,x⟩) (.inr ⟨j,y⟩)]
  exact D.profiles_assembled charts s t x y hne

theorem prepared_cross (F : D.Assembly charts) (s t : S) (x : V i s) (y : V j t) (hij : i < j) :
    A.colour s t (F.actual s (.inr ⟨i,x⟩)) (F.actual t (.inr ⟨j,y⟩)) =
      A.colour s t ((charts i j hij).left s x) ((charts i j hij).right t y) :=
  (F.realizes s t _ _).trans (D.blockColour_forward charts s t x y hij)

/-- All chosen visible pairs stay exact, in both orientations. -/
theorem visible_exact (F : D.Assembly charts) (keep : B → B → Prop)
    (sym : ∀ i j, keep i j → keep j i)
    (hk : ∀ i j (hij : i < j), keep i j → ∀ s t x y,
      A.colour s t ((charts i j hij).left s x) ((charts i j hij).right t y) =
        A.colour s t (D.point i s x) (D.point j t y))
    (s t : S) (x : V i s) (y : V j t) (hkeep : keep i j) :
    A.colour s t (F.actual s (.inr ⟨i,x⟩)) (F.actual t (.inr ⟨j,y⟩)) =
      A.colour s t (D.point i s x) (D.point j t y) := by
  rcases lt_trichotomy i j with h | h | h
  · exact (F.prepared_cross s t x y h).trans (hk i j h hkeep s t x y)
  · subst j; exact F.internal i s t x y
  · rw [A.colour_converse t s, A.colour_converse t s (D.point j t y) (D.point i s x)]
    exact congrArg (A.converse t s) ((F.prepared_cross t s y x h).trans (hk j i h (sym i j hkeep) t s y x))

/-- Old maximal profiles are unchanged throughout the assembled component. -/
theorem profile_equality_of_maximal (F : D.Assembly charts) (s t : S) (x : V i s) (y : V j t)
    (hne : i ≠ j) (hm : TwoBlockRepair.BlockPair.Maximal (C := C) (R := R) (level := level)
      (A.colour s t (D.point i s x) (D.point j t y))) :
    R.Includes level (A.colour s t (F.actual s (.inr ⟨i,x⟩)) (F.actual t (.inr ⟨j,y⟩)))
      (A.colour s t (D.point i s x) (D.point j t y)) := by
  apply hm _ _ (F.profile_inclusion s t x y hne)
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨true,_,_,F.domain i s x,F.domain j t y,?_,rfl⟩
    change C.value s (F.actual s (.inr ⟨i,x⟩)) < C.value t (F.actual t (.inr ⟨j,y⟩))
    rw [F.same i s x,F.same j t y]
    exact F.ordered h
  · refine ⟨false,_,_,F.domain i s x,F.domain j t y,?_,rfl⟩
    change C.value t (F.actual t (.inr ⟨j,y⟩)) < C.value s (F.actual s (.inr ⟨i,x⟩))
    rw [F.same i s x,F.same j t y]
    exact F.ordered h

end Assembly

/-- The frame and any one specified block can be fixed exactly while
    assembling the entire component. A single fixed real representative
    then reads the actual parent of every new point. -/
theorem assemble_over_block (hf : MixedFreedom (C := C))
    (hn : ∀ F : S → Type v, TriangleNormal A F)
    (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (link : ∀ t, C.FibreLink t) (b₀ : B) :
    ∃ F : D.Assembly charts, ∀ s (x : V b₀ s), F.actual s (.inr ⟨b₀,x⟩) = D.point b₀ s x := by
  classical
  let idx (s : S) (x : FrameAnd E (V b₀) s) : All E V s := match x with
    | .inl x => .inl x
    | .inr x => .inr ⟨b₀,x⟩
  have agree : ∀ s t x y, A.colour s t (withFrame D.frame (D.point b₀) s x)
      (withFrame D.frame (D.point b₀) t y) = D.labels charts s t (idx s x) (idx t y) := by
    intro s t x y
    cases x <;> cases y
    all_goals first | rfl | exact (D.blockColour_same charts _ _ _ _).symm
  obtain ⟨f,hr,hfix⟩ := realize_over_frame (D.admissible charts hf) (D.finiteFrame.sum D.finiteVertices)
    (hn _) (relocates_of_homogeneous hh) (D.finiteFrame.sum (D.finiteBlocks b₀)) idx
    (withFrame D.frame (D.point b₀)) agree
  have fixed (s : S) (x : V b₀ s) : f s (.inr ⟨b₀,x⟩) = D.point b₀ s x := hfix s (.inr x)
  obtain ⟨⟨t₀,y₀⟩⟩ := D.nonemptyBlock b₀
  have dom (i : B) (s : S) (x : V i s) : C.Domain s (f s (.inr ⟨i,x⟩)) := by
    have hc : A.colour s t₀ (f s (.inr ⟨i,x⟩)) (D.point b₀ t₀ y₀) =
        D.blockColour charts s t₀ ⟨i,x⟩ ⟨b₀,y₀⟩ := by
      rw [← fixed t₀ y₀]
      exact hr s t₀ _ _
    obtain ⟨a,b,ha,hb,hab⟩ := D.colour_in_fibre charts s t₀ x y₀
    apply ((link t₀).reads s _ _ (D.domain b₀ t₀ y₀)).mpr
    rw [hc,← hab]
    exact ((link t₀).reads s a b hb).mp ha
  let rep (i : B) := Classical.choice (D.nonemptyBlock i)
  let value (i : B) := C.value (rep i).1 (f (rep i).1 (.inr ⟨i,(rep i).2⟩))
  have same (i : B) (s : S) (x : V i s) : C.value s (f s (.inr ⟨i,x⟩)) = value i := by
    by_contra hn
    have hd := (C.different_iff (dom i s x) (dom i (rep i).1 (rep i).2)).mpr hn
    rw [hr s (rep i).1 (.inr ⟨i,x⟩) (.inr ⟨i,(rep i).2⟩)] at hd
    change C.differentList s (rep i).1 (D.blockColour charts s (rep i).1 ⟨i,x⟩ ⟨i,(rep i).2⟩) at hd
    rw [D.blockColour_same] at hd
    exact ((C.different_iff (D.domain i s x) (D.domain i (rep i).1 (rep i).2)).mp hd)
      ((D.same i s x).trans (D.same i (rep i).1 (rep i).2).symm)
  have ord : StrictMono value := by
    intro i j hij
    exact sign_of_colour (show SignRealized C true (D.blockColour charts (rep i).1 (rep j).1 ⟨i,(rep i).2⟩ ⟨j,(rep j).2⟩) from
        D.forward_colour charts (rep i).1 (rep j).1 (rep i).2 (rep j).2 hij)
      (dom i (rep i).1 (rep i).2) (dom j (rep j).1 (rep j).2) (hr _ _ _ _)
  exact ⟨⟨f,hr,fun s x => hfix s (.inl x),value,ord,dom,same⟩,fixed⟩

/-- Assembly also handles an empty component, without a fictitious anchor. -/
theorem assemble (hf : MixedFreedom (C := C))
    (hn : ∀ F : S → Type v, TriangleNormal A F)
    (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (link : ∀ t, C.FibreLink t) : Nonempty (D.Assembly charts) := by
  classical
  by_cases hb : Nonempty B
  · obtain ⟨b₀⟩ := hb
    obtain ⟨F,_⟩ := D.assemble_over_block charts hf hn hh link b₀
    exact ⟨F⟩
  · obtain ⟨f,hr,hfix⟩ := realize_over_frame (D.admissible charts hf) (D.finiteFrame.sum D.finiteVertices)
      (hn _) (relocates_of_homogeneous hh) D.finiteFrame (fun _ x => Sum.inl x) D.frame (fun _ _ _ _ => rfl)
    exact ⟨⟨f,hr,hfix,fun i => (hb ⟨i⟩).elim,fun {i} _ _ => (hb ⟨i⟩).elim,
      fun i _ _ => (hb ⟨i⟩).elim,fun i _ _ => (hb ⟨i⟩).elim⟩⟩

/-- The actual repair theorem supplies a prepared pair with the exact
    prescribed cross colours, independently of other pairs. -/
theorem prepare_chart [Finite S] [∀ s t, Finite (A.Colour s t)]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] {P₀ Q₀ : S → Type v} (hij : i < j)
    (T : (D.pair i j (ne_of_lt hij)).Prescription P₀ Q₀ true)
    (hn : ∀ F : S → Type v, TriangleNormal A F)
    (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (link : ∀ t, C.FibreLink t) {ref : S} (htri : C.TriangleFreedom ref)
    (d : A.Colour ref ref) (hd : C.Forward d) (menu : C.SafeMenu d)
    (dense : ∀ l r : α, l < r → ∃ x, C.Domain ref x ∧ l < C.value ref x ∧ C.value ref x < r) :
    ∃ chart : D.PairChart i j, ∀ s t x y,
      A.colour s t (chart.left s (T.leftIndex s x)) (chart.right t (T.rightIndex t y)) = T.cross s t x y := by
  obtain ⟨m,hm⟩ := (D.pair i j (ne_of_lt hij)).repair T hn hh link htri d hd menu dense
  exact ⟨D.chartOfRepair hij T m hm,D.chartOfRepair_prescribed hij T m hm⟩

/-- Each distinct pair either retains its exact old diagram or has an
    actual finite prescription for replacement. No compatibility of
    chosen representative positions across different pairs is required. -/
inductive PairPlan (D : Component C R level E B V) (i j : B) (hij : i < j) : Type (max u (max (v+1) (max w (max a l))))
  | keep (h : D.value i < D.value j)
  | replace (P₀ Q₀ : S → Type v) (T : (D.pair i j (ne_of_lt hij)).Prescription P₀ Q₀ true)

namespace PairPlan
variable {D} {hij : i < j}

def Matches (p : D.PairPlan i j hij) (chart : D.PairChart i j) : Prop :=
  match p with
  | .keep _ => ∀ s t x y, A.colour s t (chart.left s x) (chart.right t y) =
      A.colour s t (D.point i s x) (D.point j t y)
  | .replace _ _ T => ∀ s t x y, A.colour s t (chart.left s (T.leftIndex s x))
      (chart.right t (T.rightIndex t y)) = T.cross s t x y

theorem prepare [Finite S] [∀ s t, Finite (A.Colour s t)]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] (p : D.PairPlan i j hij)
    (hn : ∀ F : S → Type v, TriangleNormal A F)
    (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (link : ∀ t, C.FibreLink t) {ref : S} (htri : C.TriangleFreedom ref)
    (d : A.Colour ref ref) (hd : C.Forward d) (menu : C.SafeMenu d)
    (dense : ∀ l r : α, l < r → ∃ x, C.Domain ref x ∧ l < C.value ref x ∧ C.value ref x < r) :
    ∃ chart : D.PairChart i j, p.Matches chart := by
  cases p with
  | keep h => exact ⟨D.originalChart h,fun _ _ _ _ => rfl⟩
  | replace P₀ Q₀ T => exact D.prepare_chart hij T hn hh link htri d hd menu dense

end PairPlan

/-- The component replacement theorem, with exact visible labels from
    keep plans and exact prescribed labels from replace plans. All pair
    profiles are included and every block keeps its internal diagram. -/
theorem replace_component [Finite S] [∀ s t, Finite (A.Colour s t)]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    (plans : ∀ i j (hij : i < j), D.PairPlan i j hij)
    (hf : MixedFreedom (C := C))
    (hn : ∀ F : S → Type v, TriangleNormal A F)
    (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (link : ∀ t, C.FibreLink t) {ref : S} (htri : C.TriangleFreedom ref)
    (d : A.Colour ref ref) (hd : C.Forward d) (menu : C.SafeMenu d)
    (dense : ∀ l r : α, l < r → ∃ x, C.Domain ref x ∧ l < C.value ref x ∧ C.value ref x < r) :
    ∃ charts : D.Charts, (∀ i j hij, (plans i j hij).Matches (charts i j hij)) ∧ Nonempty (D.Assembly charts) := by
  classical
  have ex (i j : B) (hij : i < j) := (plans i j hij).prepare hn hh link htri d hd menu dense
  let charts : D.Charts := fun i j h => Classical.choose (ex i j h)
  exact ⟨charts,fun i j h => Classical.choose_spec (ex i j h),D.assemble charts hf hn hh link⟩

end Component
end NspFormalization.ComponentRepair
