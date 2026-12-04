import NspFormalization.Compactness

namespace NspFormalization

universe u v w i j k
variable {S : Type u} {X : S → Type v} {A : Palette S X}

abbrev Power (X : S → Type v) (n : Nat) := fun s : S => Fin n → X s
abbrev Operation (X : S → Type v) (n : Nat) := Assignment (Power X n) X
abbrev EvalPair (X : S → Type v) (n : Nat) := Sigma (Power X n) × Sigma (Power X n)

/-- One pair of evaluations is allowed exactly when its output colour occurs
    among the corresponding input colours. -/
def PairAllowed {n : Nat} (A : Palette S X) (f : Operation X n) (p : EvalPair X n) : Prop :=
  ∃ r : Fin n, A.colour p.1.1 p.2.1 (f p.1.1 p.1.2) (f p.2.1 p.2.2) =
    A.colour p.1.1 p.2.1 (p.1.2 r) (p.2.2 r)

def ListPreserving {n : Nat} (A : Palette S X) (f : Operation X n) : Prop :=
  ∀ p : EvalPair X n, PairAllowed A f p

theorem listPreserving_iff {n : Nat} (f : Operation X n) : ListPreserving A f ↔
    ∀ s t (L : A.Colour s t → Prop) (x : Power X n s) (y : Power X n t),
      (∀ r, L (A.colour s t (x r) (y r))) → L (A.colour s t (f s x) (f t y)) := by
  constructor
  · intro h s t L x y hL
    obtain ⟨r, hr⟩ := h (⟨s,x⟩,⟨t,y⟩)
    change A.colour s t (f s x) (f t y) = A.colour s t (x r) (y r) at hr
    rw [hr]
    exact hL r
  · intro h p
    rcases p with ⟨⟨s,x⟩,⟨t,y⟩⟩
    exact h s t (fun c => ∃ r, c = A.colour s t (x r) (y r)) x y (fun r => ⟨r,rfl⟩)

def projection {n : Nat} (r : Fin n) : Operation X n := fun _ x => x r

theorem projection_preserves {n : Nat} (r : Fin n) : ListPreserving A (projection (X := X) r) :=
  fun _ => ⟨r,rfl⟩

def compose {n m : Nat} (f : Operation X n) (g : Fin n → Operation X m) : Operation X m :=
  fun s x => f s (fun r => g r s x)

theorem compose_preserves {n m : Nat} {f : Operation X n} {g : Fin n → Operation X m}
    (hf : ListPreserving A f) (hg : ∀ r, ListPreserving A (g r)) : ListPreserving A (compose f g) := by
  intro p
  obtain ⟨r, hr⟩ := hf (⟨p.1.1,fun j => g j p.1.1 p.1.2⟩,⟨p.2.1,fun j => g j p.2.1 p.2.2⟩)
  obtain ⟨k, hk⟩ := hg r p
  exact ⟨k, hr.trans hk⟩

def postcompose {n : Nat} (a : Relabelling A) (f : Operation X n) : Operation X n :=
  fun s x => a.forward s (f s x)

theorem postcompose_preserves {n : Nat} (a : Relabelling A) {f : Operation X n}
    (hf : ListPreserving A f) : ListPreserving A (postcompose a f) := by
  intro p
  obtain ⟨r, hr⟩ := hf p
  exact ⟨r,(a.preserves _ _ _ _).trans hr⟩

def diagonal {n : Nat} {s : S} (x : X s) : Power X n s := fun _ => x

def frameIndex {J : S → Type j} (g : Assignment J X) (n : Nat) : ∀ s, J s → Power X n s :=
  fun s x => diagonal (g s x)

def Pins {J : S → Type j} {n : Nat} (g : Assignment J X) (f : Operation X n) : Prop :=
  FixesFrame (frameIndex g n) g f

theorem projection_pins {J : S → Type j} {n : Nat} (g : Assignment J X) (r : Fin n) :
    Pins g (projection r) := fun _ _ => rfl

theorem compose_pins {J : S → Type j} {n m : Nat} {g : Assignment J X}
    {f : Operation X n} {fs : Fin n → Operation X m}
    (hf : Pins g f) (hfs : ∀ r, Pins g (fs r)) : Pins g (compose f fs) := by
  intro s x
  change f s (fun r => fs r s (diagonal (g s x))) = g s x
  have h : (fun r => fs r s (diagonal (g s x))) = diagonal (g s x) := funext (fun r => hfs r s x)
  rw [h]
  exact hf s x

namespace FiniteCondition

/-- Package a predicate on any reindexed finite diagram as a finite condition. -/
noncomputable def ofDiagram {I : S → Type i} {J : S → Type j} (A : Palette S X)
    (idx : ∀ s, J s → I s) (hf : FiniteFamily J) (P : Labels A J → Prop) : FiniteCondition A I where
  support := (Classical.choose hf).map (fun p => ⟨p.1,idx p.1 p.2⟩)
  test f := P (diagram A (fun s x => f s (idx s x)))
  invariant := by
    intro f g h hp
    have he : diagram A (fun s x => f s (idx s x)) = diagram A (fun s x => g s (idx s x)) := by
      funext s t x y
      exact h s t (idx s x) (idx t y)
        (List.mem_map.mpr ⟨⟨s,x⟩, Classical.choose_spec hf _, rfl⟩)
        (List.mem_map.mpr ⟨⟨t,y⟩, Classical.choose_spec hf _, rfl⟩)
    rw [← he]
    exact hp

end FiniteCondition

/-- The list-preservation condition is an actual two-evaluation finite test. -/
def pairCondition {n : Nat} (A : Palette S X) (p : EvalPair X n) : FiniteCondition A (Power X n) where
  support := [p.1,p.2]
  test f := PairAllowed A f p
  invariant := by
    intro f g h hp
    obtain ⟨r, hr⟩ := hp
    exact ⟨r,(h p.1.1 p.2.1 p.1.2 p.2.2 (by simp) (by simp)).symm.trans hr⟩

def operationCondition {n : Nat} {K : Type k} (C : K → FiniteCondition A (Power X n)) :
    Sum (EvalPair X n) K → FiniteCondition A (Power X n)
  | .inl p => pairCondition A p
  | .inr q => C q

/-- A compactness theorem for list polymorphisms with extra finite tests. -/
theorem operation_compactness {n : Nat} {J : S → Type j} {K : Type k}
    [Countable S] [∀ s, Countable (X s)] [Countable K] [∀ s t, Finite (A.Colour s t)]
    (g : Assignment J X) (hf : FiniteFamily J) (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (C : K → FiniteCondition A (Power X n))
    (hsat : ∀ qs : List (Sum (EvalPair X n) K), ∃ f : Operation X n,
      Pins g f ∧ ∀ q ∈ qs, (operationCondition C q).test f) :
    ∃ f : Operation X n, Pins g f ∧ ListPreserving A f ∧ ∀ q, (C q).test f := by
  obtain ⟨f, hp, htests⟩ := Compactness.finite_test_compactness
    (operationCondition C) (frameIndex g n) g hf hh hsat
  exact ⟨f,hp,fun p => htests (.inl p),fun q => htests (.inr q)⟩

/-- An operation respecting the kernel of a surjective quotient descends to it. -/
theorem descends {Y : S → Type i} {n : Nat} (π : ∀ s, X s → Y s)
    (hsurj : ∀ s, Function.Surjective (π s)) (f : Operation X n)
    (hker : ∀ s (x y : Power X n s), (∀ r, π s (x r) = π s (y r)) →
      π s (f s x) = π s (f s y)) :
    ∃ g : Operation Y n, ∀ s (x : Power X n s), g s (fun r => π s (x r)) = π s (f s x) := by
  classical
  let sectionMap (s : S) (y : Y s) : X s := Classical.choose (hsurj s y)
  have hsection (s : S) (y : Y s) : π s (sectionMap s y) = y := Classical.choose_spec (hsurj s y)
  refine ⟨fun s y => π s (f s (fun r => sectionMap s (y r))), ?_⟩
  intro s x
  exact hker s _ _ (fun r => hsection s (π s (x r)))

/-- A quotient whose kernel is a colour list is respected by every list
    polymorphism, so it admits a descended operation. -/
theorem descends_of_list_kernel {Y : S → Type i} {n : Nat} (π : ∀ s, X s → Y s)
    (hsurj : ∀ s, Function.Surjective (π s))
    (L : ∀ s, A.Colour s s → Prop)
    (hL : ∀ s x y, π s x = π s y ↔ L s (A.colour s s x y))
    {f : Operation X n} (hf : ListPreserving A f) :
    ∃ g : Operation Y n, ∀ s (x : Power X n s), g s (fun r => π s (x r)) = π s (f s x) := by
  apply descends π hsurj f
  intro s x y hxy
  exact (hL s _ _).mpr ((listPreserving_iff f).mp hf s s (L s) x y (fun r => (hL s _ _).mp (hxy r)))

end NspFormalization
