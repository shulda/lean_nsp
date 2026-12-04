import Std

/-!
# Realizing finite sorted diagrams

Triangle completeness concerns diagrams on distinct points. This file deduces
the version with repeated values and with a prescribed finite real frame.
The definitions allow an empty index sort and allow repetitions in the frame.
-/

namespace NspFormalization

universe u v w i j

/-- Only binary colours and the identity test are needed from the real structure. -/
structure Palette (S : Type u) (X : S → Type v) where
  Colour : S → S → Type w
  colour : (s t : S) → X s → X t → Colour s t
  identity : (s : S) → Colour s s
  identity_iff : ∀ s (x y : X s), colour s s x y = identity s ↔ x = y
  converse : (s t : S) → Colour s t → Colour t s
  colour_converse : ∀ s t (x : X s) (y : X t),
    colour t s y x = converse s t (colour s t x y)

variable {S : Type u} {X : S → Type v}

abbrev Labels (A : Palette S X) (I : S → Type i) :=
  (s t : S) → I s → I t → A.Colour s t

abbrev Assignment (I : S → Type i) (X : S → Type v) :=
  (s : S) → I s → X s

/-- A list enumerates the total space of the index family, with repetitions allowed. -/
def FiniteFamily (I : S → Type i) : Prop :=
  ∃ xs : List (Sigma I), ∀ x, x ∈ xs

def Realizes (A : Palette S X) {I : S → Type i}
    (d : Labels A I) (f : Assignment I X) : Prop :=
  ∀ s t x y, A.colour s t (f s x) (f t y) = d s t x y

/-- Each triangle is witnessed jointly, including its identity edges. -/
def ActualTriangles (A : Palette S X) {I : S → Type i} (d : Labels A I) : Prop :=
  ∀ s t u x y z, ∃ (a : X s) (b : X t) (c : X u),
    A.colour s t a b = d s t x y ∧
    A.colour t u b c = d t u y z ∧
    A.colour s u a c = d s u x z

structure Admissible (A : Palette S X) {I : S → Type i} (d : Labels A I) : Prop where
  diagonal : ∀ s x, d s s x x = A.identity s
  converse : ∀ s t x y, d t s y x = A.converse s t (d s t x y)
  triangles : ActualTriangles A d

/-- An age diagram has a distinct point for each distinct index of the same sort. -/
def Separates (A : Palette S X) {I : S → Type i} (d : Labels A I) : Prop :=
  ∀ s x y, d s s x y = A.identity s ↔ x = y

/-- Use triangle completeness only for age diagrams. -/
def TriangleNormal (A : Palette S X) (I : S → Type i) : Prop :=
  ∀ d : Labels A I, FiniteFamily I → Admissible A d → Separates A d →
    ∃ f : Assignment I X, Realizes A d f

structure Relabelling (A : Palette S X) where
  forward : (s : S) → X s → X s
  backward : (s : S) → X s → X s
  backward_forward : ∀ s x, backward s (forward s x) = x
  forward_backward : ∀ s x, forward s (backward s x) = x
  preserves : ∀ s t x y, A.colour s t (forward s x) (forward t y) = A.colour s t x y

/-- Same-colour finite tuples give the usual partial isomorphism on their images.
    The identity test forces their repetitions to agree. -/
def Relocates (A : Palette S X) (J : S → Type j) : Prop :=
  FiniteFamily J → ∀ f g : Assignment J X,
    (∀ s t x y, A.colour s t (f s x) (f t y) = A.colour s t (g s x) (g t y)) →
    ∃ h : Relabelling A, ∀ s x, h.forward s (f s x) = g s x

/-- Realise the standard homogeneity assumption using enumerations of finite
    substructures. Distinct indices of each sort name distinct points. -/
def ExtendsFiniteIsomorphisms (A : Palette S X) (J : S → Type j) : Prop :=
  FiniteFamily J → ∀ f g : Assignment J X,
    (∀ s x y, f s x = f s y → x = y) →
    (∀ s x y, g s x = g s y → x = y) →
    (∀ s t x y, A.colour s t (f s x) (f t y) = A.colour s t (g s x) (g t y)) →
    ∃ h : Relabelling A, ∀ s x, h.forward s (f s x) = g s x


namespace Admissible

variable {A : Palette S X} {I : S → Type i} {d : Labels A I}
variable (hd : Admissible A d)
include hd

/-- An identity entry permits replacement in the first position of any edge. -/
theorem first_respects (s t : S) (x x' : I s) (y : I t)
    (h : d s s x x' = A.identity s) : d s t x y = d s t x' y := by
  obtain ⟨a, a', b, haa', ha'b, hab⟩ := hd.triangles s s t x x' y
  have heq : a = a' := (A.identity_iff s a a').mp (haa'.trans h)
  simpa only [heq, ha'b] using hab.symm

/-- An identity entry permits replacement in the second position. -/
theorem second_respects (s t : S) (x : I s) (y y' : I t)
    (h : d t t y y' = A.identity t) : d s t x y = d s t x y' := by
  obtain ⟨a, b, b', hab, hbb', hab'⟩ := hd.triangles s t t x y y'
  have heq : b = b' := (A.identity_iff t b b').mp (hbb'.trans h)
  simpa only [heq, hab'] using hab.symm

def identitySetoid (s : S) : Setoid (I s) where
  r x y := d s s x y = A.identity s
  iseqv := by
    refine ⟨hd.diagonal s, ?_, ?_⟩
    · intro x y h
      exact (hd.first_respects s s x y x h).symm.trans (hd.diagonal s x)
    · intro x y z hxy hyz
      exact (hd.first_respects s s x y z hxy).trans hyz

abbrev Collapsed (s : S) := Quotient (hd.identitySetoid s)

def collapse (s : S) (x : I s) : hd.Collapsed s := Quotient.mk _ x

def onClasses : Labels A hd.Collapsed :=
  fun s t =>
    Quotient.lift
      (fun x =>
        Quotient.lift
          (fun y => d s t x y)
          (fun y y' h => hd.second_respects s t x y y' h))
      (by
        intro x x' h
        funext q
        induction q using Quotient.inductionOn with
        | _ y => exact hd.first_respects s t x x' y h)

@[simp] theorem onClasses_collapse (s t : S) (x : I s) (y : I t) :
    hd.onClasses s t (hd.collapse s x) (hd.collapse t y) = d s t x y := rfl

theorem onClasses_admissible : Admissible A hd.onClasses := by
  constructor
  · intro s x
    induction x using Quotient.inductionOn with
    | _ a => exact hd.diagonal s a
  · intro s t x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b => exact hd.converse s t a b
  · intro s t u x y z
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b =>
        induction z using Quotient.inductionOn with
        | _ c => exact hd.triangles s t u a b c

theorem onClasses_separates : Separates A hd.onClasses := by
  intro s x y
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      constructor
      · intro h
        exact Quotient.sound h
      · intro h
        exact Quotient.exact h

theorem collapsed_finite (hf : FiniteFamily I) : FiniteFamily hd.Collapsed := by
  obtain ⟨xs, covers⟩ := hf
  let collapseAll : Sigma I → Sigma hd.Collapsed :=
    fun x => ⟨x.1, hd.collapse x.1 x.2⟩
  refine ⟨xs.map collapseAll, ?_⟩
  intro q
  rcases q with ⟨s, x⟩
  induction x using Quotient.inductionOn with
  | _ a => exact List.mem_map_of_mem (f := collapseAll) (covers ⟨s, a⟩)

theorem realize (hf : FiniteFamily I) (hn : TriangleNormal A hd.Collapsed) :
    ∃ f : Assignment I X, Realizes A d f := by
  obtain ⟨g, hg⟩ :=
    hn hd.onClasses (hd.collapsed_finite hf) hd.onClasses_admissible hd.onClasses_separates
  exact ⟨fun s x => g s (hd.collapse s x), fun s t x y =>
    hg s t (hd.collapse s x) (hd.collapse t y)⟩

end Admissible

/-- Actual tuples are admissible, even if they repeat points. -/
theorem actual_admissible (A : Palette S X) {J : S → Type j} (f : Assignment J X) :
    Admissible A (fun s t x y => A.colour s t (f s x) (f t y) : Labels A J) where
  diagonal s x := (A.identity_iff s (f s x) (f s x)).mpr rfl
  converse s t x y := A.colour_converse s t (f s x) (f t y)
  triangles s t u x y z := ⟨f s x, f t y, f u z, rfl, rfl, rfl⟩

/-- Homogeneity for finite injective embeddings implies the tuple form of
    homogeneity used below. Quotient out repetitions of the first tuple. The
    colour-preserving hypothesis ensures the second tuple has the same kernel. -/
theorem relocates_of_homogeneous {A : Palette S X} {J : S → Type j}
    (hh : ∀ K : S → Type j, ExtendsFiniteIsomorphisms A K) : Relocates A J := by
  intro hJ f g hagree
  let hd := actual_admissible A f
  let fClasses : Assignment hd.Collapsed X := fun s =>
    Quotient.lift (f s) (fun x y h => (A.identity_iff s _ _).mp h)
  let gClasses : Assignment hd.Collapsed X := fun s =>
    Quotient.lift (g s) (fun x y h => (A.identity_iff s _ _).mp ((hagree s s x y).symm.trans h))
  have hf_injective : ∀ s x y, fClasses s x = fClasses s y → x = y := by
    intro s x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b =>
        intro h
        exact Quotient.sound ((A.identity_iff s _ _).mpr h)
  have hg_injective : ∀ s x y, gClasses s x = gClasses s y → x = y := by
    intro s x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b =>
        intro h
        exact Quotient.sound ((hagree s s a b).trans ((A.identity_iff s _ _).mpr h))
  have hclasses :
      ∀ s t x y, A.colour s t (fClasses s x) (fClasses t y) =
        A.colour s t (gClasses s x) (gClasses t y) := by
    intro s t x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b => exact hagree s t a b
  obtain ⟨a, ha⟩ := hh hd.Collapsed (hd.collapsed_finite hJ)
    fClasses gClasses hf_injective hg_injective hclasses
  exact ⟨a, fun s x => ha s (hd.collapse s x)⟩


/-- A finite diagram with actual triangles has a realization extending the
    prescribed frame. The frame map may repeat a variable. -/
theorem realize_over_frame {A : Palette S X}
    {I : S → Type i} {J : S → Type j} {d : Labels A I}
    (hd : Admissible A d) (hf : FiniteFamily I)
    (hn : TriangleNormal A hd.Collapsed) (hh : Relocates A J)
    (hframe : FiniteFamily J) (idx : (s : S) → J s → I s) (g : Assignment J X)
    (agree : ∀ s t x y, A.colour s t (g s x) (g t y) = d s t (idx s x) (idx t y)) :
    ∃ f : Assignment I X, Realizes A d f ∧ ∀ s x, f s (idx s x) = g s x := by
  obtain ⟨f, hreal⟩ := hd.realize hf hn
  obtain ⟨a, ha⟩ := hh hframe (fun s x => f s (idx s x)) g
    (fun s t x y => (hreal s t (idx s x) (idx t y)).trans (agree s t x y).symm)
  exact ⟨fun s x => a.forward s (f s x), fun s t x y =>
    (a.preserves s t (f s x) (f t y)).trans (hreal s t x y), ha⟩

/-- A network is satisfiable exactly when a passing admissible colour diagram
    exists. This is the correctness of the colour certificate, before any
    complexity claim about finding one. -/
theorem network_certificate {A : Palette S X} {I : S → Type i}
    (hI : FiniteFamily I) (hn : ∀ J : S → Type i, TriangleNormal A J)
    (allowed : ∀ s t, I s → I t → A.Colour s t → Prop) :
    (∃ f : Assignment I X, ∀ s t x y, allowed s t x y (A.colour s t (f s x) (f t y))) ↔
    (∃ d : Labels A I, Admissible A d ∧ ∀ s t x y, allowed s t x y (d s t x y)) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, actual_admissible A f, hf⟩
  · rintro ⟨d, hd, hallowed⟩
    obtain ⟨f, hf⟩ := hd.realize hI (hn hd.Collapsed)
    exact ⟨f, fun s t x y => by rw [hf s t x y]; exact hallowed s t x y⟩


end NspFormalization
