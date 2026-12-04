import NspFormalization.ExteriorProfiles
import NspFormalization.MixedTriangles

namespace NspFormalization.TwoBlockRepair

open OrderPlacement
universe u v a l
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {J : S → Type v} {g : Assignment J X} {α : Type a} [LinearOrder α]
variable {L : Type l} {R : ExteriorProfiles.Rule A L} {level : L}
variable {C : LocalOrder A g α}
variable {E P Q P₀ Q₀ : S → Type v}

/-- The order on the two blocks after replacement. -/
def Side (forward : Bool) (x y : α) : Prop := if forward then x < y else y < x

/-- A sign is certified by an actual pair in the ordered fibre. -/
def SignRealized (C : LocalOrder A g α) (forward : Bool) {s t : S} (c : A.Colour s t) : Prop :=
  ∃ x y, C.Domain s x ∧ C.Domain t y ∧ Side forward (C.value s x) (C.value t y) ∧
    A.colour s t x y = c

theorem sign_of_colour {s t : S} {c : A.Colour s t} {forward : Bool}
    (hc : SignRealized C forward c) {x : X s} {y : X t}
    (hx : C.Domain s x) (hy : C.Domain t y) (he : A.colour s t x y = c) :
    Side forward (C.value s x) (C.value t y) := by
  obtain ⟨a,b,ha,hb,hs,hc⟩ := hc
  cases forward
  · change C.value t b < C.value s a at hs
    change C.value t y < C.value s x
    apply (C.reads t s y x hy hx).mpr
    have hl := (C.reads t s b a hb ha).mp hs
    rw [A.colour_converse,he,← hc,← A.colour_converse]
    exact hl
  · change C.value s a < C.value t b at hs
    change C.value s x < C.value t y
    apply (C.reads s t x y hx hy).mpr
    rw [he,← hc]
    exact (C.reads s t a b ha hb).mp hs

/-- The same-child condition follows from the exact inequality lists
    once membership in the fibre has been established. -/
theorem same_value_moved (C : LocalOrder A g α) (a : Relabelling A)
    {s t : S} {x : X s} {y : X t} (hx : C.Domain s x) (hy : C.Domain t y)
    (hx' : C.Domain s (a.forward s x)) (hy' : C.Domain t (a.forward t y))
    (h : C.value s x = C.value t y) :
    C.value s (a.forward s x) = C.value t (a.forward t y) := by
  by_contra hn
  have hl := (C.different_iff hx' hy').mpr hn
  rw [a.preserves] at hl
  exact ((C.different_iff hx hy).mp hl) h

/-- One actual pair of nonempty child blocks and their finite exterior.
    The outside test is exact on all actual spokes of these blocks. -/
structure BlockPair (C : LocalOrder A g α) (R : ExteriorProfiles.Rule A L) (level : L)
    (E P Q : S → Type v) where
  frame : Assignment E X
  left : Assignment P X
  right : Assignment Q X
  frameFinite : FiniteFamily E
  leftFinite : FiniteFamily P
  rightFinite : FiniteFamily Q
  leftNonempty : Nonempty (Sigma P)
  rightNonempty : Nonempty (Sigma Q)
  leftValue : α
  rightValue : α
  distinct : leftValue ≠ rightValue
  leftDom : ∀ s x, C.Domain s (left s x)
  rightDom : ∀ s x, C.Domain s (right s x)
  leftSame : ∀ s x, C.value s (left s x) = leftValue
  rightSame : ∀ s x, C.value s (right s x) = rightValue
  exterior : ∀ s x, ¬ C.Domain s (frame s x)
  outside_iff : ∀ s t r (x : P s) (y : Q t) (z : X r),
    R.outside level s t (ExteriorProfiles.Rule.spokes (A := A) (left s x) (right t y) z) ↔
      ¬ C.Domain r z

namespace BlockPair
variable (B : BlockPair C R level E P Q)

/-- Prescribed subdiagrams. The two internal mixed triangle conditions
    express legality of the prescribed diagram before adjoining the exterior. -/
structure Prescription (B : BlockPair C R level E P Q) (P₀ Q₀ : S → Type v)
    (forward : Bool) where
  leftIndex : ∀ s, P₀ s → P s
  rightIndex : ∀ s, Q₀ s → Q s
  leftFinite : FiniteFamily P₀
  rightFinite : FiniteFamily Q₀
  cross : ∀ s t, P₀ s → Q₀ t → A.Colour s t
  inclusion : ∀ s t x y, R.Includes level
    (A.colour s t (B.left s (leftIndex s x)) (B.right t (rightIndex t y))) (cross s t x y)
  sign : ∀ s t x y, SignRealized C forward (cross s t x y)
  leftTriangles : ∀ s t r (x : P₀ s) (y : P₀ t) (z : Q₀ r),
    Triangle A s t r (A.colour s t (B.left s (leftIndex s x)) (B.left t (leftIndex t y)))
      (cross t r y z) (cross s r x z)
  rightTriangles : ∀ s t r (x : P₀ s) (y : Q₀ t) (z : Q₀ r),
    Triangle A s t r (cross s t x y)
      (A.colour t r (B.right t (rightIndex t y)) (B.right r (rightIndex r z))) (cross s r x z)

variable {forward : Bool} (T : B.Prescription P₀ Q₀ forward)

/-- Only the image of the left block is changed; the right block remains
    actual. All old exterior profiles are included, even on unprescribed pairs. -/
def Repaired (a : Relabelling A) : Prop :=
  (∀ s x, a.forward s (B.frame s x) = B.frame s x) ∧
  (∀ s x, C.Domain s (a.forward s (B.left s x))) ∧
  (∃ value : α, (∀ s x, C.value s (a.forward s (B.left s x)) = value) ∧ Side forward value B.rightValue) ∧
  (∀ s t x y, A.colour s t (a.forward s (B.left s (T.leftIndex s x)))
    (B.right t (T.rightIndex t y)) = T.cross s t x y) ∧
  ∀ s t x y, R.Includes level (A.colour s t (B.left s x) (B.right t y))
    (A.colour s t (a.forward s (B.left s x)) (B.right t y))

theorem repaired_internal {a : Relabelling A} (h : B.Repaired T a) :
    (∀ s t (x : P s) (y : P t), A.colour s t (a.forward s (B.left s x)) (a.forward t (B.left t y)) =
      A.colour s t (B.left s x) (B.left t y)) ∧
    ∀ s t (x : P s) (z : E t), A.colour s t (a.forward s (B.left s x)) (B.frame t z) =
      A.colour s t (B.left s x) (B.frame t z) := by
  refine ⟨fun s t x y => a.preserves s t _ _, ?_⟩
  intro s t x z
  calc
    _ = A.colour s t (a.forward s (B.left s x)) (a.forward t (B.frame t z)) :=
      congrArg (A.colour s t (a.forward s (B.left s x))) (h.1 t z).symm
    _ = _ := a.preserves s t _ _

/-- Simultaneously collect the profiles of every original cross edge. -/
theorem cover (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    [Finite S] [∀ s t, Finite (A.Colour s t)] :
    ∃ (W : S → Type v) (w : Assignment W X),
      FiniteFamily (FrameAnd E W) ∧ (∀ r z, ¬ C.Domain r (withFrame B.frame w r z)) ∧
      R.Covers level (withFrame B.frame w) B.left B.right :=
  R.collect_over level B.frame B.frameFinite hh B.left B.right B.leftFinite B.rightFinite
    (fun r z => ¬ C.Domain r z) B.exterior
    (fun s t r x y z => (B.outside_iff s t r x y z).mp)

/-- Fixing the enlarged exterior preserves all old profiles, with no
    restriction on the colours of unprescribed new cross edges. -/
theorem profiles_of_fix {W : S → Type v} {w : Assignment W X} (a : Relabelling A)
    (hc : R.Covers level (withFrame B.frame w) B.left B.right)
    (hf : ∀ s z, a.forward s (withFrame B.frame w s z) = withFrame B.frame w s z) :
    ∀ s t x y, R.Includes level (A.colour s t (B.left s x) (B.right t y))
      (A.colour s t (a.forward s (B.left s x)) (B.right t y)) := by
  apply R.inclusion_of_preserved_spokes level hc
  · intro s r x z
    calc
      _ = A.colour s r (a.forward s (B.left s x)) (a.forward r (withFrame B.frame w r z)) :=
        congrArg (A.colour s r (a.forward s (B.left s x))) (hf r z).symm
      _ = _ := a.preserves s r _ _
  · intro s r x z
    rfl

/-- For nonempty prescribed pieces, relative realization and one
    automorphism over the exterior extend the entire left block. -/
theorem repair_nonempty [Finite S] [∀ s t, Finite (A.Colour s t)]
    (hn : ∀ F : S → Type v, TriangleNormal A F)
    (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (link : ∀ t, C.FibreLink t)
    (hp : Nonempty (Sigma P₀)) (hq : Nonempty (Sigma Q₀)) :
    ∃ a : Relabelling A, B.Repaired T a := by
  obtain ⟨W,w,hW,hout,hcov⟩ := B.cover hh
  let e := withFrame B.frame w
  let p : Assignment P₀ X := fun s x => B.left s (T.leftIndex s x)
  let q : Assignment Q₀ X := fun s x => B.right s (T.rightIndex s x)
  have hm : DiagramGlue.MixedTriangles e p q T.cross :=
    R.mixed_triangles_of_inclusion level e p q T.cross
      (fun s t r x y z => (B.outside_iff s t r (T.leftIndex s x) (T.rightIndex t y) (e r z)).mpr (hout r z))
      T.inclusion T.leftTriangles T.rightTriangles
  have hcross : ∀ s t x y, ∃ a b, A.colour s t a b = T.cross s t x y := by
    intro s t x y
    obtain ⟨a,b,_,_,_,hc⟩ := T.sign s t x y
    exact ⟨a,b,hc⟩
  obtain ⟨a,ha,hc⟩ := DiagramGlue.move hW T.leftFinite T.rightFinite hn hh hcross hm
  obtain ⟨⟨s₀,x₀⟩⟩ := hp
  obtain ⟨⟨t₀,y₀⟩⟩ := hq
  have hdq : C.Domain t₀ (q t₀ y₀) := B.rightDom _ _
  have hdp : C.Domain s₀ (a.forward s₀ (p s₀ x₀)) := by
    obtain ⟨b,c,hb,hc',_,hbc⟩ := T.sign s₀ t₀ x₀ y₀
    apply ((link t₀).reads s₀ _ _ hdq).mpr
    rw [hc s₀ t₀ x₀ y₀,← hbc]
    exact ((link t₀).reads s₀ b c hc').mp hb
  have newDom (s : S) (x : P s) : C.Domain s (a.forward s (B.left s x)) :=
    (link s₀).transfer C a (B.leftDom s x) (B.leftDom s₀ (T.leftIndex s₀ x₀)) hdp
  let value := C.value s₀ (a.forward s₀ (p s₀ x₀))
  have same (s : S) (x : P s) : C.value s (a.forward s (B.left s x)) = value :=
    same_value_moved C a (B.leftDom s x) (B.leftDom s₀ (T.leftIndex s₀ x₀)) (newDom s x) hdp
      ((B.leftSame s x).trans (B.leftSame s₀ (T.leftIndex s₀ x₀)).symm)
  have hs : Side forward value B.rightValue := by
    have hs' := sign_of_colour (T.sign s₀ t₀ x₀ y₀) hdp hdq (hc s₀ t₀ x₀ y₀)
    change Side forward value (C.value t₀ (B.right t₀ (T.rightIndex t₀ y₀))) at hs'
    rwa [B.rightSame] at hs'
  exact ⟨a,fun s z => ha s (.inl z),newDom,⟨value,same,hs⟩,hc,B.profiles_of_fix a hcov ha⟩

/-- Choose a nonempty interval on the required side of a fixed value. -/
theorem side_interval [NoMinOrder α] [NoMaxOrder α] (forward : Bool) (v : α) :
    ∃ lo hi : α, lo < hi ∧ ∀ x, lo < x → x < hi → Side forward x v := by
  cases forward
  · obtain ⟨lo,hlo⟩ := exists_gt v
    obtain ⟨hi,hhi⟩ := exists_gt lo
    exact ⟨lo,hi,hhi,fun x hl _ => lt_trans hlo hl⟩
  · obtain ⟨hi,hhi⟩ := exists_lt v
    obtain ⟨lo,hlo⟩ := exists_lt hi
    exact ⟨lo,hi,hlo,fun x _ hh => lt_trans hh hhi⟩

/-- With an empty prescribed piece there are no prescribed cross edges.
    Move the left block to an interval on the requested side of the actual
    right block, over the enlarged exterior alone. The right block is not
    part of the frame used for placement. -/
theorem repair_empty [Finite S] [∀ s t, Finite (A.Colour s t)]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    (hn : ∀ F : S → Type v, TriangleNormal A F)
    (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {ref : S} (link : C.FibreLink ref) (htri : C.TriangleFreedom ref)
    (d : A.Colour ref ref) (hd : C.Forward d) (menu : C.SafeMenu d)
    (dense : ∀ l r : α, l < r → ∃ x, C.Domain ref x ∧ l < C.value ref x ∧ C.value ref x < r)
    (he : ¬ Nonempty (Sigma P₀) ∨ ¬ Nonempty (Sigma Q₀)) :
    ∃ a : Relabelling A, B.Repaired T a := by
  classical
  obtain ⟨W,w,hW,hout,hcov⟩ := B.cover hh
  let e := withFrame B.frame w
  obtain ⟨lo,hi,hlo,hside⟩ := side_interval forward B.rightValue
  obtain ⟨l,hl⟩ := exists_lt (min B.leftValue lo)
  obtain ⟨r,hr⟩ := exists_gt (max B.leftValue hi)
  let : Finite (Sigma P) := B.leftFinite.to_finite
  let : Fintype (Sigma P) := Fintype.ofFinite _
  let enc := Fintype.equivFin (Sigma P)
  let I := ULift.{v} (Fin (Fintype.card (Sigma P)))
  let idx (i : I) := enc.symm i.down
  let typ (i : I) := (idx i).1
  let pts (i : I) : X (typ i) := B.left (idx i).1 (idx i).2
  let Blocks := ULift.{v} Unit
  let grp (_ : I) : Blocks := ⟨()⟩
  let pos (_ : Blocks) := B.leftValue
  have hinj : Function.Injective pos := fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ _ => rfl
  obtain ⟨a,ha,hplaced⟩ := C.place_in_gap e hW link hn hh htri d hd (menu.over C e) dense
    typ pts grp pos (fun _ => B.leftDom _ _) (fun _ => B.leftSame _ _) hinj l r (fun _ => lo) (fun _ => hi)
    (fun _ => ⟨lt_of_lt_of_le hl (min_le_left _ _),lt_of_le_of_lt (le_max_left _ _) hr⟩)
    (fun _ => ⟨le_of_lt (lt_of_lt_of_le hl (min_le_right _ _)),hlo,le_of_lt (lt_of_le_of_lt (le_max_right _ _) hr)⟩)
    (fun _ _ h => (lt_irrefl _ h).elim) (fun t z hz => (hout t z hz).elim)
  have placed (s : S) (x : P s) : C.Domain s (a.forward s (B.left s x)) ∧
      lo < C.value s (a.forward s (B.left s x)) ∧ C.value s (a.forward s (B.left s x)) < hi := by
    let i : I := ⟨enc ⟨s,x⟩⟩
    let Good (z : Sigma P) := C.Domain z.1 (a.forward z.1 (B.left z.1 z.2)) ∧
      lo < C.value z.1 (a.forward z.1 (B.left z.1 z.2)) ∧
      C.value z.1 (a.forward z.1 (B.left z.1 z.2)) < hi
    have h : Good (idx i) := hplaced i
    have hidx : idx i = ⟨s,x⟩ := enc.symm_apply_apply _
    rw [hidx] at h
    exact h
  obtain ⟨⟨s₀,x₀⟩⟩ := B.leftNonempty
  let value := C.value s₀ (a.forward s₀ (B.left s₀ x₀))
  have same (s : S) (x : P s) : C.value s (a.forward s (B.left s x)) = value :=
    same_value_moved C a (B.leftDom s x) (B.leftDom s₀ x₀) (placed s x).1 (placed s₀ x₀).1
      ((B.leftSame s x).trans (B.leftSame s₀ x₀).symm)
  refine ⟨a,fun s z => ha s (.inl z),fun s x => (placed s x).1,
    ⟨value,same,hside value (placed s₀ x₀).2.1 (placed s₀ x₀).2.2⟩,?_,B.profiles_of_fix a hcov ha⟩
  intro s t x y
  exact (he.elim (fun h => h ⟨⟨s,x⟩⟩) (fun h => h ⟨⟨t,y⟩⟩)).elim

/-- The two-block repair, including the empty-piece cases, with explicit
    geometric placement inputs. -/
theorem repair [Finite S] [∀ s t, Finite (A.Colour s t)]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    (hn : ∀ F : S → Type v, TriangleNormal A F)
    (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (link : ∀ t, C.FibreLink t) {ref : S} (htri : C.TriangleFreedom ref)
    (d : A.Colour ref ref) (hd : C.Forward d) (menu : C.SafeMenu d)
    (dense : ∀ l r : α, l < r → ∃ x, C.Domain ref x ∧ l < C.value ref x ∧ C.value ref x < r) :
    ∃ a : Relabelling A, B.Repaired T a := by
  classical
  by_cases hp : Nonempty (Sigma P₀)
  · by_cases hq : Nonempty (Sigma Q₀)
    · exact B.repair_nonempty T hn hh link hp hq
    · exact B.repair_empty T hn hh (link ref) htri d hd menu dense (Or.inr hq)
  · exact B.repair_empty T hn hh (link ref) htri d hd menu dense (Or.inl hp)

/-- The selected sign holds on every pair of actual representatives. -/
theorem repaired_sign {a : Relabelling A} (h : B.Repaired T a) (s t : S) (x : P s) (y : Q t) :
    SignRealized C forward (A.colour s t (a.forward s (B.left s x)) (B.right t y)) := by
  obtain ⟨z,hz,hs⟩ := h.2.2.1
  refine ⟨_,_,h.2.1 s x,B.rightDom t y,?_,rfl⟩
  rw [hz s x,B.rightSame t y]
  exact hs

/-- Inclusion on the converse colours follows without a new profile test. -/
theorem repaired_converse {a : Relabelling A} (h : B.Repaired T a) (s t : S) (x : P s) (y : Q t) :
    R.Includes level (A.colour t s (B.right t y) (B.left s x))
      (A.colour t s (B.right t y) (a.forward s (B.left s x))) := by
  rw [A.colour_converse s t (B.left s x) (B.right t y),
    A.colour_converse s t (a.forward s (B.left s x)) (B.right t y)]
  exact R.includes_converse level ⟨B.left s x,B.right t y,rfl⟩ (h.2.2.2.2 s t x y)

/-- Maximality is measured among actually realized strict colours, allowing
    either orientation in the same component. -/
def Maximal {s t : S} (c : A.Colour s t) : Prop :=
  ∀ d : A.Colour s t, (∃ b : Bool, SignRealized C b d) → R.Includes level c d → R.Includes level d c

theorem repaired_maximal {a : Relabelling A} (h : B.Repaired T a)
    (s t : S) (x : P s) (y : Q t)
    (hm : Maximal (C := C) (R := R) (level := level) (A.colour s t (B.left s x) (B.right t y))) :
    R.Includes level (A.colour s t (a.forward s (B.left s x)) (B.right t y))
      (A.colour s t (B.left s x) (B.right t y)) :=
  hm _ ⟨forward,B.repaired_sign T h s t x y⟩ (h.2.2.2.2 s t x y)

/-- A repair with no prescribed cross edges implements a sign change. -/
def emptyPrescription (forward : Bool) : B.Prescription (fun _ => ULift.{v} Empty) (fun _ => ULift.{v} Empty) forward where
  leftIndex := fun _ x => nomatch x.down
  rightIndex := fun _ x => nomatch x.down
  leftFinite := ⟨[],by rintro ⟨s,⟨x⟩⟩; cases x⟩
  rightFinite := ⟨[],by rintro ⟨s,⟨x⟩⟩; cases x⟩
  cross := fun _ _ x _ => nomatch x.down
  inclusion := by intro s t x y; cases x.down
  sign := by intro s t x y; cases x.down
  leftTriangles := by intro s t r x y z; cases x.down
  rightTriangles := by intro s t r x y z; cases x.down

theorem change_sign [Finite S] [∀ s t, Finite (A.Colour s t)]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    (forward : Bool) (hn : ∀ F : S → Type v, TriangleNormal A F)
    (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {ref : S} (link : C.FibreLink ref) (htri : C.TriangleFreedom ref)
    (d : A.Colour ref ref) (hd : C.Forward d) (menu : C.SafeMenu d)
    (dense : ∀ l r : α, l < r → ∃ x, C.Domain ref x ∧ l < C.value ref x ∧ C.value ref x < r) :
    ∃ a : Relabelling A, B.Repaired (B.emptyPrescription forward) a :=
  B.repair_empty _ hn hh link htri d hd menu dense (Or.inl (by rintro ⟨⟨s,⟨x⟩⟩⟩; cases x))

end BlockPair
end NspFormalization.TwoBlockRepair
