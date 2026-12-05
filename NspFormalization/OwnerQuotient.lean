import NspFormalization.CutChain
import Mathlib.Data.Fintype.Prod

namespace NspFormalization.PacketSwaps.Packet
open PacketSwaps BinaryExtraction CoordinateCharts
open CoordinateCharts.Coordinate (HasNAEObstruction)
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette S X} {s : S}

variable (P : PacketSwaps.Packet A s)

def setoid : Setoid (X s) where
  r := P.Domain
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · intro x y h
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (by rw [h,P.involutive])
    · intro x y z hxy hyz
      rcases hxy with rfl | hxy
      · exact hyz
      · rcases hyz with rfl | hyz
        · exact Or.inr hxy
        · exact Or.inl (by rw [hyz,hxy,P.involutive])

abbrev Owner := Quotient P.setoid

def owner : X s → P.Owner := Quotient.mk P.setoid

theorem owner_eq_iff (x y : X s) : P.owner x = P.owner y ↔ P.Domain x y :=
  ⟨fun h => Quotient.exact h, fun h => @Quotient.sound _ P.setoid x y h⟩

theorem owner_onto : Function.Surjective P.owner := Quotient.mk_surjective

abbrev External := {c : A.Colour s s // c ≠ A.identity s ∧ c ≠ P.m}
abbrev Colour := Option P.External

noncomputable def read (c : A.Colour s s) : P.Colour := by
  classical
  exact if h : c ≠ A.identity s ∧ c ≠ P.m then some ⟨c,h⟩ else none

def fine : P.Colour → A.Colour s s
  | none => A.identity s
  | some c => c.val

@[simp] theorem read_none (c : A.Colour s s) : P.read c = none ↔ c = A.identity s ∨ c = P.m := by
  classical
  unfold read
  split <;> simp_all
  by_cases he : c = A.identity s
  · exact Or.inl he
  · exact Or.inr (by tauto)

@[simp] theorem read_identity : P.read (A.identity s) = none := (P.read_none _).mpr (Or.inl rfl)
@[simp] theorem read_mate : P.read P.m = none := (P.read_none _).mpr (Or.inr rfl)

@[simp] theorem read_fine (c : P.Colour) : P.read (P.fine c) = c := by
  classical
  cases c with
  | none => exact P.read_identity
  | some c => simp [read,fine,c.property]

theorem fine_read (c : A.Colour s s) (h : c ≠ P.m) : P.fine (P.read c) = c := by
  classical
  unfold read
  split
  · rfl
  · rename_i hn
    have he : c = A.identity s := by by_contra hn'; exact hn ⟨hn',h⟩
    exact he.symm

theorem finite_colours [Finite (A.Colour s s)] : Finite P.Colour :=
  Finite.of_surjective P.read (fun c => ⟨P.fine c,P.read_fine c⟩)

theorem read_actual_none (x y : X s) : P.read (A.colour s s x y) = none ↔ P.Domain x y :=
  (P.read_none _).trans (P.domain_iff x y).symm

variable (hh : (full A).EdgeTransitive) (hno : ¬ HasNAEObstruction A)
include hh hno

theorem read_left (x x' y : X s) (h : P.Domain x x') :
    P.read (A.colour s s x y) = P.read (A.colour s s x' y) := by
  rcases h with rfl | rfl
  · rfl
  by_cases hd : P.Domain x y
  · have hm : P.Domain (P.mate x) y := P.setoid.iseqv.trans (P.setoid.iseqv.symm (show P.Domain x (P.mate x) from Or.inr rfl)) hd
    rw [(P.read_actual_none _ _).mpr hd,(P.read_actual_none _ _).mpr hm]
  · rw [P.external_left hh hno hd]

theorem read_right (x y y' : X s) (h : P.Domain y y') :
    P.read (A.colour s s x y) = P.read (A.colour s s x y') := by
  rcases h with rfl | rfl
  · rfl
  by_cases hd : P.Domain x y
  · rw [(P.read_actual_none _ _).mpr hd,(P.read_actual_none _ _).mpr (P.mate_domain hd)]
  · rw [P.external_right hh hno hd]

noncomputable def qcolour : P.Owner → P.Owner → P.Colour :=
  Quotient.lift₂ (fun x y => P.read (A.colour s s x y))
    (fun x y x' y' hx hy => (P.read_left hh hno x x' y hx).trans (P.read_right hh hno x' y y' hy))

@[simp] theorem qcolour_owner (x y : X s) :
    P.qcolour hh hno (P.owner x) (P.owner y) = P.read (A.colour s s x y) := rfl

theorem qcolour_identity (a b : P.Owner) : P.qcolour hh hno a b = none ↔ a = b := by
  induction a,b using Quotient.inductionOn₂ with
  | _ x y => exact (P.read_actual_none x y).trans (P.owner_eq_iff x y).symm

noncomputable def representative (a : P.Owner) : X s := Classical.choose (P.owner_onto a)
omit hh hno in
@[simp] theorem owner_representative (a : P.Owner) : P.owner (P.representative a) = a :=
  Classical.choose_spec (P.owner_onto a)

omit hh hno in
theorem countable_owners [Countable (X s)] : Countable P.Owner := by
  apply Function.Injective.countable (f := P.representative)
  intro x y he
  simpa only [P.owner_representative] using congrArg P.owner he

theorem fine_qcolour (a b : P.Owner) :
    P.fine (P.qcolour hh hno a b) = A.colour s s (P.representative a) (P.representative b) := by
  by_cases he : a = b
  · subst b
    rw [(P.qcolour_identity hh hno a a).mpr rfl]
    exact ((A.identity_iff _ _ _).mpr rfl).symm
  · have hn : A.colour s s (P.representative a) (P.representative b) ≠ P.m := by
      intro hm
      apply he
      rw [← P.owner_representative a,← P.owner_representative b,P.owner_eq_iff]
      exact Or.inr ((P.reads _ _).mp hm)
    calc
      _ = P.fine (P.qcolour hh hno (P.owner (P.representative a)) (P.owner (P.representative b))) := by rw [P.owner_representative,P.owner_representative]
      _ = _ := P.fine_read _ hn

noncomputable def ownerPalette : Palette Unit (fun _ => P.Owner) where
  Colour _ _ := P.Colour
  colour _ _ := P.qcolour hh hno
  identity _ := none
  identity_iff _ := P.qcolour_identity hh hno
  converse _ _ c := P.read (A.converse s s (P.fine c))
  colour_converse _ _ a b := by
    rw [P.fine_qcolour hh hno,← A.colour_converse]
    rw [← P.qcolour_owner hh hno,P.owner_representative,P.owner_representative]

noncomputable def coordinate : Coordinate A s (P.ownerPalette hh hno) where
  value := P.owner
  onto := P.owner_onto
  read := P.read
  reads := P.qcolour_owner hh hno
  lift_edges a b c d h := by
    refine ⟨P.representative a,P.representative b,P.representative c,P.representative d,
      P.owner_representative _,P.owner_representative _,P.owner_representative _,P.owner_representative _,?_⟩
    rw [← P.fine_qcolour hh hno,← P.fine_qcolour hh hno]
    exact congrArg P.fine h

theorem external_readback {x y : X s} (h : P.owner x ≠ P.owner y) :
    P.fine (P.qcolour hh hno (P.owner x) (P.owner y)) = A.colour s s x y := by
  rw [P.qcolour_owner]
  apply P.fine_read
  intro hm
  exact h ((P.owner_eq_iff _ _).mpr (Or.inr ((P.reads _ _).mp hm)))

omit hh hno in
theorem fine_none (c : P.Colour) : P.fine c = A.identity s ↔ c = none := by
  cases c with
  | none => simp [fine]
  | some c => simp [fine,c.property.1]

end NspFormalization.PacketSwaps.Packet

namespace NspFormalization.OwnerQuotient
open PacketSwaps BinaryExtraction CoordinateCharts
open CoordinateCharts.Coordinate (HasNAEObstruction)
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette S X} {s : S}

/-- Put a single index type on one real sort and no indices on the others. -/
abbrev Only (s : S) (I : Type v) (t : S) := I × OrderPlacement.RefSlot.{u,v} s t

def slot (i : Type v) (x : i) : Only s i s := (x,⟨⟨rfl⟩⟩)

def onlyAssignment {I : Type v} (f : I → X s) : Assignment (Only s I) X :=
  fun _ x => x.2.down.down ▸ f x.1

@[simp] theorem onlyAssignment_slot {I : Type v} (f : I → X s) (x : I) :
    onlyAssignment f s (slot I x) = f x := rfl

def onlyLabels {I : Type v} (d : I → I → A.Colour s s) : Labels A (Only s I) :=
  fun t r x y => by
    have ht := x.2.down.down
    have hr := y.2.down.down
    subst t; subst r
    exact d x.1 y.1

@[simp] theorem onlyLabels_slot {I : Type v} (d : I → I → A.Colour s s) (x y : I) :
    onlyLabels d s s (slot I x) (slot I y) = d x y := rfl

theorem only_finite {I : Unit → Type v} (h : FiniteFamily I) : FiniteFamily (Only s (I ())) := by
  obtain ⟨xs,hxs⟩ := h
  let embed : Sigma I → Sigma (Only s (I ())) := fun x => by
    rcases x with ⟨t,i⟩; cases t; exact ⟨s,slot _ i⟩
  refine ⟨xs.map embed,?_⟩
  rintro ⟨t,i,⟨⟨e⟩⟩⟩
  subst t
  exact List.mem_map_of_mem (f := embed) (hxs ⟨(),i⟩)

theorem only_injective {I : Type v} (f : I → X s) (hf : Function.Injective f) :
    ∀ t (x y : Only s I t), onlyAssignment f t x = onlyAssignment f t y → x = y := by
  rintro t ⟨x,⟨⟨h⟩⟩⟩ ⟨y,⟨⟨h'⟩⟩⟩ he
  subst t
  change f x = f y at he
  rw [hf he]

theorem only_preserves {I : Type v} (f g : I → X s)
    (h : ∀ x y, A.colour s s (f x) (f y) = A.colour s s (g x) (g y)) :
    ∀ t r (x : Only s I t) (y : Only s I r),
      A.colour t r (onlyAssignment f t x) (onlyAssignment f r y) =
      A.colour t r (onlyAssignment g t x) (onlyAssignment g r y) := by
  rintro t r ⟨x,⟨⟨h⟩⟩⟩ ⟨y,⟨⟨h'⟩⟩⟩
  subst t; subst r
  exact h x y

variable (P : PacketSwaps.Packet A s) (hh : (full A).EdgeTransitive) (hno : ¬ HasNAEObstruction A)

/-- Every separated quotient diagram has a separated fine diagram: choose
    one representative per owner in each triangle witness. -/
theorem fine_admissible {I : Unit → Type v} {d : Labels (P.ownerPalette hh hno) I}
    (hd : Admissible (P.ownerPalette hh hno) d) :
    Admissible A (onlyLabels (fun x y : I () => P.fine (d () () x y))) := by
  constructor
  · rintro t ⟨x,⟨⟨h⟩⟩⟩
    subst t
    change P.fine (d () () x x) = A.identity s
    rw [hd.diagonal () x]
    rfl
  · rintro t r ⟨x,⟨⟨h⟩⟩⟩ ⟨y,⟨⟨h'⟩⟩⟩
    subst t; subst r
    obtain ⟨a,b,c,hab,_,_⟩ := hd.triangles () () () x y y
    have hba := hd.converse () () x y
    change P.qcolour hh hno a b = d () () x y at hab
    have hr : d () () y x = P.qcolour hh hno b a := by
      rw [hba,← hab]
      exact ((P.ownerPalette hh hno).colour_converse () () a b).symm
    change P.fine (d () () y x) = A.converse s s (P.fine (d () () x y))
    rw [hr,← hab,P.fine_qcolour hh hno,P.fine_qcolour hh hno]
    exact A.colour_converse s s _ _
  · rintro t r k ⟨x,⟨⟨h⟩⟩⟩ ⟨y,⟨⟨h'⟩⟩⟩ ⟨z,⟨⟨h''⟩⟩⟩
    subst t; subst r; subst k
    obtain ⟨a,b,c,hab,hbc,hac⟩ := hd.triangles () () () x y z
    refine ⟨P.representative a,P.representative b,P.representative c,?_⟩
    change A.colour s s _ _ = P.fine (d () () x y) ∧
      A.colour s s _ _ = P.fine (d () () y z) ∧ A.colour s s _ _ = P.fine (d () () x z)
    exact ⟨(P.fine_qcolour hh hno a b).symm.trans (congrArg P.fine hab),
      (P.fine_qcolour hh hno b c).symm.trans (congrArg P.fine hbc),
      (P.fine_qcolour hh hno a c).symm.trans (congrArg P.fine hac)⟩

theorem fine_separates {I : Unit → Type v} {d : Labels (P.ownerPalette hh hno) I}
    (hs : Separates (P.ownerPalette hh hno) d) :
    Separates A (onlyLabels (fun x y : I () => P.fine (d () () x y))) := by
  rintro t ⟨x,⟨⟨h⟩⟩⟩ ⟨y,⟨⟨h'⟩⟩⟩
  subst t
  change P.fine (d () () x y) = A.identity s ↔ slot _ x = slot _ y
  exact (P.fine_none (d () () x y)).trans ((hs () x y).trans ⟨fun h => congrArg (slot _) h,fun h => congrArg Prod.fst h⟩)

theorem triangleNormal (hn : ∀ I : S → Type v, TriangleNormal A I) (I : Unit → Type v) :
    TriangleNormal (P.ownerPalette hh hno) I := by
  intro d hf hd hs
  obtain ⟨f,hf'⟩ := hn (Only s (I ())) (onlyLabels (fun x y => P.fine (d () () x y)))
    (only_finite hf) (fine_admissible P hh hno hd) (fine_separates P hh hno hs)
  let g : Assignment I (fun _ => P.Owner) := fun t x => by cases t; exact P.owner (f s (slot _ x))
  refine ⟨g,?_⟩
  intro t r x y
  cases t; cases r
  change P.qcolour hh hno (P.owner (f s (slot _ x))) (P.owner (f s (slot _ y))) = d () () x y
  rw [P.qcolour_owner, hf' s s (slot _ x) (slot _ y),onlyLabels_slot]
  exact P.read_fine (d () () x y)

theorem homogeneous (hhom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (I : Unit → Type v) : ExtendsFiniteIsomorphisms (P.ownerPalette hh hno) I := by
  intro hf f g hi hj hcol
  let fl (x : I ()) := P.representative (f () x)
  let gl (x : I ()) := P.representative (g () x)
  have hfl : Function.Injective fl := fun x y h => hi () x y (by simpa [fl] using congrArg P.owner h)
  have hgl : Function.Injective gl := fun x y h => hj () x y (by simpa [gl] using congrArg P.owner h)
  have hfg (x y : I ()) : A.colour s s (fl x) (fl y) = A.colour s s (gl x) (gl y) := by
    change A.colour s s (P.representative (f () x)) (P.representative (f () y)) = _
    rw [← P.fine_qcolour hh hno,show gl x = P.representative (g () x) from rfl,show gl y = P.representative (g () y) from rfl,← P.fine_qcolour hh hno]
    exact congrArg P.fine (hcol () () x y)
  obtain ⟨a,ha⟩ := hhom (Only s (I ())) (only_finite hf) (onlyAssignment fl) (onlyAssignment gl)
    (only_injective fl hfl) (only_injective gl hgl) (only_preserves fl gl hfg)
  let Q := P.coordinate hh hno
  refine ⟨Q.inducedAction a,?_⟩
  intro t x
  cases t
  have he := congrArg P.owner (ha s (slot _ x))
  rw [onlyAssignment_slot,onlyAssignment_slot] at he
  change P.owner (a.forward s (P.representative (f () x))) = P.owner (P.representative (g () x)) at he
  change Q.actionMap a (f () x) = g () x
  have eq : Q.value (P.representative (f () x)) = f () x := P.owner_representative _
  rw [← eq,Q.actionMap_eq]
  exact he.trans (P.owner_representative _)

/-- The full inverse image of a quotient colour-invariant class is a fine list-domain. -/
def classList (E : Setoid P.Owner) (c : A.Colour s s) : Prop :=
  ∃ x y : X s, E.r (P.owner x) (P.owner y) ∧ A.colour s s x y = c

theorem classList_iff (E : Setoid P.Owner)
    (hE : CutGeometry.ColourInvariant (P.qcolour hh hno) E) (x y : X s) :
    classList P E (A.colour s s x y) ↔ E.r (P.owner x) (P.owner y) := by
  constructor
  · rintro ⟨a,b,hab,hcol⟩
    apply (hE (P.owner a) (P.owner b) (P.owner x) (P.owner y) ?_).mp hab
    rw [P.qcolour_owner,P.qcolour_owner,hcol]
  · intro h; exact ⟨x,y,h,rfl⟩

/-- Finite quotient classes have finite real preimages, even though no
    distinguished choice of packet endpoint is invariant. -/
theorem finite_classList (E : Setoid P.Owner)
    (hE : CutGeometry.ColourInvariant (P.qcolour hh hno) E) (o : X s)
    [Finite {a : P.Owner // E.r (P.owner o) a}] :
    Finite {x : X s // classList P E (A.colour s s o x)} := by
  classical
  let C := {a : P.Owner // E.r (P.owner o) a}
  let : Finite C := inferInstanceAs (Finite {a : P.Owner // E.r (P.owner o) a})
  let : Fintype C := Fintype.ofFinite C
  let : Finite (C × Bool) := Finite.of_fintype _
  let lift (a : C × Bool) : X s := if a.2 then P.mate (P.representative a.1.val) else P.representative a.1.val
  have hown (a : C × Bool) : P.owner (lift a) = a.1.val := by
    unfold lift
    split
    · exact ((P.owner_eq_iff _ _).mpr (Or.inr (P.involutive _).symm)).trans (P.owner_representative _)
    · exact P.owner_representative _
  let f (a : C × Bool) : {x : X s // classList P E (A.colour s s o x)} :=
    ⟨lift a,(classList_iff P hh hno E hE o (lift a)).mpr (by rw [hown]; exact a.1.property)⟩
  apply Finite.of_surjective f
  intro x
  let a : C := ⟨P.owner x.val,(classList_iff P hh hno E hE o x.val).mp x.property⟩
  have he : P.owner (P.representative a.val) = P.owner x.val := P.owner_representative _
  rcases (P.owner_eq_iff _ _).mp he with he | he
  · exact ⟨(a,false), Subtype.ext (by change lift (a,false) = x.val; simp [lift,he])⟩
  · exact ⟨(a,true), Subtype.ext (by change lift (a,true) = x.val; simp [lift,he])⟩

/-- A nontrivial finite class of the owner quotient would give at least three
    actual real points in one finite list-domain, an excluded obstruction. -/
theorem finite_owner_class_singleton (E : Setoid P.Owner)
    (hE : CutGeometry.ColourInvariant (P.qcolour hh hno) E)
    (hnc : ¬ LargeSections.HasColouringObstruction A) (a b : P.Owner)
    [Finite {c : P.Owner // E.r a c}] (hab : E.r a b) : a = b := by
  classical
  by_contra hne
  let o := P.representative a
  let p := P.representative b
  have ho : P.owner o = a := P.owner_representative _
  have hp : P.owner p = b := P.owner_representative _
  have hm : P.owner (P.mate o) = a := ((P.owner_eq_iff o (P.mate o)).mpr (Or.inr rfl)).symm.trans ho
  let L := classList P E
  let : Finite {c : P.Owner // E.r (P.owner o) c} := by rw [ho]; infer_instance
  let : Finite {x : X s // L (A.colour s s o x)} := finite_classList P hh hno E hE o
  have hmem (x : X s) (h : E.r a (P.owner x)) : L (A.colour s s o x) :=
    (classList_iff P hh hno E hE _ _).mpr (ho ▸ h)
  let x : {x : X s // L (A.colour s s o x)} := ⟨o,hmem o (by rw [ho]; exact E.iseqv.refl _)⟩
  let y : {x : X s // L (A.colour s s o x)} := ⟨P.mate o,hmem (P.mate o) (by rw [hm]; exact E.iseqv.refl _)⟩
  let z : {x : X s // L (A.colour s s o x)} := ⟨p,hmem p (by rw [hp]; exact hab)⟩
  apply hnc
  apply LargeSections.obstruction_of_three_points o L x y z
  · intro he; exact P.fixed_free o (congrArg Subtype.val he).symm
  · intro he; exact hne (hm.symm.trans ((congrArg (fun q => P.owner q.val) he).trans hp))
  · intro he; exact hne (ho.symm.trans ((congrArg (fun q => P.owner q.val) he).trans hp))

theorem recurrent (hrec : ∀ x y : X s, ∃ n, DirectedWalks.Directed
      (fun a b => A.colour s s a b = A.colour s s x y) y n x) :
    ∀ a b : P.Owner, ∃ n, DirectedWalks.Directed
      (fun x y => P.qcolour hh hno x y = P.qcolour hh hno a b) b n a := by
  intro a b
  obtain ⟨x,rfl⟩ := P.owner_onto a
  obtain ⟨y,rfl⟩ := P.owner_onto b
  obtain ⟨n,h⟩ := hrec x y
  exact ⟨n,h.map P.owner (fun z w hz => by rw [P.qcolour_owner,P.qcolour_owner,hz])⟩

omit hh hno in
def pullback (E : Setoid P.Owner) : Setoid (X s) where
  r x y := E.r (P.owner x) (P.owner y)
  iseqv := ⟨fun x => E.iseqv.refl (P.owner x),fun h => E.iseqv.symm h,fun h g => E.iseqv.trans h g⟩

theorem pullback_invariant (E : Setoid P.Owner)
    (hE : CutGeometry.ColourInvariant (P.qcolour hh hno) E) :
    CutGeometry.ColourInvariant (A.colour s s) (pullback P E) := by
  intro x y z w h
  apply hE
  rw [P.qcolour_owner,P.qcolour_owner,h]

/-- The quotient of a restricted cut class has exactly the same section
    before and after pulling its two cuts back to real points. -/
noncomputable def sectionLift (F E : Setoid P.Owner) (o : X s) :
    Quotient (Coordinate.restrictedSetoid F E (P.owner o)) →
    Quotient (Coordinate.restrictedSetoid (pullback P F) (pullback P E) o) := by
  let rep (x : CutGeometry.CutClass E (P.owner o)) : CutGeometry.CutClass (pullback P E) o :=
    ⟨P.representative x.val,by change E.r (P.owner o) (P.owner (P.representative x.val)); rw [P.owner_representative]; exact x.property⟩
  exact Quotient.lift (fun x => Quotient.mk _ (rep x)) (by
    intro x y h
    apply Quotient.sound
    change F.r (P.owner (P.representative x.val)) (P.owner (P.representative y.val))
    rw [P.owner_representative,P.owner_representative]
    exact h)

theorem sectionLift_surjective (F E : Setoid P.Owner) (o : X s) :
    Function.Surjective (sectionLift P F E o) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    let y : CutGeometry.CutClass E (P.owner o) := ⟨P.owner x.val,x.property⟩
    refine ⟨Quotient.mk _ y,?_⟩
    apply Quotient.sound
    change F.r (P.owner (P.representative (P.owner x.val))) (P.owner x.val)
    rw [P.owner_representative]
    exact F.iseqv.refl _

/-- Excluding the actual fine obstructions removes every proper finite
    section of the owner quotient, not just finite equivalence classes. -/
theorem noFiniteSections (hfree : CutChain.ObstructionFree A)
    (ha : CutGeometry.PointAlign (A.colour s s)) : Coordinate.NoFiniteSections (P.ownerPalette hh hno) := by
  intro F E hF hE href o hf a b
  by_contra hn
  let r := P.representative o
  let F' := pullback P F
  let E' := pullback P E
  have hFinv : CutGeometry.ColourInvariant (A.colour s s) F' := pullback_invariant P hh hno F hF
  have hEinv : CutGeometry.ColourInvariant (A.colour s s) E' := pullback_invariant P hh hno E hE
  have href' : CutGeometry.Refines F' E' := fun x y h => href (P.owner x) (P.owner y) h
  have hstrict : ¬ CutGeometry.Refines E' F' := by
    intro h
    apply hn
    have he : E.r a.val b.val := E.iseqv.trans (E.iseqv.symm a.property) b.property
    have he' : E'.r (P.representative a.val) (P.representative b.val) := by
      change E.r (P.owner (P.representative a.val)) (P.owner (P.representative b.val))
      simpa only [P.owner_representative] using he
    have h' := h _ _ he'
    change F.r (P.owner (P.representative a.val)) (P.owner (P.representative b.val)) at h'
    simpa only [P.owner_representative] using h'
  let : Finite (Quotient (Coordinate.restrictedSetoid F E (P.owner r))) := by
    rw [show P.owner r = o from P.owner_representative _]
    exact hf
  let : Finite (Quotient (Coordinate.restrictedSetoid F' E' r)) :=
    Finite.of_surjective (sectionLift P F E r) (sectionLift_surjective P F E r)
  obtain ⟨heq,_⟩ := CutChain.finite_section hfree F' E' hFinv hEinv ha href' hstrict r
  have hm : F'.r r (P.mate r) := by
    change F.r (P.owner r) (P.owner (P.mate r))
    rw [(P.owner_eq_iff r (P.mate r)).mpr (Or.inr rfl)]
    exact F.iseqv.refl _
  exact P.fixed_free r ((heq _ _).mp hm).symm

end NspFormalization.OwnerQuotient

namespace NspFormalization.OwnerQuotient
open PacketSwaps BinaryExtraction CoordinateCharts.Coordinate
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette S X} {s t : S}

section Involutions
variable {K : Type w}

def SingleMove (f : K → K) : Prop := ∀ p q, f p ≠ p → f q ≠ q → q = p ∨ q = f p

def Joint (f g : K → K) (p q : K) : Prop :=
  q = p ∨ q = f p ∨ q = g p ∨ q = f (g p)

/-- Commuting involutions with a single moved pair at the left endpoint
    have joint orbits of size at most two. -/
theorem joint_two (f g : K → K) (hf : Function.Involutive f)
    (hg : Function.Involutive g) (hc : Function.Commute f g) (hs : SingleMove f) (p : K) :
    ∃ r : K, ∀ q, Joint f g p q → q = p ∨ q = r := by
  by_cases he : f p = p
  · refine ⟨g p,?_⟩
    have he' : f (g p) = g p := (hc p).trans (congrArg g he)
    intro q hq
    rcases hq with h | h | h | h <;> simp [h,he,he']
  · refine ⟨f p,?_⟩
    have hmove : f (g p) ≠ g p := by
      intro h; exact he (hg.injective ((hc p).symm.trans h))
    rcases hs p (g p) he hmove with h | h
    · intro q hq
      rcases hq with hq | hq | hq | hq <;> simp [hq,h]
    · intro q hq
      rcases hq with hq | hq | hq | hq <;> simp [hq,h,hf p]

end Involutions

/-- A missing packet means that this endpoint has a singleton fibre. -/
abbrev Endpoint (A : Palette S X) (s : S) := Option (PacketSwaps.Packet A s)

def step (e : Endpoint A s) : X s → X s :=
  match e with | none => id | some P => P.mate

theorem step_involutive (e : Endpoint A s) : Function.Involutive (step e) := by
  cases e with
  | none => intro x; rfl
  | some P => exact P.involutive

theorem step_relabel (e : Endpoint A s) (a : Relabelling A) (x : X s) :
    a.forward s (step e x) = step e (a.forward s x) := by
  cases e with
  | none => rfl
  | some P => exact P.mate_relabel a x

def fibre (e : Endpoint A s) (x y : X s) : Prop := y = x ∨ y = step e x

def fibreSetoid (e : Endpoint A s) : Setoid (X s) where
  r := fibre e
  iseqv := by
    refine ⟨fun x => Or.inl rfl,?_,?_⟩
    · intro x y h
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (by rw [h,step_involutive e])
    · intro x y z hxy hyz
      rcases hxy with rfl | hxy
      · exact hyz
      · rcases hyz with rfl | hyz
        · exact Or.inr hxy
        · exact Or.inl (by rw [hyz,hxy,step_involutive e])

abbrev EndpointOwner (e : Endpoint A s) := Quotient (fibreSetoid e)

def endpointOwner (e : Endpoint A s) : X s → EndpointOwner e := Quotient.mk _

theorem endpointOwner_eq_iff (e : Endpoint A s) (x y : X s) :
    endpointOwner e x = endpointOwner e y ↔ fibre e x y :=
  ⟨fun h => Quotient.exact h,fun h => @Quotient.sound _ (fibreSetoid e) x y h⟩

noncomputable def leftSwap (e : Endpoint A s) (hh : (full A).EdgeTransitive) : A.Colour s t → A.Colour s t :=
  match e with | none => id | some P => P.swap hh

theorem left_actual (e : Endpoint A s) (hh : (full A).EdgeTransitive) (x : X s) (y : X t) :
    leftSwap e hh (A.colour s t x y) = A.colour s t (step e x) y := by
  cases e with
  | none => rfl
  | some P => exact P.swap_actual hh x y

theorem left_involutive (e : Endpoint A s) (hh : (full A).EdgeTransitive) :
    Function.Involutive (leftSwap (t := t) e hh) := by
  cases e with
  | none => intro p; rfl
  | some P => exact P.swap_involutive hh

theorem left_fixed_unrealized (e : Endpoint A s) (hh : (full A).EdgeTransitive) (p : A.Colour s t)
    (h : ¬ PacketSwaps.Packet.Realized (A := A) p) : leftSwap e hh p = p := by
  cases e with
  | none => rfl
  | some P => by_contra hn; exact h (P.moved_realized hh hn)

theorem left_single (e : Endpoint A s) (hh : (full A).EdgeTransitive) (hno : ¬ HasNAEObstruction A) :
    SingleMove (leftSwap (t := t) e hh) := by
  intro p q hp hq
  cases e with
  | none => exact (hp rfl).elim
  | some P =>
    obtain ⟨x,_,_⟩ := P.moved_realized hh hp
    exact P.single_transposition hh p q x hno hp hq

/-- Right endpoint movement is converse transport on realized colours.
    No converse law on unused colour names is needed. -/
noncomputable def rightSwap (e : Endpoint A t) (hh : (full A).EdgeTransitive) (p : A.Colour s t) : A.Colour s t := by
  classical
  exact if PacketSwaps.Packet.Realized (A := A) p then
    A.converse t s (leftSwap e hh (A.converse s t p)) else p

theorem right_actual (e : Endpoint A t) (hh : (full A).EdgeTransitive) (x : X s) (y : X t) :
    rightSwap e hh (A.colour s t x y) = A.colour s t x (step e y) := by
  classical
  have h : PacketSwaps.Packet.Realized (A := A) (A.colour s t x y) := ⟨x,y,rfl⟩
  rw [rightSwap,ite_eq_left h,← A.colour_converse s t x y,left_actual,← A.colour_converse]

theorem right_involutive (e : Endpoint A t) (hh : (full A).EdgeTransitive) :
    Function.Involutive (rightSwap (s := s) e hh) := by
  classical
  intro p
  by_cases h : PacketSwaps.Packet.Realized (A := A) p
  · obtain ⟨x,y,rfl⟩ := h
    rw [right_actual,right_actual,step_involutive]
  · have he : rightSwap e hh p = p := by simp [rightSwap,h]
    rw [he,he]

theorem swaps_commute (e : Endpoint A s) (f : Endpoint A t) (hh : (full A).EdgeTransitive) :
    Function.Commute (leftSwap (t := t) e hh) (rightSwap (s := s) f hh) := by
  classical
  intro p
  by_cases h : PacketSwaps.Packet.Realized (A := A) p
  · obtain ⟨x,y,rfl⟩ := h
    rw [right_actual,left_actual,left_actual,right_actual]
  ·
    have he := left_fixed_unrealized e hh p h
    have hf : rightSwap f hh p = p := by simp [rightSwap,h]
    rw [he,hf,he]

theorem right_single (e : Endpoint A t) (hh : (full A).EdgeTransitive) (hno : ¬ HasNAEObstruction A) :
    SingleMove (rightSwap (s := s) e hh) := by
  classical
  intro p q hp hq
  have hpr : PacketSwaps.Packet.Realized (A := A) p := by by_contra h; exact hp (by simp [rightSwap,h])
  have hqr : PacketSwaps.Packet.Realized (A := A) q := by by_contra h; exact hq (by simp [rightSwap,h])
  obtain ⟨x,y,rfl⟩ := hpr
  obtain ⟨z,w,rfl⟩ := hqr
  have hpm : leftSwap e hh (A.colour t s y x) ≠ A.colour t s y x := by
    intro h; apply hp
    rw [left_actual] at h
    rw [right_actual]
    rw [A.colour_converse t s (step e y) x,A.colour_converse t s y x,h]
  have hqm : leftSwap e hh (A.colour t s w z) ≠ A.colour t s w z := by
    intro h; apply hq
    rw [left_actual] at h
    rw [right_actual,A.colour_converse t s (step e w) z,A.colour_converse t s w z,h]
  rcases left_single e hh hno _ _ hpm hqm with he | he
  · left
    exact (A.colour_converse t s w z).trans ((congrArg (A.converse t s) he).trans (A.colour_converse t s y x).symm)
  · right
    rw [left_actual] at he
    rw [right_actual]
    exact (A.colour_converse t s w z).trans ((congrArg (A.converse t s) he).trans (A.colour_converse t s (step e y) x).symm)

theorem joint_orbit_two (e : Endpoint A s) (f : Endpoint A t)
    (hh : (full A).EdgeTransitive) (hno : ¬ HasNAEObstruction A) (p : A.Colour s t) :
    ∃ q, ∀ r, Joint (leftSwap e hh) (rightSwap f hh) p r → r = p ∨ r = q :=
  joint_two _ _ (left_involutive e hh) (right_involutive f hh) (swaps_commute e f hh) (left_single e hh hno) p

def toggle (e : Endpoint A s) (b : Bool) (x : X s) : X s := if b then step e x else x

theorem toggle_fibre (e : Endpoint A s) (x y : X s) :
    fibre e x y ↔ ∃ b : Bool, toggle e b x = y := by
  constructor
  · rintro (rfl | h)
    · exact ⟨false,rfl⟩
    · exact ⟨true,h.symm⟩
  · rintro ⟨b,h⟩
    cases b
    · exact Or.inl h.symm
    · exact Or.inr h.symm

theorem toggle_relabel (e : Endpoint A s) (a : Relabelling A) (b : Bool) (x : X s) :
    a.forward s (toggle e b x) = toggle e b (a.forward s x) := by
  cases b
  · rfl
  · exact step_relabel e a x

theorem joint_iff_reps (e : Endpoint A s) (f : Endpoint A t) (hh : (full A).EdgeTransitive)
    (x : X s) (y : X t) (q : A.Colour s t) :
    Joint (leftSwap e hh) (rightSwap f hh) (A.colour s t x y) q ↔
      ∃ b c : Bool, A.colour s t (toggle e b x) (toggle f c y) = q := by
  constructor
  · intro h
    rcases h with h | h | h | h
    · exact ⟨false,false,h.symm⟩
    · rw [left_actual] at h
      exact ⟨true,false,h.symm⟩
    · rw [right_actual] at h
      exact ⟨false,true,h.symm⟩
    · rw [right_actual,left_actual] at h
      exact ⟨true,true,h.symm⟩
  · rintro ⟨b,c,h⟩
    cases b <;> cases c
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl (by rw [right_actual]; exact h.symm)))
    · exact Or.inr (Or.inl (by rw [left_actual]; exact h.symm))
    · exact Or.inr (Or.inr (Or.inr (by rw [right_actual,left_actual]; exact h.symm)))

/-- The joint colour orbits classify actual ordered pairs of owners under
    the induced real automorphism action, with no assertion about larger
    owner tuple orbits. -/
theorem joint_pair_align (e : Endpoint A s) (f : Endpoint A t) (hh : (full A).EdgeTransitive)
    (x x' : X s) (y y' : X t) :
    Joint (leftSwap e hh) (rightSwap f hh) (A.colour s t x y) (A.colour s t x' y') ↔
    ∃ a : Relabelling A,
      endpointOwner e (a.forward s x) = endpointOwner e x' ∧
      endpointOwner f (a.forward t y) = endpointOwner f y' := by
  rw [joint_iff_reps]
  constructor
  · rintro ⟨b,c,h⟩
    obtain ⟨a,_,ha⟩ := hh s t (toggle e b x,toggle f c y) (x',y') h
    have hx : a.forward s (toggle e b x) = x' := congrArg Prod.fst ha
    have hy : a.forward t (toggle f c y) = y' := congrArg Prod.snd ha
    rw [toggle_relabel] at hx hy
    exact ⟨a,(endpointOwner_eq_iff _ _ _).mpr ((toggle_fibre _ _ _).mpr ⟨b,hx⟩),
      (endpointOwner_eq_iff _ _ _).mpr ((toggle_fibre _ _ _).mpr ⟨c,hy⟩)⟩
  · rintro ⟨a,hx,hy⟩
    obtain ⟨b,hb⟩ := (toggle_fibre _ _ _).mp ((endpointOwner_eq_iff _ _ _).mp hx)
    obtain ⟨c,hc⟩ := (toggle_fibre _ _ _).mp ((endpointOwner_eq_iff _ _ _).mp hy)
    rw [← toggle_relabel] at hb hc
    refine ⟨b,c,?_⟩
    rw [← hb,← hc,a.preserves]

section JointSetoid
variable {K : Type w} (f g : K → K) (hf : Function.Involutive f)
  (hg : Function.Involutive g) (hc : Function.Commute f g)

include hf in
theorem joint_left_closed {p q : K} (h : Joint f g p q) : Joint f g p (f q) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (hf _)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl (hf _)))

include hg hc in
theorem joint_right_closed {p q : K} (h : Joint f g p q) : Joint f g p (g q) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (hc _).symm))
  · exact Or.inl (hg _)
  · exact Or.inr (Or.inl ((hc (g p)).symm.trans (congrArg f (hg p))))

def jointSetoid : Setoid K where
  r := Joint f g
  iseqv := by
    refine ⟨fun p => Or.inl rfl,?_,?_⟩
    · intro p q h
      rcases h with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (hf p).symm)
      · exact Or.inr (Or.inr (Or.inl (hg p).symm))
      · exact Or.inr (Or.inr (Or.inr (by rw [← hc (g p),hg p,hf p])))
    · intro p q r hpq hqr
      rcases hqr with rfl | rfl | rfl | rfl
      · exact hpq
      · exact joint_left_closed f g hf hpq
      · exact joint_right_closed f g hg hc hpq
      · exact joint_left_closed f g hf (joint_right_closed f g hg hc hpq)

end JointSetoid

noncomputable def mixedSetoid (e : Endpoint A s) (f : Endpoint A t) (hh : (full A).EdgeTransitive) :
    Setoid (A.Colour s t) := jointSetoid _ _ (left_involutive e hh) (right_involutive f hh) (swaps_commute e f hh)

noncomputable def mixedColour (e : Endpoint A s) (f : Endpoint A t) (hh : (full A).EdgeTransitive) :
    EndpointOwner e → EndpointOwner f → Quotient (mixedSetoid e f hh) :=
  Quotient.lift₂ (fun x y => Quotient.mk _ (A.colour s t x y)) (by
    intro x y x' y' hx hy
    obtain ⟨b,hb⟩ := (toggle_fibre e x x').mp hx
    obtain ⟨c,hc⟩ := (toggle_fibre f y y').mp hy
    apply Quotient.sound
    exact (joint_iff_reps e f hh x y _).mpr ⟨b,c,by rw [hb,hc]⟩)

@[simp] theorem mixedColour_owner (e : Endpoint A s) (f : Endpoint A t) (hh : (full A).EdgeTransitive)
    (x : X s) (y : X t) : mixedColour e f hh (endpointOwner e x) (endpointOwner f y) =
      Quotient.mk (mixedSetoid e f hh) (A.colour s t x y) := rfl

theorem mixedColour_eq_iff (e : Endpoint A s) (f : Endpoint A t) (hh : (full A).EdgeTransitive)
    (x x' : X s) (y y' : X t) :
    mixedColour e f hh (endpointOwner e x) (endpointOwner f y) =
      mixedColour e f hh (endpointOwner e x') (endpointOwner f y') ↔
    ∃ a : Relabelling A, endpointOwner e (a.forward s x) = endpointOwner e x' ∧
      endpointOwner f (a.forward t y) = endpointOwner f y' := by
  rw [mixedColour_owner,mixedColour_owner,← joint_pair_align e f hh x x' y y']
  exact ⟨fun h => Quotient.exact h,fun h => @Quotient.sound _ (mixedSetoid e f hh) _ _ h⟩

theorem mixedColour_fibre_two (e : Endpoint A s) (f : Endpoint A t) (hh : (full A).EdgeTransitive)
    (hno : ¬ HasNAEObstruction A) (c : Quotient (mixedSetoid e f hh)) :
    ∃ p q : A.Colour s t, ∀ r, Quotient.mk (mixedSetoid e f hh) r = c → r = p ∨ r = q := by
  induction c using Quotient.inductionOn with
  | _ p =>
    obtain ⟨q,hq⟩ := joint_orbit_two e f hh hno p
    exact ⟨p,q,fun r h => hq r (Quotient.exact h.symm)⟩

end NspFormalization.OwnerQuotient
