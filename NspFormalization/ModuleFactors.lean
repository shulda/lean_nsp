import NspFormalization.ModuleDecomposition

namespace NspFormalization.ModuleFactors
open CutGeometry CoordinateCharts BinaryExtraction StrongModules
universe v w
variable {α : Type v} {A : Palette Unit (fun _ => α)}

structure Factor (A : Palette Unit (fun _ => α)) where
  E : Setoid α
  invariant : ColourInvariant (A.colour () ()) E
  modules : ∀ a, Module (A.colour () ()) {x | E.r a x}

namespace Factor
variable (M : Factor A)

abbrev Owner := Quotient M.E
abbrev Cl (o : α) := CutClass M.E o

def owner : α → M.Owner := Quotient.mk M.E

theorem owner_eq (x y : α) : M.owner x = M.owner y ↔ M.E.r x y :=
  ⟨Quotient.exact,Quotient.sound⟩

theorem onto : Function.Surjective M.owner := Quotient.mk_surjective

noncomputable def rep (a : M.Owner) : α := Classical.choose (M.onto a)
@[simp] theorem owner_rep (a : M.Owner) : M.owner (M.rep a) = a := Classical.choose_spec (M.onto a)

def Inside (c : A.Colour () ()) : Prop := ∃ x y, M.E.r x y ∧ A.colour () () x y = c

theorem inside_iff (x y : α) : M.Inside (A.colour () () x y) ↔ M.E.r x y := by
  constructor
  · rintro ⟨a,b,hab,hc⟩
    exact (M.invariant a b x y hc).mp hab
  · intro h; exact ⟨x,y,h,rfl⟩

abbrev ExtColour := {c : A.Colour () () // ¬ M.Inside c}
abbrev Colour := Option M.ExtColour

noncomputable def read (c : A.Colour () ()) : M.Colour := by
  classical
  exact if h : M.Inside c then none else some ⟨c,h⟩

def fine : M.Colour → A.Colour () ()
  | none => A.identity ()
  | some c => c.val

@[simp] theorem read_none (c : A.Colour () ()) : M.read c = none ↔ M.Inside c := by
  classical
  by_cases h : M.Inside c <;> simp [read,h]

theorem external_left {x y z : α} (h : M.E.r x y) (hn : ¬ M.E.r x z) :
    A.colour () () x z = A.colour () () y z :=
  (M.modules x x y (M.E.iseqv.refl _) h z hn).1

theorem external_right {x y z : α} (h : M.E.r y z) (hn : ¬ M.E.r x y) :
    A.colour () () x y = A.colour () () x z :=
  (M.modules y y z (M.E.iseqv.refl _) h x (fun h' => hn (M.E.iseqv.symm h'))).2

theorem read_left {x x' y : α} (h : M.E.r x x') :
    M.read (A.colour () () x y) = M.read (A.colour () () x' y) := by
  by_cases he : M.E.r x y
  · rw [(M.read_none _).mpr ((M.inside_iff _ _).mpr he),
      (M.read_none _).mpr ((M.inside_iff _ _).mpr (M.E.iseqv.trans (M.E.iseqv.symm h) he))]
  · rw [M.external_left h he]

theorem read_right {x y y' : α} (h : M.E.r y y') :
    M.read (A.colour () () x y) = M.read (A.colour () () x y') := by
  by_cases he : M.E.r x y
  · rw [(M.read_none _).mpr ((M.inside_iff _ _).mpr he),
      (M.read_none _).mpr ((M.inside_iff _ _).mpr (M.E.iseqv.trans he h))]
  · rw [M.external_right h he]

noncomputable def qcolour : M.Owner → M.Owner → M.Colour :=
  Quotient.lift₂ (fun x y => M.read (A.colour () () x y))
    (fun _x _y x' _y' hx hy => (M.read_left hx).trans (M.read_right (x := x') hy))

@[simp] theorem qcolour_owner (x y : α) : M.qcolour (M.owner x) (M.owner y) = M.read (A.colour () () x y) := rfl

theorem qcolour_identity (a b : M.Owner) : M.qcolour a b = none ↔ a = b := by
  induction a,b using Quotient.inductionOn₂ with
  | _ x y => exact (M.read_none _).trans ((M.inside_iff x y).trans (M.owner_eq x y).symm)

theorem fine_qcolour (a b : M.Owner) :
    M.fine (M.qcolour a b) = A.colour () () (M.rep a) (M.rep b) := by
  classical
  by_cases he : a = b
  · subst b; rw [(M.qcolour_identity a a).mpr rfl]; exact ((A.identity_iff () _ _).mpr rfl).symm
  · have hn : ¬ M.Inside (A.colour () () (M.rep a) (M.rep b)) := by
      intro h; apply he
      have h' := (M.owner_eq _ _).mpr ((M.inside_iff _ _).mp h)
      simpa only [M.owner_rep] using h'
    have hq : M.qcolour a b = M.read (A.colour () () (M.rep a) (M.rep b)) := by
      rw [← M.qcolour_owner, M.owner_rep, M.owner_rep]
    rw [hq]
    simp [read,hn,fine]

variable [Nonempty α]

theorem inside_identity : M.Inside (A.identity ()) := by
  obtain ⟨x⟩ := ‹Nonempty α›
  exact ⟨x,x,M.E.iseqv.refl _,(A.identity_iff () x x).mpr rfl⟩

@[simp] theorem read_fine (c : M.Colour) : M.read (M.fine c) = c := by
  cases c with
  | none => exact (M.read_none _).mpr M.inside_identity
  | some c =>
    classical
    simp [read,fine,c.property]

theorem fine_none (c : M.Colour) : M.fine c = A.identity () ↔ c = none := by
  cases c with
  | none => simp [fine]
  | some c =>
    refine ⟨?_,fun h => by contradiction⟩
    intro h
    change c.val = A.identity () at h
    exact False.elim (c.property (h.symm ▸ M.inside_identity))

noncomputable def palette : Palette Unit (fun _ => M.Owner) where
  Colour _ _ := M.Colour
  colour _ _ := M.qcolour
  identity _ := none
  identity_iff _ := M.qcolour_identity
  converse _ _ c := M.read (A.converse () () (M.fine c))
  colour_converse _ _ a b := by
    rw [M.fine_qcolour,← A.colour_converse]
    rw [← M.qcolour_owner,M.owner_rep,M.owner_rep]

noncomputable def coordinate : Coordinate A () M.palette where
  value := M.owner
  onto := M.onto
  read := M.read
  reads := M.qcolour_owner
  lift_edges a b c d h := by
    refine ⟨M.rep a,M.rep b,M.rep c,M.rep d,M.owner_rep _,M.owner_rep _,M.owner_rep _,M.owner_rep _,?_⟩
    rw [← M.fine_qcolour,← M.fine_qcolour]
    exact congrArg M.fine h

omit [Nonempty α] in
theorem fine_read_external {x y : α} (h : ¬ M.E.r x y) :
    M.fine (M.read (A.colour () () x y)) = A.colour () () x y := by
  classical
  have hn : ¬ M.Inside (A.colour () () x y) := fun he => h ((M.inside_iff x y).mp he)
  simp [read,fine,hn]

instance [Finite (A.Colour () ())] : Finite M.Colour :=
  Finite.of_surjective M.read (fun c => ⟨M.fine c,M.read_fine c⟩)

def fineLabels {I : Unit → Type v} (d : Labels M.palette I) : Labels A I :=
  fun t r x y => by cases t; cases r; exact M.fine (d () () x y)

omit [Nonempty α] in
theorem fine_admissible {I : Unit → Type v} {d : Labels M.palette I}
    (hd : Admissible M.palette d) : Admissible A (M.fineLabels d) := by
  constructor
  · intro t x; cases t
    change M.fine (d () () x x) = A.identity ()
    rw [hd.diagonal () x]; rfl
  · intro t r x y; cases t; cases r
    obtain ⟨a,b,c,hab,_,_⟩ := hd.triangles () () () x y y
    have hba := hd.converse () () x y
    change M.qcolour a b = d () () x y at hab
    have hr : d () () y x = M.qcolour b a := by
      rw [hba,← hab]
      exact (M.palette.colour_converse () () a b).symm
    change M.fine (d () () y x) = A.converse () () (M.fine (d () () x y))
    rw [hr,← hab,M.fine_qcolour,M.fine_qcolour]
    exact A.colour_converse () () _ _
  · intro t r k x y z; cases t; cases r; cases k
    obtain ⟨a,b,c,hab,hbc,hac⟩ := hd.triangles () () () x y z
    exact ⟨M.rep a,M.rep b,M.rep c,
      (M.fine_qcolour a b).symm.trans (congrArg M.fine hab),
      (M.fine_qcolour b c).symm.trans (congrArg M.fine hbc),
      (M.fine_qcolour a c).symm.trans (congrArg M.fine hac)⟩

theorem quotient_normal (hn : ∀ I : Unit → Type v, TriangleNormal A I) (I : Unit → Type v) :
    TriangleNormal M.palette I := by
  intro d hf hd hs
  have hsep : Separates A (M.fineLabels d) := by
    intro t x y; cases t
    exact (M.fine_none (d () () x y)).trans (hs () x y)
  obtain ⟨f,hf'⟩ := hn I (M.fineLabels d) hf (M.fine_admissible hd) hsep
  refine ⟨fun t x => M.owner (f t x),?_⟩
  intro t r x y; cases t; cases r
  change M.qcolour (M.owner (f () x)) (M.owner (f () y)) = d () () x y
  rw [M.qcolour_owner,hf' () () x y]
  exact M.read_fine _

omit [Nonempty α] in
theorem quotient_homogeneous (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
    (I : Unit → Type v) : ExtendsFiniteIsomorphisms M.palette I := by
  intro hf f g hi hj hcol
  let fl : Assignment I (fun _ => α) := fun t x => M.rep (f t x)
  let gl : Assignment I (fun _ => α) := fun t x => M.rep (g t x)
  have hfl : ∀ t (x y : I t), fl t x = fl t y → x = y := by
    intro t x y h
    apply hi t
    simpa [fl] using congrArg M.owner h
  have hgl : ∀ t (x y : I t), gl t x = gl t y → x = y := by
    intro t x y h
    apply hj t
    simpa [gl] using congrArg M.owner h
  have hfg : ∀ t r x y, A.colour t r (fl t x) (fl r y) = A.colour t r (gl t x) (gl r y) := by
    intro t r x y; cases t; cases r
    change A.colour () () (M.rep (f () x)) (M.rep (f () y)) = A.colour () () (M.rep (g () x)) (M.rep (g () y))
    rw [← M.fine_qcolour,← M.fine_qcolour]
    exact congrArg M.fine (hcol () () x y)
  obtain ⟨a,ha⟩ := hh I hf fl gl hfl hgl hfg
  let Q := M.coordinate
  refine ⟨Q.inducedAction a,?_⟩
  intro t x; cases t
  have he := congrArg M.owner (ha () x)
  change M.owner (a.forward () (M.rep (f () x))) = M.owner (M.rep (g () x)) at he
  change Q.actionMap a (f () x) = g () x
  have eq : Q.value (M.rep (f () x)) = f () x := M.owner_rep _
  rw [← eq,Q.actionMap_eq]
  exact he.trans (M.owner_rep _)

/-- The selected class, without adding any new colours or triangles. -/
abbrev classP (o : α) := classPalette A M.E o

omit [Nonempty α] in
theorem point_align (hh : (full A).EdgeTransitive) : PointAlign (A.colour () ()) := by
  intro a b
  obtain ⟨g,_,hg⟩ := hh () () (a,a) (b,b)
    (((A.identity_iff () a a).mpr rfl).trans ((A.identity_iff () b b).mpr rfl).symm)
  exact ⟨⟨g.forward (),g.backward (),g.backward_forward (),g.forward_backward ()⟩,
    congrArg Prod.fst hg,g.preserves () ()⟩

omit [Nonempty α] in
theorem class_normal (o : α) (hh : (full A).EdgeTransitive)
    (hn : ∀ I : Unit → Type v, TriangleNormal A I) (I : Unit → Type v) :
    TriangleNormal (M.classP o) I := by
  classical
  intro d hf hd hs
  let e : Labels A I := d
  have he : Admissible A e := by
    refine ⟨hd.diagonal,hd.converse,?_⟩
    intro t r k x y z
    obtain ⟨a,b,c,h₁,h₂,h₃⟩ := hd.triangles t r k x y z
    exact ⟨a.val,b.val,c.val,h₁,h₂,h₃⟩
  obtain ⟨f,hf'⟩ := hn I e hf he hs
  by_cases hI : Nonempty (I ())
  · obtain ⟨i⟩ := hI
    obtain ⟨g,hg,hcol⟩ := point_align hh (f () i) o
    have hmem (t : Unit) (x : I t) : M.E.r o (g (f t x)) := by
      cases t
      obtain ⟨a,b,c,hab,_,_⟩ := hd.triangles () () () i x x
      have hc : A.colour () () (f () i) (f () x) = A.colour () () a.val b.val := (hf' () () i x).trans hab.symm
      rw [← hg]
      exact (M.invariant _ _ _ _ (hcol _ _)).mpr ((M.invariant _ _ _ _ hc).mpr (M.E.iseqv.trans (M.E.iseqv.symm a.property) b.property))
    refine ⟨fun t x => ⟨g (f t x),hmem t x⟩,?_⟩
    intro t r x y; cases t; cases r
    exact (hcol _ _).trans (hf' () () x y)
  · refine ⟨fun t x => ⟨o,M.E.iseqv.refl _⟩,?_⟩
    intro t r x _y; cases t; exact False.elim (hI ⟨x⟩)

omit [Nonempty α] in
theorem class_homogeneous (o : α) (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
    (I : Unit → Type v) : ExtendsFiniteIsomorphisms (M.classP o) I := by
  classical
  intro hf f g hi hj hc
  by_cases hI : Nonempty (I ())
  · obtain ⟨i⟩ := hI
    obtain ⟨a,ha⟩ := hh I hf (fun t x => (f t x).val) (fun t x => (g t x).val)
      (fun t x y h => hi t x y (Subtype.ext h)) (fun t x y h => hj t x y (Subtype.ext h)) hc
    let e : α ≃ α := ⟨a.forward (),a.backward (),a.backward_forward (),a.forward_backward ()⟩
    have he : ∀ x y, A.colour () () (e x) (e y) = A.colour () () x y := a.preserves () ()
    have hmem : M.E.r o (e (f () i).val) := by change M.E.r o (a.forward () (f () i).val); rw [ha () i]; exact (g () i).property
    let k := Coordinate.classEquiv M.E o e (Coordinate.stable_of_maps M.E o M.invariant e he (f () i) hmem)
    let b : Relabelling (M.classP o) := Coordinate.singleRelabelling k (fun x y => he x.val y.val)
    exact ⟨b,fun t x => by cases t; apply Subtype.ext; exact ha () x⟩
  · let a : Relabelling (M.classP o) := {
      forward := fun _ x => x
      backward := fun _ x => x
      backward_forward := fun _ _ => rfl
      forward_backward := fun _ _ => rfl
      preserves := fun _ _ _ _ => rfl }
    refine ⟨a,?_⟩
    intro t x; cases t; exact False.elim (hI ⟨x⟩)

abbrev Cuts {β : Type v} {K : Type w} (col : β → β → K) := {F : Setoid β // ColourInvariant col F}

noncomputable def cutCount {β : Type v} {K : Type w} [Finite K] (col : β → β → K) : Nat := by
  letI : Finite (Cuts col) := CutChain.finite_cuts col
  exact @Fintype.card (Cuts col) (Fintype.ofFinite _)

def pullback (F : Setoid M.Owner) : Setoid α where
  r x y := F.r (M.owner x) (M.owner y)
  iseqv := ⟨fun _ => F.iseqv.refl _,fun h => F.iseqv.symm h,fun h k => F.iseqv.trans h k⟩

omit [Nonempty α] in
theorem pullback_invariant (F : Cuts M.qcolour) : ColourInvariant (A.colour () ()) (M.pullback F.val) := by
  intro a b c d h
  apply F.property
  rw [M.qcolour_owner,M.qcolour_owner,h]

noncomputable def quotientCut (F : Cuts M.qcolour) : Cuts (A.colour () ()) :=
  ⟨M.pullback F.val,M.pullback_invariant F⟩

omit [Nonempty α] in
theorem quotientCut_injective : Function.Injective M.quotientCut := by
  intro F G h
  apply Subtype.ext
  apply Setoid.ext
  intro x y
  obtain ⟨a,rfl⟩ := M.onto x
  obtain ⟨b,rfl⟩ := M.onto y
  have he := congrArg Subtype.val h
  change (M.quotientCut F).val.r a b ↔ (M.quotientCut G).val.r a b
  rw [he]

omit [Nonempty α] in
theorem quotientCut_refines (F : Cuts M.qcolour) : Refines M.E (M.quotientCut F).val := by
  intro x y h
  change F.val.r (M.owner x) (M.owner y)
  rw [(M.owner_eq x y).mpr h]
  exact F.val.iseqv.refl _

noncomputable def classCut (o : α) (ha : PointAlign (A.colour () ()))
    (F : Cuts (fun x y : M.Cl o => A.colour () () x.val y.val)) : Cuts (A.colour () ()) :=
  ⟨liftSetoid ha M.invariant o F.val F.property,lift_invariant ha M.invariant o F.val F.property⟩

omit [Nonempty α] in
theorem classCut_injective (o : α) (ha : PointAlign (A.colour () ())) : Function.Injective (M.classCut o ha) := by
  intro F G h
  apply Subtype.ext
  apply Setoid.ext
  intro x y
  have he := congrArg Subtype.val h
  exact (lift_restrict ha M.invariant o F.val F.property x y).symm.trans
    ((show (M.classCut o ha F).val.r x.val y.val ↔ (M.classCut o ha G).val.r x.val y.val from by rw [he]).trans
      (lift_restrict ha M.invariant o G.val G.property x y))

omit [Nonempty α] in
theorem classCut_refines (o : α) (ha : PointAlign (A.colour () ()))
    (F : Cuts (fun x y : M.Cl o => A.colour () () x.val y.val)) : Refines (M.classCut o ha F).val M.E :=
  fun _ _ h => h.1

/-- The nontrivial modular quotient loses at least the equality cut. -/
theorem quotient_cut_decreases [Finite (A.Colour () ())]
    (hdiv : ∃ x y, M.E.r x y ∧ x ≠ y) :
    cutCount M.qcolour < cutCount (A.colour () ()) := by
  classical
  let : Finite (Cuts M.qcolour) := CutChain.finite_cuts M.qcolour
  let : Finite (Cuts (A.colour () ())) := CutChain.finite_cuts (A.colour () ())
  let : Fintype (Cuts M.qcolour) := Fintype.ofFinite _
  let : Fintype (Cuts (A.colour () ())) := Fintype.ofFinite _
  unfold cutCount
  apply Fintype.card_lt_of_injective_not_surjective M.quotientCut M.quotientCut_injective
  intro hs
  let D : Cuts (A.colour () ()) := ⟨⟨Eq,⟨fun _ => rfl,Eq.symm,Eq.trans⟩⟩,by
    intro a b c d hc
    change a = b ↔ c = d
    rw [← A.identity_iff () a b,← A.identity_iff () c d,hc]⟩
  obtain ⟨F,hF⟩ := hs D
  obtain ⟨x,y,hxy,hne⟩ := hdiv
  have he := M.quotientCut_refines F x y hxy
  rw [hF] at he
  exact hne he

omit [Nonempty α] in
/-- A proper module class loses at least the universal cut. -/
theorem class_cut_decreases [Finite (A.Colour () ())] (o : α) (ha : PointAlign (A.colour () ()))
    (hproper : ∃ x y, ¬ M.E.r x y) :
    cutCount (fun x y : M.Cl o => A.colour () () x.val y.val) < cutCount (A.colour () ()) := by
  classical
  let : Finite (Cuts (fun x y : M.Cl o => A.colour () () x.val y.val)) := CutChain.finite_cuts _
  let : Finite (Cuts (A.colour () ())) := CutChain.finite_cuts _
  let : Fintype (Cuts (fun x y : M.Cl o => A.colour () () x.val y.val)) := Fintype.ofFinite _
  let : Fintype (Cuts (A.colour () ())) := Fintype.ofFinite _
  unfold cutCount
  apply Fintype.card_lt_of_injective_not_surjective (M.classCut o ha) (M.classCut_injective o ha)
  intro hs
  let D : Cuts (A.colour () ()) := ⟨⟨fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩⟩,fun _ _ _ _ _ => Iff.rfl⟩
  obtain ⟨F,hF⟩ := hs D
  obtain ⟨x,y,hxy⟩ := hproper
  apply hxy
  apply M.classCut_refines o ha F x y
  rw [hF]
  trivial


omit [Nonempty α] in
/-- The selected class has the same colours as its original real points. -/
def liftClassConstraint {I : Unit → Type v} {o : α} (c : BinaryConstraint (M.classP o) I) :
    BinaryConstraint A (fun t => Option (I t)) where
  s := c.s
  t := c.t
  left := some c.left
  right := some c.right
  allowed := c.allowed

omit [Nonempty α] in
def anchorConstraint {I : Unit → Type v} (x : Sigma I) : BinaryConstraint A (fun t => Option (I t)) where
  s := x.1
  t := x.1
  left := none
  right := some x.2
  allowed := by cases x.1; exact M.Inside

omit [Nonempty α] in
def liftClass {o : α} (N : FiniteListNetwork (M.classP o)) : FiniteListNetwork A where
  Var t := Option (N.Var t)
  varEnum := ⟨(),none⟩ :: N.varEnum.map (fun x => ⟨x.1,some x.2⟩)
  covers := by
    rintro ⟨t,x⟩
    cases t; cases x with
    | none => exact List.mem_cons_self
    | some x => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (N.covers ⟨(),x⟩))
  constraints := N.constraints.map M.liftClassConstraint ++ N.varEnum.map M.anchorConstraint

omit [Nonempty α] in
theorem liftClass_correct (o : α) (hh : (full A).EdgeTransitive)
    (N : FiniteListNetwork (M.classP o)) : (M.liftClass N).Sat ↔ N.Sat := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨g,hg,hcol⟩ := point_align hh (f () none) o
    have hmem (t : Unit) (x : N.Var t) : M.E.r o (g (f t (some x))) := by
      cases t
      have h := hf (M.anchorConstraint ⟨(),x⟩) (List.mem_append.mpr (Or.inr (List.mem_map_of_mem (N.covers ⟨(),x⟩))))
      change M.Inside (A.colour () () (f () none) (f () (some x))) at h
      have hm := (M.invariant _ _ _ _ (hcol (f () none) (f () (some x)))).mpr ((M.inside_iff _ _).mp h)
      exact Eq.mp (congrArg (fun z => M.E.r z (g (f () (some x)))) hg) hm
    refine ⟨fun t x => ⟨g (f t (some x)),hmem t x⟩,?_⟩
    intro c hc
    have h := hf (M.liftClassConstraint c) (List.mem_append.mpr (Or.inl (List.mem_map_of_mem hc)))
    change c.allowed (A.colour c.s c.t (f c.s (some c.left)) (f c.t (some c.right))) at h
    rcases c with ⟨s,t,x,y,L⟩
    cases s; cases t
    change L (A.colour () () (g (f () (some x))) (g (f () (some y))))
    rwa [hcol]
  · rintro ⟨f,hf⟩
    let g : Assignment (M.liftClass N).Var (fun _ => α) := fun t x =>
      match x with | none => o | some x => (f t x).val
    refine ⟨g,?_⟩
    intro c hc
    change c ∈ N.constraints.map M.liftClassConstraint ++ N.varEnum.map M.anchorConstraint at hc
    rcases List.mem_append.mp hc with hc|hc
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      exact hf d hd
    · obtain ⟨⟨t,x⟩,_,rfl⟩ := List.mem_map.mp hc
      cases t
      exact (M.inside_iff o (f () x).val).mpr (f () x).property

def liftQuotientConstraint {I : Unit → Type v} (c : BinaryConstraint M.palette I) : BinaryConstraint A I where
  s := c.s
  t := c.t
  left := c.left
  right := c.right
  allowed k := c.allowed (M.read (by cases c.s; cases c.t; exact k))

def liftQuotient (N : FiniteListNetwork M.palette) : FiniteListNetwork A where
  Var := N.Var
  varEnum := N.varEnum
  covers := N.covers
  constraints := N.constraints.map M.liftQuotientConstraint

omit [Nonempty α] in
theorem liftQuotient_correct (N : FiniteListNetwork M.palette) : (M.liftQuotient N).Sat ↔ N.Sat := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun t x => M.owner (f t x),?_⟩
    intro c hc
    have h := hf (M.liftQuotientConstraint c) (List.mem_map_of_mem hc)
    rcases c with ⟨s,t,x,y,L⟩; cases s; cases t
    change L (M.qcolour (M.owner (f () x)) (M.owner (f () y)))
    rw [M.qcolour_owner]
    exact h
  · rintro ⟨f,hf⟩
    refine ⟨fun t x => M.rep (f t x),?_⟩
    intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    have h := hf d hd
    rcases d with ⟨s,t,x,y,L⟩; cases s; cases t
    change L (M.read (A.colour () () (M.rep (f () x)) (M.rep (f () y))))
    rw [← M.qcolour_owner,M.owner_rep,M.owner_rep]
    exact h

omit [Nonempty α] in
theorem liftClass_counts (o : α) (N : FiniteListNetwork (M.classP o)) :
    (M.liftClass N).varEnum.length = N.varEnum.length + 1 ∧
      (M.liftClass N).constraints.length = N.constraints.length + N.varEnum.length := by
  simp [liftClass,Nat.add_comm]

omit [Nonempty α] in
theorem liftQuotient_counts (N : FiniteListNetwork M.palette) :
    (M.liftQuotient N).varEnum.length = N.varEnum.length ∧
      (M.liftQuotient N).constraints.length = N.constraints.length := by
  simp [liftQuotient]


omit [Nonempty α] in
/-- The matching-free no-finite-section property survives the quotient. -/
theorem quotient_noFiniteSections (hn : Coordinate.NoFiniteSections A) :
    Coordinate.NoFiniteSections M.palette := by
  intro F E hF hE href o hf a b
  let r := M.rep o
  let F' := M.pullback F
  let E' := M.pullback E
  let j : CutClass E o → CutClass E' r := fun x => ⟨M.rep x.val,by
    change E.r (M.owner r) (M.owner (M.rep x.val))
    rw [M.owner_rep,M.owner_rep]; exact x.property⟩
  let q : Quotient (Coordinate.restrictedSetoid F E o) → Quotient (Coordinate.restrictedSetoid F' E' r) :=
    Quotient.map j (fun x y h => by
      change F.r (M.owner (M.rep x.val)) (M.owner (M.rep y.val))
      rw [M.owner_rep,M.owner_rep]; exact h)
  have hq : Function.Surjective q := by
    intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      let y : CutClass E o := ⟨M.owner x.val,by
        have h := x.property
        change E.r (M.owner r) (M.owner x.val) at h
        rwa [M.owner_rep] at h⟩
      refine ⟨Quotient.mk _ y,Quotient.sound ?_⟩
      change F.r (M.owner (M.rep y.val)) (M.owner x.val)
      rw [M.owner_rep]
      exact F.iseqv.refl _
  have hfin := Finite.of_surjective q hq
  have h := hn F' E' (M.pullback_invariant ⟨F,hF⟩) (M.pullback_invariant ⟨E,hE⟩)
    (fun x y h => href (M.owner x) (M.owner y) h) r hfin (j a) (j b)
  change F.r (M.owner (M.rep a.val)) (M.owner (M.rep b.val)) at h
  simpa only [M.owner_rep] using h

omit [Nonempty α] in
/-- The same property survives a selected class, by lifting its cuts. -/
theorem class_noFiniteSections (o : α) (ha : PointAlign (A.colour () ()))
    (hn : Coordinate.NoFiniteSections A) : Coordinate.NoFiniteSections (M.classP o) := by
  intro F E hF hE href r hf a b
  let F' := liftSetoid ha M.invariant o F hF
  let E' := liftSetoid ha M.invariant o E hE
  have href' : Refines F' E' := by
    intro x y h
    rcases h with ⟨hxy,u,v,huv,hcol⟩
    exact ⟨hxy,u,v,href u v huv,hcol⟩
  let j : CutClass E r → CutClass E' r.val := fun x => ⟨x.val.val,
    (lift_restrict ha M.invariant o E hE r x.val).mpr x.property⟩
  let q : Quotient (Coordinate.restrictedSetoid F E r) → Quotient (Coordinate.restrictedSetoid F' E' r.val) :=
    Quotient.map j (fun x y h => (lift_restrict ha M.invariant o F hF x.val y.val).mpr h)
  have hq : Function.Surjective q := by
    intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      let y : M.Cl o := ⟨x.val,M.E.iseqv.trans r.property x.property.1⟩
      let z : CutClass E r := ⟨y,(lift_restrict ha M.invariant o E hE r y).mp x.property⟩
      exact ⟨Quotient.mk _ z,congrArg (Quotient.mk _) (Subtype.ext rfl)⟩
  have hfin := Finite.of_surjective q hq
  exact (lift_restrict ha M.invariant o F hF a.val b.val).mp
    (hn F' E' (lift_invariant ha M.invariant o F hF) (lift_invariant ha M.invariant o E hE)
      href' r.val hfin (j a) (j b))


omit [Nonempty α] in
/-- The quotient and any nontrivial class are again infinite in the
    absence of proper finite sections. -/
theorem factors_infinite (o : α) (ha : PointAlign (A.colour () ()))
    (hn : Coordinate.NoFiniteSections A) (hdiv : ∃ x y, M.E.r x y ∧ x ≠ y)
    (hproper : ∃ x y, ¬ M.E.r x y) : Infinite (M.Cl o) ∧ Infinite M.Owner := by
  obtain ⟨x,y,hxy,hne⟩ := hdiv
  obtain ⟨e,he,hcol⟩ := ha x o
  have hy : M.E.r o (e y) := by rw [← he]; exact (M.invariant _ _ _ _ (hcol x y)).mpr hxy
  have hdiv' : ∃ a b : M.Cl o, a ≠ b :=
    ⟨⟨o,M.E.iseqv.refl _⟩,⟨e y,hy⟩,fun h => hne (e.injective (he.trans (congrArg Subtype.val h)))⟩
  refine ⟨Coordinate.infinite_class_of_noFiniteSections M.invariant hn o hdiv',?_⟩
  obtain ⟨a,b,hab⟩ := hproper
  let E : Setoid M.Owner := ⟨fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩⟩
  have hD : ∃ x y : CutClass E (M.owner a), x ≠ y :=
    ⟨⟨M.owner a,trivial⟩,⟨M.owner b,trivial⟩,fun h => hab ((M.owner_eq a b).mp (congrArg Subtype.val h))⟩
  let : Infinite (CutClass E (M.owner a)) := Coordinate.infinite_class_of_noFiniteSections
    (B := M.palette) (fun _ _ _ _ _ => Iff.rfl) (M.quotient_noFiniteSections hn) (M.owner a) hD
  exact Infinite.of_injective (fun x : CutClass E (M.owner a) => x.val) Subtype.val_injective

omit [Nonempty α] in
/-- A class-preserving chart for each owner, with exact internal labels. -/
structure Charts (o : α) where
  localEquiv : ∀ a : M.Owner, M.Cl o ≃ M.Cl (M.rep a)
  preserves : ∀ a x y, A.colour () () (localEquiv a x).val (localEquiv a y).val = A.colour () () x.val y.val

omit [Nonempty α] in
noncomputable def charts (o : α) (ha : PointAlign (A.colour () ())) : M.Charts o := by
  classical
  let e (a : M.Owner) := Classical.choose (ha o (M.rep a))
  have he (a : M.Owner) := Classical.choose_spec (ha o (M.rep a))
  have hm (a : M.Owner) (x : α) : M.E.r o x ↔ M.E.r (M.rep a) (e a x) := by
    rw [← (he a).1]
    exact (M.invariant _ _ _ _ ((he a).2 o x)).symm
  let k (a : M.Owner) : M.Cl o ≃ M.Cl (M.rep a) :=
    { toFun := fun x => ⟨e a x.val,(hm a _).mp x.property⟩
      invFun := fun x => ⟨(e a).symm x.val,(hm a _).mpr (by rw [Equiv.apply_symm_apply]; exact x.property)⟩
      left_inv := fun x => Subtype.ext ((e a).symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext ((e a).apply_symm_apply x.val) }
  exact ⟨k,fun a x y => (he a).2 x.val y.val⟩

namespace Charts
variable {M} {o : α} (C : M.Charts o)

omit [Nonempty α] in
def output (a : M.Owner) (x : M.Cl o) : α := (C.localEquiv a x).val

omit [Nonempty α] in
@[simp] theorem output_owner (a : M.Owner) (x : M.Cl o) : M.owner (C.output a x) = a :=
  ((M.owner_eq _ _).mpr (M.E.iseqv.symm (C.localEquiv a x).property)).trans (M.owner_rep a)

omit [Nonempty α] in
def input (x : α) : M.Cl o := (C.localEquiv (M.owner x)).symm ⟨x,
  (M.owner_eq _ _).mp (M.owner_rep (M.owner x))⟩

omit [Nonempty α] in
@[simp] theorem output_input (x : α) : C.output (M.owner x) (C.input x) = x := by
  unfold output input
  rw [Equiv.apply_symm_apply]

omit [Nonempty α] in
theorem input_at (x : α) (a : M.Owner) (ha : M.owner x = a) :
    C.input x = (C.localEquiv a).symm ⟨x,(M.owner_eq _ _).mp ((M.owner_rep a).trans ha.symm)⟩ := by
  subst a
  rfl

omit [Nonempty α] in
@[simp] theorem input_output (a : M.Owner) (x : M.Cl o) : C.input (C.output a x) = x := by
  rw [C.input_at _ a (C.output_owner a x)]
  change (C.localEquiv a).symm (C.localEquiv a x) = x
  exact Equiv.symm_apply_apply _ _

omit [Nonempty α] in
theorem output_read (a : M.Owner) (x y : M.Cl o) :
    A.colour () () (C.output a x) (C.output a y) = A.colour () () x.val y.val := C.preserves a x y

omit [Nonempty α] in
theorem input_read {x y : α} (h : M.owner x = M.owner y) :
    A.colour () () (C.input x).val (C.input y).val = A.colour () () x y := by
  rw [← C.output_read (M.owner x),C.output_input,h,C.output_input]

/-- Combine an injection on the owners with an operation on a single class. -/
def combine {n : Nat} (f : Operation (fun _ : Unit => M.Owner) n)
    (g : Operation (fun _ : Unit => M.Cl o) n) : Operation (fun _ : Unit => α) n :=
  fun _ x => C.output (f () (fun i => M.owner (x i))) (g () (fun i => C.input (x i)))

omit [Nonempty α] in
@[simp] theorem combine_owner {n : Nat} (f : Operation (fun _ : Unit => M.Owner) n)
    (g : Operation (fun _ : Unit => M.Cl o) n) (x : Fin n → α) :
    M.owner (C.combine f g () x) = f () (fun i => M.owner (x i)) := C.output_owner _ _

omit [Nonempty α] in
@[simp] theorem combine_input {n : Nat} (f : Operation (fun _ : Unit => M.Owner) n)
    (g : Operation (fun _ : Unit => M.Cl o) n) (x : Fin n → α) :
    C.input (C.combine f g () x) = g () (fun i => C.input (x i)) := C.input_output _ _

omit [Nonempty α] in
/-- Injectivity of the owner operation makes the within-class case use only
    pairs having the same owner at every input position. -/
theorem combine_preserves {n : Nat} {f : Operation (fun _ : Unit => M.Owner) n}
    {g : Operation (fun _ : Unit => M.Cl o) n} (hf : ListPreserving M.palette f)
    (hi : Function.Injective (f ())) (hg : ListPreserving (M.classP o) g) : ListPreserving A (C.combine f g) := by
  rintro ⟨⟨s,x⟩,⟨t,y⟩⟩; cases s; cases t
  let a := fun i => M.owner (x i)
  let b := fun i => M.owner (y i)
  by_cases h : a = b
  · obtain ⟨i,hi'⟩ := hg (⟨(),fun i => C.input (x i)⟩,⟨(),fun i => C.input (y i)⟩)
    change A.colour () () (g () (fun i => C.input (x i))).val (g () (fun i => C.input (y i))).val =
      A.colour () () (C.input (x i)).val (C.input (y i)).val at hi'
    refine ⟨i,?_⟩
    change A.colour () () (C.output (f () a) _) (C.output (f () b) _) = A.colour () () (x i) (y i)
    rw [h,C.output_read,hi',C.input_read (congrFun h i)]
  · obtain ⟨i,hi'⟩ := hf (⟨(),a⟩,⟨(),b⟩)
    have he : ¬ M.E.r (C.combine f g () x) (C.combine f g () y) := by
      intro he
      have he' := (M.owner_eq _ _).mpr he
      rw [C.combine_owner,C.combine_owner] at he'
      exact h (hi he')
    change M.qcolour (f () a) (f () b) = M.qcolour (a i) (b i) at hi'
    have heq : M.read (A.colour () () (C.combine f g () x) (C.combine f g () y)) =
        M.read (A.colour () () (x i) (y i)) := by
      rw [← M.qcolour_owner,← M.qcolour_owner,C.combine_owner,C.combine_owner]
      exact hi'
    have hex : ¬ M.E.r (x i) (y i) := by
      intro hx
      have hh := (M.read_none _).mpr ((M.inside_iff _ _).mpr hx)
      exact he ((M.inside_iff _ _).mp ((M.read_none _).mp (heq.trans hh)))
    exact ⟨i,(M.fine_read_external he).symm.trans ((congrArg M.fine heq).trans (M.fine_read_external hex))⟩

omit [Nonempty α] in
theorem combine_injective {n : Nat} {f : Operation (fun _ : Unit => M.Owner) n}
    {g : Operation (fun _ : Unit => M.Cl o) n} (hf : Function.Injective (f ()))
    (hg : Function.Injective (g ())) : Function.Injective (C.combine f g ()) := by
  intro x y he
  have h₁ : (fun i => M.owner (x i)) = (fun i => M.owner (y i)) := hf (by simpa only [C.combine_owner] using congrArg M.owner he)
  have h₂ : (fun i => C.input (x i)) = (fun i => C.input (y i)) := hg (by simpa only [C.combine_input] using congrArg C.input he)
  funext i
  calc
    x i = C.output (M.owner (x i)) (C.input (x i)) := (C.output_input _).symm
    _ = C.output (M.owner (y i)) (C.input (y i)) := by rw [congrFun h₁ i,congrFun h₂ i]
    _ = y i := C.output_input _


private theorem canonical_eval {β : Type v} {B : Palette Unit (fun _ => β)}
    {f : Operation (fun _ : Unit => β) 2} (hf : Canonical B f)
    (x y x' y' : Fin 2 → β)
    (h : ∀ i, B.colour () () (x i) (y i) = B.colour () () (x' i) (y' i)) :
    B.colour () () (f () x) (f () y) = B.colour () () (f () x') (f () y') := by
  have he := hf () () (x 0,y 0) (x 1,y 1) (x' 0,y' 0) (x' 1,y' 1) (h 0) (h 1)
  simpa only [colour,applyEdge,two_eta] using he

omit [Nonempty α] in
/-- Canonical binary injections of the two factors combine canonically. -/
theorem combine_canonical {f : Operation (fun _ : Unit => M.Owner) 2}
    {g : Operation (fun _ : Unit => M.Cl o) 2} (hf : Canonical M.palette f)
    (hi : Function.Injective (f ())) (hg : Canonical (M.classP o) g) : Canonical A (C.combine f g) := by
  intro s t e d e' d' he hd
  cases s; cases t
  let x := two e.1 d.1
  let y := two e.2 d.2
  let x' := two e'.1 d'.1
  let y' := two e'.2 d'.2
  have hword (i : Fin 2) : A.colour () () (x i) (y i) = A.colour () () (x' i) (y' i) := by
    rcases fin2_cases i with rfl | rfl
    · exact he
    · simpa only [x,y,x',y',two_one,colour] using hd
  change A.colour () () (C.combine f g () x) (C.combine f g () y) =
    A.colour () () (C.combine f g () x') (C.combine f g () y')
  let a := fun i => M.owner (x i)
  let b := fun i => M.owner (y i)
  let a' := fun i => M.owner (x' i)
  let b' := fun i => M.owner (y' i)
  have hread (i : Fin 2) : M.qcolour (a i) (b i) = M.qcolour (a' i) (b' i) := by
    change M.qcolour (M.owner (x i)) (M.owner (y i)) = M.qcolour (M.owner (x' i)) (M.owner (y' i))
    rw [M.qcolour_owner,M.qcolour_owner,hword]
  have hq := canonical_eval hf a b a' b' hread
  change M.qcolour (f () a) (f () b) = M.qcolour (f () a') (f () b') at hq
  have hq' : M.read (A.colour () () (C.combine f g () x) (C.combine f g () y)) =
      M.read (A.colour () () (C.combine f g () x') (C.combine f g () y')) := by
    rw [← M.qcolour_owner,← M.qcolour_owner,C.combine_owner,C.combine_owner,C.combine_owner,C.combine_owner]
    exact hq
  by_cases hab : a = b
  · have hab' : a' = b' := by
      funext i
      apply (M.qcolour_identity _ _).mp
      rw [← hread i,congrFun hab i]
      exact (M.qcolour_identity _ _).mpr rfl
    have hcol (i : Fin 2) : A.colour () () (C.input (x i)).val (C.input (y i)).val =
        A.colour () () (C.input (x' i)).val (C.input (y' i)).val := by
      rw [C.input_read (congrFun hab i),C.input_read (congrFun hab' i),hword]
    have he := canonical_eval hg (fun i => C.input (x i)) (fun i => C.input (y i))
      (fun i => C.input (x' i)) (fun i => C.input (y' i)) hcol
    change A.colour () () (C.output (f () a) _) (C.output (f () b) _) =
      A.colour () () (C.output (f () a') _) (C.output (f () b') _)
    rw [hab,hab',C.output_read,C.output_read]
    exact he
  · have hnot : ¬ M.E.r (C.combine f g () x) (C.combine f g () y) := by
      intro h
      have he := (M.owner_eq _ _).mpr h
      rw [C.combine_owner,C.combine_owner] at he
      exact hab (hi he)
    have hnot' : ¬ M.E.r (C.combine f g () x') (C.combine f g () y') := by
      intro h
      exact hnot ((M.inside_iff _ _).mp ((M.read_none _).mp
        (hq'.trans ((M.read_none _).mpr ((M.inside_iff _ _).mpr h)))))
    exact (M.fine_read_external hnot).symm.trans ((congrArg M.fine hq').trans (M.fine_read_external hnot'))

end Charts
end Factor
end NspFormalization.ModuleFactors
