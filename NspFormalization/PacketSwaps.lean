import NspFormalization.PrependObstruction

namespace NspFormalization.PacketSwaps
open BinaryExtraction OrderPlacement CoordinateCharts.Coordinate
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette S X} {s t : S}

/-- The nonidentity colour of an actual two-point equivalence class. -/
structure Packet (A : Palette S X) (s : S) where
  mate : X s → X s
  involutive : Function.Involutive mate
  fixed_free : ∀ x, mate x ≠ x
  m : A.Colour s s
  reads : ∀ x y, A.colour s s x y = m ↔ y = mate x

/-- Each cut class has exactly two points, with its partner unique. -/
def TwoPointClasses (E : Setoid (X s)) : Prop :=
  ∀ x, ∃ y, E.r x y ∧ y ≠ x ∧ ∀ z, E.r x z → z = x ∨ z = y

noncomputable def cutMate {E : Setoid (X s)} (h : TwoPointClasses E) (x : X s) : X s :=
  Classical.choose (h x)

theorem cutMate_spec {E : Setoid (X s)} (h : TwoPointClasses E) (x : X s) :
    E.r x (cutMate h x) ∧ cutMate h x ≠ x ∧ ∀ z, E.r x z → z = x ∨ z = cutMate h x :=
  Classical.choose_spec (h x)

theorem cutMate_involutive {E : Setoid (X s)} (h : TwoPointClasses E) :
    Function.Involutive (cutMate h) := by
  intro x
  have hm := cutMate_spec h x
  exact ((cutMate_spec h (cutMate h x)).2.2 x (E.iseqv.symm hm.1)).elim
    (fun he => (hm.2.1 he.symm).elim) Eq.symm

theorem cutMate_relabel {E : Setoid (X s)} (h : TwoPointClasses E)
    (hE : CutGeometry.ColourInvariant (A.colour s s) E) (a : Relabelling A) (x : X s) :
    a.forward s (cutMate h x) = cutMate h (a.forward s x) := by
  have hm := cutMate_spec h x
  have he := (hE _ _ _ _ (a.preserves s s x (cutMate h x))).mpr hm.1
  rcases (cutMate_spec h (a.forward s x)).2.2 _ he with h' | h'
  · exact (hm.2.1 (by simpa only [a.backward_forward] using congrArg (a.backward s) h')).elim
  · exact h'

/-- A two-point invariant cut gives an actual packet, and the mate colour
    is independent of the chosen anchor. -/
noncomputable def Packet.ofCut {E : Setoid (X s)} (h : TwoPointClasses E)
    (hE : CutGeometry.ColourInvariant (A.colour s s) E) (hh : (full A).EdgeTransitive)
    (o : X s) : Packet A s where
  mate := cutMate h
  involutive := cutMate_involutive h
  fixed_free x := (cutMate_spec h x).2.1
  m := A.colour s s o (cutMate h o)
  reads x y := by
    constructor
    · intro he
      have hr := (hE _ _ _ _ he).mpr (cutMate_spec h o).1
      rcases (cutMate_spec h x).2.2 y hr with hy | hy
      · subst y
        have hid := (A.identity_iff s x x).mpr rfl
        exact ((cutMate_spec h o).2.1 ((A.identity_iff s o (cutMate h o)).mp (he.symm.trans hid)).symm).elim
      · exact hy
    · intro hy
      subst y
      have he : A.colour s s x x = A.colour s s o o :=
        ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)
      obtain ⟨a,_,ha⟩ := hh s s (x,x) (o,o) he
      have hx : a.forward s x = o := congrArg Prod.fst ha
      rw [← hx,← cutMate_relabel h hE a,a.preserves]


namespace Packet
variable (P : Packet A s)

def Domain (o x : X s) : Prop := x = o ∨ x = P.mate o

omit P in
theorem ofCut_domain_iff {E : Setoid (X s)} (h : TwoPointClasses E)
    (hE : CutGeometry.ColourInvariant (A.colour s s) E) (hh : (full A).EdgeTransitive)
    (o x y : X s) : (Packet.ofCut h hE hh o).Domain x y ↔ E.r x y := by
  change (y = x ∨ y = cutMate h x) ↔ E.r x y
  exact ⟨fun hy => hy.elim (fun e => e.symm ▸ E.iseqv.refl x)
      (fun e => e.symm ▸ (cutMate_spec h x).1), (cutMate_spec h x).2.2 y⟩

theorem domain_iff (o x : X s) : P.Domain o x ↔
    A.colour s s o x = A.identity s ∨ A.colour s s o x = P.m := by
  rw [A.identity_iff,P.reads,eq_comm (a := o)]
  rfl

theorem mate_domain {o x : X s} (hx : P.Domain o x) : P.Domain o (P.mate x) := by
  rcases hx with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (P.involutive _)

theorem two_points {o x y : X s} (hx : P.Domain o x) (hy : P.Domain o y) :
    x = y ∨ x = P.mate y := by
  rcases hx with h | h <;> rcases hy with h' | h' <;> rw [h,h']
  · exact Or.inl rfl
  · exact Or.inr (P.involutive _).symm
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem mate_eq_iff_ne {o x y : X s} (hx : P.Domain o x) (hy : P.Domain o y) :
    P.mate x = y ↔ x ≠ y := by
  constructor
  · intro h he; exact P.fixed_free x (h.trans he.symm)
  · intro h
    rcases P.two_points hx hy with he | he
    · exact (h he).elim
    · rw [he,P.involutive]

theorem mate_relabel (a : Relabelling A) (x : X s) :
    a.forward s (P.mate x) = P.mate (a.forward s x) := by
  apply (P.reads _ _).mp
  rw [a.preserves]
  exact (P.reads _ _).mpr rfl

theorem swapped_colour_eq (hh : (full A).EdgeTransitive) {x x' : X s} {y y' : X t}
    (h : A.colour s t x y = A.colour s t x' y') :
    A.colour s t (P.mate x) y = A.colour s t (P.mate x') y' := by
  obtain ⟨a,_,ha⟩ := hh s t (x,y) (x',y') h
  have hx : a.forward s x = x' := congrArg Prod.fst ha
  have hy : a.forward t y = y' := congrArg Prod.snd ha
  rw [← hx,← hy,← P.mate_relabel,a.preserves]

def Realized (p : A.Colour s t) : Prop := ∃ x y, A.colour s t x y = p

/-- Unrealized colours are fixed. On actual orbitals, this is the partner action. -/
noncomputable def swap (_hh : (full A).EdgeTransitive) (p : A.Colour s t) : A.Colour s t := by
  classical
  exact if h : Realized (A := A) p then A.colour s t (P.mate (Classical.choose h)) (Classical.choose (Classical.choose_spec h)) else p

theorem swap_actual (hh : (full A).EdgeTransitive) (x : X s) (y : X t) :
    P.swap hh (A.colour s t x y) = A.colour s t (P.mate x) y := by
  classical
  unfold swap
  split
  · rename_i h
    exact P.swapped_colour_eq hh (Classical.choose_spec (Classical.choose_spec h))
  · rename_i h; exact (h ⟨x,y,rfl⟩).elim

theorem swap_involutive (hh : (full A).EdgeTransitive) : Function.Involutive (P.swap (t := t) hh) := by
  classical
  intro p
  by_cases h : Realized (A := A) p
  · obtain ⟨x,y,rfl⟩ := h
    rw [P.swap_actual hh,P.swap_actual hh,P.involutive]
  · have he : P.swap hh p = p := by simp [swap,h]
    rw [he,he]

theorem moved_realized (hh : (full A).EdgeTransitive) {p : A.Colour s t} (h : P.swap hh p ≠ p) : Realized (A := A) p := by
  classical
  by_contra hn
  exact h (by simp [swap,hn])

theorem realized_over (hh : (full A).EdgeTransitive) {p : A.Colour s t} (hp : Realized (A := A) p) (x : X s) :
    ∃ y, A.colour s t x y = p := by
  obtain ⟨a,b,hab⟩ := hp
  have h : A.colour s s a a = A.colour s s x x :=
    ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)
  obtain ⟨f,_,he⟩ := hh s s (a,a) (x,x) h
  have hx : f.forward s a = x := congrArg Prod.fst he
  exact ⟨f.forward t b,by rw [← hx,f.preserves,hab]⟩

variable (hh : (full A).EdgeTransitive) (p q : A.Colour s t)

/-- Two distinct moved orbits. -/
structure TwoMoved : Prop where
  move_p : P.swap hh p ≠ p
  move_q : P.swap hh q ≠ q
  distinct : p ≠ q
  apart : P.swap hh p ≠ q

def Test (x y z : X s) : Prop := ∃ a : X t,
    (A.colour s t y a = p ∨ A.colour s t y a = q) ∧
    (A.colour s t x a = p ∨ A.colour s t x a = q ∨ A.colour s t x a = P.swap hh q) ∧
    (A.colour s t z a = p ∨ A.colour s t z a = P.swap hh p ∨ A.colour s t z a = q)

theorem test_iff (hm : P.TwoMoved hh p q) {o x y z : X s}
    (hx : P.Domain o x) (hy : P.Domain o y) (hz : P.Domain o z) :
    P.Test hh p q x y z ↔ x = y ∨ z = y := by
  have hpq : p ≠ P.swap hh q := fun h => hm.apart ((congrArg (P.swap hh) h).trans (P.swap_involutive hh q))
  have hppqq : P.swap hh p ≠ P.swap hh q := fun h => hm.distinct ((P.swap_involutive hh p).symm.trans ((congrArg (P.swap hh) h).trans (P.swap_involutive hh q)))
  constructor
  · rintro ⟨a,ha,hx',hz'⟩
    rcases ha with ha | ha
    · left
      rcases P.two_points hx hy with he | he
      · exact he
      · rw [he,← P.swap_actual hh,ha] at hx'
        exact (hx'.elim hm.move_p (fun h => h.elim hm.apart hppqq)).elim
    · right
      rcases P.two_points hz hy with he | he
      · exact he
      · rw [he,← P.swap_actual hh,ha] at hz'
        exact (hz'.elim (Ne.symm hpq) (fun h => h.elim (Ne.symm hppqq) hm.move_q)).elim
  · rintro (he | he)
    · obtain ⟨a,ha⟩ := realized_over hh (P.moved_realized hh hm.move_p) y
      refine ⟨a,Or.inl ha,Or.inl (he ▸ ha),?_⟩
      rcases P.two_points hz hy with he | he
      · exact Or.inl (he ▸ ha)
      · rw [he,← P.swap_actual hh,ha]; exact Or.inr (Or.inl rfl)
    · obtain ⟨a,ha⟩ := realized_over hh (P.moved_realized hh hm.move_q) y
      refine ⟨a,Or.inr ha,?_,Or.inr (Or.inr (he ▸ ha))⟩
      rcases P.two_points hx hy with he | he
      · exact Or.inr (Or.inl (he ▸ ha))
      · rw [he,← P.swap_actual hh,ha]; exact Or.inr (Or.inr rfl)

theorem nae_test (hm : P.TwoMoved hh p q) {o x y z : X s}
    (hx : P.Domain o x) (hy : P.Domain o y) (hz : P.Domain o z) :
    P.Test hh p q (P.mate x) y (P.mate z) ↔ x ≠ y ∨ z ≠ y := by
  rw [P.test_iff hh p q hm (P.mate_domain hx) hy (P.mate_domain hz),P.mate_eq_iff_ne hx hy,P.mate_eq_iff_ne hz hy]

noncomputable def code (o : X s) : BooleanCode X (RefSlot.{u,v} s) where
  domain a := P.Domain o (entry a)
  bit a := by classical exact decide (entry a ≠ o)
  onto b := by
    classical
    cases b
    · exact ⟨unaryAssignment o,Or.inl rfl,by simp [entry_unary]⟩
    · exact ⟨unaryAssignment (P.mate o),Or.inr rfl,by simp [entry_unary,P.fixed_free]⟩

theorem bit_eq_iff (o : X s) {a b : Assignment (RefSlot.{u,v} s) X}
    (ha : (P.code o).domain a) (hb : (P.code o).domain b) :
    (P.code o).bit a = (P.code o).bit b ↔ entry a = entry b := by
  classical
  change P.Domain o (entry a) at ha
  change P.Domain o (entry b) at hb
  change decide (entry a ≠ o) = decide (entry b ≠ o) ↔ _
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha,hb] <;> simp [P.fixed_free,Ne.symm (P.fixed_free o)]

theorem nae_iff (o : X s) (a : Assignment (BooleanCode.Copies (RefSlot.{u,v} s) 3) X) :
    (P.code o).NAERelation a ↔
      (∀ i : Fin 3, P.Domain o (entry (BooleanCode.component a i))) ∧
      (entry (BooleanCode.component a 0) ≠ entry (BooleanCode.component a 1) ∨
        entry (BooleanCode.component a 2) ≠ entry (BooleanCode.component a 1)) := by
  constructor
  · rintro ⟨hd,hn⟩
    refine ⟨hd,?_⟩
    by_contra hc
    push Not at hc
    obtain ⟨i,j,hij⟩ := hn
    have hb (i : Fin 3) : (P.code o).bit (BooleanCode.component a i) = (P.code o).bit (BooleanCode.component a 1) := by
      apply (P.bit_eq_iff o (hd i) (hd 1)).mpr
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl | rfl
      · exact hc.1
      · rfl
      · exact hc.2
    exact hij ((hb i).trans (hb j).symm)
  · rintro ⟨hd,h | h⟩
    · exact ⟨hd,⟨0,1,fun he => h ((P.bit_eq_iff o (hd 0) (hd 1)).mp he)⟩⟩
    · exact ⟨hd,⟨2,1,fun he => h ((P.bit_eq_iff o (hd 2) (hd 1)).mp he)⟩⟩

abbrev Terminal (s : S) (r : S) : Type v := BooleanCode.Copies (RefSlot.{u,v} s) 3 r
abbrev Auxiliary (s : S) (r : S) : Type v := BooleanCode.Copies (RefSlot.{u,v} s) 2 r
abbrev GadgetVar (s t : S) := FrameAnd (RefSlot.{u,v} s)
    (FrameAnd (Terminal.{u,v} s) (FrameAnd (Auxiliary.{u,v} s) (RefSlot.{u,v} t)))

def origin (s t : S) : GadgetVar.{u,v} s t s := .inl ⟨⟨rfl⟩⟩
def term (s t : S) (i : Fin 3) : GadgetVar.{u,v} s t s := .inr (.inl (i,⟨⟨rfl⟩⟩))
def aux (s t : S) (i : Fin 2) : GadgetVar.{u,v} s t s := .inr (.inr (.inl (i,⟨⟨rfl⟩⟩)))
def witness (s t : S) : GadgetVar.{u,v} s t t := .inr (.inr (.inr ⟨⟨rfl⟩⟩))

theorem gadget_finite (s t : S) : FiniteFamily (GadgetVar.{u,v} s t) :=
  (refSlot_finite s).sum ((BooleanCode.copies_finite (refSlot_finite s) 3).sum
    ((BooleanCode.copies_finite (refSlot_finite s) 2).sum (refSlot_finite t)))

noncomputable def constraints : List (BinaryConstraint A (GadgetVar.{u,v} s t)) :=
  [⟨s,s,origin s t,term s t 0,fun c => c = A.identity s ∨ c = P.m⟩,
   ⟨s,s,origin s t,term s t 1,fun c => c = A.identity s ∨ c = P.m⟩,
   ⟨s,s,origin s t,term s t 2,fun c => c = A.identity s ∨ c = P.m⟩,
   ⟨s,s,term s t 0,aux s t 0,fun c => c = P.m⟩,
   ⟨s,s,term s t 2,aux s t 1,fun c => c = P.m⟩,
   ⟨s,t,term s t 1,witness s t,fun c => c = p ∨ c = q⟩,
   ⟨s,t,aux s t 0,witness s t,fun c => c = p ∨ c = q ∨ c = P.swap hh q⟩,
   ⟨s,t,aux s t 1,witness s t,fun c => c = p ∨ c = P.swap hh p ∨ c = q⟩]

theorem constraints_iff (f : Assignment (GadgetVar.{u,v} s t) X) :
    (∀ c ∈ P.constraints hh p q, c.Holds f) ↔
    (∀ i : Fin 3, P.Domain (f s (origin s t)) (f s (term s t i))) ∧
    f s (aux s t 0) = P.mate (f s (term s t 0)) ∧
    f s (aux s t 1) = P.mate (f s (term s t 2)) ∧
    (A.colour s t (f s (term s t 1)) (f t (witness s t)) = p ∨
      A.colour s t (f s (term s t 1)) (f t (witness s t)) = q) ∧
    (A.colour s t (f s (aux s t 0)) (f t (witness s t)) = p ∨
      A.colour s t (f s (aux s t 0)) (f t (witness s t)) = q ∨
      A.colour s t (f s (aux s t 0)) (f t (witness s t)) = P.swap hh q) ∧
    (A.colour s t (f s (aux s t 1)) (f t (witness s t)) = p ∨
      A.colour s t (f s (aux s t 1)) (f t (witness s t)) = P.swap hh p ∨
      A.colour s t (f s (aux s t 1)) (f t (witness s t)) = q) := by
  simp only [constraints,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    BinaryConstraint.Holds]
  rw [← P.domain_iff,← P.domain_iff,← P.domain_iff,P.reads,P.reads]
  constructor
  · rintro ⟨h0,h1,h2,h⟩
    refine ⟨?_,h⟩
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> assumption
  · rintro ⟨hd,h⟩
    exact ⟨hd 0,hd 1,hd 2,h⟩

/-- The gadget uses a single common real anchor and private witnesses. -/
noncomputable def naeDefinition (o : X s) (hm : P.TwoMoved hh p q) :
    PPDefinition A (unaryAssignment.{u,v} o) (P.code o).NAERelation where
  Var := GadgetVar s t
  finite := gadget_finite s t
  frameVar := fun _ j => .inl j
  terminalVar := fun _ i => .inr (.inl i)
  constraints := P.constraints hh p q
  correct a := by
    rw [P.nae_iff o a]
    constructor
    · rintro ⟨hd,hn⟩
      let x (i : Fin 3) := entry (BooleanCode.component a i)
      obtain ⟨b,hb,hx,hz⟩ := (P.nae_test hh p q hm (hd 0) (hd 1) (hd 2)).mpr hn
      let f : Assignment (GadgetVar.{u,v} s t) X := withFrame (unaryAssignment o)
        (withFrame a (withFrame (fun r i => unaryAssignment (P.mate (x (if i.1 = 0 then 0 else 2))) r i.2)
          (unaryAssignment b)))
      refine ⟨f,fun _ _ => rfl,fun _ _ => rfl,?_⟩
      apply (P.constraints_iff hh p q f).mpr
      exact ⟨hd,rfl,rfl,hb,hx,hz⟩
    · rintro ⟨f,hf,ha,hc⟩
      have ho : f s (origin s t) = o := hf s ⟨⟨rfl⟩⟩
      have he (i : Fin 3) : f s (term s t i) = entry (BooleanCode.component a i) := ha s (i,⟨⟨rfl⟩⟩)
      obtain ⟨hd,hu,hv,hy,hx,hz⟩ := (P.constraints_iff hh p q f).mp hc
      rw [ho] at hd
      have hd' (i : Fin 3) : P.Domain o (entry (BooleanCode.component a i)) := he i ▸ hd i
      refine ⟨hd', (P.nae_test hh p q hm (hd' 0) (hd' 1) (hd' 2)).mp ?_⟩
      rw [hu,he 0] at hx
      rw [hv,he 2] at hz
      rw [he 1] at hy
      exact ⟨f t (witness s t),hy,hx,hz⟩

theorem obstruction (o : X s) (hm : P.TwoMoved hh p q) : HasNAEObstruction A :=
  ⟨RefSlot.{u,v} s,RefSlot.{u,v} s,unaryAssignment o,refSlot_finite s,refSlot_finite s,
    P.code o,⟨P.naeDefinition hh p q o hm⟩⟩

/-- In the absence of the finite obstruction, every moved colour belongs
    to one and the same two-element orbit. -/
theorem single_transposition (o : X s) (hno : ¬ HasNAEObstruction A)
    (hp : P.swap hh p ≠ p) (hq : P.swap hh q ≠ q) : q = p ∨ q = P.swap hh p := by
  by_contra hn
  push Not at hn
  exact hno (P.obstruction hh p q o ⟨hp,hq,Ne.symm hn.1,Ne.symm hn.2⟩)

/-- On the self palette the identity and the mate already form the moved pair. -/
theorem swap_identity (hh : (full A).EdgeTransitive) (o : X s) : P.swap hh (A.identity s) = P.m := by
  have h := (A.identity_iff s o o).mpr rfl
  rw [← h,P.swap_actual]
  exact (P.reads _ _).mpr (P.involutive _).symm

theorem mate_ne_identity (o : X s) : P.m ≠ A.identity s := by
  intro h
  have he := (P.reads o (P.mate o)).mpr rfl
  rw [h] at he
  exact P.fixed_free o ((A.identity_iff _ _ _).mp he).symm

theorem self_external_fixed (hh : (full A).EdgeTransitive) (o : X s) (hno : ¬ HasNAEObstruction A)
    (c : A.Colour s s) (he : c ≠ A.identity s) (hm : c ≠ P.m) : P.swap hh c = c := by
  by_contra hn
  have hmove : P.swap hh (A.identity s) ≠ A.identity s := by
    rw [P.swap_identity hh o]; exact P.mate_ne_identity o
  rcases P.single_transposition hh (A.identity s) c o hno hmove hn with h | h
  · exact he h
  · exact hm (h.trans (P.swap_identity hh o))

theorem swap_mate (hh : (full A).EdgeTransitive) (o : X s) : P.swap hh P.m = A.identity s := by
  rw [← P.swap_identity hh o,P.swap_involutive]

theorem external_left (hh : (full A).EdgeTransitive) (hno : ¬ HasNAEObstruction A)
    {x y : X s} (h : ¬ P.Domain x y) : A.colour s s (P.mate x) y = A.colour s s x y := by
  rw [← P.swap_actual hh]
  apply P.self_external_fixed hh x hno
  · intro he; exact h ((P.domain_iff _ _).mpr (Or.inl he))
  · intro he; exact h ((P.domain_iff _ _).mpr (Or.inr he))

theorem external_right (hh : (full A).EdgeTransitive) (hno : ¬ HasNAEObstruction A)
    {x y : X s} (h : ¬ P.Domain x y) : A.colour s s x (P.mate y) = A.colour s s x y := by
  have hy : ¬ P.Domain y x := by
    intro hy
    rcases hy with he | he
    · exact h (Or.inl he.symm)
    · exact h (Or.inr (by rw [he,P.involutive]))
  rw [A.colour_converse s s (P.mate y) x,A.colour_converse s s y x,P.external_left hh hno hy]

end Packet
end NspFormalization.PacketSwaps
