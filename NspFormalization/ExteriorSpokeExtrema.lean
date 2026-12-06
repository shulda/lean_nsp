import NspFormalization.ReferenceRankPlacement
import NspFormalization.UnaryOwnerAlgebraicity

namespace NspFormalization.ExteriorSpokeExtrema
open CutGeometry RankTransversal RankOrdered TopCuts RankSigns
open ReferenceRankPlacement CoordinateForest RootedMaps OrbitAvoidance OwnerFrameAlgebraicity
open Cslib.Complexity BinaryExtraction
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s t : S} {E F : Setoid (X s)} {h : Adjacent (A := A) E F} {o : X s}

/-- The actual neighbours of a real anchor, in one named parent. -/
def Fibre (p : A.Colour s t) (y : X t) (x : X s) : Prop :=
  F.r o x ∧ A.colour s t x y = p

include h in
/-- A parent-fixing relabelling transports real membership and order. -/
theorem class_move (e : Relabelling A) (he : F.r o (e.forward s o)) (x : X s) :
    F.r o (e.forward s x) ↔ F.r o x := by
  have h' := h.upper _ _ _ _ (e.preserves s s o x)
  exact ⟨fun hx => h'.mp (F.iseqv.trans (F.iseqv.symm he) hx),
    fun hx => F.iseqv.trans he (h'.mpr hx)⟩

variable (D : Data h o)

theorem value_eq {a b : X s} (ha : F.r o a) (hb : F.r o b) :
    value h o a = value h o b ↔ E.r a b := by
  rw [value_of_class ha,value_of_class hb]
  exact ⟨fun he => Quotient.exact (s := lowerCut h.upper o E) he,fun he => Quotient.sound (s := lowerCut h.upper o E) he⟩

theorem value_lt {a b : X s} (ha : F.r o a) (hb : F.r o b) :
    @LT.lt _ D.ownerOrder.toLT (value h o a) (value h o b) ↔ ¬ E.r a b ∧ D.Forward (A.colour s s a b) := by
  rw [value_of_class ha,value_of_class hb]
  exact D.owner_lt _ _

theorem order_move (e : Relabelling A) (he : F.r o (e.forward s o)) {a b : X s}
    (ha : F.r o a) (hb : F.r o b) :
    @LT.lt _ D.ownerOrder.toLT (value h o (e.forward s a)) (value h o (e.forward s b)) ↔
      @LT.lt _ D.ownerOrder.toLT (value h o a) (value h o b) := by
  rw [value_lt D ((class_move (h := h) e he a).mpr ha) ((class_move (h := h) e he b).mpr hb),
    value_lt D ha hb,e.preserves s s a b]
  exact and_congr_left (fun _ => not_congr (h.lower _ _ _ _ (e.preserves s s a b)))

/-- Extremality of one child value among a spoke fibre is invariant under
    the joint parent and real anchor stabilizer. -/
def Extreme (p : A.Colour s t) (y : X t) (upper : Bool) (a : X s) : Prop :=
  let _ := D.ownerOrder
  ∀ x, Fibre (F := F) (o := o) p y x →
    if upper then value h o x ≤ value h o a else value h o a ≤ value h o x

theorem extreme_fixed {p : A.Colour s t} {y : X t} {a : X s} {upper : Bool}
    (ha : Fibre (F := F) (o := o) p y a) (extreme : Extreme D p y upper a)
    (e : Relabelling A) (he : F.r o (e.forward s o)) (hy : e.forward t y = y) :
    E.r a (e.forward s a) := by
  let _ := D.ownerOrder
  have move (x : X s) : Fibre (F := F) (o := o) p y (e.forward s x) ↔ Fibre (F := F) (o := o) p y x := by
    have hc : A.colour s t (e.forward s x) y = A.colour s t x y := by
      calc
        _ = A.colour s t (e.forward s x) (e.forward t y) := congrArg (A.colour s t (e.forward s x)) hy.symm
        _ = _ := e.preserves s t x y
    unfold Fibre
    rw [class_move (h := h) e he x,hc]
  have hga := (move a).mpr ha
  have moved : Extreme D p y upper (e.forward s a) := by
    intro x hx
    let b := e.backward s x
    have hbx : e.forward s b = x := e.forward_backward s x
    have hb := (move b).mp (hbx.symm ▸ hx)
    have hb' := extreme b hb
    have hle (c d : X s) (hc : F.r o c) (hd : F.r o d) :
        value h o (e.forward s c) ≤ value h o (e.forward s d) ↔ value h o c ≤ value h o d := by
      rw [← not_lt,← not_lt,order_move D e he hd hc]
    cases upper
    · have h' := (hle a b ha.1 hb.1).mpr hb'
      simpa [hbx] using h'
    · have h' := (hle b a hb.1 ha.1).mpr hb'
      simpa [hbx] using h'
  have h₁ := extreme _ hga
  have h₂ := moved _ ha
  apply (value_eq (h := h) ha.1 hga.1).mp
  cases upper
  · exact le_antisymm h₁ h₂
  · exact le_antisymm h₂ h₁

section Native
variable [Finite S] [DecidableEq S] [∀ r u, Finite (A.Colour r u)] [∀ r, Countable (X r)] [Infinite (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (floor : AboveFloor A s E)

omit [∀ r, Countable (X r)] [Infinite (X s)] in
include hh hno floor in
/-- The stabilizer of a parent has infinitely many images of a child
    owner in that parent. Real homogeneity supplies all representatives. -/
theorem parent_orbit_infinite {a : X s} (ha : F.r o a) :
    Infinite ((cutAction E h.lower).Orbit
      (fixingTuple (fun _ : Unit => cutAction F h.upper) (fun _ => Quotient.mk F o)) (Quotient.mk E a)) := by
  let Q := Owner h o
  let T := cutAction E h.lower
  let G := fixingTuple (fun _ : Unit => cutAction F h.upper) (fun _ => Quotient.mk F o)
  let : Infinite Q := quotient_infinite hh hno h o floor
  let f : Q → Quotient E := Quotient.lift (fun b => Quotient.mk E b.val) (fun _ _ he => Quotient.sound he)
  have fi : Function.Injective f := by
    intro u v he
    revert he
    refine Quotient.inductionOn₂ u v ?_
    intro u v he
    exact Quotient.sound (Quotient.exact (s := E) he)
  have image (q : Q) : ∃ e, G.mem e ∧ T.act e (Quotient.mk E a) = f q := by
    obtain ⟨b,rfl⟩ := Quotient.mk_surjective q
    obtain ⟨e,he⟩ := sort_transitive (full_edge_transitive hh) s a b.val
    change e.forward s a = b.val at he
    have hF : F.r o (e.forward s o) := by
      have hx : F.r (e.forward s o) (e.forward s a) := (h.upper _ _ _ _ (e.preserves s s o a)).mpr ha
      rw [he] at hx
      exact F.iseqv.trans (in_class b) (F.iseqv.symm hx)
    refine ⟨e,fun _ => ?_,?_⟩
    · change Quotient.mk F (e.forward s o) = Quotient.mk F o
      exact Quotient.sound (F.iseqv.symm hF)
    · change Quotient.mk E (e.forward s a) = Quotient.mk E b.val
      rw [he]
  let f' (q : Q) : T.Orbit G (Quotient.mk E a) := ⟨f q,image q⟩
  apply not_finite_iff_infinite.mp
  intro hfin
  let : Finite Q := Finite.of_injective f' (fun _ _ he => fi (congrArg Subtype.val he))
  exact not_finite Q

include hn hh hno floor in
/-- A mixed spoke with neighbours in two actual parents cannot have a
    greatest or least child value in either fibre. -/
theorem no_extreme {p : A.Colour s t} {y : X t} {a b : X s} {upper : Bool}
    (ha : Fibre (F := F) (o := o) p y a) (hb : A.colour s t b y = p) (hout : ¬ F.r o b) :
    ¬ Extreme D p y upper a := by
  intro ext
  let K : Setoid (X t) := ⟨Eq,⟨Eq.refl,Eq.symm,Eq.trans⟩⟩
  have hK : ColourInvariant (A.colour t t) K := by
    intro x y z w hc
    change x = y ↔ z = w
    rw [← A.identity_iff t x y,← A.identity_iff t z w,hc]
  let P := cutAction F h.upper
  let G := fixingTuple (fun _ : Unit => P) (fun _ => Quotient.mk F o)
  let T := cutAction E h.lower
  let U := cutAction K hK
  have hinf : Infinite (T.Orbit G (Quotient.mk E a)) := parent_orbit_infinite (h := h) hh hno floor ha.1
  have fixed (e : Relabelling A) (he : G.mem e) (hy : U.act e (Quotient.mk K y) = Quotient.mk K y) :
      T.act e (Quotient.mk E a) = Quotient.mk E a := by
    have hep : Quotient.mk F (e.forward s o) = Quotient.mk F o := he ()
    have hy' : e.forward t y = y := Quotient.exact (s := K) hy
    exact Quotient.sound (E.iseqv.symm (extreme_fixed D ha ext e (F.iseqv.symm (Quotient.exact hep)) hy'))
  obtain ⟨f,hf⟩ := UnaryOwnerAlgebraicity.global_map_of_frame_fixed hn hh hno
    (fun _ : Unit => s) (fun _ => F) (fun _ => h.upper) K hK E h.lower floor
    (fun _ => Quotient.mk F o) (Quotient.mk K y) (Quotient.mk E a) hinf fixed
  obtain ⟨e,_,he⟩ := full_edge_transitive hh s t (a,y) (b,y) (ha.2.trans hb.symm)
  have hea : e.forward s a = b := congrArg Prod.fst he
  have hey : e.forward t y = y := congrArg Prod.snd he
  have heq : (cutAction K hK).act e (Quotient.mk K y) = Quotient.mk K y := congrArg (Quotient.mk K) hey
  have heq' : (cutAction E h.lower).act e (Quotient.mk E a) = Quotient.mk E b := congrArg (Quotient.mk E) hea
  have hh' := f.equivariant e (Quotient.mk K y)
  rw [heq,hf,heq'] at hh'
  exact hout (F.iseqv.trans ha.1 (h.refines _ _ (Quotient.exact hh')))

end Native
end NspFormalization.ExteriorSpokeExtrema
