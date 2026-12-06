import NspFormalization.SafeRepeatedColour
import NspFormalization.ExteriorSpokeCofinality
import NspFormalization.InteriorSpokeEnds

namespace NspFormalization.SafeSpokeGeometry
open CutGeometry RankTransversal RankOrdered ReferenceRankPlacement ExteriorSpokeExtrema
open ExteriorSpokeCuts TopCuts OrderedRankActions CutMapFactorization BinaryExtraction
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s t : S} {E F : Setoid (X s)} {h : Adjacent (A := A) E F} {o : X s}
variable (D : Data h o)

/-- The selected open end of a fine spoke, within the actual named parent. -/
def HasEnd (p : A.Colour s t) (y : X t) (up : Bool) : Prop :=
  let _ := D.ownerOrder
  ∀ q : Owner h o, ∃ x, Fibre (F := F) (o := o) p y x ∧
    if up then q < value h o x else value h o x < q

/-- An open direction can be transported by a parent-preserving actual map. -/
theorem end_move {p : A.Colour s t} {y : X t} {up : Bool}
    (g : Relabelling A) (hg : F.r o (g.forward s o)) (hp : HasEnd D p y up) :
    HasEnd D p (g.forward t y) up := by
  let _ := D.ownerOrder
  intro q
  obtain ⟨a,ha,haq⟩ := value_surj (h := h) (o := o) q
  let a' := g.backward s a
  have hga : g.forward s a' = a := g.forward_backward s a
  have ha' : F.r o a' := (class_move (h := h) g hg a').mp (hga ▸ ha)
  obtain ⟨b,hb,hlt⟩ := hp (value h o a')
  refine ⟨g.forward s b,⟨(class_move (h := h) g hg b).mpr hb.1,(g.preserves _ _ _ _).trans hb.2⟩,?_⟩
  cases up
  · change value h o (g.forward s b) < q
    rw [← haq,← hga]
    exact (order_move D g hg hb.1 ha').mpr hlt
  · change q < value h o (g.forward s b)
    rw [← haq,← hga]
    exact (order_move D g hg ha' hb.1).mpr hlt

/-- For nonempty spoke fibres in the parent, the open direction is read
    by the exact fine colour; the anchor need not have the reference sort. -/
theorem end_transfer (hh : (full A).EdgeTransitive) {p : A.Colour s t}
    {y z : X t} {a b : X s} {up : Bool}
    (ha : Fibre (F := F) (o := o) p y a) (hb : Fibre (F := F) (o := o) p z b)
    (hp : HasEnd D p y up) : HasEnd D p z up := by
  obtain ⟨g,_,he⟩ := hh s t (a,y) (b,z) (ha.2.trans hb.2.symm)
  have hga : g.forward s a = b := congrArg Prod.fst he
  have hgy : g.forward t y = z := congrArg Prod.snd he
  have hf : F.r (g.forward s o) b := by
    rw [← hga]
    exact (h.upper _ _ _ _ (g.preserves s s o a)).mpr ha.1
  have hg := F.iseqv.trans hb.1 (F.iseqv.symm hf)
  rw [← hgy]
  exact end_move D g hg hp

/-- One open end implies infinitely many actual child values. -/
theorem infinite_of_end {p : A.Colour s t} {y : X t} {up : Bool} (hp : HasEnd D p y up) :
    Infinite (SafeRepeatedColour.FibreValues h o p y) := by
  let _ := D.ownerOrder
  have hn : ∃ q, q ∈ SafeRepeatedColour.FibreValues h o p y := by
    obtain ⟨x,hx,_⟩ := hp (value h o o)
    exact ⟨value h o x,x,hx.1,hx.2,rfl⟩
  cases up
  · apply SafeRepeatedColour.fibre_infinite (reverseData D) hn
    intro q hq
    obtain ⟨x,hx,he⟩ := hp q
    exact ⟨value h o x,⟨x,hx.1,hx.2,rfl⟩,(reverse_value_lt D _ _).mpr he⟩
  · apply SafeRepeatedColour.fibre_infinite D hn
    intro q hq
    obtain ⟨x,hx,he⟩ := hp q
    exact ⟨value h o x,⟨x,hx.1,hx.2,rfl⟩,he⟩

/-- A nonempty fine state has an open direction in the named parent. -/
def OpenState (p : A.Colour s t) : Prop :=
  ∃ (y : X t) (a : X s) (up : Bool), Fibre (F := F) (o := o) p y a ∧ HasEnd D p y up

theorem state_infinite (hh : (full A).EdgeTransitive) {p : A.Colour s t} {y : X t} {a : X s}
    (hs : OpenState D p) (ha : Fibre (F := F) (o := o) p y a) :
    Infinite (SafeRepeatedColour.FibreValues h o p y) := by
  obtain ⟨z,b,up,hb,he⟩ := hs
  exact infinite_of_end D (end_transfer D hh hb ha he)

/-- Two states at a common anchor with the same open direction have both
    strict orderings, witnessed by actual fine pairs in the parent. -/
theorem mixed_orders {p q : A.Colour s t} {y : X t} {up : Bool}
    (hp : HasEnd D p y up) (hq : HasEnd D q y up) :
    let _ := D.ownerOrder
    (∃ a b, Fibre (F := F) (o := o) p y a ∧ Fibre (F := F) (o := o) q y b ∧ value h o a < value h o b) ∧
    (∃ a b, Fibre (F := F) (o := o) p y a ∧ Fibre (F := F) (o := o) q y b ∧ value h o b < value h o a) := by
  let _ := D.ownerOrder
  obtain ⟨a,ha,_⟩ := hp (value h o o)
  obtain ⟨b,hb,_⟩ := hq (value h o o)
  cases up
  · obtain ⟨a',ha',hlt⟩ := hp (value h o b)
    obtain ⟨b',hb',hlt'⟩ := hq (value h o a)
    exact ⟨⟨a',b,ha',hb,hlt⟩,⟨a,b',ha,hb',hlt'⟩⟩
  · obtain ⟨b',hb',hlt⟩ := hq (value h o a)
    obtain ⟨a',ha',hlt'⟩ := hp (value h o b)
    exact ⟨⟨a,b',ha,hb',hlt⟩,⟨a',b,ha',hb,hlt'⟩⟩

/-- Both strict menu signs from actual open fibres. -/
theorem mixed_signs {p q : A.Colour s t} {y : X t} {up : Bool}
    (hp : HasEnd D p y up) (hq : HasEnd D q y up) :
    (∃ d, D.Forward d ∧ Triangle A s s t d q p) ∧
    (∃ d, RankColour E F d ∧ ¬ D.Forward d ∧ Triangle A s s t d q p) := by
  let _ := D.ownerOrder
  obtain ⟨⟨a,b,ha,hb,hab⟩,⟨c,d,hc,hd,hdc⟩⟩ := mixed_orders D hp hq
  refine ⟨⟨A.colour s s a b,((value_lt D ha.1 hb.1).mp hab).2,a,b,y,rfl,hb.2,ha.2⟩,?_⟩
  have hlt := (value_lt D hd.1 hc.1).mp hdc
  have hne : ¬ E.r c d := fun he => hlt.1 (E.iseqv.symm he)
  have hr : RankColour E F (A.colour s s c d) := ⟨c,d,rfl,F.iseqv.trans (F.iseqv.symm hc.1) hd.1,hne⟩
  refine ⟨A.colour s s c d,hr,fun hf => lt_asymm hdc ((value_lt D hc.1 hd.1).mpr ⟨hne,hf⟩),c,d,y,rfl,hd.2,hc.2⟩

section Outside
variable [Finite S] [DecidableEq S] [∀ r u, Finite (A.Colour r u)] [∀ r, Countable (X r)] [Infinite (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (floor : AboveFloor A s E)
include hn hh hno floor

/-- The outside-parent case: a repeated square crosses the parent cut. -/
theorem crossing_ends {p : A.Colour s t} {y : X t} {a : X s}
    (ha : Fibre (F := F) (o := o) p y a)
    (hcross : ∃ x x' : X s, ∃ z : X t, A.colour s t x z = p ∧ A.colour s t x' z = p ∧ ¬ F.r x x') :
    HasEnd D p y true ∧ HasEnd D p y false := by
  have he := ExteriorSpokeCofinality.of_crossing_square hn hh hno floor D ha hcross
  exact ⟨fun q => (he q).1,fun q => (he q).2⟩
end Outside

section Top
variable (hall : ∀ a b, F.r a b)

/-- Exterior in a full top, including finite anchor sorts with no cut map. -/
theorem exterior_ends (hh : (full A).EdgeTransitive) {p : A.Colour s t} {y : X t} {a : X s}
    (ha : A.colour s t a y = p)
    (outside : let _ := D.ownerOrder; ¬ ∃ f : X t → OpenCut (Owner h o), RealEquivariant (globalAction D hall) f) :
    HasEnd D p y true ∧ HasEnd D p y false := by
  have he := TopSpokeCutMaps.exterior_ends D hall hh ⟨value h o a,a,ha,rfl⟩ outside
  constructor
  · intro q
    obtain ⟨b,hb,hlt⟩ := (he q).1
    exact ⟨b,⟨hall o b,hb⟩,hlt⟩
  · intro q
    obtain ⟨b,hb,hlt⟩ := (he q).2
    exact ⟨b,⟨hall o b,hb⟩,hlt⟩

variable {T : Setoid (X t)} (hT : IsTop A t T) (z : X t) (U : Data (topAdjacent hT) z)
variable [Finite (A.Colour s s)] [Finite (A.Colour t t)]
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
include hh hT z U

/-- Strict upper-ray states at a synchronized interior anchor. -/
theorem interior_upper :
    let _ := D.ownerOrder
    let _ := D.dense
    let _ := D.noMin
    ∀ (f : X t → OpenCut (Owner h o)), RealEquivariant (globalAction D hall) f →
      ∀ (a : X s) (y : X t), f y < OpenCut.principal (value h o a) →
        HasEnd D (A.colour s t a y) y true := by
  let _ := D.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  dsimp only
  intro f ef a y hs q
  obtain ⟨b,hb,hlt⟩ := (InteriorSpokeEnds.upper_ends D hall hT z U hh f ef a y hs).1 (OpenCut.principal q)
  exact ⟨b,⟨hall o b,hb⟩,OpenCut.principal_strictMono.lt_iff_lt.mp hlt⟩

/-- Strict lower-ray states at a synchronized interior anchor. -/
theorem interior_lower :
    let _ := D.ownerOrder
    let _ := D.dense
    let _ := D.noMin
    ∀ (f : X t → OpenCut (Owner h o)), RealEquivariant (globalAction D hall) f →
      ∀ (a : X s) (y : X t), OpenCut.principal (value h o a) < f y →
        HasEnd D (A.colour s t a y) y false := by
  let _ := D.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  dsimp only
  intro f ef a y hs q
  obtain ⟨b,hb,hlt⟩ := (InteriorSpokeEnds.lower_ends D hall hT z U hh f ef a y hs).1 (OpenCut.principal q)
  exact ⟨b,⟨hall o b,hb⟩,OpenCut.principal_strictMono.lt_iff_lt.mp hlt⟩
end Top

end NspFormalization.SafeSpokeGeometry
