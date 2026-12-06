import NspFormalization.SafeSpokeGeometry
import NspFormalization.SafeMenuCompilerCorrect

namespace NspFormalization.SafeCommonEnds
open CutGeometry RankTransversal RankOrdered ReferenceRankPlacement ExteriorSpokeExtrema
open SafeSpokeGeometry BinaryExtraction TopCuts Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {E F : Setoid (X s)} {h : Adjacent (A := A) E F} {o : X s}
variable (D : Data h o)
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (floor : AboveFloor A s E)
include hn hh hno floor

/-- The selected colour is uniform over all actual fine open states, with
    no assumptions about any repeated or mixed triangle menu. -/
theorem common_repeated :
    ∃ d : A.Colour s s, D.Forward d ∧ ∀ t (p : A.Colour s t),
      OpenState D p → SafeMixedMenu.Menu p p d := by
  obtain ⟨d,hd,hr⟩ := SafeRepeatedColour.common_repeated D hn hh hno floor
    (fun _ p => OpenState D p)
    (fun t p y hp he => state_infinite D (full_edge_transitive hh) hp
      (show Fibre (F := F) (o := o) p y o from ⟨F.iseqv.refl o,he⟩))
  refine ⟨d,hd,?_⟩
  intro t p hp
  obtain ⟨y,a,up,ha,he⟩ := hp
  exact hr t p ⟨y,a,up,ha,he⟩ ⟨a,y,ha.1,ha.2⟩

/-- Both signs of any menu on a common open ray allow the same common
    repeated colour, using the native polynomial NAE reduction. -/
theorem common :
    ∃ d : A.Colour s s, D.Forward d ∧ ∀ t (p q : A.Colour s t) (y : X t) (up : Bool),
      HasEnd D p y up → HasEnd D q y up →
        SafeMixedMenu.Menu p q d ∧ SafeMixedMenu.Menu p q (A.converse s s d) := by
  obtain ⟨d,hd,hr⟩ := common_repeated D hn hh hno floor
  refine ⟨d,hd,?_⟩
  intro t p q y up hp hq
  obtain ⟨a,ha,_⟩ := hp (value h o o)
  obtain ⟨b,hb,_⟩ := hq (value h o o)
  have rp : SafeMixedMenu.Menu p p d := hr t p ⟨y,a,up,ha,hp⟩
  have rq : SafeMixedMenu.Menu q q d := hr t q ⟨y,b,up,hb,hq⟩
  have realP : ∃ (x : X s) (z : X t), A.colour s t x z = p := ⟨a,y,ha.2⟩
  have realQ : ∃ (x : X s) (z : X t), A.colour s t x z = q := ⟨b,y,hb.2⟩
  obtain ⟨⟨c,hc,hpc⟩,⟨e,he,he',hpe⟩⟩ := mixed_signs D hp hq
  have hd' := SafeMenuCompilerCorrect.safe_of_signs D p q d e hn hh hno c hd hc he he'
    realP realQ rp rq hpc hpe
  obtain ⟨⟨c',hc',hqc⟩,⟨e',he'',he''',hqe⟩⟩ := mixed_signs D hq hp
  have hrev := SafeMenuCompilerCorrect.safe_of_signs D q p d e' hn hh hno c' hd hc' he'' he'''
    realQ realP rq rp hqc hqe
  exact ⟨hd',hrev.swap12⟩

/-- Actual fine labels of two points in the named parent can be used as
    the two spoke states. Both new edge orientations are legal at the
    anchor, uniformly over all choices of that anchor. -/
theorem common_anchor :
    ∃ d : A.Colour s s, D.Forward d ∧ ∀ t (z : X t) (a b : X s) (up : Bool),
      HasEnd D (A.colour s t a z) z up → HasEnd D (A.colour s t b z) z up →
      Triangle A t s s (A.colour t s z a) d (A.colour t s z b) ∧
      Triangle A t s s (A.colour t s z a) (A.converse s s d) (A.colour t s z b) := by
  obtain ⟨d,hd,hs⟩ := common D hn hh hno floor
  refine ⟨d,hd,?_⟩
  intro t z a b up ha hb
  obtain ⟨hm,hm'⟩ := hs t _ _ z up ha hb
  exact ⟨by simpa only [← A.colour_converse] using hm.swap23.swap12,
    by simpa only [← A.colour_converse] using hm'.swap23.swap12⟩

end NspFormalization.SafeCommonEnds
