import NspFormalization.SafeReferenceCompletion

namespace NspFormalization.SafeParentUniform
open CutGeometry RankTransversal RankOrdered ReferenceRankPlacement ExteriorSpokeExtrema
open ExteriorSpokeCuts SafeSpokeGeometry RankSigns BinaryExtraction OrbitAvoidance
open Cslib.Complexity TopCuts CoordinateForest
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {E F : Setoid (X s)} {h : Adjacent (A := A) E F} {o o' : X s}
variable (D : Data h o) (D' : Data h o')

/-- The selected common orientation transports the entire strict open ray
    of an actual spoke, including its non-reference anchor. -/
theorem end_move_between {t : S} {p : A.Colour s t} {y : X t} {up : Bool}
    (hs : ∀ q, RankColour E F q → (D.Forward q ↔ D'.Forward q))
    (g : Relabelling A) (hg : F.r o' (g.forward s o)) (hp : HasEnd D p y up) :
    HasEnd D' p (g.forward t y) up := by
  let _ := D.ownerOrder
  let _ := D'.ownerOrder
  intro q
  obtain ⟨a,ha,haq⟩ := value_surj (h := h) (o := o') q
  let b := g.backward s a
  have hgb : g.forward s b = a := g.forward_backward s a
  have hb : F.r o b := (class_move_between (h := h) g hg b).mp (hgb ▸ ha)
  obtain ⟨x,hx,hlt⟩ := hp (value h o b)
  refine ⟨g.forward s x,(fibre_move_between (h := h) g hg p y x).mpr hx,?_⟩
  cases up
  · change value h o' (g.forward s x) < q
    rw [← haq,← hgb]
    exact (order_move_between D D' hs g hg hx.1 hb).mpr hlt
  · change q < value h o' (g.forward s x)
    rw [← haq,← hgb]
    exact (order_move_between D D' hs g hg hb hx.1).mpr hlt

/-- Transporting a ray to another parent is reversible. -/
theorem end_move_between_iff {t : S} {p : A.Colour s t} {y : X t} {up : Bool}
    (hs : ∀ q, RankColour E F q → (D.Forward q ↔ D'.Forward q))
    (g : Relabelling A) (hg : F.r o' (g.forward s o)) :
    HasEnd D' p (g.forward t y) up ↔ HasEnd D p y up := by
  refine ⟨?_,end_move_between D D' hs g hg⟩
  intro hp
  have hg' : F.r o (g⁻¹.forward s o') := by
    apply (class_move_between (h := h) g hg _).mp
    change F.r o' (g.forward s (g.backward s o'))
    rw [g.forward_backward]
  have he := end_move_between D' D (fun q hq => (hs q hq).symm) g⁻¹ hg' hp
  change HasEnd D p (g.backward t (g.forward t y)) up at he
  rwa [g.backward_forward] at he

/-- Reversal changes the direction of every spoke, but preserves the
    fact that two spokes are open in the same direction. -/
theorem end_reverse {t : S} {p : A.Colour s t} {y : X t} {up : Bool} :
    HasEnd (reverseData D) p y (!up) ↔ HasEnd D p y up := by
  cases up <;> rfl

/-- There is a common end in the original order iff there is one after
    reversing the order. -/
theorem common_end_reverse {t : S} (p q : A.Colour s t) (y : X t) :
    (∃ up, HasEnd (reverseData D) p y up ∧ HasEnd (reverseData D) q y up) ↔
      (∃ up, HasEnd D p y up ∧ HasEnd D q y up) := by
  constructor
  · rintro ⟨up,hp,hq⟩
    cases up
    · exact ⟨true,(end_reverse D (up := true)).mp hp,(end_reverse D (up := true)).mp hq⟩
    · exact ⟨false,(end_reverse D (up := false)).mp hp,(end_reverse D (up := false)).mp hq⟩
  · rintro ⟨up,hp,hq⟩
    exact ⟨!up,(end_reverse D).mpr hp,(end_reverse D).mpr hq⟩

variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
include hh

/-- Any two certificates of the actual rank have a common orientation
    after at most one reversal of the second certificate. -/
theorem orientation (d : A.Colour s s) (hd : D.Forward d) :
    (∀ q, RankColour E F q → (D.Forward q ↔ D'.Forward q)) ∨
    (∀ q, RankColour E F q → (D.Forward q ↔ (reverseData D').Forward q)) := by
  have hr := D.forward_rank hd
  have align (W : Data h o') (hw : W.Forward d) (q : A.Colour s s) (hq : RankColour E F q) :
      D.Forward q ↔ W.Forward q := by
    simpa only [hd,hw,true_iff] using signs_agree D W hh hr hq
  by_cases hd' : D'.Forward d
  · exact Or.inl (align D' hd')
  · exact Or.inr (align (reverseData D') ((reverse_forward D' hr).mpr hd'))

/-- For any actual parent motion, the common-end predicate of two states
    is invariant, regardless of the choice of ordered certificates. -/
theorem common_end_between (d : A.Colour s s) (hd : D.Forward d)
    {t : S} (p q : A.Colour s t) (y : X t)
    (g : Relabelling A) (hg : F.r o' (g.forward s o)) :
    (∃ up, HasEnd D' p (g.forward t y) up ∧ HasEnd D' q (g.forward t y) up) ↔
      (∃ up, HasEnd D p y up ∧ HasEnd D q y up) := by
  have same (W : Data h o') (hs : ∀ c, RankColour E F c → (D.Forward c ↔ W.Forward c)) :
      (∃ up, HasEnd W p (g.forward t y) up ∧ HasEnd W q (g.forward t y) up) ↔
        (∃ up, HasEnd D p y up ∧ HasEnd D q y up) := by
    constructor
    · rintro ⟨up,hp,hq⟩
      exact ⟨up,(end_move_between_iff D W hs g hg).mp hp,(end_move_between_iff D W hs g hg).mp hq⟩
    · rintro ⟨up,hp,hq⟩
      exact ⟨up,(end_move_between_iff D W hs g hg).mpr hp,(end_move_between_iff D W hs g hg).mpr hq⟩
  rcases orientation D D' hh d hd with hs | hs
  · exact same D' hs
  · exact (common_end_reverse D' p q (g.forward t y)).symm.trans (same (reverseData D') hs)

section Native
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (floorE : AboveFloor A s E)
include hn hh hno floorE

/-- A single actual fine colour and its converse work in every parent,
    for every pair of states having a common open direction there.
    No agreement of the chosen local orientations is required. -/
theorem uniform_common_anchor :
    ∃ d : A.Colour s s, D.Forward d ∧
      ∀ (u : X s) (W : Data h u) (t : S) (z : X t) (a b : X s),
        (∃ up, HasEnd W (A.colour s t a z) z up ∧ HasEnd W (A.colour s t b z) z up) →
        Triangle A t s s (A.colour t s z a) d (A.colour t s z b) ∧
        Triangle A t s s (A.colour t s z a) (A.converse s s d) (A.colour t s z b) := by
  obtain ⟨d,hd,hm⟩ := SafeCommonEnds.common_anchor D hn hh hno floorE
  refine ⟨d,hd,?_⟩
  intro u W t z a b hends
  obtain ⟨g,hg⟩ := sort_transitive (full_edge_transitive hh) s o u
  change g.forward s o = u at hg
  have he : F.r u (g.forward s o) := hg.symm ▸ F.iseqv.refl u
  let y := g.backward t z
  have hy : g.forward t y = z := g.forward_backward t z
  obtain ⟨up,hp,hq⟩ := (common_end_between D W hh d hd (A.colour s t a z) (A.colour s t b z) y g he).mp
    (hy.symm ▸ hends)
  let a' := g.backward s a
  let b' := g.backward s b
  have ha : g.forward s a' = a := g.forward_backward s a
  have hb : g.forward s b' = b := g.forward_backward s b
  have cp : A.colour s t a' y = A.colour s t a z := by rw [← g.preserves s t a' y,ha,hy]
  have cq : A.colour s t b' y = A.colour s t b z := by rw [← g.preserves s t b' y,hb,hy]
  have ht := hm t y a' b' up (cp.symm ▸ hp) (cq.symm ▸ hq)
  rw [← g.preserves t s y a',← g.preserves t s y b',hy,ha,hb] at ht
  exact ht

/-- A common forward colour exists for *all* actual above-floor parent
    charts, and the same two fine colours are safe in every chart. The
    data in each parent can be chosen with the forward sign of that colour. -/
theorem uniform_parent_safe (floorF : AboveFloor A s F) :
    ∃ d : A.Colour s s, D.Forward d ∧ ∀ u : X s,
      ∃ W : Data h u, W.Forward d ∧
        (∀ p, RankColour E F p → (D.Forward p ↔ W.Forward p)) ∧
        ∀ t (a b : X s) (ha : F.r u a) (hb : F.r u b) (z : X t),
          SafeSliceAnchorApplication.ParentCondition h u hn hh hno W floorE floorF a b ha hb z →
          Triangle A t s s (A.colour t s z a) d (A.colour t s z b) ∧
          Triangle A t s s (A.colour t s z a) (A.converse s s d) (A.colour t s z b) := by
  obtain ⟨d,hd,hm⟩ := uniform_common_anchor D hh hn hno floorE
  refine ⟨d,hd,fun u => ?_⟩
  have hr := D.forward_rank hd
  obtain ⟨W⟩ := ordered_rank hn hh hno h u floorE d hr (D.acyclic d hr)
  obtain ⟨V,hV⟩ := orient_like D W hh
  refine ⟨V,(hV d hr).mp hd,hV,?_⟩
  intro t a b ha hb z hs
  exact hm u V t z a b (SafeSliceAnchorApplication.parent_common_end h u hn hh hno V floorE floorF a b ha hb z hs)

end Native
end NspFormalization.SafeParentUniform
