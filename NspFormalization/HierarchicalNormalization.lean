import NspFormalization.HierarchicalLocalNormalization
import NspFormalization.HierarchicalProjectionReadout

namespace NspFormalization.HierarchicalNormalization
open OrderPlacement OrderPlacement.LocalOrder SafeNativeRowCompiler
open SafeBandCharts SafeBandUniform SafeBandProfiles ExteriorProfiles
open ProfileNormalization SafeBandCorrespondence SafeBandProjectedAP SafeBandAPAssembly
open TwoBlockRepair SafeComponentIndependence TopSlice OrbitAvoidance CoordinateForest BinaryExtraction
open ActualCutForest SafeBandGeometry HierarchicalLevelPreservation HierarchicalProjectionReadout
open Cslib.Complexity

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {W : S → Type v} {Y T : Type v} {C : Chart A Y}
attribute [local instance] Atlas.order

section TypeStep
variable (B : Atlas C T) (t : T) (q₀ : Y) {n : Nat} (labels : Sigma W → Fin n)

/-- The selected type of a hidden pair, with the actual parent existential. -/
def TypeHidden (w : Assignment W X) (e : Edge W) : Prop :=
  StrictAt B t (w e.1.1 e.1.2) (w e.2.1 e.2.2) ∧ labels e.1 = labels e.2

theorem type_hidden_iff (w : Assignment W X) (e : Edge W) :
    TypeHidden B t labels w e ↔ ∃ q, HierarchicalLocalNormalization.HiddenAt (B.chart t q) labels w e := by
  constructor
  · rintro ⟨⟨q,hq⟩,he⟩
    exact ⟨q,hq.1,hq.2.1,hq.2.2.1,he⟩
  · rintro ⟨q,hq⟩
    exact ⟨⟨q,hq.1,hq.2.1,hq.2.2.1,rfl⟩,hq.2.2.2⟩

variable [Finite S] [DecidableEq S] [∀ s u, Finite (A.Colour s u)] [∀ s, Countable (X s)]
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (trans : Hom.Transitive C.action)

include hom normal nonhard trans in
/-- A repair at one actual parent changes only hidden pairs of its type.
    Compare the profiles at the fixed representative parent, not the
    dynamically changing actual parent. -/
theorem normalize_type (G : AtlasGeometry B) (hW : FiniteFamily W)
    (w : Assignment W X) (hv : ∀ q, HierarchicalLocalNormalization.EligibleAt (B.chart t q) labels w)
    (e : Edge W) (he : TypeHidden B t labels w e) :
    ∃ z : Assignment W X,
      (∀ a, ¬ TypeHidden B t labels w a → colour (A := A) z a = colour w a) ∧
      (∀ a, TypeHidden B t labels w a → TypeHidden B t labels z a ∧
        (exteriorRule (B.chart t q₀) (B.reader t q₀)).Includes () (colour w a) (colour z a)) ∧
      TwoBlockRepair.BlockPair.Maximal (C := B.chart t q₀)
        (R := exteriorRule (B.chart t q₀) (B.reader t q₀)) (level := ()) (colour z e) := by
  obtain ⟨q,hq⟩ := (type_hidden_iff B t labels w e).mp he
  let _ := G.dense t q
  let _ := G.noMin t q
  let _ := G.noMax t q
  obtain ⟨z,hz⟩ := HierarchicalLocalNormalization.normalize_local (B.chart t q) (B.reader t q) labels
    hom normal nonhard (G.geo t q) (G.frameFinite t q) hW w (hv q)
  obtain ⟨g,hg⟩ := trans q q₀
  let motion := B.motion t q q₀ g hg
  have strict (f : Assignment W X) (a : Edge W)
      (h : HierarchicalLocalNormalization.HiddenAt (B.chart t q) labels f a) :
      StrictPalette (B.chart t q) a.1.1 a.2.1 (colour (A := A) f a) :=
    ⟨_,_,h.1,h.2.1,h.2.2.1,rfl⟩
  refine ⟨z,?_,?_,?_⟩
  · intro a ha
    exact hz.visible a (fun h => ha ((type_hidden_iff B t labels w a).mpr ⟨q,h⟩))
  · intro a ha
    by_cases h : HierarchicalLocalNormalization.HiddenAt (B.chart t q) labels w a
    · have h' := (hz.hidden a).mp h
      exact ⟨(type_hidden_iff B t labels z a).mpr ⟨q,h'⟩,
        (includes_between _ _ _ _ g motion hom (strict w a h) (strict z a h')).mp (hz.includes a h)⟩
    · have eq := hz.visible a h
      have hs : StrictAt B t (z a.1.1 a.1.2) (z a.2.1 a.2.2) :=
        (strictAt_fine B (full_edge_transitive hom) eq.symm).mp ha.1
      refine ⟨⟨hs,ha.2⟩,?_⟩
      rw [eq]
      exact (exteriorRule (B.chart t q₀) (B.reader t q₀)).includes_refl () _
  · have h' := (hz.hidden e).mp hq
    exact (maximal_between _ _ _ _ g motion hom (strict z e h')).mp (hz.maximal e h')

end TypeStep

section Hierarchy
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)

noncomputable abbrev root := coherentAtlas H.rootAtlas H.rootBase (root_trans A)
noncomputable abbrev proper (p : CutIndex.Kind A) := coherentAtlas (H.properAtlas p) (H.properBase p) (parentTrans (H.rep p) hom)

noncomputable def localRule (k : H.Rank) : Rule A Unit :=
  match k with
  | .inl r => exteriorRule ((root H).chart r H.rootBase) ((root H).reader r H.rootBase)
  | .inr ⟨p,r⟩ => exteriorRule ((proper H p).chart r (H.properBase p)) ((proper H p).reader r (H.properBase p))

/-- One fixed exterior rule per type. Its argument is a rank, never a
    particular parent in a finite diagram. -/
noncomputable def rankRule : Rule A H.Rank where
  outside k := (localRule H k).outside ()
  symmetric k := (localRule H k).symmetric ()

def RankAllowed (k : H.Rank) {s t : S} (c : A.Colour s t) : Prop :=
  match k with
  | .inl r => ∃ b : Bool, SignRealized ((root H).chart r H.rootBase) b c
  | .inr ⟨p,r⟩ => ∃ b : Bool, SignRealized ((proper H p).chart r (H.properBase p)) b c

def RankMaximal (k : H.Rank) {s t : S} (c : A.Colour s t) : Prop :=
  ∀ d : A.Colour s t, RankAllowed H k d → (rankRule H).Includes k c d → (rankRule H).Includes k d c

variable {n : H.Rank → Nat} (labels : ∀ k, Sigma W → Fin (n k))

def HiddenEdge (k : H.Rank) (w : Assignment W X) (e : Edge W) : Prop :=
  H.Hidden k (fun j => (labels j e.1).val) (fun j => (labels j e.2).val)
    (w e.1.1 e.1.2) (w e.2.1 e.2.2)

theorem hidden_root (r : H.RootType) (w : Assignment W X) (e : Edge W) :
    HiddenEdge H labels (.inl r) w e ↔ TypeHidden (root H) r (labels (.inl r)) w e := by
  change (StrictAt H.rootAtlas r _ _ ∧ _ = _) ↔ (StrictAt (root H) r _ _ ∧ _ = _)
  exact and_congr ((coherent_strictAt H.rootAtlas H.rootBase (root_trans A) r _ _).symm)
    ⟨Fin.ext,congrArg Fin.val⟩

theorem hidden_proper (p : CutIndex.Kind A) (r : H.ProperType p) (w : Assignment W X) (e : Edge W) :
    HiddenEdge H labels (.inr ⟨p,r⟩) w e ↔ TypeHidden (proper H p) r (labels (.inr ⟨p,r⟩)) w e := by
  change (StrictAt (H.properAtlas p) r _ _ ∧ _ = _) ↔ (StrictAt (proper H p) r _ _ ∧ _ = _)
  exact and_congr ((coherent_strictAt (H.properAtlas p) (H.properBase p) (parentTrans (H.rep p) hom) r _ _).symm)
    ⟨Fin.ext,congrArg Fin.val⟩

/-- An actual single-parent normalization, expressed as a hierarchy-level
    edit. The chosen parent and the child partition are recomputed from w. -/
theorem native_step (hW : FiniteFamily W) (w : Assignment W X) (hw : H.EligibleDiagram labels w)
    (k : H.Rank) (e : Edge W) (he : HiddenEdge H labels k w e) :
    ∃ z : Assignment W X,
      (∀ a, ¬ HiddenEdge H labels k w a → colour (A := A) z a = colour w a) ∧
      (∀ a, HiddenEdge H labels k w a → HiddenEdge H labels k z a ∧
        (rankRule H).Includes k (colour w a) (colour z a)) ∧
      RankMaximal H k (colour z e) := by
  obtain ⟨hr,hp⟩ := (H.eligibleDiagram_iff labels w).mp hw
  cases k with
  | inl r =>
    let G := coherentInputs H.rootAtlas H.rootBase (root_trans A)
      (rootInputs hom normal nonhard H.rootRanks H.rootDistinct)
    have hv (q : ULift.{v} Unit) : HierarchicalLocalNormalization.EligibleAt ((root H).chart r q) (labels (.inl r)) w :=
      fun i j hi hj hlt => hr r q ⟨i,hi⟩ ⟨j,hj⟩ hlt
    obtain ⟨z,hvis,hinc,hm⟩ := normalize_type (root H) r H.rootBase (labels (.inl r))
      hom normal nonhard (root_trans A) G hW w hv e ((hidden_root H labels r w e).mp he)
    refine ⟨z,fun a h => hvis a (fun h' => h ((hidden_root H labels r w a).mpr h')),?_,hm⟩
    intro a ha
    obtain ⟨hz,hi⟩ := hinc a ((hidden_root H labels r w a).mp ha)
    exact ⟨(hidden_root H labels r z a).mpr hz,hi⟩
  | inr r =>
    obtain ⟨p,r⟩ := r
    let G := coherentInputs (H.properAtlas p) (H.properBase p) (parentTrans (H.rep p) hom)
      (canonicalInputs hom normal nonhard (H.rep p) (H.properRanks p) (H.properDistinct p))
    have hv (q : (H.rep p).Point) : HierarchicalLocalNormalization.EligibleAt
        ((proper H p).chart r q) (labels (.inr ⟨p,r⟩)) w :=
      fun i j hi hj hlt => hp p r q ⟨i,hi⟩ ⟨j,hj⟩ hlt
    obtain ⟨z,hvis,hinc,hm⟩ := normalize_type (proper H p) r (H.properBase p) (labels (.inr ⟨p,r⟩))
      hom normal nonhard (parentTrans (H.rep p) hom) G hW w hv e ((hidden_proper H labels p r w e).mp he)
    refine ⟨z,fun a h => hvis a (fun h' => h ((hidden_proper H labels p r w a).mpr h')),?_,hm⟩
    intro a ha
    obtain ⟨hz,hi⟩ := hinc a ((hidden_proper H labels p r w a).mp ha)
    exact ⟨(hidden_proper H labels p r z a).mpr hz,hi⟩

/-- The hidden-rank layout of a finite lift; not a frozen parent layout. -/
noncomputable def layout (w : Assignment W X) : Layout W H.Rank := by
  classical
  intro e
  exact if h : ∃ k, HiddenEdge H labels k w e then some (Classical.choose h) else none

theorem layout_some (w : Assignment W X) (e : Edge W) (k : H.Rank) :
    layout H labels w e = some k ↔ HiddenEdge H labels k w e := by
  classical
  unfold layout
  split
  · rename_i h
    constructor
    · intro he
      exact (Option.some.inj he) ▸ Classical.choose_spec h
    · intro he
      exact congrArg some (H.hidden_unique (Classical.choose_spec h) he)
  · rename_i h
    constructor
    · intro he; cases he
    · intro he; exact (h ⟨k,he⟩).elim

theorem layout_edit {w z : Assignment W X} (he : H.RankEdit labels w z) :
    layout H labels w = layout H labels z := by
  funext e
  cases h : layout H labels w e with
  | none =>
    cases h' : layout H labels z e with
    | none => rfl
    | some k =>
      have hn := (layout_some H labels z e k).mp h'
      have hm := (H.rankEdit_hidden labels he e.1 e.2 k).mpr hn
      rw [(layout_some H labels w e k).mpr hm] at h
      cases h
  | some k =>
    exact ((layout_some H labels z e k).mpr
      ((H.rankEdit_hidden labels he e.1 e.2 k).mp ((layout_some H labels w e k).mp h))).symm

theorem rankEdit_refl (w : Assignment W X) : H.RankEdit labels w w := fun _ _ => Or.inl rfl

/-- A local normalization is an actual rank edit and a profile extension
    relative to the original (or any equivalent) hidden-rank layout. -/
theorem step_extension {w z : Assignment W X} {k : H.Rank}
    (hv : ∀ a, ¬ HiddenEdge H labels k w a → colour (A := A) z a = colour w a)
    (hi : ∀ a, HiddenEdge H labels k w a → HiddenEdge H labels k z a ∧
      (rankRule H).Includes k (colour w a) (colour z a)) :
    H.RankEdit labels w z ∧ LevelEdit (rankRule H) (layout H labels w) k w z := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro i j
    by_cases he : HiddenEdge H labels k w (i,j)
    · exact Or.inr ⟨k,he,(hi (i,j) he).1.1⟩
    · exact Or.inl (hv (i,j) he).symm
  · intro a ha
    exact hv a (fun he => ha ((layout_some H labels w a k).mpr he))
  · intro a ha
    exact (hi a ((layout_some H labels w a k).mp ha)).2

def Normalized (w : Assignment W X) : Prop :=
  ∀ k e, HiddenEdge H labels k w e → RankMaximal H k (colour w e)

/-- Simultaneous normalization over all levels, with no global chart
    disjointness and no bound on the number of ambient parents. The
    potential is finite because the diagram and each profile are finite. -/
theorem normalize (hW : FiniteFamily W) (f₀ : Assignment W X) (h₀ : H.EligibleDiagram labels f₀) :
    ∃ f : Assignment W X, H.EligibleDiagram labels f ∧ H.RankEdit labels f₀ f ∧
      Extends (rankRule H) (layout H labels f₀) f₀ f ∧ Normalized H labels f := by
  classical
  let R := rankRule H
  let L := layout H labels f₀
  obtain ⟨es,hcover⟩ := finite_edges hW
  obtain ⟨bound,hbound⟩ := potential_bounded R L es
  let P (m : Nat) := ∃ f : Assignment W X, H.EligibleDiagram labels f ∧ H.RankEdit labels f₀ f ∧
    Extends R L f₀ f ∧ potential R L f es = m
  have p₀ : P (potential R L f₀ es) := ⟨f₀,h₀,rankEdit_refl H labels f₀,extends_refl R L f₀,rfl⟩
  obtain ⟨f,hf,hed,hinc,hmax⟩ := Nat.findGreatest_spec (P := P) (hbound f₀) p₀
  refine ⟨f,hf,hed,hinc,?_⟩
  intro k e he c hc hfc
  by_contra hn
  obtain ⟨z,hvis,hstep,hm⟩ := native_step H labels hW f hf k e he
  obtain ⟨he',hl⟩ := step_extension H labels hvis hstep
  have hL : L = layout H labels f := layout_edit H labels hed
  have hfz : Extends R L f z := by
    rw [hL]
    exact levelEdit_extends R _ hl
  have hnew : ¬ R.Includes k (colour z e) (colour f e) := by
    intro hb
    have hzc : R.Includes k (colour z e) c := R.includes_trans k hb hfc
    exact hn (R.includes_trans k (hm c hc hzc) hb)
  have hk : L e = some k := by rw [hL]; exact (layout_some H labels f e k).mpr he
  have hs := potential_strict R L es hfz e (hcover e) k hk hnew
  have pnew : P (potential R L z es) := ⟨z,H.rankEdit_eligible labels he' hf,H.rankEdit_trans labels hed he',
    extends_trans R L hinc hfz,rfl⟩
  have hb := Nat.le_findGreatest (P := P) (hbound z) pnew
  omega


/-- Every actual hidden fine colour belongs to the fixed rank's permitted
    palette at its representative parent. -/
theorem allowed_of_hidden {k : H.Rank} {w : Assignment W X} {e : Edge W}
    (he : HiddenEdge H labels k w e) : RankAllowed H k (colour w e) := by
  cases k with
  | inl r =>
    obtain ⟨q,hq⟩ := (type_hidden_iff (root H) r (labels (.inl r)) w e).mp
      ((hidden_root H labels r w e).mp he)
    exact (strict_iff_sign _).mp ((HierarchicalLocalNormalization.strict_parent (root H) (root_trans A)
      r q H.rootBase _ _ _).mp ⟨_,_,hq.1,hq.2.1,hq.2.2.1,rfl⟩)
  | inr r =>
    obtain ⟨p,r⟩ := r
    obtain ⟨q,hq⟩ := (type_hidden_iff (proper H p) r (labels (.inr ⟨p,r⟩)) w e).mp
      ((hidden_proper H labels p r w e).mp he)
    exact (strict_iff_sign _).mp ((HierarchicalLocalNormalization.strict_parent (proper H p) (parentTrans (H.rep p) hom)
      r q (H.properBase p) _ _ _).mp ⟨_,_,hq.1,hq.2.1,hq.2.2.1,rfl⟩)

/-- The hierarchy-wide projected colour erases the rank tag and the fine
    colour of a hidden pair, retaining its exterior profile. -/
noncomputable def project (w : Assignment W X) (e : Edge W) :
    Atlas.ProjectedColour (A := A) e.1.1 e.2.1 :=
  match layout H labels w e with
  | none => Sum.inl (colour w e)
  | some k => Sum.inr {a | (rankRule H).Profile k (colour w e) a}

theorem project_hidden {w : Assignment W X} {e : Edge W} {k : H.Rank}
    (he : HiddenEdge H labels k w e) :
    project H labels w e = Sum.inr {a | (rankRule H).Profile k (colour w e) a} := by
  simp only [project,(layout_some H labels w e k).mpr he]

theorem project_visible {w : Assignment W X} {e : Edge W}
    (he : ¬ ∃ k, HiddenEdge H labels k w e) : project H labels w e = Sum.inl (colour w e) := by
  classical
  simp [project,layout,he]

/-- A profile extension cannot change the projected label of a pair
    whose original profile is already maximal among the actual strict colours. -/
theorem retains_maximal {w z : Assignment W X} (hed : H.RankEdit labels w z)
    (hi : Extends (rankRule H) (layout H labels w) w z) (e : Edge W)
    (hm : ∀ k, HiddenEdge H labels k w e → RankMaximal H k (colour w e)) :
    project H labels w e = project H labels z e := by
  cases h : layout H labels w e with
  | none =>
    have hz : layout H labels z e = none := (congrFun (layout_edit H labels hed) e).symm.trans h
    simp only [project,h,hz,hi.1 e h]
  | some k =>
    have hw := (layout_some H labels w e k).mp h
    have hz := (H.rankEdit_hidden labels hed e.1 e.2 k).mp hw
    have he := hi.2 e k h
    have hb := hm k hw _ (allowed_of_hidden H labels hz) he
    rw [project_hidden H labels hw,project_hidden H labels hz]
    apply congrArg Sum.inr
    ext a
    exact ⟨he a,hb a⟩

/-- Global normalization retains every old normalized projected pair,
    even when other pairs still need improvement. -/
theorem normalize_retains (hW : FiniteFamily W) (w : Assignment W X) (hw : H.EligibleDiagram labels w) :
    ∃ z, H.EligibleDiagram labels z ∧ H.RankEdit labels w z ∧ Normalized H labels z ∧
      ∀ e, (∀ k, HiddenEdge H labels k w e → RankMaximal H k (colour w e)) →
        project H labels w e = project H labels z e := by
  obtain ⟨z,hz,hed,hi,hn⟩ := normalize H labels hW w hw
  exact ⟨z,hz,hed,hn,retains_maximal H labels hed hi⟩

end Hierarchy
end NspFormalization.HierarchicalNormalization
