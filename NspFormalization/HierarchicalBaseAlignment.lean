import NspFormalization.HierarchicalDescendantAlignment
import NspFormalization.HierarchicalChartAlignment
import NspFormalization.HierarchicalProjectionMatch

set_option maxHeartbeats 2000000

namespace NspFormalization.HierarchicalBaseAlignment
open OrderPlacement OrderPlacement.LocalOrder SafeNativeRowCompiler
open SafeBandCharts SafeBandUniform SafeBandProfiles ExteriorProfiles
open ProfileNormalization SafeBandCorrespondence SafeBandProjectedAP
open SafeBandAlignmentFamily HierarchicalChartAlignment HierarchicalLocalNormalization
open TwoBlockRepair SafeComponentIndependence TopSlice OrbitAvoidance CoordinateForest BinaryExtraction
open ActualCutForest SafeBandGeometry HierarchicalLevelPreservation HierarchicalProjectionReadout
open HierarchicalNormalization HierarchicalProjectionMatch HierarchicalDescendantAlignment
open Cslib.Complexity SafeBandAPAssembly
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {W I : S → Type v} {Y T : Type v} {C : Chart A Y}
attribute [local instance] Atlas.order

section TypeStep
variable (B : Atlas C T) (t : T) (q₀ q r : Y) {n : Nat} (labels : Sigma W → Fin n)
variable (idx : ∀ s, I s → W s) (w : Assignment W X) (target : Assignment I X)

/-- The selected base in corresponding actual parents. Profile inclusion
    is compared at the fixed representative, not at either current parent. -/
structure ChartMatch : Prop where
  domain : ∀ i : Sigma I, (B.chart t q).Domain i.1 (w i.1 (idx i.1 i.2)) →
    (B.chart t r).Domain i.1 (target i.1 i.2)
  child : ∀ (i j : Sigma I), (B.chart t q).Domain i.1 (w i.1 (idx i.1 i.2)) →
    (B.chart t q).Domain j.1 (w j.1 (idx j.1 j.2)) →
      ((B.chart t q).value i.1 (w i.1 (idx i.1 i.2)) = (B.chart t q).value j.1 (w j.1 (idx j.1 j.2)) ↔
       (B.chart t r).value i.1 (target i.1 i.2) = (B.chart t r).value j.1 (target j.1 j.2))
  visible : ∀ e : Edge I, (B.chart t q).Domain e.1.1 (w e.1.1 (idx e.1.1 e.1.2)) →
    (B.chart t q).Domain e.2.1 (w e.2.1 (idx e.2.1 e.2.2)) →
    ¬ HiddenAt (B.chart t q) labels w (baseEdge idx e) → colour (A := A) target e = colour (A := A) w (baseEdge idx e)
  includes : ∀ e : Edge I, HiddenAt (B.chart t q) labels w (baseEdge idx e) →
    (exteriorRule (B.chart t q₀) (B.reader t q₀)).Includes () (colour (A := A) w (baseEdge idx e)) (colour (A := A) target e)

variable [Finite S] [DecidableEq S] [∀ s u, Finite (A.Colour s u)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (trans : Hom.Transitive C.action)

include hom normal nonhard trans in
/-- Transport the other base into the current parent, align the local
    chart, and compare the resulting edit at the type representative. -/
theorem align_type (G : AtlasGeometry B) (hW : FiniteFamily W) (hI : FiniteFamily I)
    (hv : EligibleAt (B.chart t q) labels w) (hm : ChartMatch B t q₀ q r labels idx w target)
    (hmax : ∀ e, TypeHidden B t labels w e →
      BlockPair.Maximal (C := B.chart t q₀) (R := exteriorRule (B.chart t q₀) (B.reader t q₀)) (level := ()) (colour (A := A) w e))
    (e₀ : Edge I) (he₀ : HiddenAt (B.chart t q) labels w (baseEdge idx e₀)) :
    ∃ z : Assignment W X,
      (∀ a, ¬ TypeHidden B t labels w a → colour (A := A) z a = colour (A := A) w a) ∧
      (∀ a, TypeHidden B t labels w a → TypeHidden B t labels z a ∧
        (exteriorRule (B.chart t q₀) (B.reader t q₀)).Includes () (colour (A := A) w a) (colour (A := A) z a)) ∧
      (∀ e : Edge I, colour (A := A) z (baseEdge idx e) = colour (A := A) target e ∨
        colour (A := A) z (baseEdge idx e) = colour (A := A) w (baseEdge idx e)) ∧
      colour (A := A) z (baseEdge idx e₀) = colour (A := A) target e₀ := by
  obtain ⟨a,ha⟩ := trans q r
  obtain ⟨b,hb⟩ := trans q q₀
  let ma := B.motion t q r a ha
  let mb := B.motion t q q₀ b hb
  let tar : Assignment I X := fun s i => a.backward s (target s i)
  have tcol (e : Edge I) : colour (A := A) tar e = colour (A := A) target e := by
    rcases e with ⟨⟨s,x⟩,⟨u,y⟩⟩
    unfold ProfileNormalization.colour
    rw [← a.preserves]
    simp only [tar,a.forward_backward]
  have hd (i : Sigma I) (hi : (B.chart t q).Domain i.1 (w i.1 (idx i.1 i.2))) :
      (B.chart t q).Domain i.1 (tar i.1 i.2) := by
    apply (ma.domain i.1 _).mp
    simpa only [tar,a.forward_backward] using hm.domain i hi
  have hchild (i j : Sigma I) (hi : (B.chart t q).Domain i.1 (w i.1 (idx i.1 i.2)))
      (hj : (B.chart t q).Domain j.1 (w j.1 (idx j.1 j.2))) :
      ((B.chart t q).value i.1 (w i.1 (idx i.1 i.2)) = (B.chart t q).value j.1 (w j.1 (idx j.1 j.2))) ↔
      ((B.chart t q).value i.1 (tar i.1 i.2) = (B.chart t q).value j.1 (tar j.1 j.2)) := by
    have h := (ma.distinct i.1 j.1 (tar i.1 i.2) (tar j.1 j.2) (hd i hi) (hd j hj))
    simp only [tar,a.forward_backward] at h
    have hh : (B.chart t r).value i.1 (target i.1 i.2) = (B.chart t r).value j.1 (target j.1 j.2) ↔
        (B.chart t q).value i.1 (tar i.1 i.2) = (B.chart t q).value j.1 (tar j.1 j.2) := by
      simpa only [not_not] using not_congr h
    exact (hm.child i j hi hj).trans hh
  have strict (f : Assignment W X) (e : Edge W) (h : HiddenAt (B.chart t q) labels f e) :
      StrictPalette (B.chart t q) e.1.1 e.2.1 (colour (A := A) f e) :=
    ⟨_,_,h.1,h.2.1,h.2.2.1,rfl⟩
  have hm' : LocalMatch (B.chart t q) (B.reader t q) labels idx w tar := by
    refine ⟨fun s i h => hd ⟨s,i⟩ h,hchild,?_,?_⟩
    · intro e hx hy hn
      exact (tcol e).trans (hm.visible e hx hy hn)
    · intro e h
      have ht : StrictPalette (B.chart t q) e.1.1 e.2.1 (colour (A := A) tar e) :=
        ⟨_,_,hd e.1 h.1,hd e.2 h.2.1,fun he => h.2.2.1 ((hchild e.1 e.2 h.1 h.2.1).mpr he),rfl⟩
      apply (includes_between _ _ _ _ b mb hom (strict w (baseEdge idx e) h) ht).mpr
      rw [tcol]
      exact hm.includes e h
  have hmax' (e : Edge W) (he : HiddenAt (B.chart t q) labels w e) :
      BlockPair.Maximal (C := B.chart t q) (R := exteriorRule (B.chart t q) (B.reader t q)) (level := ()) (colour (A := A) w e) :=
    (maximal_between _ _ _ _ b mb hom (strict w e he)).mpr (hmax e ((type_hidden_iff B t labels w e).mpr ⟨q,he⟩))
  let _ := G.dense t q
  let _ := G.noMin t q
  let _ := G.noMax t q
  obtain ⟨z,hz,hsel⟩ := align_local (B.chart t q) (B.reader t q) labels idx hom normal nonhard
    (G.geo t q) (G.frameFinite t q) hW hI w hv tar hm' hmax'
  refine ⟨z,?_,?_,?_,(hsel e₀ he₀).trans (tcol e₀)⟩
  · intro e he
    exact hz.visible e (fun h => he ((type_hidden_iff B t labels w e).mpr ⟨q,h⟩))
  · intro e he
    by_cases h : HiddenAt (B.chart t q) labels w e
    · have h' := (hz.hidden e).mp h
      exact ⟨(type_hidden_iff B t labels z e).mpr ⟨q,h'⟩,
        (includes_between _ _ _ _ b mb hom (strict w e h) (strict z e h')).mp (hz.includes e h)⟩
    · have eq := hz.visible e h
      have hs : StrictAt B t (z e.1.1 e.1.2) (z e.2.1 e.2.2) :=
        (strictAt_fine B (full_edge_transitive hom) eq.symm).mp he.1
      refine ⟨⟨hs,he.2⟩,?_⟩
      rw [eq]
      exact (exteriorRule (B.chart t q₀) (B.reader t q₀)).includes_refl () _
  · intro e
    by_cases h : HiddenAt (B.chart t q) labels w (baseEdge idx e)
    · exact Or.inl ((hsel e h).trans (tcol e))
    · exact Or.inr (hz.visible _ h)

end TypeStep

section Hierarchy
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (labels : ∀ k, Sigma W → Fin (n k)) (idx : ∀ s, I s → W s)

def restrict (w : Assignment W X) : Assignment I X := fun s i => w s (idx s i)
def restrictLabels (k : H.Rank) (i : Sigma I) : Fin (n k) := labels k ⟨i.1,idx i.1 i.2⟩

theorem restrict_layout (w : Assignment W X) (e : Edge I) :
    layout H (restrictLabels H labels idx) (restrict idx w) e = layout H labels w (baseEdge idx e) := by
  cases h : layout H (restrictLabels H labels idx) (restrict idx w) e with
  | none =>
    cases h' : layout H labels w (baseEdge idx e) with
    | none => rfl
    | some k =>
      have he := (layout_some H labels w (baseEdge idx e) k).mp h'
      have he' := (layout_some H (restrictLabels H labels idx) (restrict idx w) e k).mpr he
      rw [he'] at h
      cases h
  | some k =>
    exact ((layout_some H labels w (baseEdge idx e) k).mpr
      ((layout_some H (restrictLabels H labels idx) (restrict idx w) e k).mp h)).symm

theorem restrict_project (w : Assignment W X) (e : Edge I) :
    project H (restrictLabels H labels idx) (restrict idx w) e = project H labels w (baseEdge idx e) := by
  unfold HierarchicalNormalization.project
  rw [restrict_layout H labels idx]
  rfl

variable {w : Assignment W X} {target : Assignment I X}

/-- At a minimally unmatched level, every nonhidden pair inside its
    chart already agrees: either it is globally visible, or tied in this
    child and hidden strictly below. -/
theorem visible_inside {k : H.Rank}
    (hm : HierarchicalProjectionMatch.Match H (restrictLabels H labels idx) (restrict idx w) target)
    (hbelow : ∀ j (e : Edge I), HiddenEdge H labels j w (baseEdge idx e) → level H j < level H k →
      colour (A := A) w (baseEdge idx e) = colour (A := A) target e)
    (e : Edge I) (h : Tied H k (w e.1.1 (idx e.1.1 e.1.2)) (w e.2.1 (idx e.2.1 e.2.2)) ∨
      (H.Strict k (w e.1.1 (idx e.1.1 e.1.2)) (w e.2.1 (idx e.2.1 e.2.2)) ∧
        (labels k ⟨e.1.1,idx e.1.1 e.1.2⟩) ≠ labels k ⟨e.2.1,idx e.2.1 e.2.2⟩)) :
    colour (A := A) target e = colour (A := A) w (baseEdge idx e) := by
  cases he : layout H labels w (baseEdge idx e) with
  | none =>
    exact (match_visible H (restrictLabels H labels idx) e (hm e) ((restrict_layout H labels idx w e).trans he)).symm
  | some j =>
    have hj := (layout_some H labels w (baseEdge idx e) j).mp he
    rcases h with ht | ⟨hs,hne⟩
    · exact (hbelow j e hj (strict_below_tied H hj.1 ht)).symm
    · have eq := H.strict_unique hj.1 hs
      subst j
      exact (hne (Fin.ext hj.2)).elim

/-- A rank edit with profile inclusion preserves the whole normalized
    projected diagram and its normalized status. -/
theorem normalized_edit {z : Assignment W X} {k : H.Rank}
    (hw : H.EligibleDiagram labels w) (hn : HierarchicalNormalization.Normalized H labels w)
    (hv : ∀ a, ¬ HiddenEdge H labels k w a → colour (A := A) z a = colour (A := A) w a)
    (hi : ∀ a, HiddenEdge H labels k w a → HiddenEdge H labels k z a ∧
      (rankRule H).Includes k (colour (A := A) w a) (colour (A := A) z a)) :
    H.EligibleDiagram labels z ∧ HierarchicalNormalization.Normalized H labels z ∧ HierarchicalProjectionMatch.Match H labels w z := by
  obtain ⟨hed,he⟩ := step_extension H labels hv hi
  have ext := levelEdit_extends (rankRule H) (layout H labels w) he
  refine ⟨H.rankEdit_eligible labels hed hw,?_,fun e => retains_maximal H labels hed ext e (fun k he => hn k e he)⟩
  intro j e hz c hc hinc
  have h := (H.rankEdit_hidden labels hed e.1 e.2 j).mpr hz
  have he' := ext.2 e j ((layout_some H labels w e j).mpr h)
  exact (rankRule H).includes_trans j (hn j e h c hc ((rankRule H).includes_trans j he' hinc)) he'

/-- Select the actual current chart of one unmatched base edge, and use
    the other base's corresponding parent and child values. The only
    previously required exact equalities are strictly finer hidden pairs. -/
theorem native_align_step (hW : FiniteFamily W) (hI : FiniteFamily I)
    (hw : H.EligibleDiagram labels w) (hn : HierarchicalNormalization.Normalized H labels w)
    (hm : HierarchicalProjectionMatch.Match H (restrictLabels H labels idx) (restrict idx w) target)
    (k : H.Rank) (e₀ : Edge I) (he₀ : HiddenEdge H labels k w (baseEdge idx e₀))
    (hbelow : ∀ j (e : Edge I), HiddenEdge H labels j w (baseEdge idx e) → level H j < level H k →
      colour (A := A) w (baseEdge idx e) = colour (A := A) target e) :
    ∃ z, H.EligibleDiagram labels z ∧ HierarchicalNormalization.Normalized H labels z ∧
      HierarchicalProjectionMatch.Match H labels w z ∧
      (∀ e : Edge I, colour (A := A) z (baseEdge idx e) = colour (A := A) target e ∨
        colour (A := A) z (baseEdge idx e) = colour (A := A) w (baseEdge idx e)) ∧
      colour (A := A) z (baseEdge idx e₀) = colour (A := A) target e₀ := by
  obtain ⟨hr,hp⟩ := (H.eligibleDiagram_iff labels w).mp hw
  cases k with
  | inl t =>
    let k : H.Rank := .inl t
    let B := root H
    obtain ⟨q,hq⟩ := (type_hidden_iff B t (labels k) w (baseEdge idx e₀)).mp
      ((hidden_root H labels t w (baseEdge idx e₀)).mp he₀)
    let G := coherentInputs H.rootAtlas H.rootBase (root_trans A)
      (rootInputs hom normal nonhard H.rootRanks H.rootDistinct)
    have cm : ChartMatch B t H.rootBase q q (labels k) idx w target := by
      refine ⟨?_,?_,?_,?_⟩
      · intro i hi
        exact root_target_domain H (w := restrict idx w) (z := target) t q i hi
      · intro i j hi hj
        have h := root_target_child H (restrictLabels H labels idx) hm t q i j hi hj
        simpa only [not_not,restrict,B] using not_congr h
      · intro e hx hy hh
        apply visible_inside H labels idx hm hbelow e
        by_cases ht : (B.chart t q).value e.1.1 (w e.1.1 (idx e.1.1 e.1.2)) =
            (B.chart t q).value e.2.1 (w e.2.1 (idx e.2.1 e.2.2))
        · exact Or.inl (coherent_tied H.rootAtlas H.rootBase (root_trans A) t q hx hy ht)
        · exact Or.inr ⟨(coherent_strictAt H.rootAtlas H.rootBase (root_trans A) t _ _).mp
            ⟨q,hx,hy,ht,rfl⟩,fun h => hh ⟨hx,hy,ht,h⟩⟩
      · intro e he
        have hh : HiddenEdge H labels k w (baseEdge idx e) :=
          (hidden_root H labels t w _).mpr ((type_hidden_iff B t (labels k) w _).mpr ⟨q,he⟩)
        exact (match_profile H (restrictLabels H labels idx) e (hm e) hh).1
    have hmax (e : Edge W) (he : TypeHidden B t (labels k) w e) :
        BlockPair.Maximal (C := B.chart t H.rootBase)
          (R := exteriorRule (B.chart t H.rootBase) (B.reader t H.rootBase)) (level := ()) (colour (A := A) w e) :=
      hn k e ((hidden_root H labels t w e).mpr he)
    obtain ⟨z,hvis,hinc,hkeep,hex⟩ := align_type B t H.rootBase q q (labels k) idx w target
      hom normal nonhard (root_trans A) G hW hI
      (fun i j hi hj hlt => hr t q ⟨i,hi⟩ ⟨j,hj⟩ hlt) cm hmax e₀ hq
    have hv (e : Edge W) (he : ¬ HiddenEdge H labels k w e) : colour (A := A) z e = colour (A := A) w e :=
      hvis e (fun h => he ((hidden_root H labels t w e).mpr h))
    have hi (e : Edge W) (he : HiddenEdge H labels k w e) : HiddenEdge H labels k z e ∧
        (rankRule H).Includes k (colour (A := A) w e) (colour (A := A) z e) := by
      obtain ⟨hz,hi⟩ := hinc e ((hidden_root H labels t w e).mp he)
      exact ⟨(hidden_root H labels t z e).mpr hz,hi⟩
    obtain ⟨hz,hnz,hmz⟩ := normalized_edit H labels hw hn hv hi
    exact ⟨z,hz,hnz,hmz,hkeep,hex⟩
  | inr r =>
    obtain ⟨p,t⟩ := r
    let k : H.Rank := .inr ⟨p,t⟩
    let B := proper H p
    obtain ⟨q,hq⟩ := (type_hidden_iff B t (labels k) w (baseEdge idx e₀)).mp
      ((hidden_proper H labels p t w (baseEdge idx e₀)).mp he₀)
    let r := SafeBandCorrespondence.targetParent (C := SafeParentChart.chart (H.rep p).invariant) (restrict idx w) target q
    let G := coherentInputs (H.properAtlas p) (H.properBase p) (parentTrans (H.rep p) hom)
      (canonicalInputs hom normal nonhard (H.rep p) (H.properRanks p) (H.properDistinct p))
    have cm : ChartMatch B t (H.properBase p) q r (labels k) idx w target := by
      refine ⟨?_,?_,?_,?_⟩
      · intro i hi
        exact target_domain H (restrictLabels H labels idx) hm p t i hi
      · intro i j hi hj
        have h := target_child H (restrictLabels H labels idx) hm p t i j hi hj
        simpa only [not_not,restrict,B,r] using not_congr h
      · intro e hx hy hh
        apply visible_inside H labels idx hm hbelow e
        by_cases ht : (B.chart t q).value e.1.1 (w e.1.1 (idx e.1.1 e.1.2)) =
            (B.chart t q).value e.2.1 (w e.2.1 (idx e.2.1 e.2.2))
        · exact Or.inl (coherent_tied (H.properAtlas p) (H.properBase p)
            (parentTrans (H.rep p) hom) t q hx hy ht)
        · exact Or.inr ⟨(coherent_strictAt (H.properAtlas p) (H.properBase p)
            (parentTrans (H.rep p) hom) t _ _).mp ⟨q,hx,hy,ht,rfl⟩,
            fun h => hh ⟨hx,hy,ht,h⟩⟩
      · intro e he
        have hh : HiddenEdge H labels k w (baseEdge idx e) :=
          (hidden_proper H labels p t w _).mpr ((type_hidden_iff B t (labels k) w _).mpr ⟨q,he⟩)
        exact (match_profile H (restrictLabels H labels idx) e (hm e) hh).1
    have hmax (e : Edge W) (he : TypeHidden B t (labels k) w e) :
        BlockPair.Maximal (C := B.chart t (H.properBase p))
          (R := exteriorRule (B.chart t (H.properBase p)) (B.reader t (H.properBase p))) (level := ()) (colour (A := A) w e) :=
      hn k e ((hidden_proper H labels p t w e).mpr he)
    obtain ⟨z,hvis,hinc,hkeep,hex⟩ := align_type B t (H.properBase p) q r (labels k) idx w target
      hom normal nonhard (parentTrans (H.rep p) hom) G hW hI
      (fun i j hi hj hlt => hp p t q ⟨i,hi⟩ ⟨j,hj⟩ hlt) cm hmax e₀ hq
    have hv (e : Edge W) (he : ¬ HiddenEdge H labels k w e) : colour (A := A) z e = colour (A := A) w e :=
      hvis e (fun h => he ((hidden_proper H labels p t w e).mpr h))
    have hi (e : Edge W) (he : HiddenEdge H labels k w e) : HiddenEdge H labels k z e ∧
        (rankRule H).Includes k (colour (A := A) w e) (colour (A := A) z e) := by
      obtain ⟨hz,hi⟩ := hinc e ((hidden_proper H labels p t w e).mp he)
      exact ⟨(hidden_proper H labels p t z e).mpr hz,hi⟩
    obtain ⟨hz,hnz,hmz⟩ := normalized_edit H labels hw hn hv hi
    exact ⟨z,hz,hnz,hmz,hkeep,hex⟩


/-- Align all selected fine base colours while retaining the entire normalized
    projected diagram. Minimize the level of a remaining disagreement, then
    increase the number of agreeing pairs by a native chart repair. -/
theorem align_base (hW : FiniteFamily W) (hI : FiniteFamily I) (w₀ : Assignment W X)
    (target : Assignment I X) (hw₀ : H.EligibleDiagram labels w₀)
    (hn₀ : HierarchicalNormalization.Normalized H labels w₀)
    (hm₀ : HierarchicalProjectionMatch.Match H (restrictLabels H labels idx) (restrict idx w₀) target) :
    ∃ z, H.EligibleDiagram labels z ∧ HierarchicalNormalization.Normalized H labels z ∧
      HierarchicalProjectionMatch.Match H labels w₀ z ∧
      ∀ e : Edge I, colour (A := A) z (baseEdge idx e) = colour (A := A) target e := by
  classical
  let : Finite (Sigma I) := hI.to_finite
  let : Fintype (Edge I) := Fintype.ofFinite _
  let good (f : Assignment W X) := (Finset.univ : Finset (Edge I)).filter
    (fun e => colour (A := A) f (baseEdge idx e) = colour (A := A) target e)
  let P (m : Nat) := ∃ f : Assignment W X, H.EligibleDiagram labels f ∧
    HierarchicalNormalization.Normalized H labels f ∧ HierarchicalProjectionMatch.Match H labels w₀ f ∧
    (good f).card = m
  have hbound (f : Assignment W X) : (good f).card ≤ (Finset.univ : Finset (Edge I)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have p₀ : P (good w₀).card := ⟨w₀,hw₀,hn₀,fun _ => rfl,rfl⟩
  obtain ⟨f,hf,hnf,hmf,hmax⟩ := Nat.findGreatest_spec (P := P) (hbound w₀) p₀
  refine ⟨f,hf,hnf,hmf,?_⟩
  by_contra hall
  obtain ⟨a,ha⟩ := not_forall.mp hall
  have hm : HierarchicalProjectionMatch.Match H (restrictLabels H labels idx) (restrict idx f) target := by
    intro e
    exact (restrict_project H labels idx f e).trans
      ((hmf (baseEdge idx e)).symm.trans ((restrict_project H labels idx w₀ e).symm.trans (hm₀ e)))
  let bad := (Finset.univ : Finset (Edge I)).filter
    (fun e => colour (A := A) f (baseEdge idx e) ≠ colour (A := A) target e)
  let lev (e : Edge I) : WithTop (CutIndex.Kind A) := (layout H labels f (baseEdge idx e)).elim ⊤ (level H)
  have hne : (bad.image lev).Nonempty := ⟨lev a,Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩⟩
  obtain ⟨m,hmmin⟩ := (bad.image lev).exists_minimal hne
  obtain ⟨e,he,hel⟩ := Finset.mem_image.mp hmmin.1
  have hbad := (Finset.mem_filter.mp he).2
  have hhidden : ∃ k, layout H labels f (baseEdge idx e) = some k := by
    cases h : layout H labels f (baseEdge idx e) with
    | none => exact (hbad (match_visible H (restrictLabels H labels idx) e (hm e)
        ((restrict_layout H labels idx f e).trans h))).elim
    | some k => exact ⟨k,rfl⟩
  obtain ⟨k,hk⟩ := hhidden
  have hlevel : level H k = m := by
    simpa only [lev,hk,Option.elim_some] using hel
  have hbelow (j : H.Rank) (b : Edge I) (hb : HiddenEdge H labels j f (baseEdge idx b))
      (hlt : level H j < level H k) : colour (A := A) f (baseEdge idx b) = colour (A := A) target b := by
    by_contra hn
    have hb' : b ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
    have hmem : level H j ∈ bad.image lev := Finset.mem_image.mpr ⟨b,hb',by
      simp only [lev,(layout_some H labels f (baseEdge idx b) j).mpr hb,Option.elim_some]⟩
    rw [hlevel] at hlt
    exact (not_le_of_gt hlt) (hmmin.2 hmem (le_of_lt hlt))
  obtain ⟨z,hz,hnz,hmz,hkeep,hex⟩ := native_align_step H labels idx hW hI hf hnf hm k e
    ((layout_some H labels f (baseEdge idx e) k).mp hk) hbelow
  have hsub : good f ⊆ good z := by
    intro b hb
    have hcol := (Finset.mem_filter.mp hb).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hkeep b).elim id (fun h => h.trans hcol)⟩
  have hstrict : (good f).card < (good z).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub,fun eq => hbad ?_⟩
    have hem : e ∈ good z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hex⟩
    rw [← eq] at hem
    exact (Finset.mem_filter.mp hem).2
  have pnew : P (good z).card := ⟨z,hz,hnz,fun b => (hmf b).trans (hmz b),rfl⟩
  have hle := Nat.le_findGreatest (P := P) (hbound z) pnew
  omega

end Hierarchy
end NspFormalization.HierarchicalBaseAlignment
