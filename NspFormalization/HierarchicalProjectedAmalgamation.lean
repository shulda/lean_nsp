import NspFormalization.HierarchicalBaseAlignment
import NspFormalization.HierarchicalAncestorSchedule
import NspFormalization.SafeBandUnion

set_option maxHeartbeats 2000000

namespace NspFormalization.HierarchicalProjectedAmalgamation
open ActualCutForest CoordinateForest OrbitAvoidance BinaryExtraction TopCuts
open SafeBandCharts SafeBandGeometry HierarchicalLevelPlacement HierarchicalLevelPreservation
open HierarchicalProjectionReadout HierarchicalNormalization HierarchicalProjectionMatch
open HierarchicalAncestorSchedule HierarchicalCoherentAvoidance HierarchicalPlacementMotion
open SafeBandCorrespondence SafeBandProjectedAP ProfileNormalization
open TopSlice OrderPlacement OrderPlacement.LocalOrder SafeBandUniform Cslib.Complexity
open RankTransversal SafeComponentOrder SafeComponentIndependence SafeNativeRowCompiler
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
attribute [local instance] Atlas.order

section Union
variable {Y T : Type v} {C : Chart A Y} (B : Atlas C T)
variable {K : Type v} {W : K → S → Type v} {I : S → Type v} {n : T → Nat}
variable (labels : ∀ t d, Sigma (W d) → Fin (n t))
variable (base : Assignment I X) (baseLabels : ∀ t, Sigma I → Fin (n t))
variable (w : ∀ d, Assignment (W d) X)

abbrev Union (W : K → S → Type v) (s : S) := Σ d : K, W d s

def unionAssignment : Assignment (Union W) X := fun s i => w i.1 s i.2

/-- The union uses the actual labels from each indexed input, including
    any repetitions in its real point display. -/
def unionLabels (t : T) (i : Sigma (Union W)) : Fin (n t) :=
  labels t i.2.1 ⟨i.1,i.2.2⟩

/-- One common system of placed bands makes the actual union eligible,
    including pairs belonging to distinct input diagrams. -/
theorem union_eligible (hp : AllPlaced B labels base baseLabels w) :
    AllEligible B (unionLabels labels) (unionAssignment w) := by
  intro t q i j hij
  obtain ⟨lo,hi,_,hsep,_,hall⟩ := hp t q
  let ii : InChart (B.chart t q) (w i.val.2.1) := ⟨⟨i.val.1,i.val.2.2⟩,i.property⟩
  let jj : InChart (B.chart t q) (w j.val.2.1) := ⟨⟨j.val.1,j.val.2.2⟩,j.property⟩
  exact (hall i.val.2.1 ii).2.trans_le (hsep _ _ hij) |>.trans (hall j.val.2.1 jj).1

end Union

section Hierarchy
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)

section Move
variable {V : S → Type v} {n : H.Rank → Nat}
variable (lab : ∀ k, Sigma V → Fin (n k))

/-- Native automorphisms preserve exact fine labels, hence all eligibility
    and normalization predicates and every projected colour. -/
theorem move_edit (w : Assignment V X) (a : Relabelling A) :
    H.RankEdit lab w (move a w) := fun _ _ => Or.inl (a.preserves _ _ _ _).symm

theorem move_normalized (w : Assignment V X) (a : Relabelling A) (hn : Normalized H lab w) :
    Normalized H lab (move a w) := by
  intro k e he
  have hw : HiddenEdge H lab k w e :=
    (H.rankEdit_hidden lab (move_edit H lab w a) e.1 e.2 k).mpr he
  have hcol : colour (A := A) (move a w) e = colour w e := a.preserves _ _ _ _
  rw [hcol]
  exact hn k e hw

theorem move_match (w : Assignment V X) (a : Relabelling A) :
    Match H lab w (move a w) := by
  intro e
  have hcol : colour (A := A) (move a w) e = colour w e := a.preserves _ _ _ _
  by_cases he : ∃ k, HiddenEdge H lab k w e
  · obtain ⟨k,hk⟩ := he
    have hz : HiddenEdge H lab k (move a w) e :=
      (H.rankEdit_hidden lab (move_edit H lab w a) e.1 e.2 k).mp hk
    rw [project_hidden H lab hk,project_hidden H lab hz,hcol]
  · have hz : ¬ ∃ k, HiddenEdge H lab k (move a w) e := by
      rintro ⟨k,hk⟩
      exact he ⟨k,(H.rankEdit_hidden lab (move_edit H lab w a) e.1 e.2 k).mpr hk⟩
    rw [project_visible H lab he,project_visible H lab hz,hcol]

end Move

section Placement
variable {K : Type v} {W : K → S → Type v} {I : S → Type v} {n : H.Rank → Nat}
variable (lab : ∀ k d, Sigma (W d) → Fin (n k))
variable (idx : ∀ d s, I s → W d s)
variable (base : Assignment I X) (w : ∀ d, Assignment (W d) X)
variable (hI : FiniteFamily I) (hW : ∀ d, FiniteFamily (W d))
variable (d₀ : K)
variable (hl : ∀ k d (i : Sigma I), lab k d ⟨i.1,idx d i.1 i.2⟩ = lab k d₀ ⟨i.1,idx d₀ i.1 i.2⟩)
variable (hs : Shared base idx w)
variable (hw : ∀ d, H.EligibleDiagram (fun k => lab k d) (w d))
variable (hroot : Finite H.RootType) (hproper : ∀ p, Finite (H.ProperType p))

def baseLabels (k : H.Rank) (i : Sigma I) : Fin (n k) := lab k d₀ ⟨i.1,idx d₀ i.1 i.2⟩

include hs hw in
theorem base_eligible : H.EligibleDiagram (baseLabels H lab idx d₀) base := by
  intro i j
  simpa only [baseLabels,hs d₀] using hw d₀ ⟨i.1,idx d₀ i.1 i.2⟩ ⟨j.1,idx d₀ j.1 j.2⟩

include hl in
theorem labels_compatible (k : H.Rank) (d : K) (s : S) (i : I s) :
    lab k d ⟨s,idx d s i⟩ = baseLabels H lab idx d₀ k ⟨s,i⟩ := by
  exact hl k d ⟨s,i⟩

/-- Instantiate the native ancestor schedule at the very same selected
    root types as the hierarchy-wide projection. -/
noncomputable def rootLevel : Level hom normal nonhard base idx (rootChart A) (root_trans A) where
  Index := H.RootType
  finite := hroot
  parent := H.rootBase
  ranks := H.rootRanks
  distinct := H.rootDistinct
  size r := n (.inl r)
  labels r := lab (.inl r)
  baseLabels r := baseLabels H lab idx d₀ (.inl r)
  compatible r := labels_compatible H lab idx d₀ hl (.inl r)
  baseEligible := ((H.eligibleDiagram_iff (baseLabels H lab idx d₀) base).mp (base_eligible H lab idx base w d₀ hs hw)).1

/-- Even parent kinds with no selected rank have a level in the schedule. -/
noncomputable def properLevel (p : CutIndex.Kind A) :
    Level hom normal nonhard base idx (SafeParentChart.chart (H.rep p).invariant) (parentTrans (H.rep p) hom) where
  Index := H.ProperType p
  finite := hproper p
  parent := H.properBase p
  ranks := H.properRanks p
  distinct := H.properDistinct p
  size r := n (.inr ⟨p,r⟩)
  labels r := lab (.inr ⟨p,r⟩)
  baseLabels r := baseLabels H lab idx d₀ (.inr ⟨p,r⟩)
  compatible r := labels_compatible H lab idx d₀ hl (.inr ⟨p,r⟩)
  baseEligible := ((H.eligibleDiagram_iff (baseLabels H lab idx d₀) base).mp (base_eligible H lab idx base w d₀ hs hw)).2 p

variable [Finite K]
include hI hW hl hs hw hroot hproper in
/-- Place both actual diagrams over their common real base, simultaneously
    at all hierarchy levels, with the native finite-orbit avoidance. -/
theorem place_shared : ∃ a : K → Relabelling A,
    (∀ d, FixesBase base (a d)) ∧
    H.EligibleDiagram (unionLabels lab) (unionAssignment (moved a w)) ∧
    ∀ c : CutIndex A, Separated base c (moved a w) := by
  let : Nonempty K := ⟨d₀⟩
  let R := rootLevel H lab idx base w d₀ hl hs hw hroot
  let P := properLevel H lab idx base w d₀ hl hs hw hproper
  have hr : R.Eligible w := fun d => ((H.eligibleDiagram_iff (fun k => lab k d) (w d)).mp (hw d)).1
  have hp : ∀ p, (P p).Eligible w := fun p d => ((H.eligibleDiagram_iff (fun k => lab k d) (w d)).mp (hw d)).2 p
  obtain ⟨a,ha,hr',hp',hsep⟩ := global_placement hom normal nonhard base idx hI hW H.rep R P H.repKind w hs hr hp
  refine ⟨a,ha,(H.eligibleDiagram_iff _ _).mpr ⟨?_,?_⟩,hsep⟩
  · exact union_eligible (root H) (fun r => lab (.inl r)) base (fun r => baseLabels H lab idx d₀ (.inl r)) _ hr'
  · intro p
    exact union_eligible (proper H p) (fun r => lab (.inr ⟨p,r⟩)) base (fun r => baseLabels H lab idx d₀ (.inr ⟨p,r⟩)) _ (hp' p)

end Placement

section Assembly
variable {K : Type v} {W : K → S → Type v} {I : S → Type v} {n : H.Rank → Nat}
variable (lab : ∀ k d, Sigma (W d) → Fin (n k))
variable (idx : ∀ d s, I s → W d s)
variable (w : ∀ d, Assignment (W d) X) (d₀ : K)

/-- The canonical inclusions of the indexed displays into their union. -/
def includeSide (d : K) (s : S) (i : W d s) : Union W s := ⟨d,i⟩

def side (z : Assignment (Union W) X) (d : K) : Assignment (W d) X := fun s i => z s ⟨d,i⟩

def sideEdge (d : K) (e : Edge (W d)) : Edge (Union W) :=
  (⟨e.1.1,⟨d,e.1.2⟩⟩,⟨e.2.1,⟨d,e.2.2⟩⟩)

theorem side_project (z : Assignment (Union W) X) (d : K) (e : Edge (W d)) :
    project H (fun k => lab k d) (side z d) e = project H (unionLabels lab) z (sideEdge d e) :=
  HierarchicalBaseAlignment.restrict_project H (unionLabels lab) (includeSide d) z e

/-- A rank edit preserves equality of repeated actual points, since
    an identity edge is not strict at any rank. -/
theorem edit_preserves_eq {z u : Assignment (Union W) X}
    (he : H.RankEdit (unionLabels lab) z u) {s : S} {i j : Union W s}
    (h : z s i = z s j) : u s i = u s j := by
  rcases he ⟨s,i⟩ ⟨s,j⟩ with hf | ⟨k,hk,_⟩
  · exact (A.identity_iff s _ _).mp (hf.symm.trans ((A.identity_iff s _ _).mpr h))
  · have hh := hk.1
    rw [h] at hh
    exact (no_strict_diagonal H k s _ hh).elim

/-- All input projected labels remain unchanged, and the prescribed
    shared real base remains identified in the final normalized union. -/
def Amalgam (z : Assignment (Union W) X) : Prop :=
  H.EligibleDiagram (unionLabels lab) z ∧ Normalized H (unionLabels lab) z ∧
  (∀ d s i, z s ⟨d,idx d s i⟩ = z s ⟨d₀,idx d₀ s i⟩) ∧
  ∀ d, Match H (fun k => lab k d) (w d) (side z d)

variable [Finite K]
variable (hW : ∀ d, FiniteFamily (W d)) (hI : FiniteFamily I)

omit [Finite S] [DecidableEq S] in
include hW in
/-- Finiteness of the actual family of indexed displays. -/
theorem finite_union : FiniteFamily (Union W) := by
  let : ∀ d, Finite (Sigma (W d)) := fun d => (hW d).to_finite
  let : Finite (Sigma (Union W)) := Finite.of_injective
    (fun i : Sigma (Union W) => (⟨i.2.1,⟨i.1,i.2.2⟩⟩ : Σ d : K, Sigma (W d))) (by
      intro i j h
      exact congrArg (fun x : Σ d : K, Sigma (W d) => (⟨x.2.1,⟨x.1,x.2.2⟩⟩ : Sigma (Union W))) h)
  exact FiniteFamily.of_finite

include hW in
/-- Once simultaneous placement makes the union eligible, global
    normalization retains each maximal projected input edge. -/
theorem normalize_union (hw : H.EligibleDiagram (unionLabels lab) (unionAssignment w))
    (hn : ∀ d, Normalized H (fun k => lab k d) (w d))
    (hs : ∀ d s i, w d s (idx d s i) = w d₀ s (idx d₀ s i)) :
    ∃ z, Amalgam H lab idx w d₀ z := by
  obtain ⟨z,hz,he,hmax,hretain⟩ := normalize_retains H (unionLabels lab) (finite_union hW) (unionAssignment w) hw
  refine ⟨z,hz,hmax,?_,?_⟩
  · intro d s i
    exact edit_preserves_eq H lab he (hs d s i)
  · intro d e
    have h := hretain (sideEdge d e) (fun k hk => hn d k e hk)
    exact (side_project H lab (unionAssignment w) d e).trans (h.trans (side_project H lab z d e).symm)

variable (hroot : Finite H.RootType) (hproper : ∀ p, Finite (H.ProperType p))

include hW hI hroot hproper in
/-- Amalgamate already aligned fine displays via the actual native
    ancestor schedule and hierarchy-wide normalization. -/
theorem amalgamate_shared (base : Assignment I X) (hs : Shared base idx w)
    (hw : ∀ d, H.EligibleDiagram (fun k => lab k d) (w d))
    (hn : ∀ d, Normalized H (fun k => lab k d) (w d))
    (hl : ∀ k d (i : Sigma I), lab k d ⟨i.1,idx d i.1 i.2⟩ = lab k d₀ ⟨i.1,idx d₀ i.1 i.2⟩) :
    ∃ z, Amalgam H lab idx w d₀ z := by
  obtain ⟨a,ha,hu,_⟩ := place_shared H lab idx base w hI hW d₀ hl hs hw hroot hproper
  let u := moved a w
  have hun : ∀ d, Normalized H (fun k => lab k d) (u d) := fun d =>
    move_normalized H (fun k => lab k d) (w d) (a d) (hn d)
  have hus : Shared base idx u := shared_move base idx hs a ha
  obtain ⟨z,hz,hmax,heq,hm⟩ := normalize_union H lab idx u d₀ hW hu hun
    (fun d s i => (hus d s i).trans (hus d₀ s i).symm)
  exact ⟨z,hz,hmax,heq,fun d e => (move_match H (fun k => lab k d) (w d) (a d) e).trans (hm d e)⟩

include hW hI hroot hproper in
/-- Indexed amalgamation of arbitrary normalized hierarchical projections.
    Exact matching of the fine base is derived from the projected match,
    then original homogeneity identifies that base. No homogeneity or AP
    of the projected structure is assumed. -/
theorem amalgamate_indexed
    (hw : ∀ d, H.EligibleDiagram (fun k => lab k d) (w d))
    (hn : ∀ d, Normalized H (fun k => lab k d) (w d))
    (hl : ∀ k d (i : Sigma I), lab k d ⟨i.1,idx d i.1 i.2⟩ = lab k d₀ ⟨i.1,idx d₀ i.1 i.2⟩)
    (hm : ∀ d, Match H (HierarchicalBaseAlignment.restrictLabels H (fun k => lab k d) (idx d))
      (HierarchicalBaseAlignment.restrict (idx d) (w d))
      (HierarchicalBaseAlignment.restrict (idx d₀) (w d₀))) :
    ∃ z, Amalgam H lab idx w d₀ z := by
  classical
  let base := HierarchicalBaseAlignment.restrict (idx d₀) (w d₀)
  have he (d : K) : ∃ f : Assignment (W d) X,
      H.EligibleDiagram (fun k => lab k d) f ∧ Normalized H (fun k => lab k d) f ∧
      Match H (fun k => lab k d) (w d) f ∧ ∀ s i, f s (idx d s i) = base s i := by
    obtain ⟨f,hf,hfn,hfm,hfine⟩ := HierarchicalBaseAlignment.align_base H (fun k => lab k d) (idx d)
      (hW d) hI (w d) base (hw d) (hn d) (hm d)
    obtain ⟨a,ha⟩ := align_repeated (HierarchicalBaseAlignment.restrict (idx d) f) base hI hom hfine
    exact ⟨move a f,H.rankEdit_eligible _ (move_edit H _ f a) hf,
      move_normalized H _ f a hfn,fun e => (hfm e).trans (move_match H _ f a e),ha⟩
  choose f hf hfn hfm hfs using he
  obtain ⟨z,hz,hmax,heq,hproj⟩ := amalgamate_shared H lab idx f d₀ hW hI hroot hproper base hfs hf hfn hl
  exact ⟨z,hz,hmax,heq,fun d e => (hfm d e).trans (hproj d e)⟩

end Assembly
end Hierarchy
end NspFormalization.HierarchicalProjectedAmalgamation
