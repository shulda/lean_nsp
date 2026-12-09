import NspFormalization.ProjectedSiteReturnComparison
import NspFormalization.SafeBandTiedCycle
import NspFormalization.HierarchicalRankCoverage

set_option maxHeartbeats 3000000

namespace NspFormalization.ProjectedSiteReturnTied
open AgeExtensionSchedule SiteCyclicDiagram NativeSiteRecurrence SiteReturnRamsey
open TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open OrbitAvoidance CoordinateForest
open HierarchicalProjectionReadout HierarchicalCopiedAge HierarchicalNormalization
open SafeBandCorrespondence SafeBandProjectedAP SafeBandProfiles ExteriorProfiles
open SafeBandCharts SafeBandUniform SafeBandGeometry
open SafeBandAPAssembly
open TwoBlockRepair OrderPlacement OrderPlacement.LocalOrder SafeComponentIndependence SafeNativeRowCompiler
open ProjectedComparisonMasks ProjectedComparisonLimit ProjectedSiteReturnComparison
open ProjectedOwnerReadout SafeBandRetainedTransfer
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels copy_finite projected_finite converseLabel)
open AlternatingWalks DirectedWalks
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Atlas
variable {Y T : Type v} {C : Chart A Y} (B : Atlas C T)
attribute [local instance] Atlas.order
variable {σ : Bool → S} (u v' : SiteCyclicDiagram.Site X σ) (t : T)

/-- The two tied sites share an actual chart whenever a cross pair is strict. -/
theorem blocks_of_conflict
    (hu : TogetherAt B t (u false) (u true) ∧ ¬ StrictAt B t (u false) (u true))
    (hv : TogetherAt B t (v' false) (v' true) ∧ ¬ StrictAt B t (v' false) (v' true))
    {a b : Bool} (hc : StrictAt B t (u a) (v' b)) :
    ∃ q, (∀ a, (B.chart t q).Domain (σ a) (u a)) ∧
      (∀ a, (B.chart t q).Domain (σ a) (v' a)) ∧
      (∀ a, (B.chart t q).value (σ a) (u a) = (B.chart t q).value (σ false) (u false)) ∧
      (∀ a, (B.chart t q).value (σ a) (v' a) = (B.chart t q).value (σ false) (v' false)) ∧
      (B.chart t q).value (σ false) (u false) ≠ (B.chart t q).value (σ false) (v' false) := by
  obtain ⟨q,hq⟩ := hc
  obtain ⟨r,huf,hut,he⟩ := (tied_at B).mp hu
  obtain ⟨s,hvf,hvt,he'⟩ := (tied_at B).mp hv
  have hdu (a : Bool) : (B.chart t r).Domain (σ a) (u a) := by cases a <;> assumption
  have hdv (a : Bool) : (B.chart t s).Domain (σ a) (v' a) := by cases a <;> assumption
  have er : r = q := (B.same_chart (hdu a) hq.1).2
  have es : s = q := (B.same_chart (hdv b) hq.2.1).2
  subst r; subst s
  have eu (a : Bool) : (B.chart t q).value (σ a) (u a) = (B.chart t q).value (σ false) (u false) := by
    cases a
    · rfl
    · exact he.symm
  have ev (a : Bool) : (B.chart t q).value (σ a) (v' a) = (B.chart t q).value (σ false) (v' false) := by
    cases a
    · rfl
    · exact he'.symm
  exact ⟨q,hdu,hdv,eu,ev,fun e => hq.2.2.1 ((eu a).trans (e.trans (ev b).symm))⟩

variable (trans : Hom.Transitive C.action)

include trans in
/-- Align the full fine diagram to the representative parent. -/
theorem blocks_at_base (q₀ q : Y)
    (hu : ∀ a, (B.chart t q).Domain (σ a) (u a))
    (hv : ∀ a, (B.chart t q).Domain (σ a) (v' a))
    (hut : ∀ a, (B.chart t q).value (σ a) (u a) = (B.chart t q).value (σ false) (u false))
    (hvt : ∀ a, (B.chart t q).value (σ a) (v' a) = (B.chart t q).value (σ false) (v' false))
    (hne : (B.chart t q).value (σ false) (u false) ≠ (B.chart t q).value (σ false) (v' false)) :
    ∃ f : Relabelling A,
      (∀ a, (B.chart t q₀).Domain (σ a) (f.forward (σ a) (u a))) ∧
      (∀ a, (B.chart t q₀).Domain (σ a) (f.forward (σ a) (v' a))) ∧
      (∀ a, (B.chart t q₀).value (σ a) (f.forward (σ a) (u a)) =
        (B.chart t q₀).value (σ false) (f.forward (σ false) (u false))) ∧
      (∀ a, (B.chart t q₀).value (σ a) (f.forward (σ a) (v' a)) =
        (B.chart t q₀).value (σ false) (f.forward (σ false) (v' false))) ∧
      (B.chart t q₀).value (σ false) (f.forward (σ false) (u false)) ≠
        (B.chart t q₀).value (σ false) (f.forward (σ false) (v' false)) := by
  classical
  obtain ⟨f,hf⟩ := trans q q₀
  let m := B.motion t q q₀ f hf
  exact ⟨f,fun a => (m.domain _ _).mpr (hu a),fun a => (m.domain _ _).mpr (hv a),
    fun a => not_not.mp (fun h => ((m.distinct _ _ _ _ (hu a) (hu false)).mp h) (hut a)),
    fun a => not_not.mp (fun h => ((m.distinct _ _ _ _ (hv a) (hv false)).mp h) (hvt a)),
    (m.distinct _ _ _ _ (hu false) (hv false)).mpr hne⟩

variable [Finite S] [DecidableEq S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (G : AtlasGeometry B)

include trans hom normal nonhard G in
/-- At the representative parent, construct actual opposite-sign block
    diagrams and use freedom on three values to close the projected cycle. -/
theorem atlas_cycle (q₀ : Y)
    (hu : TogetherAt B t (u false) (u true) ∧ ¬ StrictAt B t (u false) (u true))
    (hv : TogetherAt B t (v' false) (v' true) ∧ ¬ StrictAt B t (v' false) (v' true))
    {a b : Bool} (hc : StrictAt B t (u a) (v' b))
    (hwithin : ∀ a b, Read A v' v' a b = Read A u u a b)
    (hm : ∀ a b, BlockPair.Maximal (C := B.chart t q₀)
      (R := exteriorRule (B.chart t q₀) (B.reader t q₀)) (level := ()) (Read A u v' a b)) :
    ∃ w : Fin 3 → SiteCyclicDiagram.Site X σ,
      (∀ i a b, Read A (w i) (w i) a b = Read A u u a b) ∧
      ∀ i j : Fin 3, (i.val + 1) % 3 = j.val → ∀ a b,
        StrictAt B t (w i a) (w j b) ∧
        (exteriorRule (B.chart t q₀) (B.reader t q₀)).Includes () (Read A u v' a b) (Read A (w i) (w j) a b) ∧
        (exteriorRule (B.chart t q₀) (B.reader t q₀)).Includes () (Read A (w i) (w j) a b) (Read A u v' a b) := by
  obtain ⟨q,hud,hvd,hut,hvt,hne⟩ := blocks_of_conflict B u v' t hu hv hc
  obtain ⟨f,hu₀,hv₀,hut₀,hvt₀,hne₀⟩ := blocks_at_base B u v' t trans q₀ q hud hvd hut hvt hne
  let u₀ : SiteCyclicDiagram.Site X σ := fun a => f.forward (σ a) (u a)
  let v₀ : SiteCyclicDiagram.Site X σ := fun a => f.forward (σ a) (v' a)
  let L := B.chart t q₀
  let D := B.reader t q₀
  let R := exteriorRule L D
  let geo := G.geo t q₀
  let : DenselyOrdered (B.Value t q₀) := G.dense t q₀
  let : NoMinOrder (B.Value t q₀) := G.noMin t q₀
  let : NoMaxOrder (B.Value t q₀) := G.noMax t q₀
  let : Nonempty (B.Value t q₀) := G.nonempty t q₀
  have huc (a b : Bool) : Read A u₀ u₀ a b = Read A u u a b := f.preserves _ _ _ _
  have hvc (a b : Bool) : Read A v₀ v₀ a b = Read A u u a b := (f.preserves _ _ _ _).trans (hwithin a b)
  have hcross (a b : Bool) : Read A u₀ v₀ a b = Read A u v' a b := f.preserves _ _ _ _
  have hm₀ (a b : Bool) : BlockPair.Maximal (C := L) (R := R) (level := ()) (Read A u₀ v₀ a b) := by
    rw [hcross]; exact hm a b
  obtain ⟨up,hup,hutp,hiup,hsp,hpp⟩ := SafeBandTiedCycle.signed_pair L D geo normal hom u₀ v₀ hu₀ hv₀ hut₀ hvt₀ hne₀ hm₀ true
  obtain ⟨dn,hdn,hdnt,hidn,hsn,hpn⟩ := SafeBandTiedCycle.signed_pair L D geo normal hom u₀ v₀ hu₀ hv₀ hut₀ hvt₀ hne₀ hm₀ false
  have hf := freedom_of_nonhard L D geo normal hom nonhard (G.frameFinite t q₀)
  have htri (a b c : Bool) : Triangle A (σ a) (σ b) (σ c)
      (Read A up v₀ a b) (Read A up v₀ b c) (Read A v₀ dn a c) :=
    hf _ _ _ _ _ _ ⟨_,_,hup a,hv₀ b,hsp a b,rfl⟩ ⟨_,_,hup b,hv₀ c,hsp b c,rfl⟩
      ⟨_,_,hv₀ a,hdn c,hsn c a,rfl⟩
  obtain ⟨w,hw⟩ := SafeBandTiedCycle.cycle_realize up v₀ dn v₀
    (fun a b => (hvc a b).trans ((hiup a b).trans (huc a b)).symm)
    (fun a b => (hidn a b).trans (hiup a b).symm)
    (fun a b => (hvc a b).trans ((hiup a b).trans (huc a b)).symm) htri normal
  refine ⟨w,?_,?_⟩
  · intro i a b
    rw [hw]
    simpa [SafeBandTiedCycle.cycleLabel] using (hiup a b).trans (huc a b)
  · intro i j hij a b
    have pos (i j : Fin 3) (he : Read A (w i) (w j) a b = Read A up v₀ a b) :
        StrictAt B t (w i a) (w j b) ∧ R.Includes () (Read A u v' a b) (Read A (w i) (w j) a b) ∧
        R.Includes () (Read A (w i) (w j) a b) (Read A u v' a b) := by
      refine ⟨(strictAt_fine B (full_edge_transitive hom) he).mpr ⟨q₀,hup a,hv₀ b,ne_of_lt (hsp a b),rfl⟩,?_⟩
      rw [he,← hcross]; exact ⟨(hpp a b).1,(hpp a b).2.1⟩
    have neg (i j : Fin 3) (he : Read A (w i) (w j) a b = Read A dn v₀ a b) :
        StrictAt B t (w i a) (w j b) ∧ R.Includes () (Read A u v' a b) (Read A (w i) (w j) a b) ∧
        R.Includes () (Read A (w i) (w j) a b) (Read A u v' a b) := by
      refine ⟨(strictAt_fine B (full_edge_transitive hom) he).mpr ⟨q₀,hdn a,hv₀ b,ne_of_gt (hsn a b),rfl⟩,?_⟩
      rw [he,← hcross]; exact ⟨(hpn a b).1,(hpn a b).2.1⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;>
      first | exact pos _ _ (hw _ _ a b) | exact neg _ _ (hw _ _ a b) | omega

end Atlas
section Hierarchy
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable {σ : Bool → Copy P}
variable (u v' : SiteCyclicDiagram.Site X (fun a => (σ a).1))

/-- One strict pair between tied sites forces all four role pairs to be
    strict at that same rank, independently of other hierarchy levels. -/
theorem all_strict {k : H.Rank}
    (hu : H.Together k (u false) (u true) ∧ ¬ H.Strict k (u false) (u true))
    (hv : H.Together k (v' false) (v' true) ∧ ¬ H.Strict k (v' false) (v' true))
    {a b : Bool} (hc : H.Strict k (u a) (v' b)) :
    ∀ a b, H.Strict k (u a) (v' b) := by
  cases k with
  | inl r =>
    obtain ⟨q,hud,hvd,hut,hvt,hne⟩ := blocks_of_conflict H.rootAtlas u v' r hu hv hc
    intro a b
    exact ⟨q,hud a,hvd b,fun he => hne ((hut a).symm.trans (he.trans (hvt b))),rfl⟩
  | inr r =>
    obtain ⟨d,r⟩ := r
    obtain ⟨q,hud,hvd,hut,hvt,hne⟩ := blocks_of_conflict (H.properAtlas d) u v' r hu hv hc
    intro a b
    exact ⟨q,hud a,hvd b,fun he => hne ((hut a).symm.trans (he.trans (hvt b))),rfl⟩

/-- Lift the actual local cyclic construction to the hierarchy's fixed
    representative profile rule. No cross-level placement oracle is used. -/
theorem rank_cycle {k : H.Rank}
    (hu : H.Together k (u false) (u true) ∧ ¬ H.Strict k (u false) (u true))
    (hv : H.Together k (v' false) (v' true) ∧ ¬ H.Strict k (v' false) (v' true))
    {a b : Bool} (hc : H.Strict k (u a) (v' b))
    (hwithin : ∀ a b, Read A v' v' a b = Read A u u a b)
    (hm : ∀ a b, RankMaximal H k (Read A u v' a b)) :
    ∃ w : Fin 3 → SiteCyclicDiagram.Site X (fun a => (σ a).1),
      (∀ i a b, Read A (w i) (w i) a b = Read A u u a b) ∧
      ∀ i j : Fin 3, (i.val + 1) % 3 = j.val → ∀ a b,
        H.Strict k (w i a) (w j b) ∧
        (rankRule H).Includes k (Read A u v' a b) (Read A (w i) (w j) a b) ∧
        (rankRule H).Includes k (Read A (w i) (w j) a b) (Read A u v' a b) := by
  cases k with
  | inl r =>
    let T := root_trans A
    let B := root H
    let G := coherentInputs H.rootAtlas H.rootBase T (rootInputs hom normal nonhard H.rootRanks H.rootDistinct)
    have ht {s t : S} (x : X s) (y : X t) := coherent_togetherAt H.rootAtlas H.rootBase T r x y
    have hs {s t : S} (x : X s) (y : X t) := coherent_strictAt H.rootAtlas H.rootBase T r x y
    obtain ⟨w,hw,hc'⟩ := atlas_cycle B u v' r T hom normal nonhard G H.rootBase
      ⟨(ht _ _).mpr hu.1,fun e => hu.2 ((hs _ _).mp e)⟩
      ⟨(ht _ _).mpr hv.1,fun e => hv.2 ((hs _ _).mp e)⟩
      ((hs _ _).mpr hc) hwithin hm
    exact ⟨w,hw,fun i j hij a b => ⟨(hs _ _).mp (hc' i j hij a b).1,(hc' i j hij a b).2⟩⟩
  | inr r =>
    obtain ⟨d,r⟩ := r
    let T := parentTrans (H.rep d) hom
    let B := proper H d
    let G := coherentInputs (H.properAtlas d) (H.properBase d) T
      (canonicalInputs hom normal nonhard (H.rep d) (H.properRanks d) (H.properDistinct d))
    have ht {s t : S} (x : X s) (y : X t) := coherent_togetherAt (H.properAtlas d) (H.properBase d) T r x y
    have hs {s t : S} (x : X s) (y : X t) := coherent_strictAt (H.properAtlas d) (H.properBase d) T r x y
    obtain ⟨w,hw,hc'⟩ := atlas_cycle B u v' r T hom normal nonhard G (H.properBase d)
      ⟨(ht _ _).mpr hu.1,fun e => hu.2 ((hs _ _).mp e)⟩
      ⟨(ht _ _).mpr hv.1,fun e => hv.2 ((hs _ _).mp e)⟩
      ((hs _ _).mpr hc) hwithin hm
    exact ⟨w,hw,fun i j hij a b => ⟨(hs _ _).mp (hc' i j hij a b).1,(hc' i j hij a b).2⟩⟩

/-- Replacing an eligible hidden pair by a strict pair of the same rank
    with identical exterior profile preserves the complete normalized
    hierarchy test, including all ancestor and finer band conditions. -/
theorem hidden_transfer {k : H.Rank} {s t : S} {x x' : X s} {y y' : X t}
    {l m : H.Rank → Nat}
    (hh : H.Hidden k l m x y) (hs : H.Strict k x' y')
    (hg : PairGood H l m x y)
    (hi : (rankRule H).Includes k (A.colour s t x y) (A.colour s t x' y'))
    (hj : (rankRule H).Includes k (A.colour s t x' y') (A.colour s t x y)) :
    PairGood H l m x' y' ∧ pairProject H l m x' y' = pairProject H l m x y := by
  have hh' : H.Hidden k l m x' y' := ⟨hs,hh.2⟩
  refine ⟨⟨H.eligiblePair_recolour hh hs hg.1,?_⟩,?_⟩
  · intro j h
    have he := H.hidden_unique h hh'
    subst j
    intro c hc hinc
    exact (rankRule H).includes_trans k (hg.2 k hh c hc ((rankRule H).includes_trans k hi hinc)) hi
  · rw [pairProject_hidden H hh',pairProject_hidden H hh]
    apply congrArg Sum.inr
    ext e
    exact ⟨hj e,hi e⟩

variable (M : Model.{0,v,0} (copyLanguage P A))

/-- The actual projected cycle in the tied case. Every band vector is
    retained; only the four hidden cross profiles are sign-repaired. -/
theorem tied_cycle (ha : ExactAge H P M) {k : H.Rank}
    (hu : H.Together k (u false) (u true) ∧ ¬ H.Strict k (u false) (u true))
    (hv : H.Together k (v' false) (v' true) ∧ ¬ H.Strict k (v' false) (v' true))
    {a b : Bool} (hc : H.Strict k (u a) (v' b))
    (hband : ∀ a b, copyLabels P (σ a) k = copyLabels P (σ b) k)
    (hwithin : ∀ a b, Read A v' v' a b = Read A u u a b)
    (gu : ∀ a b, PairGood H (copyLabels P (σ a)) (copyLabels P (σ b)) (u a) (u b))
    (gf : ∀ a b, PairGood H (copyLabels P (σ a)) (copyLabels P (σ b)) (u a) (v' b))
    (gr : ∀ a b, PairGood H (copyLabels P (σ a)) (copyLabels P (σ b)) (v' a) (u b)) :
    ∃ z : Fin 3 → SiteCyclicDiagram.Site M.Point σ,
      (∀ i a b, Read M.palette (z i) (z i) a b =
        pairProject H (copyLabels P (σ a)) (copyLabels P (σ b)) (u a) (u b)) ∧
      ∀ i j : Fin 3, (i.val + 1) % 3 = j.val → ∀ a b,
        Read M.palette (z i) (z j) a b = pairProject H (copyLabels P (σ a)) (copyLabels P (σ b)) (u a) (v' b) := by
  have hh (a b : Bool) : H.Hidden k (copyLabels P (σ a)) (copyLabels P (σ b)) (u a) (v' b) :=
    ⟨all_strict H P u v' hu hv hc a b,hband a b⟩
  obtain ⟨w,hw,hcross⟩ := rank_cycle H P u v' hu hv hc hwithin (fun a b => (gf a b).2 k (hh a b))
  have forward (i j : Fin 3) (hij : (i.val + 1) % 3 = j.val) (a b : Bool) :=
    hidden_transfer H (hh a b) (hcross i j hij a b).1 (gf a b) (hcross i j hij a b).2.1 (hcross i j hij a b).2.2
  have backward (i j : Fin 3) (hij : (i.val + 1) % 3 = j.val) (a b : Bool) :
      PairGood H (copyLabels P (σ a)) (copyLabels P (σ b)) (w j a) (w i b) := by
    have h := hcross i j hij b a
    have hhide := (hidden_swap H k).mp (hh b a)
    have hs := (ProjectedComparisonMasks.strict_swap H).mp h.1
    have hinc : (rankRule H).Includes k (Read A v' u a b) (Read A (w j) (w i) a b) := by
      change (rankRule H).Includes k (A.colour (σ a).1 (σ b).1 (v' a) (u b)) (A.colour (σ a).1 (σ b).1 (w j a) (w i b))
      rw [A.colour_converse (σ b).1 (σ a).1 (u b) (v' a),
        A.colour_converse (σ b).1 (σ a).1 (w i b) (w j a)]
      exact (rankRule H).includes_converse k ⟨u b,v' a,rfl⟩ h.2.1
    have hdec : (rankRule H).Includes k (Read A (w j) (w i) a b) (Read A v' u a b) := by
      change (rankRule H).Includes k (A.colour (σ a).1 (σ b).1 (w j a) (w i b)) (A.colour (σ a).1 (σ b).1 (v' a) (u b))
      rw [A.colour_converse (σ b).1 (σ a).1 (w i b) (w j a),
        A.colour_converse (σ b).1 (σ a).1 (u b) (v' a)]
      exact (rankRule H).includes_converse k ⟨w i b,w j a,rfl⟩ h.2.2
    exact (hidden_transfer H hhide hs (gr a b) hinc hdec).1
  let f : SafeBandProjectedAge.Lift (X := X) P (Slots.{v} σ 3) := by
    intro c ⟨⟨⟨i,a⟩,he⟩⟩; subst c; exact w i a
  have hgood : Valid H P f ∧ Maximal H P f := (good_iff H P f).mpr (by
    rintro c d ⟨⟨⟨i,a⟩,he⟩⟩ ⟨⟨⟨j,b⟩,he'⟩⟩
    subst c; subst d
    change PairGood H (copyLabels P (σ a)) (copyLabels P (σ b)) (w i a) (w j b)
    by_cases h : i = j
    · subst j; exact (pairGood_fine H _ _ (hw i a b)).mpr (gu a b)
    by_cases hij : (i.val + 1) % 3 = j.val
    · exact (forward i j hij a b).1
    · exact backward j i (by omega) a b)
  obtain ⟨g,hg⟩ := realize_assignment H P M ha (slots_finite σ 3) f hgood.1 hgood.2
  let z (i : Fin 3) (a : Bool) := g (σ a) (slot σ i a)
  have hread (i j : Fin 3) (a b : Bool) : Read M.palette (z i) (z j) a b =
      pairProject H (copyLabels P (σ a)) (copyLabels P (σ b)) (w i a) (w j b) :=
    hg _ _ (slot σ i a) (slot σ j b)
  exact ⟨z,fun i a b => (hread i i a b).trans (pairProject_fine H _ _ (hw i a b)),
    fun i j hij a b => (hread i j a b).trans (forward i j hij a b).2⟩

omit u v'

/-- A visible label is the exact original fine colour, not merely a
    condition on the rank of the pair. -/
theorem fine_of_visible {s t : S} {x : X s} {y : X t} {l m : H.Rank → Nat}
    {c : A.Colour s t} (he : pairProject H l m x y = Sum.inl c) : A.colour s t x y = c := by
  by_cases hh : ∃ k, H.Hidden k l m x y
  · obtain ⟨k,hk⟩ := hh
    rw [pairProject_hidden H hk] at he
    cases he
  · rw [pairProject_visible H hh] at he
    exact Sum.inl.inj he

/-- Lift the projected display simultaneously, retaining all band and
    maximality certificates rather than just the projected pair labels. -/
theorem good_fine_display (ha : ExactAge H P M) {m : Nat} (z : Fin m → SiteCyclicDiagram.Site M.Point σ) :
    ∃ w : Fin m → SiteCyclicDiagram.Site X (fun a => (σ a).1),
      (∀ i j a b, PairGood H (copyLabels P (σ a)) (copyLabels P (σ b)) (w i a) (w j b)) ∧
      ∀ i j a b, pairProject H (copyLabels P (σ a)) (copyLabels P (σ b)) (w i a) (w j b) =
        Read M.palette (z i) (z j) a b := by
  obtain ⟨g,hv,hm,hg⟩ := lift_assignment H P M ha (slots_finite σ m) (siteDisplay z)
  have hgood := (good_iff H P g).mp ⟨hv,hm⟩
  exact ⟨fun i a => g (σ a) (slot σ i a),fun i j a b => hgood _ _ (slot σ i a) (slot σ j b),
    fun i j a b => hg _ _ (slot σ i a) (slot σ j b)⟩

/-- A genuine forward record with a strict pair at a tied rank returns in
    three steps in the full ambient projected age. -/
theorem tied_forward_return (ha : ExactAge H P M)
    (p : ProjectedComparisonMasks.Site H P (σ false) (σ true))
    {z : Fin 3 → SiteCyclicDiagram.Site M.Point σ}
    {w : Fin 3 → SiteCyclicDiagram.Site X (fun a => (σ a).1)}
    (hf : ForwardData M.palette z)
    (hg : ∀ i j a b, PairGood H (copyLabels P (σ a)) (copyLabels P (σ b)) (w i a) (w j b))
    (hw : ∀ i j a b, pairProject H (copyLabels P (σ a)) (copyLabels P (σ b)) (w i a) (w j b) =
      Read M.palette (z i) (z j) a b)
    (hl : Read M.palette (z 0) (z 0) false true = p.label)
    {u : SiteCyclicDiagram.Site M.Point σ} {q : PairRecord M.palette σ}
    (hu : ∀ i a b, Read M.palette (z i) (z i) a b = Read M.palette u u a b)
    (hq : ∀ a b, Read M.palette (z 0) (z 1) a b = q a b)
    {k : H.Rank} (hk : Tied H P p k) {a b : Bool} (hc : H.Strict k (w 0 a) (w 1 b)) :
    Returns (Orbital (record (A := M.palette) (u := u)) q) := by
  have hlabel (i : Fin 3) : pairProject H (copyLabels P (σ false)) (copyLabels P (σ true)) (w i false) (w i true) = p.label :=
    (hw i i false true).trans ((hf.within i false true).trans hl)
  have ht (i : Fin 3) : H.Together k (w i false) (w i true) ∧ ¬ H.Strict k (w i false) (w i true) := by
    have he := (hlabel i).trans (pairProject_visible H p.visible).symm
    have hs := pairProject_status H he k
    exact ⟨hs.1.mpr hk.2,fun e => tied_not_strict H P p hk (hs.2.mp e)⟩
  have hb (a b : Bool) : copyLabels P (σ a) k = copyLabels P (σ b) k := by
    cases a <;> cases b
    · rfl
    · exact relevant_bands H P _ _ hk.1
    · exact (relevant_bands H P _ _ hk.1).symm
    · rfl
  have hcol (i : Fin 3) : Read A (w i) (w i) false true = A.colour _ _ p.left p.right := fine_of_visible H (hlabel i)
  have hwithin (a b : Bool) : Read A (w 1) (w 1) a b = Read A (w 0) (w 0) a b := by
    cases a <;> cases b
    · exact ((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm
    · exact (hcol 1).trans (hcol 0).symm
    · change A.colour (σ true).1 (σ false).1 (w 1 true) (w 1 false) = A.colour (σ true).1 (σ false).1 (w 0 true) (w 0 false)
      rw [A.colour_converse _ _ (w 1 false) (w 1 true), A.colour_converse _ _ (w 0 false) (w 0 true)]
      exact congrArg (A.converse _ _) ((hcol 1).trans (hcol 0).symm)
    · exact ((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm
  obtain ⟨r,hr,hcross⟩ := tied_cycle H P (w 0) (w 1) M ha (ht 0) (ht 1) hc hb hwithin (hg 0 0) (hg 0 1) (hg 1 0)
  let t (i : Fin 3) : FixedSite M.palette u := ⟨r i,fun a b => (hr i a b).trans ((hw 0 0 a b).trans (hu 0 a b))⟩
  have e (i j : Fin 3) (hij : (i.val+1)%3 = j.val) : Orbital record q (t i) (t j) := by
    funext a b
    exact (hcross i j hij a b).trans ((hw 0 1 a b).trans (hq a b))
  exact ⟨t 0,3,by decide,.cons (e 0 1 (by decide)) (.cons (e 1 2 (by decide)) (.cons (e 2 0 (by decide)) (.nil _)))⟩

end Hierarchy

section Full
open HierarchicalRankCoverage ProjectedComparisonAmalgamation
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable {σ : Bool → Copy P}

/-- Every forward record on a visible site returns: the exact comparison
    handles the nonconflicting case and the three-child cycle handles the
    conflicting case. Self recurrence of the ambient model is explicit. -/
theorem returns_visible (ha : ExactAge H P M)
    (hroot : Finite H.RootType) (hproper : ∀ d, Finite (H.ProperType d))
    (hr : ∀ d (q : M.palette.Colour d d), (∃ x y, M.colour d d x y = q) →
      TransversalRecurrence.Returns (fun x y : M.Point d => M.colour d d x y = q))
    (u : SiteCyclicDiagram.Site M.Point σ) (q : PairRecord M.palette σ)
    (hvisible : ∃ a : A.Colour (σ false).1 (σ true).1, Read M.palette u u false true = Sum.inl a)
    (ht : ForwardTriple (record (A := M.palette) (u := u)) q) :
    Returns (Orbital (record (A := M.palette) (u := u)) q) := by
  classical
  obtain ⟨a,ha'⟩ := hvisible
  obtain ⟨p,hp⟩ := site_of_label H P M ha (u false) (u true) ha'
  obtain ⟨z,hf,hu,hq⟩ := forward_display M ht
  obtain ⟨w,hg,hw⟩ := good_fine_display H P M ha z
  have hl : Read M.palette (z 0) (z 0) false true = p.label := (hu 0 false true).trans (ha'.trans hp.symm)
  by_cases hthin : ∀ a b k, Tied H P p k → ¬ H.Strict k (w 0 a) (w 1 b)
  · obtain ⟨N,hcount,_,hh,haN⟩ := comparison_limit H P p
      hroot hproper
    exact forward_return H P M p hf hw hl N ha haN hcount hh
      hr hu hq hthin
  · have he : ∃ a b k, Tied H P p k ∧ H.Strict k (w 0 a) (w 1 b) := by
      by_contra hn
      apply hthin
      intro a b k hk hs
      exact hn ⟨a,b,k,hk,hs⟩
    obtain ⟨a,b,k,hk,hs⟩ := he
    exact tied_forward_return H P M ha p hf hg hw hl hu hq hk hs

/-- Actual orbital recurrence for every visible two-role site of the
    hierarchical projected model. -/
theorem visible_point_recurrence (ha : ExactAge H P M)
    (hroot : Finite H.RootType) (hproper : ∀ d, Finite (H.ProperType d))
    (hr : ∀ d (q : M.palette.Colour d d), (∃ x y, M.colour d d x y = q) →
      TransversalRecurrence.Returns (fun x y : M.Point d => M.colour d d x y = q))
    (hh : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)
    (u : SiteCyclicDiagram.Site M.Point σ)
    (hvisible : ∃ a : A.Colour (σ false).1 (σ true).1, Read M.palette u u false true = Sum.inl a) :
    PointRecurrence (NativeSiteRecurrence.act (A := M.palette) (u := u)) := by
  let (s t : Copy P) : Finite (M.palette.Colour s t) := projected_finite s.1 t.1
  let (s t : Copy P) : Fintype (M.palette.Colour s t) := Fintype.ofFinite _
  let code (r : PairRecord M.palette σ) := (r false false,r false true,r true false,r true true)
  let : Finite (M.palette.Colour (σ false) (σ false) × M.palette.Colour (σ false) (σ true) ×
    M.palette.Colour (σ true) (σ false) × M.palette.Colour (σ true) (σ true)) := Finite.of_fintype _
  let : Finite (PairRecord M.palette σ) := Finite.of_injective code (by
    intro x y he
    funext a b
    cases a <;> cases b
    · exact congrArg Prod.fst he
    · exact congrArg (fun p => p.2.1) he
    · exact congrArg (fun p => p.2.2.1) he
    · exact congrArg (fun p => p.2.2.2) he)
  exact SiteReturnRamsey.point_recurrence (pair_data hh u) (fun q => returns_visible H P M ha hroot hproper hr u q hvisible)

end Full

section NativeFull
open HierarchicalRankCoverage
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

/-- The selected hierarchy supplies all recurrence and finiteness inputs
    for the actual orbital recurrence of every visible site. -/
theorem native_visible_point_recurrence
    {n : (allHierarchy hom normal nonhard).Rank → Nat} (P : Scheme S n)
    (M : Model.{0,v,0} (copyLanguage P A))
    (ha : ExactAge (allHierarchy hom normal nonhard) P M)
    (hh : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)
    {σ : Bool → Copy P} (u : SiteCyclicDiagram.Site M.Point σ)
    (hvisible : ∃ a : A.Colour (σ false).1 (σ true).1, Read M.palette u u false true = Sum.inl a) :
    PointRecurrence (NativeSiteRecurrence.act (A := M.palette) (u := u)) :=
  visible_point_recurrence (allHierarchy hom normal nonhard) P M ha
    (all_root_finite hom normal nonhard) (all_proper_finite hom normal nonhard)
    (all_recurrent hom normal nonhard P M ha) hh u hvisible

end NativeFull
end NspFormalization.ProjectedSiteReturnTied
