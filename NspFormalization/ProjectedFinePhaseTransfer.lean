import NspFormalization.ProjectedVisibleBottomActivity
import NspFormalization.ProjectedComparisonMasks

set_option maxHeartbeats 2000000

namespace NspFormalization.ProjectedFinePhaseTransfer
noncomputable section
open BinaryExtraction CutGeometry NativeBottomFamily Cslib.Complexity
open ActualCutForest CoordinateForest OrbitAvoidance TopCuts TopSlice
open SafeBandCharts SafeBandCorrespondence SafeBandProjectedAP SafeBandGeometry
open HierarchicalRankReadout HierarchicalProjectionReadout HierarchicalCopiedAge
open OrderPlacement OrderPlacement.LocalOrder
open AgeExtensionSchedule
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels copy_finite projected_finite)
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}

omit [∀ s, Countable (X s)] in
/-- At an infinite endpoint the actual selected bottom lies below every
    cut above the matching floor. -/
theorem bottom_refines {s : S} (hi : Infinite (X s)) {E : Setoid (X s)}
    (hf : AboveFloor A s E) : Refines (chooseData s hom nonhard).cut E := by
  rcases (chooseData s hom nonhard).bottom hi with htwo | ⟨he,_⟩
  · exact hf _ (chooseData s hom nonhard).invariant htwo
  · intro x y h
    have hxy := (he x y).mp h
    subst y
    exact E.iseqv.refl x

section Native
variable {Y T : Type v} {C : Chart A Y} {q₀ : Y}
variable (R : T → SelectedRank C q₀) (trans : Hom.Transitive C.action)
variable (hd : DistinctTypes R hom trans normal nonhard)
local notation "B" => nativeAtlas R hom trans normal nonhard hd
attribute [local instance] Atlas.order

/-- Changing an infinite-sort point inside its bottom class retains its
    chart membership, actual parent, and child value. -/
theorem native_tie {r : T} {q : Y} {s : S} {x x' : X s}
    (hi : Infinite (X s)) (hx : ((B).chart r q).Domain s x)
    (hb : (chooseData s hom nonhard).cut.r x x') :
    ((B).chart r q).Domain s x' ∧ ((B).chart r q).value s x = ((B).chart r q).value s x' := by
  obtain ⟨E,hE,hfloor,hread⟩ := participating_rank (R r) hom normal nonhard trans q s x hx
  have he : E.r x x' := bottom_refines hi hfloor x x' hb
  have hp := hE.refines x x' he
  change C.value s x = C.value s x' at hp
  have hx' := (B).domain_at_parent (full_edge_transitive hom) hx (hp.symm.trans ((B).parent r q s x hx))
  exact ⟨hx', (hread q x x' hx hx').mpr he⟩

/-- The same tie holds in the coherently oriented atlas. -/
theorem coherent_tie {r : T} {q : Y} {s : S} {x x' : X s}
    (hi : Infinite (X s)) (hx : ((coherentAtlas B q₀ trans).chart r q).Domain s x)
    (hb : (chooseData s hom nonhard).cut.r x x') :
    ((coherentAtlas B q₀ trans).chart r q).Domain s x' ∧
      ((coherentAtlas B q₀ trans).chart r q).value s x =
        ((coherentAtlas B q₀ trans).chart r q).value s x' := by
  obtain ⟨hy,he⟩ := native_tie R trans hd hi ((coherent_domain B q₀ trans r q s x).mp hx) hb
  have hy' := (coherent_domain B q₀ trans r q s x').mpr hy
  exact ⟨hy',by
    by_contra hn
    exact ((chartAt_distinct B q₀ trans r q hx hy').mp hn) he⟩

end Native

section Atlas
variable {Y T : Type v} {C : Chart A Y} (B : Atlas C T)
attribute [local instance] Atlas.order
variable {r : T} {s t : S} {x x' : X s} {y : X t}
variable (h : ∀ q, (B.chart r q).Domain s x →
    (B.chart r q).Domain s x' ∧ (B.chart r q).value s x = (B.chart r q).value s x')
variable (h' : ∀ q, (B.chart r q).Domain s x' →
    (B.chart r q).Domain s x ∧ (B.chart r q).value s x' = (B.chart r q).value s x)

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
include h h' in
private theorem together_replace : TogetherAt B r x y ↔ TogetherAt B r x' y :=
  ⟨fun ⟨q,hx,hy⟩ => ⟨q,(h q hx).1,hy⟩,fun ⟨q,hx,hy⟩ => ⟨q,(h' q hx).1,hy⟩⟩

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
include h h' in
private theorem strict_replace : StrictAt B r x y ↔ StrictAt B r x' y := by
  constructor
  · rintro ⟨q,hx,hy,hn,_⟩
    exact ⟨q,(h q hx).1,hy,fun he => hn ((h q hx).2.trans he),rfl⟩
  · rintro ⟨q,hx,hy,hn,_⟩
    exact ⟨q,(h' q hx).1,hy,fun he => hn ((h' q hx).2.trans he),rfl⟩

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
include h h' in
private theorem oriented_replace : LtAt B r x y ↔ LtAt B r x' y := by
  constructor
  · rintro ⟨q,hx,hy,hl⟩
    exact ⟨q,(h q hx).1,hy,by rwa [← (h q hx).2]⟩
  · rintro ⟨q,hx,hy,hl⟩
    exact ⟨q,(h' q hx).1,hy,by rwa [← (h' q hx).2]⟩

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
include h h' in
private theorem oriented_replace_right : LtAt B r y x ↔ LtAt B r y x' := by
  constructor
  · rintro ⟨q,hy,hx,hl⟩
    exact ⟨q,hy,(h q hx).1,by rwa [← (h q hx).2]⟩
  · rintro ⟨q,hy,hx,hl⟩
    exact ⟨q,hy,(h' q hx).1,by rwa [← (h' q hx).2]⟩
end Atlas

variable (H : Hierarchy hom normal nonhard)
variable {s t : S} {x x' : X s} {y : X t}
variable (hi : Infinite (X s)) (hb : (chooseData s hom nonhard).cut.r x x')

include hi hb in
/-- Participation together is unchanged by an actual bottom-class move. -/
theorem together_left (k : H.Rank) : H.Together k x y ↔ H.Together k x' y := by
  cases k with
  | inl r =>
    exact together_replace H.rootAtlas (fun q hx => native_tie H.rootRanks (root_trans A) H.rootDistinct hi hx hb)
      (fun q hx => native_tie H.rootRanks (root_trans A) H.rootDistinct hi hx ((chooseData s hom nonhard).cut.iseqv.symm hb))
  | inr k =>
    exact together_replace (H.properAtlas k.1) (fun q hx => native_tie (H.properRanks k.1) (parentTrans (H.rep k.1) hom) (H.properDistinct k.1) hi hx hb)
      (fun q hx => native_tie (H.properRanks k.1) (parentTrans (H.rep k.1) hom) (H.properDistinct k.1) hi hx ((chooseData s hom nonhard).cut.iseqv.symm hb))

include hi hb in
/-- Hidden ranks do not change under a bottom-class move. -/
theorem strict_left (k : H.Rank) : H.Strict k x y ↔ H.Strict k x' y := by
  cases k with
  | inl r =>
    exact strict_replace H.rootAtlas (fun q hx => native_tie H.rootRanks (root_trans A) H.rootDistinct hi hx hb)
      (fun q hx => native_tie H.rootRanks (root_trans A) H.rootDistinct hi hx ((chooseData s hom nonhard).cut.iseqv.symm hb))
  | inr k =>
    exact strict_replace (H.properAtlas k.1) (fun q hx => native_tie (H.properRanks k.1) (parentTrans (H.rep k.1) hom) (H.properDistinct k.1) hi hx hb)
      (fun q hx => native_tie (H.properRanks k.1) (parentTrans (H.rep k.1) hom) (H.properDistinct k.1) hi hx ((chooseData s hom nonhard).cut.iseqv.symm hb))

include hi hb in
/-- Both directed signs are unchanged in the coherent actual orders. -/
theorem oriented_left (k : H.Rank) : H.Oriented k x y ↔ H.Oriented k x' y := by
  cases k with
  | inl r =>
    exact oriented_replace (coherentAtlas H.rootAtlas H.rootBase (root_trans A))
      (fun q hx => coherent_tie H.rootRanks (root_trans A) H.rootDistinct hi hx hb)
      (fun q hx => coherent_tie H.rootRanks (root_trans A) H.rootDistinct hi hx ((chooseData s hom nonhard).cut.iseqv.symm hb))
  | inr k =>
    exact oriented_replace (coherentAtlas (H.properAtlas k.1) (H.properBase k.1) (parentTrans (H.rep k.1) hom))
      (fun q hx => coherent_tie (H.properRanks k.1) (parentTrans (H.rep k.1) hom) (H.properDistinct k.1) hi hx hb)
      (fun q hx => coherent_tie (H.properRanks k.1) (parentTrans (H.rep k.1) hom) (H.properDistinct k.1) hi hx ((chooseData s hom nonhard).cut.iseqv.symm hb))

include hi hb in
theorem oriented_right (k : H.Rank) : H.Oriented k y x ↔ H.Oriented k y x' := by
  cases k with
  | inl r =>
    exact oriented_replace_right (coherentAtlas H.rootAtlas H.rootBase (root_trans A))
      (fun q hx => coherent_tie H.rootRanks (root_trans A) H.rootDistinct hi hx hb)
      (fun q hx => coherent_tie H.rootRanks (root_trans A) H.rootDistinct hi hx ((chooseData s hom nonhard).cut.iseqv.symm hb))
  | inr k =>
    exact oriented_replace_right (coherentAtlas (H.properAtlas k.1) (H.properBase k.1) (parentTrans (H.rep k.1) hom))
      (fun q hx => coherent_tie (H.properRanks k.1) (parentTrans (H.rep k.1) hom) (H.properDistinct k.1) hi hx hb)
      (fun q hx => coherent_tie (H.properRanks k.1) (parentTrans (H.rep k.1) hom) (H.properDistinct k.1) hi hx ((chooseData s hom nonhard).cut.iseqv.symm hb))

include hi hb in
/-- Eligibility and visible colour status are preserved in both orientations.
    No equality of hidden maximal profiles is claimed. -/
theorem visible_good_left (l m : H.Rank → Nat)
    (hg : PairGood H l m x y) (hv : ¬ ∃ k, H.Hidden k l m x y) :
    PairGood H l m x' y ∧ ¬ ∃ k, H.Hidden k l m x' y := by
  have hn : ¬ ∃ k, H.Hidden k l m x' y := by
    rintro ⟨k,hk⟩
    exact hv ⟨k,(strict_left H hi hb k).mpr hk.1,hk.2⟩
  refine ⟨⟨?_,fun k hk => (hn ⟨k,hk⟩).elim⟩,hn⟩
  intro k ht hl
  exact (oriented_left H hi hb k).mp (hg.1 k ((together_left H hi hb k).mpr ht) hl)

include hi hb in
theorem visible_good_right (l m : H.Rank → Nat)
    (hg : PairGood H m l y x) (hv : ¬ ∃ k, H.Hidden k m l y x) :
    PairGood H m l y x' ∧ ¬ ∃ k, H.Hidden k m l y x' := by
  have hn : ¬ ∃ k, H.Hidden k m l y x' := by
    rintro ⟨k,hk⟩
    have hs := (ProjectedComparisonMasks.strict_swap H).mp hk.1
    exact hv ⟨k,(ProjectedComparisonMasks.strict_swap H).mp ((strict_left H hi hb k).mpr hs),hk.2⟩
  refine ⟨⟨?_,fun k hk => (hn ⟨k,hk⟩).elim⟩,hn⟩
  intro k ht hl
  have ht' := (ProjectedComparisonMasks.together_swap H).mp ht
  exact (oriented_right H hi hb k).mp (hg.1 k ((ProjectedComparisonMasks.together_swap H).mp ((together_left H hi hb k).mpr ht')) hl)


section Copied
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)
variable {c e : Copy P}

/-- A bottom pair on a single infinite copied sort is eligible and visible,
    including its reverse. -/
theorem bottom_pair_good {a b : X c.1} (hi : Infinite (X c.1))
    (hb : (chooseData c.1 hom nonhard).cut.r a b) :
    PairGood H (copyLabels P c) (copyLabels P c) a b := by
  refine ⟨fun k _ h => (lt_irrefl _ h).elim,?_⟩
  intro k hk
  exact (HierarchicalProjectionMatch.no_strict_diagonal H k c.1 b
    ((strict_left H hi hb k).mp hk.1)).elim

include ha in
/-- Three actual points with all nine pair tests can be realized together,
    even when the two copied sorts coincide or points repeat. -/
private theorem realize_three (a b : X c.1) (z : X e.1)
    (hab : PairGood H (copyLabels P c) (copyLabels P c) a b)
    (hba : PairGood H (copyLabels P c) (copyLabels P c) b a)
    (haz : PairGood H (copyLabels P c) (copyLabels P e) a z)
    (hza : PairGood H (copyLabels P e) (copyLabels P c) z a)
    (hbz : PairGood H (copyLabels P c) (copyLabels P e) b z)
    (hzb : PairGood H (copyLabels P e) (copyLabels P c) z b) :
    ∃ (u w : M.Point c) (v' : M.Point e),
      M.colour c c u w = pairProject H (copyLabels P c) (copyLabels P c) a b ∧
      M.colour c e u v' = pairProject H (copyLabels P c) (copyLabels P e) a z ∧
      M.colour c e w v' = pairProject H (copyLabels P c) (copyLabels P e) b z := by
  classical
  let L : RealAlgebraicity.Frame (fun i : Copy P => X i.1) := {⟨c,a⟩,⟨c,b⟩,⟨e,z⟩}
  let f : SafeBandProjectedAge.Lift (X := X) P (RealAlgebraicity.Family L) := fun _ p => p.val
  have hgood : Valid H P f ∧ Maximal H P f := by
    apply (good_iff H P f).mpr
    intro i j p q
    have hp := p.property
    have hq := q.property
    change (⟨i,p.val⟩ : Sigma (fun i : Copy P => X i.1)) ∈ L at hp
    change (⟨j,q.val⟩ : Sigma (fun i : Copy P => X i.1)) ∈ L at hq
    simp only [L,Finset.mem_insert,Finset.mem_singleton] at hp hq
    rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq <;>
      have hi := congrArg Sigma.fst hp <;> have hj := congrArg Sigma.fst hq <;>
      (first | change i = c at hi | change i = e at hi) <;>
      (first | change j = c at hj | change j = e at hj) <;>
      subst i <;> subst j
    all_goals
      have hx := eq_of_heq (Sigma.mk.inj hp).2
      have hy := eq_of_heq (Sigma.mk.inj hq).2
      simp only [f,hx,hy]
      first | exact hab | exact hba | exact haz | exact hza | exact hbz | exact hzb |
        exact ProjectedComparisonMasks.pairGood_diag H P _
  obtain ⟨g,hg⟩ := realize_assignment H P M ha (RealAlgebraicity.family_finite L) f hgood.1 hgood.2
  let p : RealAlgebraicity.Family L c := ⟨a,by simp [L]⟩
  let q : RealAlgebraicity.Family L c := ⟨b,by simp [L]⟩
  let r : RealAlgebraicity.Family L e := ⟨z,by simp [L]⟩
  exact ⟨g c p,g c q,g e r,hg c c p q,hg c e p r,hg c e q r⟩

local instance copiedSortFinite : Finite (Copy P) := copy_finite P
local instance copiedColourFinite (d e : Copy P) : Finite (M.palette.Colour d e) := projected_finite d.1 e.1
variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)
variable (hnoM : ¬ NPHard (StandardNetwork.encoding M.palette) (StandardNetwork.problem M.palette))

include ha in
/-- A visible fine left-phase change survives in the full copied structure.
    Inactivity of its projected label therefore implies inactivity of the
    original colour at this infinite endpoint. -/
theorem left_inactive_of_visible (p : ProjectedComparisonMasks.Site H P c e)
    (hi : Infinite (X c.1))
    (hin : NativeInactiveSites.LeftInactive (fun d => chooseData d homM hnoM) p.label) :
    NativeInactiveSites.LeftInactive (fun s => chooseData s hom nonhard) (A.colour c.1 e.1 p.left p.right) := by
  apply NativeInactiveSites.left_of_at _ (full_edge_transitive hom) p.left p.right
  intro a hb
  let l := copyLabels P c
  let m := copyLabels P e
  have hv : ¬ ∃ k, H.Hidden k m l p.right p.left := by
    rintro ⟨k,hk⟩
    exact p.visible ⟨k,(hidden_swap H k).mpr hk⟩
  obtain ⟨hg,hvis⟩ := visible_good_left H hi hb l m p.good p.visible
  obtain ⟨hr,_⟩ := visible_good_right H hi hb l m p.goodRev hv
  obtain ⟨u,w,z,huw,huz,hwz⟩ := realize_three H P M ha p.left a p.right
    (bottom_pair_good H P (c := c) hi hb) (bottom_pair_good H P (c := c) hi ((chooseData c.1 hom nonhard).cut.iseqv.symm hb))
    p.good p.goodRev hg hr
  have hc : (chooseData c homM hnoM).cut.r u w :=
    (ProjectedVisibleBottomActivity.selected_read H P M ha c homM hnoM huw.symm).mpr hb
  rw [pairProject_visible H p.visible] at huz
  rw [pairProject_visible H hvis] at hwz
  have he := hin u w z hc huz
  exact Sum.inl.inj (hwz.symm.trans he)


include ha in
/-- The converse visible site gives the right-endpoint transfer without
    any distinct-copy assumption. -/
theorem right_inactive_of_visible (p : ProjectedComparisonMasks.Site H P c e)
    (hi : Infinite (X e.1))
    (hin : NativeInactiveSites.RightInactive (fun d => chooseData d homM hnoM) p.label) :
    NativeInactiveSites.RightInactive (fun s => chooseData s hom nonhard) (A.colour c.1 e.1 p.left p.right) := by
  let q : ProjectedComparisonMasks.Site H P e c := ⟨p.right,p.left,p.goodRev,p.good,by
    rintro ⟨k,hk⟩
    exact p.visible ⟨k,(hidden_swap H k).mpr hk⟩⟩
  have he : q.label = M.palette.converse c e p.label := by
    change Sum.inl (A.colour e.1 c.1 p.right p.left) = Sum.inl (A.converse c.1 e.1 (A.colour c.1 e.1 p.left p.right))
    rw [A.colour_converse]
  have hq : NativeInactiveSites.LeftInactive (fun d => chooseData d homM hnoM) q.label := he.symm ▸ hin
  unfold NativeInactiveSites.RightInactive
  rw [← A.colour_converse]
  exact left_inactive_of_visible H P M ha homM hnoM q hi hq

end Copied

end
end NspFormalization.ProjectedFinePhaseTransfer


namespace NspFormalization.ProjectedFinePhaseTransfer
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport RelativeNativeTransport
open NativeBottomFamily NativeInactiveSites Cslib.Complexity
open AgeExtensionSchedule HierarchicalCopiedAge HierarchicalRankCoverage
open SafeBandProjectedAge (Scheme Copy copyLanguage copy_finite projected_finite)
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable {n : (allHierarchy hom normal nonhard).Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable (ha : ExactAge (allHierarchy hom normal nonhard) P M)
variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)
local instance fullSortFinite : Finite (Copy P) := copy_finite P
local instance fullColourFinite (d e : Copy P) : Finite (M.palette.Colour d e) := projected_finite d.1 e.1
variable [∀ c, Countable (M.Point c)]
local notation "H" => allHierarchy hom normal nonhard

include ha homM in
/-- The remaining rigid visible pair on infinite endpoints has two
    genuinely inactive original fine states, as required for owner transport. -/
theorem rigid_fine_inactive (p : Word M.palette) (hp : Nonempty (Test p))
    (u w : ProjectedComparisonMasks.Site H P p.s p.t)
    (hu : u.label = p.first) (hw : w.label = p.second)
    (hs : Infinite (X p.s.1)) (ht : Infinite (X p.t.1))
    (hn : ¬ CyclicTable (unrestrictedClone M.palette) p) :
    Inactive (fun s => chooseData s hom nonhard) (A.colour p.s.1 p.t.1 u.left u.right) ∧
    Inactive (fun s => chooseData s hom nonhard) (A.colour p.s.1 p.t.1 w.left w.right) := by
  let hno := HierarchicalListReduction.projected_nonhard H P M ha
  let D := fun c => chooseData c homM hno
  have hsi : Infinite (M.Point p.s) := not_finite_iff_infinite.mp
    (fun hf => hs.not_finite ((ProjectedVisibleBottomActivity.finite_iff H P M ha p.s).mpr hf))
  have hti : Infinite (M.Point p.t) := not_finite_iff_infinite.mp
    (fun hf => ht.not_finite ((ProjectedVisibleBottomActivity.finite_iff H P M ha p.t).mpr hf))
  have hInactive : Inactive D p.first ∧ Inactive D p.second := by
    by_contra hb
    apply hn
    apply ProjectedPacketUniformMinority.cyclic_of_active P M ha homM p hp hsi hti
    exact not_and_or.mp hb
  exact ⟨⟨left_inactive_of_visible H P M ha homM hno u hs (hu.symm ▸ hInactive.1.1),
      right_inactive_of_visible H P M ha homM hno u ht (hu.symm ▸ hInactive.1.2)⟩,
    ⟨left_inactive_of_visible H P M ha homM hno w hs (hw.symm ▸ hInactive.2.1),
      right_inactive_of_visible H P M ha homM hno w ht (hw.symm ▸ hInactive.2.2)⟩⟩


end
end NspFormalization.ProjectedFinePhaseTransfer
