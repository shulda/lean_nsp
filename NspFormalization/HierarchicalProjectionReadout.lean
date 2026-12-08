import NspFormalization.HierarchicalBottomAlgebraicity
import NspFormalization.HierarchicalCoordinateStatus

namespace NspFormalization.HierarchicalProjectionReadout
open ActualCutForest CutGeometry CoordinateForest OrbitAvoidance BinaryExtraction TopCuts
open SafeBandCharts SafeBandGeometry HierarchicalLevelPlacement HierarchicalLevelPreservation
open SafeBandCorrespondence SafeBandProjectedAP SafeBandListReduction HierarchicalCoordinateStatus
open TopSlice OrderPlacement OrderPlacement.LocalOrder SafeBandUniform Cslib.Complexity
open RankTransversal SafeComponentOrder

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Atlas
variable {Y T : Type v} {C : Chart A Y} (H : Atlas C T)
attribute [local instance] Atlas.order

/-- The selected type is read independently of its actual parent. -/
def StrictAt (k : T) {s t : S} (x : X s) (y : X t) : Prop :=
  ∃ q, H.HiddenAt (k,q) (fun _ => 0) (fun _ => 0) x y

def TogetherAt (k : T) {s t : S} (x : X s) (y : X t) : Prop :=
  ∃ q, (H.chart k q).Domain s x ∧ (H.chart k q).Domain t y

theorem strictAt_unique {k l : T} {s t : S} {x : X s} {y : X t}
    (hk : StrictAt H k x y) (hl : StrictAt H l x y) : k = l := by
  obtain ⟨q,hq⟩ := hk
  obtain ⟨r,hr⟩ := hl
  exact (H.same_chart hq.1 hr.1).1

theorem strictAt_fine (hh : (full A).EdgeTransitive) {k : T} {s t : S}
    {x a : X s} {y b : X t} (he : A.colour s t x y = A.colour s t a b) :
    StrictAt H k x y ↔ StrictAt H k a b := by
  have step : ∀ (x a : X s) (y b : X t), A.colour s t x y = A.colour s t a b →
      StrictAt H k x y → StrictAt H k a b := by
    intro x a y b he h
    obtain ⟨q,hq⟩ := h
    obtain ⟨g,_,hg⟩ := hh s t (x,y) (a,b) he
    have hx : g.forward s x = a := congrArg Prod.fst hg
    have hy : g.forward t y = b := congrArg Prod.snd hg
    let r := C.action.act g q
    have hm := H.motion k q r g rfl
    refine ⟨r,?_,?_,?_,rfl⟩
    · rw [← hx]; exact (hm.domain s x).mpr hq.1
    · rw [← hy]; exact (hm.domain t y).mpr hq.2.1
    · rw [← hx,← hy]; exact (hm.distinct s t x y hq.1 hq.2.1).mpr hq.2.2.1
  exact ⟨step x a y b he,step a x b y he.symm⟩

/-- Transport the signed readout of an actual fine colour. -/
def LtAt (k : T) {s t : S} (x : X s) (y : X t) : Prop :=
  ∃ q, (H.chart k q).Domain s x ∧ (H.chart k q).Domain t y ∧
    (H.chart k q).value s x < (H.chart k q).value t y

theorem ltAt_strict {k : T} {s t : S} {x : X s} {y : X t} (h : LtAt H k x y) :
    StrictAt H k x y := by
  obtain ⟨q,hx,hy,hlt⟩ := h
  exact ⟨q,hx,hy,ne_of_lt hlt,rfl⟩

theorem ltAt_fine (hh : (full A).EdgeTransitive) (hc : OrderCoherent H) {k : T} {s t : S}
    {x a : X s} {y b : X t} (he : A.colour s t x y = A.colour s t a b) :
    LtAt H k x y ↔ LtAt H k a b := by
  have step : ∀ (x a : X s) (y b : X t), A.colour s t x y = A.colour s t a b →
      LtAt H k x y → LtAt H k a b := by
    intro x a y b he h
    obtain ⟨q,hx,hy,hlt⟩ := h
    obtain ⟨g,_,hg⟩ := hh s t (x,y) (a,b) he
    have ex : g.forward s x = a := congrArg Prod.fst hg
    have ey : g.forward t y = b := congrArg Prod.snd hg
    let r := C.action.act g q
    have hm := H.motion k q r g rfl
    refine ⟨r,?_,?_,?_⟩
    · rw [← ex]; exact (hm.domain s x).mpr hx
    · rw [← ey]; exact (hm.domain t y).mpr hy
    · rw [← ex,← ey]; exact (hc k q r g rfl s t x y hx hy).mpr hlt
  exact ⟨step x a y b he,step a x b y he.symm⟩

theorem togetherAt_fine (hh : (full A).EdgeTransitive) {k : T} {s t : S}
    {x a : X s} {y b : X t} (he : A.colour s t x y = A.colour s t a b) :
    TogetherAt H k x y ↔ TogetherAt H k a b := by
  have step : ∀ (x a : X s) (y b : X t), A.colour s t x y = A.colour s t a b →
      TogetherAt H k x y → TogetherAt H k a b := by
    intro x a y b he h
    obtain ⟨q,hx,hy⟩ := h
    obtain ⟨g,_,hg⟩ := hh s t (x,y) (a,b) he
    have ex : g.forward s x = a := congrArg Prod.fst hg
    have ey : g.forward t y = b := congrArg Prod.snd hg
    let r := C.action.act g q
    have hm := H.motion k q r g rfl
    refine ⟨r,?_,?_⟩
    · rw [← ex]; exact (hm.domain s x).mpr hx
    · rw [← ey]; exact (hm.domain t y).mpr hy
  exact ⟨step x a y b he,step a x b y he.symm⟩

theorem coherent_strictAt (q₀ : Y) (trans : Hom.Transitive C.action)
    (k : T) {s t : S} (x : X s) (y : X t) :
    StrictAt (coherentAtlas H q₀ trans) k x y ↔ StrictAt H k x y := by
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨q,(coherent_hidden H q₀ trans (k,q) (fun _ => 0) (fun _ => 0) x y).mp hq⟩
  · rintro ⟨q,hq⟩
    exact ⟨q,(coherent_hidden H q₀ trans (k,q) (fun _ => 0) (fun _ => 0) x y).mpr hq⟩

theorem coherent_togetherAt (q₀ : Y) (trans : Hom.Transitive C.action)
    (k : T) {s t : S} (x : X s) (y : X t) :
    TogetherAt (coherentAtlas H q₀ trans) k x y ↔ TogetherAt H k x y := by
  constructor
  · rintro ⟨q,hx,hy⟩
    exact ⟨q,(coherent_domain H q₀ trans k q s x).mp hx,(coherent_domain H q₀ trans k q t y).mp hy⟩
  · rintro ⟨q,hx,hy⟩
    exact ⟨q,(coherent_domain H q₀ trans k q s x).mpr hx,(coherent_domain H q₀ trans k q t y).mpr hy⟩

/-- The two formulations quantify over precisely the same actual parent. -/
theorem pairValid_iff (l m : T → Nat) {s t : S} (x : X s) (y : X t) :
    PairValid H l m x y ↔ ∀ k, TogetherAt H k x y → l k < m k → LtAt H k x y := by
  constructor
  · intro h k ht he
    obtain ⟨q,hx,hy⟩ := ht
    exact ⟨q,hx,hy,h (k,q) hx hy he⟩
  · intro h k hx hy he
    obtain ⟨q,hq,_,hl⟩ := h k.1 ⟨k.2,hx,hy⟩ he
    have eq := (H.same_chart hx hq).2
    subst q
    exact hl

/-- The diagram and the pairwise tests use exactly the same band order. -/
theorem allEligible_iff {W : S → Type v} {n : T → Nat} (labels : ∀ k, Sigma W → Fin (n k))
    (w : Assignment W X) : AllEligible H labels w ↔
    ∀ (i j : Sigma W), PairValid H (fun k => (labels k i).val) (fun k => (labels k j).val)
      (w i.1 i.2) (w j.1 j.2) := by
  constructor
  · intro h i j k hi hj hl
    exact h k.1 k.2 ⟨i,hi⟩ ⟨j,hj⟩ hl
  · intro h k q i j hl
    exact h i.val j.val (k,q) i.property j.property hl

end Atlas

section Native
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

/-- All rank families indexed by actual parent kinds, with a single
    representative of each kind. No disjointness between levels is required. -/
structure Hierarchy where
  RootType : Type v
  rootBase : ULift.{v} Unit
  rootRanks : RootType → SelectedRank (rootChart A) rootBase
  rootDistinct : DistinctTypes rootRanks hom (root_trans A) normal nonhard
  rep : CutIndex.Kind A → CutIndex A
  repKind : ∀ k, (rep k).kind = k
  ProperType : CutIndex.Kind A → Type v
  properBase : ∀ k, (rep k).Point
  properRanks : ∀ k, ProperType k → SelectedRank (SafeParentChart.chart (rep k).invariant) (properBase k)
  properDistinct : ∀ k, DistinctTypes (properRanks k) hom (parentTrans (rep k) hom) normal nonhard

namespace Hierarchy
variable {hom normal nonhard} (H : Hierarchy hom normal nonhard)

abbrev Rank := H.RootType ⊕ (Σ k, H.ProperType k)

noncomputable abbrev rootAtlas := nativeAtlas H.rootRanks hom (root_trans A) normal nonhard H.rootDistinct
noncomputable abbrev properAtlas (k : CutIndex.Kind A) :=
  nativeAtlas (H.properRanks k) hom (parentTrans (H.rep k) hom) normal nonhard (H.properDistinct k)

/-- Strictness at a rank includes participation in the same actual parent. -/
def Strict (k : H.Rank) {s t : S} (x : X s) (y : X t) : Prop :=
  match k with
  | .inl r => StrictAt H.rootAtlas r x y
  | .inr ⟨p,r⟩ => StrictAt (H.properAtlas p) r x y

/-- Hiddenness adds only the band equality to the native strict rank. -/
def Hidden (k : H.Rank) (l m : H.Rank → Nat) {s t : S} (x : X s) (y : X t) : Prop :=
  H.Strict k x y ∧ l k = m k

include hom normal nonhard in
theorem strict_unique {k l : H.Rank} {s t : S} {x : X s} {y : X t}
    (hk : H.Strict k x y) (hl : H.Strict l x y) : k = l := by
  cases k with
  | inl k =>
    cases l with
    | inl l => exact congrArg Sum.inl (strictAt_unique H.rootAtlas hk hl)
    | inr l =>
      obtain ⟨p,l⟩ := l
      obtain ⟨q,hq⟩ := hk
      obtain ⟨r,hr⟩ := hl
      exact (hq.2.2.1 (root_proper_disjoint hom normal nonhard (H.rep p)
        (H.properRanks p l) (H.rootRanks k) r q s t x y hr.1 hr.2.1 hq.1 hq.2.1)).elim
  | inr k =>
    obtain ⟨p,k⟩ := k
    cases l with
    | inl l =>
      obtain ⟨q,hq⟩ := hk
      obtain ⟨r,hr⟩ := hl
      exact (hr.2.2.1 (root_proper_disjoint hom normal nonhard (H.rep p)
        (H.properRanks p k) (H.rootRanks l) q r s t x y hq.1 hq.2.1 hr.1 hr.2.1)).elim
    | inr l =>
      obtain ⟨d,l⟩ := l
      have he : p = d := by
        obtain ⟨q,hq⟩ := hk
        obtain ⟨r,hr⟩ := hl
        exact (H.repKind p).symm.trans ((strict_parent_unique hom normal nonhard
          (H.rep p) (H.rep d) (H.properRanks p k) (H.properRanks d l) q r s t x y
          hq.1 hq.2.1 hq.2.2.1 hr.1 hr.2.1 hr.2.2.1).trans (H.repKind d))
      subst d
      have e := strictAt_unique (H.properAtlas p) hk hl
      subst l
      rfl

theorem hidden_unique {k l : H.Rank} {a b : H.Rank → Nat} {s t : S} {x : X s} {y : X t}
    (hk : H.Hidden k a b x y) (hl : H.Hidden l a b x y) : k = l :=
  H.strict_unique hk.1 hl.1

theorem strict_fine {k : H.Rank} {s t : S} {x a : X s} {y b : X t}
    (he : A.colour s t x y = A.colour s t a b) :
    H.Strict k x y ↔ H.Strict k a b := by
  cases k with
  | inl k => exact strictAt_fine H.rootAtlas (full_edge_transitive hom) he
  | inr k => exact strictAt_fine (H.properAtlas k.1) (full_edge_transitive hom) he

/-- Equality on every shared actual proper coordinate is invariant under
    replacing a strict pair by another strict pair of the same rank. -/
theorem strict_coordinates {k : H.Rank} {s t : S} {x a : X s} {y b : X t}
    (h : H.Strict k x y) (h' : H.Strict k a b)
    (d : CutIndex A) (f : SafeParentChart.ParentMap d.invariant s)
    (g : SafeParentChart.ParentMap d.invariant t) : f x = g y ↔ f a = g b := by
  cases k with
  | inl k =>
    obtain ⟨q,hq⟩ := h
    obtain ⟨r,hr⟩ := h'
    exact ⟨fun he => (root_status hom normal nonhard (H.rootRanks k) q s t x y
      hq.1 hq.2.1 hq.2.2.1 d f g he).elim,
      fun he => (root_status hom normal nonhard (H.rootRanks k) r s t a b
        hr.1 hr.2.1 hr.2.2.1 d f g he).elim⟩
  | inr k =>
    obtain ⟨p,k⟩ := k
    obtain ⟨q,hq⟩ := h
    obtain ⟨r,hr⟩ := h'
    exact canonical_status_invariant hom normal nonhard (H.rep p) (H.properRanks p k)
      q r s t x a y b hq.1 hq.2.1 hq.2.2.1 hr.1 hr.2.1 hr.2.2.1 d f g


/-- Participation at a rank is distinct from strictness at that rank. -/
def Together (k : H.Rank) {s t : S} (x : X s) (y : X t) : Prop :=
  match k with
  | .inl r => TogetherAt H.rootAtlas r x y
  | .inr ⟨p,r⟩ => TogetherAt (H.properAtlas p) r x y

/-- All signed readouts use the orientation transported from the fixed
    representative parent, not an arbitrary orientation at each parent. -/
def Oriented (k : H.Rank) {s t : S} (x : X s) (y : X t) : Prop :=
  match k with
  | .inl r => LtAt (coherentAtlas H.rootAtlas H.rootBase (root_trans A)) r x y
  | .inr ⟨p,r⟩ => LtAt (coherentAtlas (H.properAtlas p) (H.properBase p) (parentTrans (H.rep p) hom)) r x y

theorem oriented_strict {k : H.Rank} {s t : S} {x : X s} {y : X t}
    (h : H.Oriented k x y) : H.Strict k x y := by
  cases k with
  | inl k =>
    exact (coherent_strictAt H.rootAtlas H.rootBase (root_trans A) k x y).mp (ltAt_strict _ h)
  | inr k =>
    exact (coherent_strictAt (H.properAtlas k.1) (H.properBase k.1) (parentTrans (H.rep k.1) hom) k.2 x y).mp
      (ltAt_strict _ h)

theorem oriented_fine {k : H.Rank} {s t : S} {x a : X s} {y b : X t}
    (he : A.colour s t x y = A.colour s t a b) :
    H.Oriented k x y ↔ H.Oriented k a b := by
  cases k with
  | inl k => exact ltAt_fine _ (full_edge_transitive hom) (coherent_order H.rootAtlas H.rootBase (root_trans A)) he
  | inr k =>
    exact ltAt_fine _ (full_edge_transitive hom)
      (coherent_order (H.properAtlas k.1) (H.properBase k.1) (parentTrans (H.rep k.1) hom)) he

theorem together_fine {k : H.Rank} {s t : S} {x a : X s} {y b : X t}
    (he : A.colour s t x y = A.colour s t a b) : H.Together k x y ↔ H.Together k a b := by
  cases k with
  | inl k => exact togetherAt_fine H.rootAtlas (full_edge_transitive hom) he
  | inr k => exact togetherAt_fine (H.properAtlas k.1) (full_edge_transitive hom) he

/-- Replacing a strict pair at the same rank retains participation together
    in every other chart, even when the new parent identifiers differ. -/
theorem strict_together {k j : H.Rank} {s t : S} {x a : X s} {y b : X t}
    (h : H.Strict k x y) (h' : H.Strict k a b) :
    H.Together j x y ↔ H.Together j a b := by
  have step : ∀ (x a : X s) (y b : X t), H.Strict k x y → H.Strict k a b →
      H.Together j x y → H.Together j a b := by
    intro x a y b h h' hj
    cases j with
    | inl j =>
      obtain ⟨q,hx,hy⟩ := hj
      obtain ⟨r,_,ha⟩ := H.rootAtlas.domain_of_sort (full_edge_transitive hom) hx a
      obtain ⟨u,_,hb⟩ := H.rootAtlas.domain_of_sort (full_edge_transitive hom) hy b
      have he : u = r := Subsingleton.elim _ _
      subst u
      exact ⟨r,ha,hb⟩
    | inr j =>
      obtain ⟨p,j⟩ := j
      let d := H.rep p
      let B := H.properAtlas p
      obtain ⟨q,hx,hy⟩ := hj
      obtain ⟨r,hr,ha⟩ := B.domain_of_sort (full_edge_transitive hom) hx a
      obtain ⟨u,hu,hb⟩ := B.domain_of_sort (full_edge_transitive hom) hy b
      have hpx := B.parent j q s x hx
      have hpy := B.parent j q t y hy
      let f := (HierarchicalRankReadout.parent_map_exists d s x q hpx).some
      let g := (HierarchicalRankReadout.parent_map_exists d t y q hpy).some
      have hf := SafeParentChart.chart_value d.invariant (full_edge_transitive hom)
        (StandardNonhard.obstructionFree nonhard hom) d.floor f
      have hg := SafeParentChart.chart_value d.invariant (full_edge_transitive hom)
        (StandardNonhard.obstructionFree nonhard hom) d.floor g
      have ex : f x = q := Option.some.inj ((hf x).symm.trans hpx)
      have ey : g y = q := Option.some.inj ((hg y).symm.trans hpy)
      have ea : f a = r := Option.some.inj ((hf a).symm.trans hr)
      have eb : g b = u := Option.some.inj ((hg b).symm.trans hu)
      have ee := (H.strict_coordinates h h' d f g).mp (ex.trans ey.symm)
      have he : u = r := eb.symm.trans (ee.symm.trans ea)
      rw [he] at hb
      exact ⟨r,ha,hb⟩
  exact ⟨step x a y b h h',step a x b y h' h⟩

/-- Pair eligibility is expressed without naming any parent identifier. -/
def EligiblePair (l m : H.Rank → Nat) {s t : S} (x : X s) (y : X t) : Prop :=
  ∀ k, H.Together k x y → l k < m k → H.Oriented k x y

theorem eligiblePair_fine {l m : H.Rank → Nat} {s t : S} {x a : X s} {y b : X t}
    (he : A.colour s t x y = A.colour s t a b) :
    H.EligiblePair l m x y ↔ H.EligiblePair l m a b := by
  constructor
  · intro h k ht hl
    exact (H.oriented_fine he).mp (h k ((H.together_fine he).mpr ht) hl)
  · intro h k ht hl
    exact (H.oriented_fine he).mpr (h k ((H.together_fine he).mp ht) hl)

/-- An eligible hidden pair can be replaced by any strict pair of the
    same rank, independently of its fine colour, sign and actual parent. -/
theorem eligiblePair_recolour {k : H.Rank} {l m : H.Rank → Nat} {s t : S}
    {x a : X s} {y b : X t} (h : H.Hidden k l m x y) (h' : H.Strict k a b)
    (hv : H.EligiblePair l m x y) : H.EligiblePair l m a b := by
  intro j hj hlt
  have hs := H.oriented_strict (hv j ((H.strict_together h.1 h').mpr hj) hlt)
  have he := H.strict_unique hs h.1
  subst j
  exact (ne_of_lt hlt h.2).elim

/-- After such an edit, every rank has precisely the same hiddenness. -/
theorem hidden_recolour {k j : H.Rank} {l m : H.Rank → Nat} {s t : S}
    {x a : X s} {y b : X t} (h : H.Hidden k l m x y) (h' : H.Strict k a b) :
    H.Hidden j l m x y ↔ H.Hidden j l m a b := by
  constructor
  · intro hj
    have he := H.strict_unique hj.1 h.1
    subst j
    exact ⟨h',h.2⟩
  · intro hj
    have he := H.strict_unique hj.1 h'
    subst j
    exact h


section Diagrams
variable {W : S → Type v} {n : H.Rank → Nat}
variable (labels : ∀ k, Sigma W → Fin (n k))

def EligibleDiagram (w : Assignment W X) : Prop :=
  ∀ (i j : Sigma W), H.EligiblePair (fun k => (labels k i).val) (fun k => (labels k j).val)
    (w i.1 i.2) (w j.1 j.2)

/-- The uniform pairwise eligibility is precisely the levelwise eligibility
    of the root and every actual proper parent kind. -/
theorem eligibleDiagram_iff (w : Assignment W X) : H.EligibleDiagram labels w ↔
    AllEligible (coherentAtlas H.rootAtlas H.rootBase (root_trans A)) (fun k => labels (.inl k)) w ∧
    ∀ p, AllEligible (coherentAtlas (H.properAtlas p) (H.properBase p) (parentTrans (H.rep p) hom))
      (fun k => labels (.inr ⟨p,k⟩)) w := by
  constructor
  · intro h
    constructor
    · apply (allEligible_iff _ _ w).mpr
      intro i j
      apply (pairValid_iff _ _ _ _ _).mpr
      intro k ht hl
      exact h i j (.inl k) ((coherent_togetherAt H.rootAtlas H.rootBase (root_trans A) k _ _).mp ht) hl
    · intro p
      apply (allEligible_iff _ _ w).mpr
      intro i j
      apply (pairValid_iff _ _ _ _ _).mpr
      intro k ht hl
      exact h i j (.inr ⟨p,k⟩) ((coherent_togetherAt (H.properAtlas p) (H.properBase p)
        (parentTrans (H.rep p) hom) k _ _).mp ht) hl
  · rintro ⟨hr,hp⟩ i j k ht hl
    cases k with
    | inl k =>
      have h := (allEligible_iff _ _ w).mp hr i j
      exact (pairValid_iff _ _ _ _ _).mp h k
        ((coherent_togetherAt H.rootAtlas H.rootBase (root_trans A) k _ _).mpr ht) hl
    | inr k =>
      obtain ⟨p,k⟩ := k
      have h := (allEligible_iff _ _ w).mp (hp p) i j
      exact (pairValid_iff _ _ _ _ _).mp h k
        ((coherent_togetherAt (H.properAtlas p) (H.properBase p) (parentTrans (H.rep p) hom) k _ _).mpr ht) hl

/-- A local edit may change many edges at once. Its certificate is purely
    pairwise and does not freeze the old actual parent enumeration. -/
def RankEdit (w z : Assignment W X) : Prop :=
  ∀ (i j : Sigma W), A.colour i.1 j.1 (w i.1 i.2) (w j.1 j.2) =
      A.colour i.1 j.1 (z i.1 i.2) (z j.1 j.2) ∨
    ∃ k, H.Hidden k (fun k => (labels k i).val) (fun k => (labels k j).val)
        (w i.1 i.2) (w j.1 j.2) ∧ H.Strict k (z i.1 i.2) (z j.1 j.2)

theorem rankEdit_eligible {w z : Assignment W X} (he : H.RankEdit labels w z)
    (hw : H.EligibleDiagram labels w) : H.EligibleDiagram labels z := by
  intro i j
  rcases he i j with hf | ⟨k,hk,hz⟩
  · exact (H.eligiblePair_fine hf).mp (hw i j)
  · exact H.eligiblePair_recolour hk hz (hw i j)

theorem rankEdit_hidden {w z : Assignment W X} (he : H.RankEdit labels w z)
    (i j : Sigma W) (k : H.Rank) :
    H.Hidden k (fun k => (labels k i).val) (fun k => (labels k j).val) (w i.1 i.2) (w j.1 j.2) ↔
    H.Hidden k (fun k => (labels k i).val) (fun k => (labels k j).val) (z i.1 i.2) (z j.1 j.2) := by
  rcases he i j with hf | ⟨r,hr,hz⟩
  · exact and_congr_left' (H.strict_fine hf)
  · exact H.hidden_recolour hr hz

theorem rankEdit_trans {w z u : Assignment W X} (he : H.RankEdit labels w z)
    (hf : H.RankEdit labels z u) : H.RankEdit labels w u := by
  intro i j
  rcases he i j with e | ⟨k,hk,hs⟩
  · rcases hf i j with f | ⟨l,hl,ht⟩
    · exact Or.inl (e.trans f)
    · exact Or.inr ⟨l,⟨(H.strict_fine e).mpr hl.1,hl.2⟩,ht⟩
  · rcases hf i j with f | ⟨l,hl,ht⟩
    · exact Or.inr ⟨k,hk,(H.strict_fine f).mp hs⟩
    · have hkl := H.strict_unique hs hl.1
      subst l
      exact Or.inr ⟨k,hk,ht⟩

end Diagrams

end Hierarchy
end Native
end NspFormalization.HierarchicalProjectionReadout
