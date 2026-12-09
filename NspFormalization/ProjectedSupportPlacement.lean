import NspFormalization.ProjectedComparisonAmalgamation
import NspFormalization.ProjectedMixedAlgebraicity

set_option maxHeartbeats 2000000

namespace NspFormalization.ProjectedSupportPlacement
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge HierarchicalProjectionMatch
open ProjectedComparisonMasks SafeBandCorrespondence CutGeometry CoordinateForest OrbitAvoidance TopCuts
open HierarchicalCoordinateStatus SafeBandGeometry
open ProjectedOwnerReadout
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Grouped Lift groupAssign grouped_finite)
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)

/-- On any common proper chart, the two real sorts admit the parent maps,
    and the chart test on arbitrary pairs is equality under these maps. -/
theorem common_parent_maps {f : CutIndex.Kind A} {l : H.ProperType f} {s t : S}
    {x : X s} {y : X t} (h : H.Together (.inr ⟨f,l⟩) x y) :
    ∃ (F : SafeParentChart.ParentMap (H.rep f).invariant s)
      (G : SafeParentChart.ParentMap (H.rep f).invariant t),
      ∀ a b, H.Together (.inr ⟨f,l⟩) a b ↔ F a = G b := by
  obtain ⟨q,hx,hy⟩ := h
  let B := H.properAtlas f
  let d := H.rep f
  let F := (HierarchicalRankReadout.parent_map_exists d s x q (B.parent l q s x hx)).some
  let G := (HierarchicalRankReadout.parent_map_exists d t y q (B.parent l q t y hy)).some
  refine ⟨F,G,fun a b => ?_⟩
  have he := together_iff_parent B (full_edge_transitive hom) (k := l) ⟨q,hx,hy⟩ a b
  unfold SameParent at he
  rw [SafeParentChart.chart_value d.invariant (full_edge_transitive hom)
    (StandardNonhard.obstructionFree nonhard hom) d.floor F a,
    SafeParentChart.chart_value d.invariant (full_edge_transitive hom)
    (StandardNonhard.obstructionFree nonhard hom) d.floor G b] at he
  exact he.trans ⟨fun ⟨z,ha,hb⟩ => (Option.some.inj ha).trans (Option.some.inj hb).symm,
    fun eq => ⟨F a,rfl,congrArg some eq.symm⟩⟩

/-- All proper parent kinds admitting maps from one real sort are comparable,
    including ranks which are not relevant for a copied palette. -/
theorem common_kind_chain {d f : CutIndex.Kind A} {s : S} (x : X s)
    (F : SafeParentChart.ParentMap (H.rep d).invariant s)
    (G : SafeParentChart.ParentMap (H.rep f).invariant s) : d ≤ f ∨ f ≤ d := by
  let hh := full_edge_transitive hom
  let hno := StandardNonhard.obstructionFree nonhard hom
  have ha := BinarySections.pointAlign_of_homogeneous hom s
  have hc := CutChain.comparable hno (Hom.kernel F) (Hom.kernel G)
    (real_kernel_invariant _ F hh) (real_kernel_invariant _ G hh) ha
  have eq (a b : CutIndex.Kind A) : CutIndex.Ancestor (H.rep a) (H.rep b) ↔ a ≤ b := by
    change (H.rep a).kind ≤ (H.rep b).kind ↔ a ≤ b
    rw [H.repKind,H.repKind]
  rcases hc with h | h
  · exact Or.inl ((eq d f).mp ⟨Hom.factor F G (F.surjective ((H.rep d).transitive hh) x) h⟩)
  · exact Or.inr ((eq f d).mp ⟨Hom.factor G F (G.surjective ((H.rep f).transitive hh) x) h⟩)

/-- Equality in the finer of two common proper coordinates implies equality
    in the other, whether or not its selected chart is relevant. -/
theorem agrees_up_kind {d f : CutIndex.Kind A} (hdf : d ≤ f) {s t : S}
    (F : SafeParentChart.ParentMap (H.rep d).invariant s)
    (G : SafeParentChart.ParentMap (H.rep d).invariant t)
    (F' : SafeParentChart.ParentMap (H.rep f).invariant s)
    (G' : SafeParentChart.ParentMap (H.rep f).invariant t)
    {x : X s} {y : X t} (he : F x = G y) : F' x = G' y := by
  have hmap : CutIndex.Ancestor (H.rep d) (H.rep f) := by
    change (H.rep d).kind ≤ (H.rep f).kind
    rwa [H.repKind,H.repKind]
  exact agrees_up (full_edge_transitive hom) (StandardNonhard.obstructionFree nonhard hom)
    (H.rep d) (H.rep f) hmap.some F G F' G' he

variable {n : H.Rank → Nat} (P : Scheme S n) {c e : Copy P}

/-- A good strict witness at a proper relevant rank forces equal bands at
    every other chart in which its two endpoints occur together. -/
theorem bands_of_other_together {k j : H.Rank} {x : X c.1} {y : X e.1}
    (hg : PairGood H (copyLabels P c) (copyLabels P e) x y)
    (hr : PairGood H (copyLabels P e) (copyLabels P c) y x)
    (hs : H.Strict k x y) (ht : H.Together j x y) (hne : j ≠ k) :
    copyLabels P c j = copyLabels P e j := by
  rcases lt_trichotomy (copyLabels P c j) (copyLabels P e j) with hl | he | hl
  · exact (hne (H.strict_unique (H.oriented_strict (hg.1 j ht hl)) hs)).elim
  · exact he
  · have hs' := H.oriented_strict (hr.1 j ((together_swap H).mp ht) hl)
    exact (hne (H.strict_unique ((strict_swap H).mp hs') hs)).elim

/-- Above a relevant proper parent, both copies have the same bands at
    every common selected chart. That chart need not itself be relevant. -/
theorem coarser_bands {d : CutIndex.Kind A} {k : H.ProperType d}
    (hk : Relevant H P c e (.inr ⟨d,k⟩)) {f : CutIndex.Kind A} {l : H.ProperType f}
    (hdf : d < f) {a : X c.1} {b : X e.1} (ht : H.Together (.inr ⟨f,l⟩) a b) :
    copyLabels P c (.inr ⟨f,l⟩) = copyLabels P e (.inr ⟨f,l⟩) := by
  let F := (relevant_maps H P hk).1.some
  let G := (relevant_maps H P hk).2.some
  have hre := relevant_parent H P hk (i := c) (j := e) (Or.inl rfl) (Or.inr rfl)
  obtain ⟨F',G',hread⟩ := common_parent_maps H ht
  obtain ⟨x,y,hg,hr,hs,_⟩ := hk
  have he := (same_parent_iff H P (H.rep d) ⟨F⟩ ⟨G⟩ x y).mp
    ((hre x y).mp (strict_together_rank H hs))
  have he' : F x = G y := he
  have hco := (hread x y).mpr (agrees_up_kind H hdf.le F G F' G' he')
  apply bands_of_other_together H P hg hr hs hco
  intro h
  have eq : f = d := congrArg Sigma.fst (Sum.inr.inj h)
  exact (ne_of_lt hdf) eq.symm

/-- The same compatibility holds at a shared root chart. -/
theorem root_bands {d : CutIndex.Kind A} {k : H.ProperType d}
    (hk : Relevant H P c e (.inr ⟨d,k⟩)) {l : H.RootType}
    {a : X c.1} {b : X e.1} (ht : H.Together (.inl l) a b) :
    copyLabels P c (.inl l) = copyLabels P e (.inl l) := by
  obtain ⟨x,y,hg,hr,hs,_⟩ := hk
  obtain ⟨q,ha,hb⟩ := ht
  obtain ⟨r,_,hx⟩ := H.rootAtlas.domain_of_sort (full_edge_transitive hom) ha x
  obtain ⟨u,_,hy⟩ := H.rootAtlas.domain_of_sort (full_edge_transitive hom) hb y
  have eq : u = r := Subsingleton.elim _ _
  subst u
  exact bands_of_other_together H P hg hr hs ⟨r,hx,hy⟩ (by intro h; cases h)

/-- Any cross pair with distinct values of a relevant proper parent is
    eligible for the full band hierarchy in both orientations. -/
theorem separated_eligible {d : CutIndex.Kind A} {k : H.ProperType d}
    (hk : Relevant H P c e (.inr ⟨d,k⟩)) (x : X c.1) (y : X e.1)
    (hne : ¬ H.Together (.inr ⟨d,k⟩) x y) :
    H.EligiblePair (copyLabels P c) (copyLabels P e) x y ∧
      H.EligiblePair (copyLabels P e) (copyLabels P c) y x := by
  let F := (relevant_maps H P hk).1.some
  let G := (relevant_maps H P hk).2.some
  have hn : F x ≠ G y := by
    intro eq
    apply hne
    exact (relevant_parent H P hk (i := c) (j := e) (Or.inl rfl) (Or.inr rfl) x y).mpr
      ((same_parent_iff H P (H.rep d) ⟨F⟩ ⟨G⟩ x y).mpr eq)
  have bands (j : H.Rank) (hj : H.Together j x y) : copyLabels P c j = copyLabels P e j := by
    cases j with
    | inl l => exact root_bands H P hk hj
    | inr j =>
      obtain ⟨f,l⟩ := j
      obtain ⟨F',G',hread⟩ := common_parent_maps H hj
      rcases common_kind_chain H x F F' with hdf | hfd
      · by_cases he : d = f
        · subst f
          exact (hn (agrees_up_kind H (le_refl d) F' G' F G ((hread x y).mp hj))).elim
        · exact coarser_bands H P hk (lt_of_le_of_ne hdf he) hj
      · exact (hn (agrees_up_kind H hfd F' G' F G ((hread x y).mp hj))).elim
  refine ⟨fun j hj hl => ?_,fun j hj hl => ?_⟩
  · exact (ne_of_lt hl (bands j hj)).elim
  · exact (ne_of_lt hl (bands j ((together_swap H).mpr hj)).symm).elim

section Ties
open HierarchicalCommonChild

/-- Equality in one selected child, including actual parent participation. -/
def FineTie (k : H.Rank) {s t : S} (x : X s) (y : X t) : Prop :=
  H.Together k x y ∧ ¬ H.Strict k x y

theorem fineTie_symm {k : H.Rank} {s t : S} {x : X s} {y : X t} :
    FineTie H k x y ↔ FineTie H k y x :=
  and_congr (together_swap H) (not_congr (strict_swap H))

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
private theorem tie_trans_at {Y T : Type v} {C : Chart A Y} (B : Atlas C T)
    {k : T} {s t r : S} {x : X s} {y : X t} {z : X r}
    (h : TogetherAt B k x y ∧ ¬ StrictAt B k x y)
    (h' : TogetherAt B k y z ∧ ¬ StrictAt B k y z) :
    TogetherAt B k x z ∧ ¬ StrictAt B k x z := by
  obtain ⟨q,hx,hy,he⟩ := (tied_at B).mp h
  obtain ⟨p,hyp,hz,he'⟩ := (tied_at B).mp h'
  have eq := (B.same_chart hy hyp).2
  change q = p at eq
  subst p
  exact (tied_at B).mpr ⟨q,hx,hz,he.trans he'⟩

theorem fineTie_trans {k : H.Rank} {s t r : S} {x : X s} {y : X t} {z : X r}
    (h : FineTie H k x y) (h' : FineTie H k y z) : FineTie H k x z := by
  cases k with
  | inl l => exact tie_trans_at H.rootAtlas h h'
  | inr l => obtain ⟨d,l⟩ := l; exact tie_trans_at (H.properAtlas d) h h'

variable (p : Site H P c e)

/-- At each tied rank there is an actual common original child coordinate.
    Equality of its mixed readouts tests both parent and child equality. -/
theorem tied_child_maps {k : H.Rank} (hk : Tied H P p k) :
    ∃ d : CutIndex A, ∃ F : SafeParentChart.ParentMap d.invariant c.1,
      ∃ G : SafeParentChart.ParentMap d.invariant e.1,
        ∀ x y, FineTie H k x y ↔ F x = G y := by
  cases k with
  | inl l =>
    obtain ⟨q,hx,hy,ht⟩ := tied_root H P p hk
    obtain ⟨d,F,G,_,hread⟩ := common_child (H.rootRanks l) hom normal nonhard
      (root_trans A) q c.1 e.1 p.left p.right hx hy ht
    refine ⟨d,F,G,fun x y => ?_⟩
    have ht' := relevant_root_together H P hk.1 x y
    obtain ⟨r,hxr,hyr⟩ := ht'
    constructor
    · intro he
      exact (hread r x y hxr hyr).mp ((tied_at H.rootAtlas).mp he |>.elim (fun u hu => by
        have eq := (H.rootAtlas.same_chart hu.1 hxr).2
        change u = r at eq
        subst u
        exact hu.2.2))
    · intro he
      exact (tied_at H.rootAtlas).mpr ⟨r,hxr,hyr,(hread r x y hxr hyr).mpr he⟩
  | inr l =>
    obtain ⟨b,l⟩ := l
    obtain ⟨q,hx,hy,ht⟩ := tied_proper H P p hk
    let B := H.properAtlas b
    obtain ⟨d,F,G,m,_,hread⟩ := canonical_child_parent hom normal nonhard (H.rep b)
      (H.properRanks b l) q c.1 e.1 p.left p.right hx hy ht
    refine ⟨d,F,G,fun x y => ?_⟩
    constructor
    · intro he
      obtain ⟨r,hxr,hyr,ht⟩ := (tied_at B).mp he
      exact (hread r x y hxr hyr).2.2.mp ht
    · intro he
      let r := m (F x)
      have hxc : (SafeParentChart.chart (H.rep b).invariant).value c.1 x = some r :=
        SafeParentChart.chart_value (H.rep b).invariant (full_edge_transitive hom)
          (StandardNonhard.obstructionFree nonhard hom) (H.rep b).floor (m.comp F) x
      have hyc : (SafeParentChart.chart (H.rep b).invariant).value e.1 y = some r := by
        rw [SafeParentChart.chart_value (H.rep b).invariant (full_edge_transitive hom)
          (StandardNonhard.obstructionFree nonhard hom) (H.rep b).floor (m.comp G) y]
        exact congrArg some (congrArg m he.symm)
      have hxr := B.domain_at_parent (full_edge_transitive hom) hx hxc
      have hyr := B.domain_at_parent (full_edge_transitive hom) hy hyc
      exact (tied_at B).mpr ⟨r,hxr,hyr,(hread r x y hxr hyr).2.2.mpr he⟩

include p in
/-- The same mixed readout also reads the self-child relation on each role.
    It uses the actual surjectivity of the two common child maps. -/
theorem child_self_maps {k : H.Rank} {d : CutIndex A}
    (F : SafeParentChart.ParentMap d.invariant c.1)
    (G : SafeParentChart.ParentMap d.invariant e.1)
    (hread : ∀ x y, FineTie H k x y ↔ F x = G y) :
    (∀ x y, FineTie H k x y ↔ F x = F y) ∧
    (∀ x y, FineTie H k x y ↔ G x = G y) := by
  have surF := F.surjective (d.transitive (full_edge_transitive hom)) p.left
  have surG := G.surjective (d.transitive (full_edge_transitive hom)) p.right
  constructor
  · intro x y
    obtain ⟨z,hz⟩ := surG (F y)
    have hyz := (hread y z).mpr hz.symm
    constructor
    · intro h
      exact ((hread x z).mp (fineTie_trans H h hyz)).trans hz
    · intro h
      exact fineTie_trans H ((hread x z).mpr (h.trans hz.symm)) ((fineTie_symm H).mp hyz)
  · intro x y
    obtain ⟨z,hz⟩ := surF (G y)
    have hzy := (hread z y).mpr hz
    constructor
    · intro h
      exact ((hread z x).mp (fineTie_trans H hzy ((fineTie_symm H).mp h))).symm.trans hz
    · intro h
      exact fineTie_trans H ((fineTie_symm H).mp ((hread z x).mpr (hz.trans h.symm))) hzy

end Ties

section Projected
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)

/-- The given actual fine lift reads equality of projected owner values
    for any chosen original maps. -/
theorem copyOwner_lift_iff {d : CutIndex A} {i j : Copy P}
    (F : SafeParentChart.ParentMap d.invariant i.1)
    (G : SafeParentChart.ParentMap d.invariant j.1)
    (x : M.Point i) (y : M.Point j) {a : X i.1} {b : X j.1}
    (he : pairProject H (copyLabels P i) (copyLabels P j) a b = M.colour i j x y) :
    copyOwner H P M ha d i ⟨F⟩ x = copyOwner H P M ha d j ⟨G⟩ y ↔ F a = G b := by
  let u : Part H P M d := ⟨⟨i,x⟩,⟨F⟩⟩
  let z : Part H P M d := ⟨⟨j,y⟩,⟨G⟩⟩
  refine (owner_eq H P M ha d u z).trans ((read_iff H P M d (p := ⟨i,x⟩) (q := ⟨j,y⟩) he).trans ?_)
  unfold SameParent
  rw [SafeParentChart.chart_value d.invariant (full_edge_transitive hom)
    (StandardNonhard.obstructionFree nonhard hom) d.floor F a,
    SafeParentChart.chart_value d.invariant (full_edge_transitive hom)
    (StandardNonhard.obstructionFree nonhard hom) d.floor G b]
  exact ⟨fun ⟨r,h₁,h₂⟩ => (Option.some.inj h₁).trans (Option.some.inj h₂).symm,
    fun eq => ⟨F a,rfl,congrArg some eq.symm⟩⟩

/-- The actual projected child equality predicate does not depend on a fine lift. -/
def TieRead (k : H.Rank) {i j : Copy P} (x : M.Point i) (y : M.Point j) : Prop :=
  ∃ a : X i.1, ∃ b : X j.1,
    pairProject H (copyLabels P i) (copyLabels P j) a b = M.colour i j x y ∧ FineTie H k a b

theorem tieRead_iff {k : H.Rank} {i j : Copy P} {x : M.Point i} {y : M.Point j}
    {a : X i.1} {b : X j.1}
    (he : pairProject H (copyLabels P i) (copyLabels P j) a b = M.colour i j x y) :
    TieRead H P M k x y ↔ FineTie H k a b := by
  constructor
  · rintro ⟨u,z,h,hz⟩
    exact ⟨(pairProject_status H (h.trans he.symm) k).1.mp hz.1,
      fun hs => hz.2 ((pairProject_status H (h.trans he.symm) k).2.mpr hs)⟩
  · exact fun h => ⟨a,b,he,h⟩

/-- A common fine child map induces the exact child test on projected copies. -/
theorem projected_child_iff {k : H.Rank} {d : CutIndex A} {i j : Copy P}
    (F : SafeParentChart.ParentMap d.invariant i.1)
    (G : SafeParentChart.ParentMap d.invariant j.1)
    (hread : ∀ a b, FineTie H k a b ↔ F a = G b)
    (x : M.Point i) (y : M.Point j) :
    TieRead H P M k x y ↔ copyOwner H P M ha d i ⟨F⟩ x = copyOwner H P M ha d j ⟨G⟩ y := by
  obtain ⟨a,b,_,_,he⟩ := actual_pair H P M ha x y
  exact (tieRead_iff H P M he).trans ((hread a b).trans (copyOwner_lift_iff H P M ha F G x y he).symm)

/-- A child of a tied site cannot be an ancestor-source for a separated
    parent: it would make the two actual parent values equal. -/
theorem child_not_below_separated (p : Site H P c e) {k : H.Rank} (hk : Tied H P p k)
    {d : CutIndex A} (F : SafeParentChart.ParentMap d.invariant c.1)
    (G : SafeParentChart.ParentMap d.invariant e.1)
    (hread : ∀ a b, FineTie H k a b ↔ F a = G b)
    {b : CutIndex.Kind A} {l : H.ProperType b}
    (hl : Separated H P p (.inr ⟨b,l⟩)) : ¬ CutIndex.Ancestor d (H.rep b) := by
  intro h
  let F' := (relevant_maps H P hl.1).1.some
  let G' := (relevant_maps H P hl.1).2.some
  have he := (hread p.left p.right).mp ⟨hk.2,tied_not_strict H P p hk⟩
  have he' := agrees_up (full_edge_transitive hom) (StandardNonhard.obstructionFree nonhard hom)
    d (H.rep b) h.some F G F' G' he
  exact hl.2 ((relevant_parent H P hl.1 (i := c) (j := e) (Or.inl rfl) (Or.inr rfl) p.left p.right).mpr
    ((same_parent_iff H P (H.rep b) (relevant_maps H P hl.1).1 (relevant_maps H P hl.1).2 p.left p.right).mpr he'))


/-- The strict test on projected endpoints, independent of fine representatives. -/
def StrictRead (k : H.Rank) {i j : Copy P} (x : M.Point i) (y : M.Point j) : Prop :=
  ∃ a : X i.1, ∃ b : X j.1,
    pairProject H (copyLabels P i) (copyLabels P j) a b = M.colour i j x y ∧ H.Strict k a b

theorem strictRead_iff {k : H.Rank} {i j : Copy P} {x : M.Point i} {y : M.Point j}
    {a : X i.1} {b : X j.1}
    (he : pairProject H (copyLabels P i) (copyLabels P j) a b = M.colour i j x y) :
    StrictRead H P M k x y ↔ H.Strict k a b := by
  constructor
  · rintro ⟨u,z,h,hz⟩
    exact (pairProject_status H (h.trans he.symm) k).2.mp hz
  · exact fun h => ⟨a,b,he,h⟩

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
private theorem tie_strict_at {Y T : Type v} {C : Chart A Y} (B : Atlas C T)
    {k : T} {s t r : S} {x : X s} {y : X t} {z : X r}
    (h : TogetherAt B k x y ∧ ¬ StrictAt B k x y) (hs : StrictAt B k x z) :
    StrictAt B k y z := by
  obtain ⟨q,hx,hy,he⟩ := (tied_at B).mp h
  obtain ⟨p,hxp,hzp,hne,_⟩ := hs
  have eq := (B.same_chart hx hxp).2
  change q = p at eq
  subst p
  exact ⟨q,hy,hzp,fun e => hne (he.trans e),rfl⟩

theorem fineTie_strict {k : H.Rank} {s t r : S} {x : X s} {y : X t} {z : X r}
    (h : FineTie H k x y) (hs : H.Strict k x z) : H.Strict k y z := by
  cases k with
  | inl l => exact tie_strict_at H.rootAtlas h hs
  | inr l => obtain ⟨d,l⟩ := l; exact tie_strict_at (H.properAtlas d) h hs

include ha in
/-- Replacing an endpoint by a point in the same child preserves the
    strict status against every other endpoint, including other copies.
    All three points are lifted together. -/
theorem tieRead_strict {k : H.Rank} {i j l : Copy P}
    (x : M.Point i) (y : M.Point j) (z : M.Point l) (h : TieRead H P M k x y) :
    StrictRead H P M k x z ↔ StrictRead H P M k y z := by
  let L : List (Sigma M.Point) := [⟨i,x⟩,⟨j,y⟩,⟨l,z⟩]
  obtain ⟨f,_,_,hf⟩ := lift_frame H P M ha L
  let a : Frame H P M L i := ⟨x,by simp [L]⟩
  let b : Frame H P M L j := ⟨y,by simp [L]⟩
  let c : Frame H P M L l := ⟨z,by simp [L]⟩
  have ht := (tieRead_iff H P M (hf i j a b)).mp h
  rw [strictRead_iff H P M (hf i l a c),strictRead_iff H P M (hf j l b c)]
  exact ⟨fineTie_strict H ht,fineTie_strict H ((fineTie_symm H).mp ht)⟩

/-- Holding the actual projected child coordinate fixes all strict tests
    of that endpoint, not merely those of the site in which it was read. -/
theorem fixed_child_strict {k : H.Rank} {d : CutIndex A} {i j : Copy P}
    (F : SafeParentChart.ParentMap d.invariant i.1)
    (hread : ∀ a b, FineTie H k a b ↔ F a = F b)
    (g : Relabelling M.palette) (x : M.Point i) (y : M.Point j)
    (h : (ownerAction H P M ha d).act g (copyOwner H P M ha d i ⟨F⟩ x) =
      copyOwner H P M ha d i ⟨F⟩ x) :
    StrictRead H P M k (g.forward i x) y ↔ StrictRead H P M k x y := by
  have he : copyOwner H P M ha d i ⟨F⟩ (g.forward i x) = copyOwner H P M ha d i ⟨F⟩ x :=
    ((copyOwner H P M ha d i ⟨F⟩).equivariant g x).trans h
  exact tieRead_strict H P M ha _ _ _ ((projected_child_iff H P M ha F F hread _ _).mpr he)

end Projected

section ProtectedChildren
open ProjectedMixedAlgebraicity
variable (p : Site H P c e)

/-- Common child data on both roles, with all self and mixed tests. -/
structure ChildData (k : H.Rank) where
  cut : CutIndex A
  left : SafeParentChart.ParentMap cut.invariant c.1
  right : SafeParentChart.ParentMap cut.invariant e.1
  mixed : ∀ a b, FineTie H k a b ↔ left a = right b
  leftSelf : ∀ a b, FineTie H k a b ↔ left a = left b
  rightSelf : ∀ a b, FineTie H k a b ↔ right a = right b

theorem childData_exists {k : H.Rank} (hk : Tied H P p k) : Nonempty (ChildData H P (c := c) (e := e) k) := by
  obtain ⟨d,F,G,hr⟩ := tied_child_maps H P p hk
  obtain ⟨hl,hh⟩ := child_self_maps H P p F G hr
  exact ⟨⟨d,F,G,hr,hl,hh⟩⟩

noncomputable def tiedChild (k : H.Rank) (hk : Tied H P p k) : ChildData H P (c := c) (e := e) k :=
  (childData_exists H P p hk).some

variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)
variable (hroot : Finite H.RootType) (hproper : ∀ b, Finite (H.ProperType b))
variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)

/-- All actual common child values of the moving pair form a finite mixed frame. -/
noncomputable def childEntries (x : M.Point c) (y : M.Point e) (k : {k : H.Rank // Tied H P p k}) :
    List (Entry H P M ha) :=
  let C := tiedChild H P p k.val k.property
  [.inr ⟨C.cut,copyOwner H P M ha C.cut c ⟨C.left⟩ x⟩,
   .inr ⟨C.cut,copyOwner H P M ha C.cut e ⟨C.right⟩ y⟩]

noncomputable def childFrame (x : M.Point c) (y : M.Point e) : List (Entry H P M ha) := by
  classical
  let : Finite H.Rank := rank_finite H hroot hproper
  let : Fintype {k : H.Rank // Tied H P p k} := Fintype.ofFinite _
  exact Finset.univ.toList.flatMap (childEntries H P p M ha x y)

theorem childFrame_mem (x : M.Point c) (y : M.Point e) (k : {k : H.Rank // Tied H P p k})
    (a : Entry H P M ha) (h : a ∈ childEntries H P p M ha x y k) :
    a ∈ childFrame H P p M ha hroot hproper x y := by
  classical
  unfold childFrame
  exact List.mem_flatMap.mpr ⟨k,by simp,h⟩

include homM in
/-- No common child of a tied site can determine a separated parent,
    even in the actual projected mixed owner action. -/
theorem child_nondetermining {k : H.Rank} (hk : Tied H P p k)
    {d : CutIndex.Kind A} {l : H.ProperType d} (hl : Separated H P p (.inr ⟨d,l⟩))
    (C : ChildData H P (c := c) (e := e) k) (u : Owner H P M ha C.cut)
    (z : Owner H P M ha (H.rep d)) :
    ¬ Determines H P M ha (.inr ⟨C.cut,u⟩) (.inr ⟨H.rep d,z⟩) := by
  intro h
  obtain ⟨m,_⟩ := determines_ancestor H P M ha homM h
  exact child_not_below_separated H P p hk C.left C.right C.mixed hl ⟨m⟩

include homM in
theorem childFrame_nondetermining (x : M.Point c) (y : M.Point e)
    {d : CutIndex.Kind A} {l : H.ProperType d} (hl : Separated H P p (.inr ⟨d,l⟩))
    (z : Owner H P M ha (H.rep d)) (a : Entry H P M ha)
    (ha' : a ∈ childFrame H P p M ha hroot hproper x y) :
    ¬ Determines H P M ha a (.inr ⟨H.rep d,z⟩) := by
  classical
  unfold childFrame at ha'
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp ha'
  unfold childEntries at hk
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
  rcases hk with rfl | rfl
  · exact child_nondetermining H P p M ha homM k.property hl (tiedChild H P p k.val k.property) _ z
  · exact child_nondetermining H P p M ha homM k.property hl (tiedChild H P p k.val k.property) _ z

include hroot hproper homM in
/-- Actual finite coset avoidance over a mixed frame, using unary
    algebraicity rather than a new placement assumption. -/
theorem avoid_free_owners (d : CutIndex A) (L : List (Entry H P M ha))
    (bad : List (Owner H P M ha d × Owner H P M ha d))
    (hfree : ∀ pair ∈ bad, ∀ a ∈ L, ¬ Determines H P M ha a (.inr ⟨d,pair.1⟩)) :
    ∃ g : Relabelling M.palette, (fixMixed H P M ha L).mem g ∧
      ∀ pair ∈ bad, (ownerAction H P M ha d).act g pair.1 ≠ pair.2 := by
  apply (ownerAction H P M ha d).avoid (fixMixed H P M ha L) bad
  intro pair hp
  apply not_finite_iff_infinite.mp
  intro h
  obtain ⟨a,ha',hd⟩ := (mixed_frame_iff H P M ha hroot hproper homM d
    (ProjectedComparisonAmalgamation.cut_infinite (hom := hom) (nonhard := nonhard) d) L pair.1).mp h
  exact hfree pair hp a ha' hd

/-- If a proper owner entry is fixed, its actual owner value is fixed. -/
theorem fixed_owner_entry (L : List (Entry H P M ha)) (g : Relabelling M.palette)
    (hg : (fixMixed H P M ha L).mem g) (d : CutIndex A) (z : Owner H P M ha d)
    (hz : (.inr ⟨d,z⟩ : Entry H P M ha) ∈ L) :
    (ownerAction H P M ha d).act g z = z := by
  have h := hg (.inr ⟨d,z⟩) hz
  change (Sum.inr ⟨d,(ownerAction H P M ha d).act g z⟩ : Entry H P M ha) = .inr ⟨d,z⟩ at h
  have eq := Sum.inr.inj h
  injection eq

include hroot hproper homM in
/-- Move a pair in the actual projected structure, fixing all specified mixed
    frame entries and all its common tied children, while avoiding every
    prescribed equality of free separated-parent values. Strict tests of
    each moving endpoint against arbitrary fixed endpoints are unchanged
    at every tied rank. -/
theorem avoid_separated_preserving_ties (x : M.Point c) (y : M.Point e)
    {d : CutIndex.Kind A} {l : H.ProperType d} (hl : Separated H P p (.inr ⟨d,l⟩))
    (L : List (Entry H P M ha))
    (bad : List (Owner H P M ha (H.rep d) × Owner H P M ha (H.rep d)))
    (hfree : ∀ pair ∈ bad, ∀ a ∈ L, ¬ Determines H P M ha a (.inr ⟨H.rep d,pair.1⟩)) :
    ∃ g : Relabelling M.palette, (fixMixed H P M ha L).mem g ∧
      (∀ pair ∈ bad, (ownerAction H P M ha (H.rep d)).act g pair.1 ≠ pair.2) ∧
      ∀ (k : H.Rank), Tied H P p k → ∀ (j : Copy P) (z : M.Point j),
        (StrictRead H P M k (g.forward c x) z ↔ StrictRead H P M k x z) ∧
        (StrictRead H P M k (g.forward e y) z ↔ StrictRead H P M k y z) := by
  let C := childFrame H P p M ha hroot hproper x y
  obtain ⟨g,hg,havoid⟩ := avoid_free_owners H P M ha hroot hproper homM (H.rep d) (L ++ C) bad (by
    intro pair hp a ha'
    rcases List.mem_append.mp ha' with he | he
    · exact hfree pair hp a he
    · exact childFrame_nondetermining H P p M ha hroot hproper homM x y hl pair.1 a he)
  refine ⟨g,fun a h => hg a (List.mem_append_left C h),havoid,?_⟩
  intro k hk j z
  let D := tiedChild H P p k hk
  have hleft := fixed_owner_entry H P M ha (L ++ C) g hg D.cut
    (copyOwner H P M ha D.cut c ⟨D.left⟩ x) (List.mem_append_right L
      (childFrame_mem H P p M ha hroot hproper x y ⟨k,hk⟩ _ (by simp [childEntries,D])))
  have hright := fixed_owner_entry H P M ha (L ++ C) g hg D.cut
    (copyOwner H P M ha D.cut e ⟨D.right⟩ y) (List.mem_append_right L
      (childFrame_mem H P p M ha hroot hproper x y ⟨k,hk⟩ _ (by simp [childEntries,D])))
  exact ⟨fixed_child_strict H P M ha D.left D.leftSelf g x z hleft,
    fixed_child_strict H P M ha D.right D.rightSelf g y z hright⟩

end ProtectedChildren

section Repair
open ProjectedMixedAlgebraicity
variable (p : Site H P c e)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)
variable (hroot : Finite H.RootType) (hproper : ∀ b, Finite (H.ProperType b))
variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)

/-- Pinned parent values are fixed by the actual mixed frame stabilizer. -/
theorem pinned_owner_fixed (d : CutIndex A) (L : List (Entry H P M ha))
    (g : Relabelling M.palette) (hg : (fixMixed H P M ha L).mem g)
    (u : Owner H P M ha d) (hp : ∃ a ∈ L, Determines H P M ha a (.inr ⟨d,u⟩)) :
    (ownerAction H P M ha d).act g u = u := by
  obtain ⟨a,ha',hd⟩ := hp
  have h := determines_fixed H P M ha hd g (hg a ha')
  change (Sum.inr ⟨d,(ownerAction H P M ha d).act g u⟩ : Entry H P M ha) = .inr ⟨d,u⟩ at h
  have eq := Sum.inr.inj h
  injection eq

include hroot hproper homM in
/-- A request may involve a pinned source, provided it already satisfies
    the requested disequality. All other requests can be met together. -/
theorem avoid_separated_pinned (x : M.Point c) (y : M.Point e)
    {d : CutIndex.Kind A} {l : H.ProperType d} (hl : Separated H P p (.inr ⟨d,l⟩))
    (L : List (Entry H P M ha))
    (requests : List (Owner H P M ha (H.rep d) × Owner H P M ha (H.rep d)))
    (hpin : ∀ pair ∈ requests, (∃ a ∈ L, Determines H P M ha a (.inr ⟨H.rep d,pair.1⟩)) → pair.1 ≠ pair.2) :
    ∃ g : Relabelling M.palette, (fixMixed H P M ha L).mem g ∧
      (∀ pair ∈ requests, (ownerAction H P M ha (H.rep d)).act g pair.1 ≠ pair.2) ∧
      ∀ (k : H.Rank), Tied H P p k → ∀ (j : Copy P) (z : M.Point j),
        (StrictRead H P M k (g.forward c x) z ↔ StrictRead H P M k x z) ∧
        (StrictRead H P M k (g.forward e y) z ↔ StrictRead H P M k y z) := by
  classical
  let free (pair : Owner H P M ha (H.rep d) × Owner H P M ha (H.rep d)) :=
    ∀ a ∈ L, ¬ Determines H P M ha a (.inr ⟨H.rep d,pair.1⟩)
  let bad := requests.filter (fun pair => decide (free pair))
  obtain ⟨g,hg,havoid,hs⟩ := avoid_separated_preserving_ties H P p M ha hroot hproper homM x y hl L bad (by
    intro pair h
    exact of_decide_eq_true (List.mem_filter.mp h).2)
  refine ⟨g,hg,?_,hs⟩
  intro pair h
  by_cases hf : free pair
  · exact havoid pair (List.mem_filter.mpr ⟨h,decide_eq_true hf⟩)
  · have hp : ∃ a ∈ L, Determines H P M ha a (.inr ⟨H.rep d,pair.1⟩) := by
      by_contra hn
      exact hf (fun a ha' hd => hn ⟨a,ha',hd⟩)
    rw [pinned_owner_fixed H P M ha (H.rep d) L g hg pair.1 hp]
    exact hpin pair h hp

include ha in
theorem strictRead_swap {k : H.Rank} {i j : Copy P} (x : M.Point i) (y : M.Point j) :
    StrictRead H P M k x y ↔ StrictRead H P M k y x := by
  obtain ⟨a,b,_,_,he⟩ := actual_pair H P M ha x y
  have he' : pairProject H (copyLabels P j) (copyLabels P i) b a = M.colour j i y x :=
    (pairProject_converse H _ _ a b).trans ((congrArg (SafeBandProjectedAge.converseLabel i.1 j.1) he).trans
      (M.converse i j x y).symm)
  exact (strictRead_iff H P M he).trans ((strict_swap H).trans (strictRead_iff H P M he').symm)

include ha in
/-- Same-copy comparisons need only the tied tests. -/
theorem projected_same_mask (i : Copy P) (x y : M.Point i) :
    Mask H P p i i (M.colour i i x y) ↔ ∀ k, Tied H P p k → ¬ StrictRead H P M k x y := by
  obtain ⟨a,b,_,_,he⟩ := actual_pair H P M ha x y
  rw [mask_iff H P p he]
  constructor
  · exact fun h k hk hs => h.1 k hk ((strictRead_iff H P M he).mp hs)
  · exact fun h => ⟨fun k hk hs => h k hk ((strictRead_iff H P M he).mpr hs),fun hn => (hn rfl).elim⟩

/-- Mixed comparisons need exactly the tied tests and separation at the
    greatest separated proper parent, expressed on the actual owner carriers. -/
theorem projected_mixed_mask (hne : c ≠ e) {d : CutIndex.Kind A} {l : H.ProperType d}
    (hl : Separated H P p (.inr ⟨d,l⟩))
    (hmax : ∀ f (r : H.ProperType f), Separated H P p (.inr ⟨f,r⟩) → f ≤ d)
    (x : M.Point c) (y : M.Point e) :
    Mask H P p c e (M.colour c e x y) ↔
      (∀ k, Tied H P p k → ¬ StrictRead H P M k x y) ∧
        copyOwner H P M ha (H.rep d) c (relevant_maps H P hl.1).1 x ≠
        copyOwner H P M ha (H.rep d) e (relevant_maps H P hl.1).2 y := by
  obtain ⟨a,b,_,_,he⟩ := actual_pair H P M ha x y
  rw [mask_iff H P p he,fineAllowed_greatest H P p hne hl hmax a b]
  refine and_congr ?_ ?_
  · exact forall_congr' (fun k => imp_congr_right (fun _ => not_congr (strictRead_iff H P M he).symm))
  · exact not_congr ((same_parent_iff H P (H.rep d) (relevant_maps H P hl.1).1 (relevant_maps H P hl.1).2 a b).trans
      (copyOwner_lift_iff H P M ha (relevant_maps H P hl.1).1.some (relevant_maps H P hl.1).2.some x y he).symm)

/-- The two cross-role parent disequalities needed to put the pair of
    sites in the actual comparison age. -/
noncomputable def crossRequests {d : CutIndex.Kind A} {l : H.ProperType d}
    (hl : Separated H P p (.inr ⟨d,l⟩))
    (x₀ : M.Point c) (x₁ : M.Point e) (y₀ : M.Point c) (y₁ : M.Point e) :
    List (Owner H P M ha (H.rep d) × Owner H P M ha (H.rep d)) :=
  let F := copyOwner H P M ha (H.rep d) c (relevant_maps H P hl.1).1
  let G := copyOwner H P M ha (H.rep d) e (relevant_maps H P hl.1).2
  [(F y₀,G x₁),(G y₁,F x₀)]

include hroot hproper homM in
/-- Repair the separation constraints in the actual projected structure.
    No thinning conflict is introduced. The only pinning premise says
    that a source parent already determined by the retained mixed frame
    does not coincide with the fixed endpoint in the opposite role. -/
theorem repair_comparison_pair (hne : c ≠ e) {d : CutIndex.Kind A} {l : H.ProperType d}
    (hl : Separated H P p (.inr ⟨d,l⟩))
    (hmax : ∀ f (r : H.ProperType f), Separated H P p (.inr ⟨f,r⟩) → f ≤ d)
    (x₀ : M.Point c) (x₁ : M.Point e) (y₀ : M.Point c) (y₁ : M.Point e)
    (L : List (Entry H P M ha))
    (hsafe : ∀ k, Tied H P p k →
      ¬ StrictRead H P M k y₀ x₀ ∧ ¬ StrictRead H P M k y₀ x₁ ∧
      ¬ StrictRead H P M k y₁ x₀ ∧ ¬ StrictRead H P M k y₁ x₁)
    (hpin : ∀ pair ∈ crossRequests H P p M ha hl x₀ x₁ y₀ y₁,
      (∃ a ∈ L, Determines H P M ha a (.inr ⟨H.rep d,pair.1⟩)) → pair.1 ≠ pair.2) :
    ∃ g : Relabelling M.palette, (fixMixed H P M ha L).mem g ∧
      Mask H P p c c (M.colour c c (g.forward c y₀) x₀) ∧
      Mask H P p c e (M.colour c e (g.forward c y₀) x₁) ∧
      Mask H P p c e (M.colour c e x₀ (g.forward e y₁)) ∧
      Mask H P p e e (M.colour e e (g.forward e y₁) x₁) := by
  obtain ⟨g,hg,hav,hs⟩ := avoid_separated_pinned H P p M ha hroot hproper homM y₀ y₁ hl L
    (crossRequests H P p M ha hl x₀ x₁ y₀ y₁) hpin
  let F := copyOwner H P M ha (H.rep d) c (relevant_maps H P hl.1).1
  let G := copyOwner H P M ha (H.rep d) e (relevant_maps H P hl.1).2
  have h₀ := hav (F y₀,G x₁) (by simp [crossRequests,F,G])
  have h₁ := hav (G y₁,F x₀) (by simp [crossRequests,F,G])
  have e₀ : F (g.forward c y₀) ≠ G x₁ := fun he => h₀ ((F.equivariant g y₀).symm.trans he)
  have e₁ : F x₀ ≠ G (g.forward e y₁) := fun he => h₁ ((G.equivariant g y₁).symm.trans he.symm)
  refine ⟨g,hg,?_,?_,?_,?_⟩
  · apply (projected_same_mask H P p M ha c _ _).mpr
    exact fun k hk hs' => (hsafe k hk).1 ((hs k hk c x₀).1.mp hs')
  · apply (projected_mixed_mask H P p M ha hne hl hmax _ _).mpr
    exact ⟨fun k hk hs' => (hsafe k hk).2.1 ((hs k hk e x₁).1.mp hs'),e₀⟩
  · apply (projected_mixed_mask H P p M ha hne hl hmax _ _).mpr
    refine ⟨fun k hk hs' => ?_,e₁⟩
    exact (hsafe k hk).2.2.1 ((hs k hk c x₀).2.mp ((strictRead_swap H P M ha _ _).mp hs'))
  · apply (projected_same_mask H P p M ha e _ _).mpr
    exact fun k hk hs' => (hsafe k hk).2.2.2 ((hs k hk e x₁).2.mp hs')

end Repair

end NspFormalization.ProjectedSupportPlacement
