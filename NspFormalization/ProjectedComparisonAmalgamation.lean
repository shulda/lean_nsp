import NspFormalization.ProjectedComparisonNormality
import NspFormalization.HierarchicalAgeLimit

set_option maxHeartbeats 2000000

namespace NspFormalization.ProjectedComparisonAmalgamation
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge HierarchicalProjectionMatch
open ProjectedComparisonMasks SafeBandCorrespondence CutGeometry CoordinateForest OrbitAvoidance TopCuts
open HierarchicalProjectedAmalgamation HierarchicalCoherentAvoidance HierarchicalLevelPlacement
open HierarchicalBottomAlgebraicity HierarchicalNormalization
open HierarchicalBracketAvoidance
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Grouped Lift groupAssign grouped_finite)
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n) {c e : Copy P} (p : Site H P c e)
attribute [local instance] Atlas.order

omit [∀ s, Countable (X s)] in
include hom nonhard in
/-- A proper owner above the packet floor cannot live on a finite real sort. -/
theorem cut_infinite (d : CutIndex A) : Infinite d.Point := by
  have hi : Infinite (X d.sort) := by
    apply not_finite_iff_infinite.mp
    intro hf
    let _ := hf
    obtain ⟨x,y,hxy⟩ := d.proper
    have hne : x ≠ y := fun he => hxy (he ▸ d.cut.iseqv.refl x)
    let E : Setoid (X d.sort) := ⟨fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩⟩
    have he : ColourInvariant (A.colour d.sort d.sort) E := fun _ _ _ _ _ => Iff.rfl
    have hc (z : X d.sort) : z = x ∨ z = y := by
      rcases StandardNonhard.finite_no_three nonhard hom d.sort x y z with h | h | h
      · exact (hne h).elim
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    have ht : PacketSwaps.TwoPointClasses E := by
      intro z
      rcases hc z with rfl | rfl
      · exact ⟨y,trivial,Ne.symm hne,fun u _ => hc u⟩
      · exact ⟨x,trivial,hne,fun u _ => (hc u).symm⟩
    exact hxy (d.floor E he ht x y trivial)
  let _ := hi
  exact proper_quotient_infinite (StandardNonhard.obstructionFree nonhard hom)
    (BinarySections.pointAlign_of_homogeneous hom d.sort) d.cut d.invariant d.proper

section Domain
variable {Y T : Type v} {C : Chart A Y} (B : Atlas C T)
variable {r : T} {q : Y}

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
/-- Absence of strictness, in a specified common chart, forces identical child readings. -/
theorem equal_child {s t : S} {x : X s} {y : X t}
    (hx : (B.chart r q).Domain s x) (hy : (B.chart r q).Domain t y)
    (hn : ¬ StrictAt B r x y) : (B.chart r q).value s x = (B.chart r q).value t y := by
  by_contra he
  exact hn ⟨q,hx,hy,he,rfl⟩
end Domain

/-- Each relevant proper chart contains all points on the two sorts at the given parent. -/
theorem proper_domain {d : CutIndex.Kind A} {r : H.ProperType d}
    (hr : Relevant H P c e (.inr ⟨d,r⟩)) {i : Copy P} (hi : i = c ∨ i = e)
    (x : X i.1) {q : (H.rep d).Point}
    (hx : (SafeParentChart.chart (H.rep d).invariant).value i.1 x = some q) :
    ((H.properAtlas d).chart r q).Domain i.1 x := by
  obtain ⟨a,b,_,_,⟨u,ha,hb,_,_⟩,_⟩ := hr
  rcases hi with rfl | rfl
  · exact (H.properAtlas d).domain_at_parent (full_edge_transitive hom) ha hx
  · exact (H.properAtlas d).domain_at_parent (full_edge_transitive hom) hb hx

/-- At a relevant root chart, both sorts participate everywhere. -/
theorem root_domain {r : H.RootType}
    (hr : Relevant H P c e (.inl r)) {i : Copy P} (hi : i = c ∨ i = e)
    (x : X i.1) (q : ULift.{v} Unit) : (H.rootAtlas.chart r q).Domain i.1 x := by
  obtain ⟨a,b,_,_,⟨u,ha,hb,_,_⟩,_⟩ := hr
  rcases hi with rfl | rfl
  · obtain ⟨u',_,h⟩ := H.rootAtlas.domain_of_sort (full_edge_transitive hom) ha x
    exact (Subsingleton.elim u' q) ▸ h
  · obtain ⟨u',_,h⟩ := H.rootAtlas.domain_of_sort (full_edge_transitive hom) hb x
    exact (Subsingleton.elim u' q) ▸ h

/-- A rank edit preserves every comparison test, including those at ranks
    different from the one whose fine representative was changed. -/
theorem edit_allowed {W : S → Type v} {lab : ∀ k : H.Rank, Sigma W → Fin (n k)}
    {w z : Assignment W X} (he : H.RankEdit lab w z) (u v' : Sigma W)
    (i j : Copy P) (hi : i.1 = u.1) (hj : j.1 = v'.1) :
    FineAllowed H P p (i := i) (j := j) (hi ▸ w u.1 u.2) (hj ▸ w v'.1 v'.2) ↔
    FineAllowed H P p (i := i) (j := j) (hi ▸ z u.1 u.2) (hj ▸ z v'.1 v'.2) := by
  -- cast-free version is used below
  rcases i with ⟨s,a⟩; rcases j with ⟨t,b⟩
  dsimp at hi hj
  subst s; subst t
  rcases he u v' with hf | ⟨r,hr,hz⟩
  · exact and_congr (forall_congr' (fun k => imp_congr_right (fun _ => not_congr (H.strict_fine hf))))
      (imp_congr_right (fun _ => forall_congr' (fun k => imp_congr_right (fun _ => not_congr (H.together_fine hf)))))
  · have hs (k : H.Rank) : H.Strict k (w u.1 u.2) (w v'.1 v'.2) ↔ H.Strict k (z u.1 u.2) (z v'.1 v'.2) := by
      constructor
      · intro h; rw [H.strict_unique h hr.1]; exact hz
      · intro h; rw [H.strict_unique h hz]; exact hr.1
    exact and_congr (forall_congr' (fun k => imp_congr_right (fun _ => not_congr (hs k))))
      (imp_congr_right (fun _ => forall_congr' (fun k => imp_congr_right (fun _ => not_congr (H.strict_together hr.1 hz)))))


section Placement
variable {K : Type v} {V : K → Copy P → Type v} {U : Copy P → Type v}
variable (idx : ∀ d i, U i → V d i)
variable (base : Lift (X := X) P U)
variable (w : ∀ d, Lift (X := X) P (V d))

/-- The actual fine displays satisfy the comparison masks and use only the two chosen copies. -/
def Allowed {J : Copy P → Type v} (f : Lift (X := X) P J) : Prop :=
  ∀ i j x y, (i = c ∨ i = e) ∧ (j = c ∨ j = e) ∧
    FineAllowed H P p (i := i) (j := j) (f i x) (f j y)

abbrev groupIdx (d : K) (s : S) (x : Grouped P U s) : Grouped P (V d) s :=
  ⟨x.1,idx d ⟨s,x.1⟩ x.2⟩

variable (hbase : ∀ d i x, w d i (idx d i x) = base i x)
variable (hside : ∀ d, Allowed H P p (w d))
variable (hsep : ∀ d : CutIndex A, HierarchicalAncestorSchedule.Separated (groupAssign P base) d
  (fun k => groupAssign P (w k)))
variable (hU : FiniteFamily U)

include hsep hU in
/-- Proper parent collisions between distinct sides are read by a point of the shared base. -/
theorem common_parent {d : CutIndex A} {k l : K} (hne : k ≠ l) {i j : Copy P}
    (x : V k i) (y : V l j) (q : d.Point)
    (hx : (SafeParentChart.chart d.invariant).value i.1 (w k i x) = some q)
    (hy : (SafeParentChart.chart d.invariant).value j.1 (w l j y) = some q) :
    ∃ (a : Copy P) (b : U a), (SafeParentChart.chart d.invariant).value a.1 (base a b) = some q := by
  have hn := hsep d k l hne ⟨i.1,⟨i.2,x⟩⟩ ⟨j.1,⟨j.2,y⟩⟩ q hx hy
  have hf : Finite (d.action.Orbit (FramePoint.stabilizer (baseFrame (A := A) (groupAssign P base))) q) := by
    classical
    by_contra hf
    exact hn (not_finite_iff_infinite.mp hf)
  obtain ⟨⟨s,⟨b,z⟩⟩,hz⟩ := (base_value_iff hom normal nonhard (groupAssign P base)
    (grouped_finite P hU) d (cut_infinite (hom := hom) (nonhard := nonhard) d) q).mp hf
  exact ⟨⟨s,b⟩,z,hz⟩

include hbase hsep hU hside in
/-- The same-child restriction survives collisions through a shared base child. -/
theorem proper_no_strict {k l : K} (hne : k ≠ l) {i j : Copy P}
    (x : V k i) (y : V l j) {d : CutIndex.Kind A} {r : H.ProperType d}
    (ht : Tied H P p (.inr ⟨d,r⟩)) : ¬ H.Strict (.inr ⟨d,r⟩) (w k i x) (w l j y) := by
  rintro ⟨q,hx,hy,hn,_⟩
  let B := H.properAtlas d
  obtain ⟨a,b,hb⟩ := common_parent (H := H) P base w hsep hU hne x y q
    (B.parent r q i.1 _ hx) (B.parent r q j.1 _ hy)
  have hs := hside k i a x (idx k a b)
  have hz := proper_domain H P ht.1 hs.2.1 (base a b) hb
  have hl := hs.2.2.1 (.inr ⟨d,r⟩) ht
  rw [hbase k a b] at hl
  have hr := (hside l a j (idx l a b) y).2.2.1 (.inr ⟨d,r⟩) ht
  rw [hbase l a b] at hr
  exact hn ((equal_child B hx hz hl).trans (equal_child B hz hy hr))

include hbase hsep hU hside in
/-- Separation between the two copies survives a collision through the base, which belongs to one of the two copies. -/
theorem proper_no_together {k l : K} (hne : k ≠ l) {i j : Copy P} (hij : i ≠ j)
    (x : V k i) (y : V l j) {d : CutIndex.Kind A} {r : H.ProperType d}
    (ht : ProjectedComparisonMasks.Separated H P p (.inr ⟨d,r⟩)) :
    ¬ H.Together (.inr ⟨d,r⟩) (w k i x) (w l j y) := by
  rintro ⟨q,hx,hy⟩
  let B := H.properAtlas d
  obtain ⟨a,b,hb⟩ := common_parent (H := H) P base w hsep hU hne x y q
    (B.parent r q i.1 _ hx) (B.parent r q j.1 _ hy)
  have hs := hside k i a x (idx k a b)
  have hz := proper_domain H P ht.1 hs.2.1 (base a b) hb
  by_cases he : i = a
  · have hn : a ≠ j := he ▸ hij
    have hl := (hside l a j (idx l a b) y).2.2.2 hn (.inr ⟨d,r⟩) ht
    rw [hbase l a b] at hl
    exact hl ⟨q,hz,hy⟩
  · have hl := hs.2.2.2 he (.inr ⟨d,r⟩) ht
    rw [hbase k a b] at hl
    exact hl ⟨q,hx,hz⟩

include hbase hside in
/-- At the root, a shared base point supplies the single permitted child. -/
theorem root_no_strict (hb : Nonempty (Sigma U)) {k l : K} {i j : Copy P}
    (x : V k i) (y : V l j) {r : H.RootType}
    (ht : Tied H P p (.inl r)) : ¬ H.Strict (.inl r) (w k i x) (w l j y) := by
  rintro ⟨q,hx,hy,hn,_⟩
  obtain ⟨⟨a,b⟩⟩ := hb
  have hs := hside k i a x (idx k a b)
  have hz := root_domain H P ht.1 hs.2.1 (base a b) q
  have hl := hs.2.2.1 (.inl r) ht
  rw [hbase k a b] at hl
  have hr := (hside l a j (idx l a b) y).2.2.1 (.inl r) ht
  rw [hbase l a b] at hr
  exact hn ((equal_child H.rootAtlas hx hz hl).trans (equal_child H.rootAtlas hz hy hr))

include hbase hsep hU hside in
/-- After native proper-parent avoidance, all comparison masks hold across the entire union. -/
theorem union_allowed (hb : Nonempty (Sigma U)) :
    Allowed H P p (fun i (x : Σ k : K, V k i) => w x.1 i x.2) := by
  rintro i j ⟨k,x⟩ ⟨l,y⟩
  by_cases he : k = l
  · subst l
    exact hside k i j x y
  refine ⟨(hside k i i x x).1,(hside l j j y y).1,?_,?_⟩
  · intro r ht
    cases r with
    | inl r => exact root_no_strict H P p idx base w hbase hside hb x y ht
    | inr r => obtain ⟨d,r⟩ := r; exact proper_no_strict H P p idx base w hbase hside hsep hU he x y ht
  · intro hij r ht
    cases r with
    | inl r => exact (separated_not_root H P p r ht).elim
    | inr r => obtain ⟨d,r⟩ := r; exact proper_no_together H P p idx base w hbase hside hsep hU he hij x y ht
end Placement


section Assembly
variable {K : Type v} [Finite K] {V : K → Copy P → Type v} {U : Copy P → Type v}
variable (idx : ∀ d i, U i → V d i) (w : ∀ d, Lift (X := X) P (V d))
variable (d₀ : K) (hV : ∀ d, FiniteFamily (V d)) (hU : FiniteFamily U)
variable (hroot : Finite H.RootType) (hproper : ∀ d, Finite (H.ProperType d))

/-- The mask predicates are intrinsic to the projected pair labels. -/
theorem allowed_match {J : Copy P → Type v} {a b : Lift (X := X) P J}
    (h : Allowed H P p a) (hm : Match H (groupLabel H P) (groupAssign P a) (groupAssign P b)) :
    Allowed H P p b := by
  intro i j x y
  obtain ⟨hi,hj,ha⟩ := h i j x y
  have he := hm (⟨i.1,⟨i.2,x⟩⟩,⟨j.1,⟨j.2,y⟩⟩)
  rw [project_pair H,project_pair H] at he
  exact ⟨hi,hj,(mask_iff H P p he.symm).mp ⟨a i x,a j y,rfl,ha⟩⟩

include hV hU hroot hproper in
/-- Shared-base placement and normalization preserve the comparison tests
    while retaining every side's original projected diagram. -/
theorem amalgamate_shared_nonempty (hb : Nonempty (Sigma U)) (base : Lift (X := X) P U)
    (hs : ∀ d i x, w d i (idx d i x) = base i x)
    (hv : ∀ d, Valid H P (w d)) (hn : ∀ d, Maximal H P (w d))
    (ha : ∀ d, Allowed H P p (w d)) :
    ∃ z : Lift (X := X) P (fun i => Σ d : K, V d i),
      Valid H P z ∧ Maximal H P z ∧ Allowed H P p z ∧
      (∀ d i x, z i ⟨d,idx d i x⟩ = z i ⟨d₀,idx d₀ i x⟩) ∧
      ∀ d i j x y, pairProject H (copyLabels P i) (copyLabels P j) (z i ⟨d,x⟩) (z j ⟨d,y⟩) =
        pairProject H (copyLabels P i) (copyLabels P j) (w d i x) (w d j y) := by
  let lab (k : H.Rank) (d : K) (u : Sigma (Grouped P (V d))) := groupLabel H P k u
  let ig := groupIdx H P idx
  let b := groupAssign P base
  let f (d : K) := groupAssign P (w d)
  have hI : FiniteFamily (Grouped P U) := grouped_finite P hU
  have hW (d : K) : FiniteFamily (Grouped P (V d)) := grouped_finite P (hV d)
  have hsg : Shared b ig f := by
    rintro d s ⟨t,x⟩
    exact hs d ⟨s,t⟩ x
  obtain ⟨a,hfix,hu,hsep⟩ := place_shared H lab ig b f hI hW d₀ (fun _ _ _ => rfl) hsg hv hroot hproper
  let u (d : K) : Lift (X := X) P (V d) := fun i x => (a d).forward i.1 (w d i x)
  have hus : ∀ d i x, u d i (idx d i x) = base i x := by
    intro d i x
    change (a d).forward i.1 (w d i (idx d i x)) = base i x
    rw [hs d i x]
    exact hfix d i.1 ⟨i.2,x⟩
  have hua (d : K) : Allowed H P p (u d) := allowed_match H P p (ha d) (move_match H (lab · d) (f d) (a d))
  have hun (d : K) : Maximal H P (u d) := move_normalized H (lab · d) (f d) (a d) (hn d)
  have hual := union_allowed H P p idx base u hus hua hsep hU hb
  obtain ⟨z,hz,hed,hzm,hretain⟩ := normalize_retains H (unionLabels lab) (finite_union hW)
    (unionAssignment (moved a f)) hu
  let zf : Lift (X := X) P (fun i => Σ d : K, V d i) := fun i x => z i.1 ⟨x.1,⟨i.2,x.2⟩⟩
  have hzv : Valid H P zf := by
    rintro ⟨s,⟨i,⟨d,x⟩⟩⟩ ⟨t,⟨j,⟨d',y⟩⟩⟩
    exact hz ⟨s,⟨d,⟨i,x⟩⟩⟩ ⟨t,⟨d',⟨j,y⟩⟩⟩
  have hzn : Maximal H P zf := by
    rintro k ⟨⟨s,⟨i,⟨d,x⟩⟩⟩,⟨t,⟨j,⟨d',y⟩⟩⟩⟩
    exact hzm k (⟨s,⟨d,⟨i,x⟩⟩⟩,⟨t,⟨d',⟨j,y⟩⟩⟩)
  have hza : Allowed H P p zf := by
    rintro i j ⟨d,x⟩ ⟨d',y⟩
    obtain ⟨hi,hj,ha⟩ := hual i j ⟨d,x⟩ ⟨d',y⟩
    have he := (edit_allowed H P p hed ⟨i.1,⟨d,⟨i.2,x⟩⟩⟩ ⟨j.1,⟨d',⟨j.2,y⟩⟩⟩ i j rfl rfl).mp ha
    exact ⟨hi,hj,he⟩
  refine ⟨zf,hzv,hzn,hza,?_,?_⟩
  · intro d i x
    exact edit_preserves_eq H lab hed (by exact (hus d i x).trans (hus d₀ i x).symm)
  · intro d i j x y
    let edge : ProfileNormalization.Edge (Grouped P (V d)) := (⟨i.1,⟨i.2,x⟩⟩,⟨j.1,⟨j.2,y⟩⟩)
    have h := hretain (sideEdge d edge) (fun k hk => hun d k edge hk)
    have hside := (side_project H lab (unionAssignment (moved a f)) d edge).trans (h.trans (side_project H lab z d edge).symm)
    have hm := (move_match H (lab · d) (f d) (a d) edge).trans hside
    rw [project_pair H,project_pair H] at hm
    exact hm.symm

include hV hU hroot hproper in
/-- Align arbitrary fine lifts of the shared projected diagram, then use
    native placement with avoidance. No comparison homogeneity assumed. -/
theorem amalgamate_nonempty (hb : Nonempty (Sigma U))
    (hv : ∀ d, Valid H P (w d)) (hn : ∀ d, Maximal H P (w d))
    (ha : ∀ d, Allowed H P p (w d))
    (he : ∀ d i j x y, pairProject H (copyLabels P i) (copyLabels P j) (w d i (idx d i x)) (w d j (idx d j y)) =
      pairProject H (copyLabels P i) (copyLabels P j) (w d₀ i (idx d₀ i x)) (w d₀ j (idx d₀ j y))) :
    ∃ z : Lift (X := X) P (fun i => Σ d : K, V d i),
      Valid H P z ∧ Maximal H P z ∧ Allowed H P p z ∧
      (∀ d i x, z i ⟨d,idx d i x⟩ = z i ⟨d₀,idx d₀ i x⟩) ∧
      ∀ d i j x y, pairProject H (copyLabels P i) (copyLabels P j) (z i ⟨d,x⟩) (z j ⟨d,y⟩) =
        pairProject H (copyLabels P i) (copyLabels P j) (w d i x) (w d j y) := by
  classical
  let b : Lift (X := X) P U := fun i x => w d₀ i (idx d₀ i x)
  have align (d : K) : ∃ f : Lift (X := X) P (V d), Valid H P f ∧ Maximal H P f ∧
      Match H (groupLabel H P) (groupAssign P (w d)) (groupAssign P f) ∧
      ∀ i x, f i (idx d i x) = b i x := by
    let ig := groupIdx H P idx d
    have hb' : Match H (HierarchicalBaseAlignment.restrictLabels H (groupLabel H P) ig)
        (HierarchicalBaseAlignment.restrict ig (groupAssign P (w d))) (groupAssign P b) := by
      rintro ⟨⟨s,⟨i,x⟩⟩,⟨t,⟨j,y⟩⟩⟩
      rw [project_pair H,project_pair H]
      exact he d ⟨s,i⟩ ⟨t,j⟩ x y
    obtain ⟨f,hf,hfn,hfm,hfine⟩ := HierarchicalBaseAlignment.align_base H (groupLabel H P) ig
      (grouped_finite P (hV d)) (grouped_finite P hU) (groupAssign P (w d)) (groupAssign P b) (hv d) (hn d) hb'
    obtain ⟨a,hal⟩ := SafeBandProjectedAP.align_repeated (HierarchicalBaseAlignment.restrict ig f) (groupAssign P b)
      (grouped_finite P hU) hom hfine
    let f' : Lift (X := X) P (V d) := fun i x => a.forward i.1 (f i.1 ⟨i.2,x⟩)
    refine ⟨f',H.rankEdit_eligible _ (move_edit H _ f a) hf,
      move_normalized H _ f a hfn,fun e => (hfm e).trans (move_match H _ f a e),?_⟩
    intro i x
    exact hal i.1 ⟨i.2,x⟩
  choose f hf hfn hfm hfs using align
  obtain ⟨z,hz,hnz,haz,hs,hcol⟩ := amalgamate_shared_nonempty H P p idx f d₀ hV hU hroot hproper hb b hfs hf hfn
    (fun d => allowed_match H P p (ha d) (hfm d))
  refine ⟨z,hz,hnz,haz,hs,?_⟩
  intro d i j x y
  have hm := hfm d (⟨i.1,⟨i.2,x⟩⟩,⟨j.1,⟨j.2,y⟩⟩)
  rw [project_pair H,project_pair H] at hm
  exact (hcol d i j x y).trans hm.symm
end Assembly

section Age
open SafeBandProjectedAge (Point read imagePoint imagePoint_surj embOfColours point_finite)

/-- Actual normalized finite representatives subject to all comparison masks. -/
abbrev ComparisonIndex := {F : Index H P // Allowed H P p (read P F.val)}

noncomputable def comparisonModel (F : ComparisonIndex H P p) : Model.{0,v,0} (copyLanguage P A) :=
  model H P F.val

theorem comparison_finite (F : ComparisonIndex H P p) : FiniteFamily (comparisonModel H P p F).Point :=
  model_finite H P F.val

noncomputable def comparisonImage {V : Copy P → Type v} (f : Lift (X := X) P V) (hV : FiniteFamily V)
    (hv : Valid H P f) (hm : Maximal H P f) (ha : Allowed H P p f) : ComparisonIndex H P p := by
  refine ⟨imageIndex H P f hV hv hm,?_⟩
  intro i j x y
  obtain ⟨a,ha'⟩ := imagePoint_surj P f hV i x
  obtain ⟨b,hb'⟩ := imagePoint_surj P f hV j y
  rw [← ha',← hb']
  exact ha i j a b

noncomputable def comparisonEmpty : ComparisonIndex H P p := ⟨HierarchicalCopiedAge.empty H P,by
  intro i _ x _
  exact (Finset.notMem_empty _ x.property).elim⟩

/-- The selected visible site gives an actual two-copy comparison diagram. -/
theorem site_index : ∃ F : ComparisonIndex H P p,
    Nonempty ((comparisonModel H P p F).Point c) ∧ Nonempty ((comparisonModel H P p F).Point e) := by
  classical
  let L : RealAlgebraicity.Frame (fun i : Copy P => X i.1) := {⟨c,p.left⟩,⟨e,p.right⟩}
  let f : Lift (X := X) P (RealAlgebraicity.Family L) := fun _ a => a.val
  have hpair : ∀ i j x y, PairGood H (copyLabels P i) (copyLabels P j) (f i x) (f j y) ∧
      (i = c ∨ i = e) ∧ (j = c ∨ j = e) ∧ FineAllowed H P p (i := i) (j := j) (f i x) (f j y) := by
    intro i j a b
    have h1 := a.property
    have h2 := b.property
    change (⟨i,a.val⟩ : Sigma (fun i : Copy P => X i.1)) ∈ L at h1
    change (⟨j,b.val⟩ : Sigma (fun i : Copy P => X i.1)) ∈ L at h2
    simp only [L,Finset.mem_insert,Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have hi : i = c := congrArg Sigma.fst h1
      have hj : j = c := congrArg Sigma.fst h2
      subst i; subst j
      have hx : a.val = p.left := eq_of_heq (Sigma.mk.inj h1).2
      have hy : b.val = p.left := eq_of_heq (Sigma.mk.inj h2).2
      simpa only [f,hx,hy] using And.intro (pairGood_diag H P (i := c) p.left)
        (And.intro (Or.inl rfl : c = c ∨ c = e) (And.intro (Or.inl rfl : c = c ∨ c = e) (fineAllowed_diag H P p (i := c) p.left)))
    · have hi : i = c := congrArg Sigma.fst h1
      have hj : j = e := congrArg Sigma.fst h2
      subst i; subst j
      have hx : a.val = p.left := eq_of_heq (Sigma.mk.inj h1).2
      have hy : b.val = p.right := eq_of_heq (Sigma.mk.inj h2).2
      simpa only [f,hx,hy] using And.intro p.good
        (And.intro (Or.inl rfl : c = c ∨ c = e) (And.intro (Or.inr rfl : e = c ∨ e = e) (fineAllowed_site H P p)))
    · have hi : i = e := congrArg Sigma.fst h1
      have hj : j = c := congrArg Sigma.fst h2
      subst i; subst j
      have hx : a.val = p.right := eq_of_heq (Sigma.mk.inj h1).2
      have hy : b.val = p.left := eq_of_heq (Sigma.mk.inj h2).2
      simpa only [f,hx,hy] using And.intro p.goodRev
        (And.intro (Or.inr rfl : e = c ∨ e = e) (And.intro (Or.inl rfl : c = c ∨ c = e) ((fineAllowed_swap H P p).mp (fineAllowed_site H P p))))
    · have hi : i = e := congrArg Sigma.fst h1
      have hj : j = e := congrArg Sigma.fst h2
      subst i; subst j
      have hx : a.val = p.right := eq_of_heq (Sigma.mk.inj h1).2
      have hy : b.val = p.right := eq_of_heq (Sigma.mk.inj h2).2
      simpa only [f,hx,hy] using And.intro (pairGood_diag H P (i := e) p.right)
        (And.intro (Or.inr rfl : e = c ∨ e = e) (And.intro (Or.inr rfl : e = c ∨ e = e) (fineAllowed_diag H P p (i := e) p.right)))
  have hg := (good_iff H P f).mpr (fun i j x y => (hpair i j x y).1)
  let hV := RealAlgebraicity.family_finite L
  let F := comparisonImage H P p f hV hg.1 hg.2 (fun i j x y => (hpair i j x y).2)
  refine ⟨F,⟨imagePoint P f hV c ⟨p.left,by simp [L]⟩⟩,⟨imagePoint P f hV e ⟨p.right,by simp [L]⟩⟩⟩

/-- Any allowed singleton is a comparison representative. -/
noncomputable def singletonIndex (i : Copy P) (hi : i = c ∨ i = e) (x : X i.1) : ComparisonIndex H P p := by
  classical
  let U := SafeBandRecurrence.Single i (ULift.{v} Unit)
  let f : Lift (X := X) P U := SafeBandRecurrence.display (fun _ : ULift.{v} Unit => x)
  have hg : Valid H P f ∧ Maximal H P f := by
    apply (good_iff H P f).mpr
    rintro a b ⟨z,⟨⟨ha⟩⟩⟩ ⟨w,⟨⟨hb⟩⟩⟩
    subst a; subst b
    exact pairGood_diag H P (i := i) x
  have hf : Allowed H P p f := by
    rintro a b ⟨z,⟨⟨ha⟩⟩⟩ ⟨w,⟨⟨hb⟩⟩⟩
    subst a; subst b
    exact ⟨hi,hi,fineAllowed_diag H P p (i := i) x⟩
  exact comparisonImage H P p f (SafeBandRecurrence.single_finite i (ULift.{v} Unit)) hg.1 hg.2 hf

/-- The singleton has one point at its designated copy and no other points. -/
theorem singleton_shape (i : Copy P) (hi : i = c ∨ i = e) (x : X i.1) :
    Nonempty ((comparisonModel H P p (singletonIndex H P p i hi x)).Point i) ∧
    (∀ j, Nonempty ((comparisonModel H P p (singletonIndex H P p i hi x)).Point j) → j = i) ∧
    ∀ j (a b : (comparisonModel H P p (singletonIndex H P p i hi x)).Point j), a = b := by
  let U := SafeBandRecurrence.Single i (ULift.{v} Unit)
  let f : Lift (X := X) P U := SafeBandRecurrence.display (fun _ : ULift.{v} Unit => x)
  let hV := SafeBandRecurrence.single_finite i (ULift.{v} Unit)
  have surj (j : Copy P) : Function.Surjective (imagePoint P f hV j) := imagePoint_surj P f hV j
  refine ⟨⟨imagePoint P f hV i (SafeBandRecurrence.slot i ⟨()⟩)⟩,?_,?_⟩
  · rintro j ⟨a⟩
    obtain ⟨⟨_,⟨⟨h⟩⟩⟩,_⟩ := surj j a
    exact h
  · intro j a b
    obtain ⟨u,hu⟩ := surj j a
    obtain ⟨v,hv⟩ := surj j b
    have he : u = v := Subsingleton.elim _ _
    exact hu.symm.trans (he ▸ hv)

/-- Embedding the singleton requires just a point at the designated sort. -/
noncomputable def singletonEmb (i : Copy P) (hi : i = c ∨ i = e) (x : X i.1)
    (F : ComparisonIndex H P p) (y : (comparisonModel H P p F).Point i) :
    Emb (comparisonModel H P p (singletonIndex H P p i hi x)) (comparisonModel H P p F) := by
  let sh := singleton_shape H P p i hi x
  let A₀ := comparisonModel H P p (singletonIndex H P p i hi x)
  let B := comparisonModel H P p F
  let f (j : Copy P) (a : A₀.Point j) : B.Point j := (sh.2.1 j ⟨a⟩).symm ▸ y
  refine embOfColours P f ?_
  intro j k a b
  have hj := sh.2.1 j ⟨a⟩
  have hk := sh.2.1 k ⟨b⟩
  subst j; subst k
  have he := sh.2.2 i a b
  subst b
  exact ((B.identity_iff i _ _).mpr rfl).trans ((A₀.identity_iff i _ _).mpr rfl).symm

variable (hroot : Finite H.RootType) (hproper : ∀ d, Finite (H.ProperType d))

include hroot hproper in
/-- Nonempty-base amalgamation of actual comparison representatives. -/
theorem amalgam_index_nonempty (a b f : ComparisonIndex H P p)
    (hb : Nonempty (Sigma (comparisonModel H P p a).Point))
    (i : Emb (comparisonModel H P p a) (comparisonModel H P p b))
    (j : Emb (comparisonModel H P p a) (comparisonModel H P p f)) :
    ∃ d : ComparisonIndex H P p, ∃ l : Emb (comparisonModel H P p b) (comparisonModel H P p d),
      ∃ r : Emb (comparisonModel H P p f) (comparisonModel H P p d), i.trans l = j.trans r := by
  let K := ULift.{v} Bool
  let d₀ : K := ⟨false⟩
  let d₁ : K := ⟨true⟩
  let F : K → ComparisonIndex H P p := fun d => Bool.rec b f d.down
  let V (d : K) := (comparisonModel H P p (F d)).Point
  let g : ∀ d : K, Emb (comparisonModel H P p a) (comparisonModel H P p (F d)) :=
    fun d => Bool.rec (motive := fun q => Emb (comparisonModel H P p a) (comparisonModel H P p (Bool.rec b f q))) i j d.down
  let U := (comparisonModel H P p a).Point
  let w (d : K) : Lift (X := X) P (V d) := read P (F d).val.val
  let idx (d : K) := (g d).map
  let : Finite K := inferInstanceAs (Finite (ULift.{v} Bool))
  have hV (d : K) : FiniteFamily (V d) := comparison_finite H P p (F d)
  have hU : FiniteFamily U := comparison_finite H P p a
  have he (d : K) (s t : Copy P) (x : U s) (y : U t) :
      pairProject H (copyLabels P s) (copyLabels P t) (w d s (idx d s x)) (w d t (idx d t y)) =
      pairProject H (copyLabels P s) (copyLabels P t) (w d₀ s (idx d₀ s x)) (w d₀ t (idx d₀ t y)) :=
    ((g d).preserves s t x y).trans ((g d₀).preserves s t x y).symm
  obtain ⟨z,hv,hm,ha,hs,hcol⟩ := amalgamate_nonempty H P p idx w d₀ hV hU hroot hproper hb
    (fun d => (F d).val.property.1) (fun d => (F d).val.property.2) (fun d => (F d).property) he
  let Z (s : Copy P) := Σ d : K, V d s
  have hZ : FiniteFamily Z := by
    let : ∀ d, Finite (Sigma (V d)) := fun d => (hV d).to_finite
    let : Finite (Sigma Z) := Finite.of_injective
      (fun u : Sigma Z => (⟨u.2.1,⟨u.1,u.2.2⟩⟩ : Σ d : K, Sigma (V d)))
      (by intro u v he; exact congrArg (fun x : Σ d : K, Sigma (V d) =>
        (⟨x.2.1,⟨x.1,x.2.2⟩⟩ : Sigma Z)) he)
    exact FiniteFamily.of_finite
  let D := comparisonImage H P p z hZ hv hm ha
  let incl (d : K) (s : Copy P) (x : V d s) := imagePoint P z hZ s ⟨d,x⟩
  let l : Emb (comparisonModel H P p b) (comparisonModel H P p D) := embOfColours P (incl d₀) (hcol d₀)
  let r : Emb (comparisonModel H P p f) (comparisonModel H P p D) := embOfColours P (incl d₁) (hcol d₁)
  exact ⟨D,l,r,Emb.ext (fun s x => Subtype.ext (hs d₁ s x).symm)⟩

include hroot hproper in
/-- Every nonempty comparison diagram can be enlarged to contain a point
    of the first copy, using an actual site and a singleton base. -/
theorem extend_first (F : ComparisonIndex H P p)
    (hn : Nonempty (Sigma (comparisonModel H P p F).Point)) :
    ∃ G : ComparisonIndex H P p, Nonempty (Emb (comparisonModel H P p F) (comparisonModel H P p G)) ∧
      Nonempty ((comparisonModel H P p G).Point c) := by
  obtain ⟨⟨i,x⟩⟩ := hn
  have hi := (F.property i i x x).1
  obtain ⟨D,hc,he⟩ := site_index H P p
  have hiD : Nonempty ((comparisonModel H P p D).Point i) := by
    rcases hi with rfl | rfl
    · exact hc
    · exact he
  obtain ⟨y⟩ := hiD
  obtain ⟨z⟩ := hc
  let B := singletonIndex H P p i hi x.val
  let l := singletonEmb H P p i hi x.val F x
  let r := singletonEmb H P p i hi x.val D y
  have hB : Nonempty (Sigma (comparisonModel H P p B).Point) :=
    ⟨⟨i,(singleton_shape H P p i hi x.val).1.some⟩⟩
  obtain ⟨G,a,b,_⟩ := amalgam_index_nonempty H P p hroot hproper B F D hB l r
  exact ⟨G,⟨a⟩,⟨b.map c z⟩⟩

/-- An empty finite diagram embeds into every comparison representative. -/
noncomputable def emptyMap (F G : ComparisonIndex H P p)
    (hf : ¬ Nonempty (Sigma (comparisonModel H P p F).Point)) :
    Emb (comparisonModel H P p F) (comparisonModel H P p G) where
  map i x := (hf ⟨⟨i,x⟩⟩).elim
  injective i x _ _ := (hf ⟨⟨i,x⟩⟩).elim
  preserves i _ x _ := (hf ⟨⟨i,x⟩⟩).elim

include hroot hproper in
/-- Joint embedding, including the case of a thinned root and empty base. -/
theorem comparison_joint (F G : ComparisonIndex H P p) :
    ∃ D : ComparisonIndex H P p,
      Nonempty (Emb (comparisonModel H P p F) (comparisonModel H P p D) × Emb (comparisonModel H P p G) (comparisonModel H P p D)) := by
  classical
  by_cases hf : Nonempty (Sigma (comparisonModel H P p F).Point)
  · by_cases hg : Nonempty (Sigma (comparisonModel H P p G).Point)
    · obtain ⟨F',⟨f⟩,⟨x⟩⟩ := extend_first H P p hroot hproper F hf
      obtain ⟨G',⟨g⟩,⟨y⟩⟩ := extend_first H P p hroot hproper G hg
      let hi : c = c ∨ c = e := Or.inl rfl
      let B := singletonIndex H P p c hi x.val
      have hB : Nonempty (Sigma (comparisonModel H P p B).Point) :=
        ⟨⟨c,(singleton_shape H P p c hi x.val).1.some⟩⟩
      obtain ⟨D,l,r,_⟩ := amalgam_index_nonempty H P p hroot hproper B F' G' hB
        (singletonEmb H P p c hi x.val F' x) (singletonEmb H P p c hi x.val G' y)
      exact ⟨D,⟨f.trans l,g.trans r⟩⟩
    · exact ⟨F,⟨Emb.id _,emptyMap H P p G F hg⟩⟩
  · exact ⟨G,⟨emptyMap H P p F G hf,Emb.id _⟩⟩

include hroot hproper in
/-- Full comparison AP, without a nonempty-base restriction. -/
theorem comparison_amalgam (a b f : ComparisonIndex H P p)
    (i : Emb (comparisonModel H P p a) (comparisonModel H P p b))
    (j : Emb (comparisonModel H P p a) (comparisonModel H P p f)) :
    ∃ d : ComparisonIndex H P p, ∃ l : Emb (comparisonModel H P p b) (comparisonModel H P p d),
      ∃ r : Emb (comparisonModel H P p f) (comparisonModel H P p d), i.trans l = j.trans r := by
  classical
  by_cases hb : Nonempty (Sigma (comparisonModel H P p a).Point)
  · exact amalgam_index_nonempty H P p hroot hproper a b f hb i j
  · obtain ⟨d,⟨l,r⟩⟩ := comparison_joint H P p hroot hproper b f
    exact ⟨d,l,r,Emb.ext (fun s x => (hb ⟨⟨s,x⟩⟩).elim)⟩

/-- The actual comparison age with full AP and JEP. -/
noncomputable def comparisonAge : Age.{0,v,0,v} (copyLanguage P A) (ComparisonIndex H P p) where
  model := comparisonModel H P p
  finite := comparison_finite H P p
  inhabited := ⟨comparisonEmpty H P p⟩
  joint := comparison_joint H P p hroot hproper
  amalgam := comparison_amalgam H P p hroot hproper

theorem comparison_hereditary : (comparisonAge H P p hroot hproper).Hereditary := by
  rintro M hM ⟨F,⟨e⟩⟩
  let f : Lift (X := X) P M.Point := fun i x => (e.map i x).val
  have hv : Valid H P f := valid_pull H P (read P F.val.val) f e.map (fun _ _ => rfl) F.val.property.1
  have hm : Maximal H P f := maximal_pull H P (read P F.val.val) f e.map (fun _ _ => rfl) F.val.property.2
  let G := comparisonImage H P p f hM hv hm (fun i j x y => F.property i j (e.map i x) (e.map j y))
  exact ⟨G,⟨⟨embOfColours P (imagePoint P f hM) (fun i j x y => e.preserves i j x y),imagePoint_surj P f hM⟩⟩⟩

include hroot hproper in
/-- The comparison has an actual countable homogeneous limit and exact finite age. -/
theorem comparison_limit : ∃ M : Model.{0,v,0} (copyLanguage P A),
    Countable (Sigma M.Point) ∧ M.FiniteExtension ∧
    (∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J) ∧
    ∀ B : Model.{0,v,0} (copyLanguage P A), FiniteFamily B.Point →
      (Nonempty (Emb B M) ↔ ∃ a : ComparisonIndex H P p, Nonempty (Iso B (comparisonModel H P p a))) := by
  let : Countable (Index H P) := index_countable H P
  let : Countable (ComparisonIndex H P p) := inferInstance
  exact HomogeneousLimit.exists_homogeneous_limit (comparisonAge H P p hroot hproper) (comparison_hereditary H P p hroot hproper)

end Age
end NspFormalization.ProjectedComparisonAmalgamation
