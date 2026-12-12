import NspFormalization.StandardNativeProductMotion
import NspFormalization.StandardProjectedGuardCorners

namespace NspFormalization.StandardNativeProductNear

open Cslib.Complexity BinaryExtraction AgeExtensionSchedule ActualCutForest
open HierarchicalProjectionReadout SafeBandCorrespondence HierarchicalCopiedAge
open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowReadout StandardNativeRowSemantics StandardNativeRowFamily
open StandardNativeProductCorner StandardNativeProductProjection
open StandardProjectedGuardCorners
open StandardParentQueries (Values)
open StandardRowStateSize (ChildState)
open SafeBandProjectedAge (Copy copyLabels Grouped Lift groupAssign copyLanguage)
attribute [local instance] Atlas.order

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)
variable (hv : valid (n+2) (I.1 ++ I.2) = true)
variable (M : Model.{0,v,0} (copyLanguage (Scheme H ls I) A))
local notation "R" => StandardPrefixCopyScheme.Selected H ls
local notation "Q" => Scheme H ls I
local notation "PV" => Var H ls I hv
local notation "B" => orderedAtlas H p

attribute [local irreducible] StandardPrefixCopyScheme.scheme PrefixProjectedAge.restrict

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)] [∀ s, Nonempty (X s)]
variable (P : Packet A) (hp : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)

include hp hc he hs in
/-- Every demanded comparison has a common actual chart on any solution of
    the retained projected network. Its literal is exactly strict order in
    the component read from that solution. -/
theorem near_geometry (hinj : Function.Injective ls) (hb : ∀ i, Before (ls i) p)
    (ha : ExactAge R Q M) (o : Nat → List Nat) (ho : (assembly H p ls I).Valid o)
    (pre : List (Comparison I)) (hpre : pre ⊆ demands I o)
    (g : (projectedNetwork H ls I hv (StandardNativeAssemblyJ.constraints H p ls I o ++
        pre.map (comparisonList H p I)) M).Solution)
    (c : Comparison I) (hcm : c ∈ demands I o) :
    let b := projectedComparison H ls I hv M p c
    let u := point H ls Q M g.val ⟨b.s,b.left⟩
    let v := point H ls Q M g.val ⟨b.t,b.right⟩
    ∃ k : Component H p, Together H p ls Q M k u u ∧ Together H p ls Q M k v v ∧
      Together H p ls Q M k u v ∧ (b.Holds g.val ↔ Less H p ls Q M k u v) := by
  let F := StandardNativeAssemblyJ.constraints H p ls I o ++ pre.map (comparisonList H p I)
  obtain ⟨f,hFine,hmatch⟩ := PrefixProjectedAge.lift_witness (A := A) (hom := hom) (normal := normal)
    (nonhard := nonhard) R (n := StandardPrefixCopyScheme.bands H ls (oldInput I)) Q M (V := PV)
    (Classical.choose (finite_vars H ls I hv)) (Classical.choose_spec (finite_vars H ls I hv))
      (fineLists H ls I hv F) ha g
  let a := StandardOccurrenceLists.pull (I.1 ++ I.2) (grouping H ls I hv) (groupAssign Q f)
  let w : Values X := fun s _ => Classical.choice (inferInstance : Nonempty (X s))
  let z := StandardNativeRowCompleteness.reassemble I w a
  have hz : values I z = a := StandardNativeRowOrderPlacement.reassemble_values I w a
  have hF : ∀ b ∈ F, b.Holds (values I z) := by
    rw [hz]
    exact ((lift_exact H ls I hv F hinj f).mp hFine).2
  have hbase := ((augmented_network_exact H p ls I P hp extra hc he hs o ho hv pre hpre z).mp hF).1.1
  obtain ⟨hd,hdisp,hbefore⟩ := (mem_demands c).mp hcm
  obtain ⟨D,_⟩ := base_read H p ls I P hp extra hc he hs z hbase (factor c) _
    (((ho _ hd).2 _).mp hbefore.members.1)
  let b := projectedComparison H ls I hv M p c
  let x := f b.s b.left
  let y := f b.t b.right
  have hx : z c.1.1 (tag I c.1).2 = x := congrFun (congrFun hz c.1.1) c.1.2
  have hy : z c.2.1 (tag I c.2).2 = y := congrFun (congrFun hz c.2.1) c.2.2
  have hdx : ((B).chart D.k D.q).Domain b.s.1 x := hx ▸ D.domain (tag I c.1) (tag_mem I c.1) rfl
  have hdy : ((B).chart D.k D.q).Domain b.t.1 y := hy ▸ D.domain (tag I c.2) (tag_mem I c.2) hdisp.symm
  let u := point H ls Q M g.val ⟨b.s,b.left⟩
  let v := point H ls Q M g.val ⟨b.t,b.right⟩
  have color_eq : M.colour b.s b.t (g.val b.s b.left) (g.val b.t b.right) =
      .inl (A.colour b.s.1 b.t.1 x y) := hmatch b.s b.t b.left b.right
  refine ⟨D.k,⟨x,x,(pairProject_visible R (hFine.2.1 _ _ _ _)).trans (hmatch _ _ _ _).symm,
      (together_iff H p D.k x x).mp ⟨D.q,hdx,hdx⟩⟩,
    ⟨y,y,(pairProject_visible R (hFine.2.1 _ _ _ _)).trans (hmatch _ _ _ _).symm,
      (together_iff H p D.k y y).mp ⟨D.q,hdy,hdy⟩⟩,
    ⟨x,y,(pairProject_visible R (hFine.2.1 _ _ _ _)).trans color_eq.symm,
      (together_iff H p D.k x y).mp ⟨D.q,hdx,hdy⟩⟩,?_⟩
  have read : b.Holds g.val ↔ (comparisonList H p I c).allowed (A.colour b.s.1 b.t.1 x y) := by
    change PrefixProjectedAge.VisibleAllowed (comparisonList H p I c).allowed
      (M.colour b.s b.t (g.val b.s b.left) (g.val b.t b.right)) ↔ _
    exact Iff.of_eq (congrArg (PrefixProjectedAge.VisibleAllowed (comparisonList H p I c).allowed) color_eq)
  refine read.trans (Iff.trans ?_ (less_lift_iff H p ls Q M hb D.k (u := u) (v := v)
    ((pairProject_visible R (hFine.2.1 _ _ _ _)).trans color_eq.symm)).symm)
  constructor
  · rintro ⟨x',y',he',k,hk⟩
    have hxy := (H.oriented_fine he').mp hk
    have hkey := ((chart_oriented_iff H p hdx hdy).mp hxy).1
    exact hkey ▸ hxy
  · intro hl
    exact ⟨x,y,rfl,D.k,hl⟩

omit [Finite H.RootType] [∀ k, Finite (H.ProperType k)] [∀ s, Nonempty (X s)] in
/-- The native component read from a participating copied sort does not
    vary between near witnesses using that real sort. -/
theorem component_unique {k l : Component H p} {u v : Sigma M.Point} (he : u.1.1 = v.1.1)
    (hu : Together H p ls Q M k u u) (hv' : Together H p ls Q M l v v) : k = l := by
  obtain ⟨⟨s,a⟩,u⟩ := u
  obtain ⟨⟨t,b⟩,v⟩ := v
  change s = t at he
  subst t
  obtain ⟨x,y,_,hx⟩ := hu
  obtain ⟨z,w,_,hz⟩ := hv'
  obtain ⟨q,hq,_⟩ := (together_iff H p k x y).mpr hx
  obtain ⟨r,hr,_⟩ := (together_iff H p l z w).mpr hz
  exact (B).type_of_sort (full_edge_transitive hom) hq hr

omit [Finite H.RootType] [∀ k, Finite (H.ProperType k)] [∀ s, Nonempty (X s)] in
/-- Chart agreement at a proper current level supplies the precise owner
    read needed for simultaneous orbital alignment. -/
theorem proper_read {d : CutIndex.Kind A} {k : Component H (some d)} {u v : Sigma M.Point}
    (h : Together H (some d) ls Q M k u v) :
    ProjectedOwnerReadout.Read R Q M (H.rep d) u v := by
  obtain ⟨x,y,hcolor,ht⟩ := h
  obtain ⟨q,hx,hy⟩ := (together_iff H (some d) k x y).mpr ht
  let D := orderedAtlas H (some d)
  exact ⟨x,y,hcolor,⟨q,D.parent k q _ _ hx,D.parent k q _ _ hy⟩⟩

omit [Finite H.RootType] [∀ k, Finite (H.ProperType k)] [∀ s, Nonempty (X s)] in
theorem proper_part {d : CutIndex.Kind A} {k : Component H (some d)} {u : Sigma M.Point}
    (h : Together H (some d) ls Q M k u u) :
    Nonempty (SafeParentChart.ParentMap (H.rep d).invariant u.1.1) := by
  obtain ⟨x,y,_,hp'⟩ := proper_read H ls I M h
  obtain ⟨q,hx,_⟩ := hp'
  by_contra hn
  rw [SafeParentChart.chart_absent (H.rep d).invariant hn] at hx
  cases hx

end NspFormalization.StandardNativeProductNear
