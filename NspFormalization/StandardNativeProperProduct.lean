import NspFormalization.StandardNativeProductObstruction
import NspFormalization.StandardNativeProductProperPlacement
import NspFormalization.StandardNativeProductNear
import NspFormalization.StandardNativeProductTerminals
import NspFormalization.StandardProjectedReferenceOwner
import NspFormalization.PrefixParentPairOrbit

namespace NspFormalization.StandardNativeProperProduct

open ActualCutForest Cslib.Complexity BinaryExtraction AgeExtensionSchedule
open HierarchicalProjectionReadout SafeBandCorrespondence HierarchicalCopiedAge PrefixProjectedAge
open HierarchicalRankCoverage
open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowReadout StandardNativeRowSemantics StandardNativeRowFamily
open StandardNativeProductCorner StandardNativeProductProjection StandardNativeProductMotion
open StandardNativeProductExactPlacement StandardNativeProductProperPlacement StandardNativeProductNear
open StandardNativeProductTerminals StandardProjectedReferenceOwner
open StandardProjectedGuardCorners StandardProjectedProperGuardAlignment StandardProjectedGuardOrder
open ProjectedOwnerReadout ProjectedGuardObstruction PrefixParentOrbitalReturn
open StandardRowStateSize (ChildState)
open StandardProtectedLevelMotion (config)
open StandardWindowAudit (Protected ProtectedRel)
open SafeBandProjectedAge (Copy copyLanguage)
open Cslib.Logic.PL (Constraint)
attribute [local instance] Atlas.order

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (idx : CutIndex.Kind A)
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)
variable (hv : valid (n+2) (I.1 ++ I.2) = true)
variable (M : Model.{0,v,0} (copyLanguage (Scheme (allHierarchy hom normal nonhard) ls I) A))
local notation "H" => allHierarchy hom normal nonhard
local notation "R" => StandardPrefixCopyScheme.Selected H ls
local notation "Q" => Scheme H ls I
local notation "p" => (some idx : Level (A := A))
local notation "cut" => Hierarchy.rep H idx
local notation "keep" => StandardPrefixCopyScheme.keep ls
local notation "B" => orderedAtlas H p
local notation "lab" => groupedLabel H ls I hv

attribute [local irreducible] StandardPrefixCopyScheme.scheme PrefixProjectedAge.restrict

private theorem find_reference (hb : ∀ i, Before (ls i) p) (ha : ExactAge R Q M)
    (homM : ∀ J : Copy Q → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (k : Component H p) (u : Sigma M.Point) (ht : Together H p ls Q M k u u) :
    ∃ x : M.Point (referenceCopy H idx ls (oldInput I) k u.1),
      Read R Q M cut u ⟨referenceCopy H idx ls (oldInput I) k u.1,x⟩ := by
  obtain ⟨x,y,_,hxy⟩ := ht
  obtain ⟨q,hx,_⟩ := (together_iff H p k x y).mpr hxy
  exact native_reference_owner H idx ls (oldInput I) k hb M ha homM u.1 ⟨q,x,hx⟩ u.2

private theorem part_of_read {u w : Sigma M.Point} (hr : Read R Q M cut u w) :
    Nonempty (SafeParentChart.ParentMap (cut).invariant w.1.1) := by
  obtain ⟨_,y,_,q,_,hy⟩ := hr
  exact HierarchicalRankReadout.parent_map_exists cut _ y q hy

private theorem read_right (ha : ExactAge R Q M) {k : Component H p} {u w : Sigma M.Point}
    (z : Part R Q M cut) (hu : Together H p ls Q M k u u) (hw : Together H p ls Q M k w w)
    (huw : Together H p ls Q M k u w) (hz : Read R Q M cut u z.val) : Read R Q M cut w z.val := by
  let a : Part R Q M cut := ⟨u,proper_part H ls I M hu⟩
  let b : Part R Q M cut := ⟨w,proper_part H ls I M hw⟩
  let eqv := read_equivalence R Q M ha cut
  exact eqv.trans (x := b) (y := a) (z := z)
    (eqv.symm (x := a) (y := b) (proper_read H ls I M huw)) hz

private theorem together_terms (hb : ∀ i, Before (ls i) p) (ha : ExactAge R Q M)
    (k : Component H p) (u w : Bool → Sigma M.Point)
    (hu : Less H p ls Q M k (u true) (u false) ∨ Less H p ls Q M k (u false) (u true))
    (hw : Less H p ls Q M k (w true) (w false) ∨ Less H p ls Q M k (w false) (w true))
    (huw : Together H p ls Q M k (u true) (w true)) :
    ∀ a b, Together H p ls Q M k (u a) (w b) := by
  let L : List (Sigma M.Point) := [u true,u false,w true,w false]
  obtain ⟨f,_,_,hf⟩ := lift_frame R Q M ha L
  have huL (b : Bool) : u b ∈ L := by cases b <;> simp [L]
  have hwL (b : Bool) : w b ∈ L := by cases b <;> simp [L]
  have domain (a : Bool → Sigma M.Point) (hL : ∀ b, a b ∈ L)
      (hs : Less H p ls Q M k (a true) (a false) ∨ Less H p ls Q M k (a false) (a true)) :
      ∃ q, ∀ b, ((B).chart k q).Domain (a b).1.1 (f (a b).1 ⟨(a b).2,hL b⟩) := by
    have read (x y : Bool) : Less H p ls Q M k (a x) (a y) ↔ (H).Oriented (atRank H p k)
        (f (a x).1 ⟨(a x).2,hL x⟩) (f (a y).1 ⟨(a y).2,hL y⟩) :=
      less_lift_iff H p ls Q M hb k (hf _ _ ⟨(a x).2,hL x⟩ ⟨(a y).2,hL y⟩)
    rcases hs.imp (read true false).mp (read false true).mp with hl | hr
    · obtain ⟨q,h₀,h₁,_⟩ := (oriented_iff H p k _ _).mpr hl
      exact ⟨q,fun b => by cases b <;> assumption⟩
    · obtain ⟨q,h₀,h₁,_⟩ := (oriented_iff H p k _ _).mpr hr
      exact ⟨q,fun b => by cases b <;> assumption⟩
  obtain ⟨q,hq⟩ := domain u huL hu
  obtain ⟨r,hr⟩ := domain w hwL hw
  have h := (together_lift_iff H p ls Q M hb k
    (hf _ _ ⟨(u true).2,huL true⟩ ⟨(w true).2,hwL true⟩)).mp huw
  obtain ⟨z,hx,hy⟩ := (together_iff H p k _ _).mpr h
  have eq : q = r := ((B).same_chart (hq true) hx).2.trans (((B).same_chart (hr true) hy).2.symm)
  subst r
  intro a b
  exact (together_lift_iff H p ls Q M hb k (hf _ _ ⟨(u a).2,huL a⟩ ⟨(w b).2,hwL b⟩)).mpr
    ((together_iff H p k _ _).mp ⟨q,hq a,hr b⟩)

variable [Finite (allHierarchy hom normal nonhard).RootType]
variable [∀ k, Finite ((allHierarchy hom normal nonhard).ProperType k)] [∀ s, Nonempty (X s)]
variable (P : Packet A) (hp : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed
  (levelScope (allHierarchy hom normal nonhard) (some idx)) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope (allHierarchy hom normal nonhard) (some idx))
  (levelComponent (allHierarchy hom normal nonhard) (some idx)) P extra) I)
variable (o : Nat → List Nat)
local notation "retained" => fun pre : List (Comparison I) =>
  StandardNativeAssemblyJ.constraints H p ls I o ++ pre.map (comparisonList H p I)
local notation "N" => fun pre => projectedNetwork H ls I hv (retained pre) M
local notation "pcmp" => projectedComparison H ls I hv M p

include hp hc he hs in
/-- Two incompatible demands at a proper level give alternating guards in
    the actual prefix model. The two orbitals are read from the separate
    witnesses, and both guards use the exact retained native lists. -/
theorem incompatible_proper
    (hinj : Function.Injective ls) (ha : ExactAge R Q M)
    (hcount : Countable (Sigma M.Point))
    (homM : ∀ J : Copy Q → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (hk : KeepsAncestors H keep cut)
    (ho : (assembly H p ls I).Valid o)
    (done : List (Level (A := A))) (hb : ∀ q ∈ done, Before q p) (hprefix : ∀ i, ls i ∈ done)
    (hP : Protected (done.map (config H)) P)
    (hExtra : ∀ e ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) e)
    (pre : List (Comparison I)) (hpre : pre ⊆ demands I o)
    (c d : Comparison I) (hcm : c ∈ demands I o) (hdm : d ∈ demands I o)
    (hlt : factor c < factor d)
    (gc gd : (N pre).Solution)
    (hgc : (pcmp c).Holds gc.val) (hgd : (pcmp d).Holds gd.val)
    (hbad : ¬ ∃ g : (N pre).Solution, (pcmp c).Holds g.val ∧ (pcmp d).Holds g.val) : False := by
  let hb' (i : Fin n) : Before (ls i) p := hb _ (hprefix i)
  let geom := near_geometry H p ls I hv M P hp extra hc he hs hinj hb' ha o ho pre hpre
  obtain ⟨k,hcx,hcy,hcxy,hcpos⟩ := geom gc c hcm
  obtain ⟨l,hdx,hdy,hdxy,hdpos⟩ := geom gd d hdm
  obtain ⟨k',hcx',hcy',hcxy',_⟩ := geom gd c hcm
  obtain ⟨l',hdx',hdy',hdxy',_⟩ := geom gc d hdm
  let left (g : (N pre).Solution) (e : Comparison I) := point H ls Q M g.val ⟨(pcmp e).s,(pcmp e).left⟩
  let right (g : (N pre).Solution) (e : Comparison I) := point H ls Q M g.val ⟨(pcmp e).t,(pcmp e).right⟩
  have hk' : k' = k := component_unique H p ls I M (u := left gd c) (v := left gc c) rfl hcx' hcx
  have hl' : l' = l := component_unique H p ls I M (u := left gc d) (v := left gd d) rfl hdx' hdx
  subst k' l'
  let s := referenceCopy H idx ls (oldInput I) k (pcmp c).s
  let t := referenceCopy H idx ls (oldInput I) l (pcmp d).s
  obtain ⟨a₁,ha₁⟩ := find_reference idx ls I M hb' ha homM k (left gc c) hcx
  obtain ⟨b₁,hb₁⟩ := find_reference idx ls I M hb' ha homM l (left gc d) hdx'
  obtain ⟨a₀,ha₀⟩ := find_reference idx ls I M hb' ha homM k (left gd c) hcx'
  obtain ⟨b₀,hb₀⟩ := find_reference idx ls I M hb' ha homM l (left gd d) hdx
  have cs : Nonempty (SafeParentChart.ParentMap (cut).invariant s.1) := part_of_read idx ls I M ha₁
  have ct : Nonempty (SafeParentChart.ParentMap (cut).invariant t.1) := part_of_read idx ls I M hb₁
  let D := parentOrder idx ls hb' Q M ha k s cs
  let E := parentOrder idx ls hb' Q M ha l t ct
  let leftImage (w : M.Point s) := ofPoint keep Q M ha cut s cs w
  let rightImage (w : M.Point t) := ofPoint keep Q M ha cut t ct w
  let Orbit (a₀ : M.Point s) (b₀ : M.Point t) (u : ParentImage keep Q M ha cut s cs)
      (v : ParentImage keep Q M ha cut t ct) : Prop :=
    SimultaneousOrbit keep Q M ha cut s t cs ct (leftImage a₀) u (rightImage b₀) v
  let cdisp := ((mem_demands c).mp hcm).2.1
  let ddisp := ((mem_demands d).mp hdm).2.1
  have corner (a : D.Pair) (b : E.Pair) (v : M.Point s) (w : M.Point t)
      (orbit : Orbit v w (D.terminals.parent a) (E.terminals.parent b))
      (apart : StandardNativeProductObstruction.Apart idx ls hb' I M ha k l s t cs ct a b)
      (g : (N pre).Solution)
      (hca : Together H p ls Q M k (left g c) (left g c))
      (hcb : Together H p ls Q M k (right g c) (right g c))
      (hcab : Together H p ls Q M k (left g c) (right g c))
      (hda : Together H p ls Q M l (left g d) (left g d))
      (hdb : Together H p ls Q M l (right g d) (right g d))
      (hdab : Together H p ls Q M l (left g d) (right g d))
      (hrefc : Read R Q M cut (left g c) ⟨s,v⟩) (hrefd : Read R Q M cut (left g d) ⟨t,w⟩)
      (hcalc : D.terminals.bit a = false ∨ Less H p ls Q M k (left g c) (right g c))
      (hcald : E.terminals.bit b = false ∨ Less H p ls Q M l (left g d) (right g d)) :
      (StandardNativeProductProjectedGuard.guard H p ls I hv M (retained pre) c d k l).holds D E a b := by
    let V := StandardNativeProductTerminals.Frame.{v} s t
    let term : Assignment V M.Point := frame ![a.val.1,a.val.2] ![b.val.1,b.val.2]
    let L := request H p ls I hv M k c cdisp (leftSlot s t 0) (leftSlot s t 1)
    let J := request H p ls I hv M l d ddisp (rightSlot s t 0) (rightSlot s t 1)
    let ac : Part R Q M cut := ⟨⟨s,v⟩,cs⟩
    let bc : Part R Q M cut := ⟨⟨t,w⟩,ct⟩
    have ngc : Near H idx ls Q M lab g.val term L ac :=
      ⟨hca,hcb,hrefc,read_right idx ls I M ha ac hca hcb hcab hrefc,a.property,
        hcalc.imp (D.bit_false a).mp id⟩
    have ngd : Near H idx ls Q M lab g.val term J bc :=
      ⟨hda,hdb,hrefd,read_right idx ls I M ha bc hda hdb hdab hrefd,b.property,
        hcald.imp (E.bit_false b).mp id⟩
    refine guard_of_orbit H idx ls I hv M P hp extra hc he hs term D E a b k l c d cdisp ddisp
      (leftSlot s t 0) (leftSlot s t 1) (rightSlot s t 0) (rightSlot s t 1) ac bc cs ct
      hinj ha homM (finite_frame s t) o ho done hb hprefix hP hExtra pre hpre g ngc ngd orbit hlt
      (fun u => by cases u <;> rfl) (fun u => by cases u <;> rfl) ?_
    intro hkl ht u v
    cases hkl
    let aa (i : Bool) : Sigma M.Point := ⟨s,if i then a.val.1 else a.val.2⟩
    let bb (i : Bool) : Sigma M.Point := ⟨t,if i then b.val.1 else b.val.2⟩
    exact apart _ _ (by cases u <;> simp) (by cases v <;> simp)
      (together_terms idx ls I M hb' ha k aa bb a.property b.property ht u v)
  refine StandardNativeProductObstruction.no_incompatible idx ls hb' I hv M ha k l s t cs ct
    (retained pre) c d hcount homM rfl rfl hk (Orbit a₁ b₁) (Orbit a₀ b₀) ?_ ?_ ?_ ?_ ?_ ?_ hbad
  · intro a u v h
    exact simultaneousOrbit_move keep Q M ha cut s t cs ct _ _ _ _ a h
  · intro a u v h
    exact simultaneousOrbit_move keep Q M ha cut s t cs ct _ _ _ _ a h
  · exact ⟨leftImage a₁,rightImage b₁,simultaneousOrbit_self keep Q M ha cut s t cs ct _ _⟩
  · exact ⟨leftImage a₀,rightImage b₀,simultaneousOrbit_self keep Q M ha cut s t cs ct _ _⟩
  · intro a b horbit hApart _ hfb
    exact corner a b a₁ b₁ horbit hApart gc hcx hcy hcxy hdx' hdy' hdxy' ha₁ hb₁
      (Or.inr (hcpos.mp hgc)) (Or.inl hfb)
  · intro a b horbit hApart hfa _
    exact corner a b a₀ b₀ horbit hApart gd hcx' hcy' hcxy' hdx hdy hdxy ha₀ hb₀
      (Or.inl hfa) (Or.inr (hdpos.mp hgd))

include hp hc he hs hv in
/-- The native PRODUCT rule at a proper level follows on every reachable
    packet with a base solution and a prefix containing its ancestors. -/
theorem product_rule (hinj : Function.Injective ls) (hk : KeepsAncestors H keep cut)
    (ho : (assembly H p ls I).Valid o)
    (done : List (Level (A := A))) (hb : ∀ q ∈ done, Before q p) (hprefix : ∀ i, ls i ∈ done)
    (hP : Protected (done.map (config H)) P)
    (hExtra : ∀ e ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) e)
    (hbase : ∃ g, (assembly H p ls I).base g) : (assembly H p ls I).ProductRule o := by
  by_contra hbad
  obtain ⟨M,hcount,_,homM,ha⟩ := PrefixProjectedAge.exists_limit H keep Q
  obtain ⟨pre,c,hcm,d,hdm,hpre,hne,hleft,hright,hno⟩ :=
    failure_projected H ls I hv M p P hp extra hc he hs hinj ha o ho hbase hbad
  obtain ⟨gc,hgc⟩ := hleft
  obtain ⟨gd,hgd⟩ := hright
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact incompatible_proper idx ls I hv M P hp extra hc he hs o hinj ha hcount homM hk
      ho done hb hprefix hP hExtra pre hpre c d hcm hdm hlt gc gd hgc hgd hno
  · exact incompatible_proper idx ls I hv M P hp extra hc he hs o hinj ha hcount homM hk
      ho done hb hprefix hP hExtra pre hpre d c hdm hcm hgt gd gc hgd hgc
      (fun ⟨g,hd,hc⟩ => hno ⟨g,hc,hd⟩)

end NspFormalization.StandardNativeProperProduct
