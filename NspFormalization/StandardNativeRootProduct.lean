import NspFormalization.StandardNativeRootProductObstruction
import NspFormalization.StandardNativeProductExactPlacement
import NspFormalization.StandardNativeProductNear
import NspFormalization.StandardNativeProductTerminals

namespace NspFormalization.StandardNativeRootProduct

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowReadout StandardNativeRowFamily StandardNativeRowSemantics
open StandardNativeProductCorner StandardNativeProductProjection StandardNativeProductMotion
open StandardNativeProductNear StandardNativeProductTerminals StandardNativeProductExactPlacement
open StandardProjectedGuardMotion StandardProjectedGuardCorners ProjectedGuardObstruction
open StandardProjectedRootGuardOrder StandardNativeRootProductObstruction
open HierarchicalProjectionReadout BinaryExtraction Cslib.Complexity AgeExtensionSchedule
open HierarchicalCopiedAge PrefixProjectedAge
open SafeBandProjectedAge (Copy copyLabels copyLanguage Lift)
open StandardWindowAudit (Protected ProtectedRel)
open StandardProtectedLevelMotion (config)
open StandardRowStateSize (ChildState)
open Cslib.Logic.PL (Constraint)

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)
variable (hv : valid (n+2) (I.1 ++ I.2) = true)
variable (M : Model.{0,v,0} (copyLanguage (Scheme H ls I) A))

local notation "R" => StandardPrefixCopyScheme.Selected H ls
local notation "Q" => Scheme H ls I
local notation "PV" => Var H ls I hv
local notation "lab" => groupedLabel H ls I hv

private noncomputable def copyWithSort (s : S) (c : Copy Q) : Copy Q := ⟨s,c.2⟩

attribute [local irreducible] StandardPrefixCopyScheme.scheme PrefixProjectedAge.restrict

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)] [∀ s, Nonempty (X s)]
variable (P : Packet A) (hp : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H none) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H none) (levelComponent H none) P extra) I)

variable (o : Nat → List Nat)
local notation "F" => fun pre : List (Comparison I) =>
  StandardNativeAssemblyJ.constraints H none ls I o ++ pre.map (comparisonList H none I)
local notation "N" => fun pre => projectedNetwork H ls I hv (F pre) M
local notation "cmp" => projectedComparison H ls I hv M none

include hp hc he hs in
/-- Two incompatible demands on a root packet yield both calibrated corners
    over every permitted choice of the fixed terminal points. -/
theorem incompatible_root
    (hinj : Function.Injective ls) (ha : ExactAge R Q M)
    (hcount : Countable (Sigma M.Point))
    (homM : ∀ J : Copy Q → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (ho : (assembly H none ls I).Valid o)
    (done : List (Level (A := A))) (hb : ∀ q ∈ done, Before q none) (hprefix : ∀ i, ls i ∈ done)
    (hP : Protected (done.map (config H)) P)
    (hExtra : ∀ e ∈ extra.map Constraint.rel, ProtectedRel ((none :: done).map (config H)) e)
    (pre : List (Comparison I)) (hpre : pre ⊆ demands I o)
    (c d : Comparison I) (hcm : c ∈ demands I o) (hdm : d ∈ demands I o)
    (hlt : factor c < factor d)
    (gc gd : (N pre).Solution)
    (hgc : (cmp c).Holds gc.val) (hgd : (cmp d).Holds gd.val)
    (hbad : ¬ ∃ g : (N pre).Solution, (cmp c).Holds g.val ∧ (cmp d).Holds g.val) : False := by
  let hb' (i : Fin n) : Before (ls i) none := hb _ (hprefix i)
  let geom := near_geometry H none ls I hv M P hp extra hc he hs hinj hb' ha o ho pre hpre
  obtain ⟨k,hcx,hcy,_,hcpos⟩ := geom gc c hcm
  obtain ⟨l,hdx,hdy,_,hdpos⟩ := geom gd d hdm
  obtain ⟨k',hcx',hcy',_,hcpos'⟩ := geom gd c hcm
  obtain ⟨l',hdx',hdy',_,hdpos'⟩ := geom gc d hdm
  have hk : k' = k := StandardNativeProductNear.component_unique H none ls I M
    (u := point H ls Q M gd.val ⟨(cmp c).s,(cmp c).left⟩)
    (v := point H ls Q M gc.val ⟨(cmp c).s,(cmp c).left⟩) rfl hcx' hcx
  have hl : l' = l := StandardNativeProductNear.component_unique H none ls I M
    (u := point H ls Q M gc.val ⟨(cmp d).s,(cmp d).left⟩)
    (v := point H ls Q M gd.val ⟨(cmp d).s,(cmp d).left⟩) rfl hdx' hdx
  subst k' l'
  let s : Copy Q := copyWithSort H ls I (StandardNativeDisplayUniformOrientation.refSort H none k) (cmp c).s
  let t : Copy Q := copyWithSort H ls I (StandardNativeDisplayUniformOrientation.refSort H none l) (cmp d).s
  let D := parentOrder H ls hb' Q M ha k s
  let E := parentOrder H ls hb' Q M ha l t
  let cdisp := ((mem_demands c).mp hcm).2.1
  let ddisp := ((mem_demands d).mp hdm).2.1
  have corner (a : D.Pair) (b : E.Pair)
      (apart : Apart H ls hb' I M ha k l s t a b)
      (g : (N pre).Solution)
      (hx : Together H none ls Q M k (point H ls Q M g.val ⟨(cmp c).s,(cmp c).left⟩)
        (point H ls Q M g.val ⟨(cmp c).s,(cmp c).left⟩))
      (hy : Together H none ls Q M k (point H ls Q M g.val ⟨(cmp c).t,(cmp c).right⟩)
        (point H ls Q M g.val ⟨(cmp c).t,(cmp c).right⟩))
      (hz : Together H none ls Q M l (point H ls Q M g.val ⟨(cmp d).s,(cmp d).left⟩)
        (point H ls Q M g.val ⟨(cmp d).s,(cmp d).left⟩))
      (hw : Together H none ls Q M l (point H ls Q M g.val ⟨(cmp d).t,(cmp d).right⟩)
        (point H ls Q M g.val ⟨(cmp d).t,(cmp d).right⟩))
      (hcal₁ : E.terminals.bit b = false ∨ (cmp d).Holds g.val)
      (hcal₀ : D.terminals.bit a = false ∨ (cmp c).Holds g.val)
      (hcg : (cmp c).Holds g.val → Less H none ls Q M k (point H ls Q M g.val ⟨(cmp c).s,(cmp c).left⟩)
        (point H ls Q M g.val ⟨(cmp c).t,(cmp c).right⟩))
      (hdg : (cmp d).Holds g.val → Less H none ls Q M l (point H ls Q M g.val ⟨(cmp d).s,(cmp d).left⟩)
        (point H ls Q M g.val ⟨(cmp d).t,(cmp d).right⟩)) :
      (StandardNativeProductProjectedGuard.guard H none ls I hv M (F pre) c d k l).holds D E a b := by
    let V := Frame.{v} s t
    let term : Assignment V M.Point := frame ![a.val.1,a.val.2] ![b.val.1,b.val.2]
    let joint : Assignment (fun j => V j ⊕ PV j) M.Point := fun j => Sum.elim (term j) (g.val j)
    obtain ⟨f,hv',hm,hcol⟩ := lift_assignment R Q M ha ((finite_frame s t).sum (finite_vars H ls I hv)) joint
    have hW : ∀ c e x y, pairProject R (copyLabels Q c) (copyLabels Q e) (f c (.inr x)) (f e (.inr y)) =
        M.colour c e (g.val c x) (g.val e y) := fun c e x y => hcol c e (.inr x) (.inr y)
    have hT : ∀ c e x y, pairProject R (copyLabels Q c) (copyLabels Q e) (f c (.inl x)) (f e (.inl y)) =
        M.colour c e (term c x) (term e y) := fun c e x y => hcol c e (.inl x) (.inl y)
    let L := request H none ls I hv M k c cdisp (leftSlot s t 0) (leftSlot s t 1)
    let J := request H none ls I hv M l d ddisp (rightSlot s t 0) (rightSlot s t 1)
    obtain ⟨lc⟩ := lift_root_guard H ls Q M hb' lab g.val term L f hW hT hx hy
      a.property (hcal₀.imp (D.bit_false a).mp hcg)
    obtain ⟨ld⟩ := lift_root_guard H ls Q M hb' lab g.val term J f hW hT hz hw
      b.property (hcal₁.imp (E.bit_false b).mp hdg)
    refine guard_of_lifted H none ls I hv M P hp extra hc he hs term f D E a b k l c d cdisp ddisp
      (leftSlot s t 0) (leftSlot s t 1) (rightSlot s t 0) (rightSlot s t 1)
      hinj ha homM (finite_frame s t) o ho done hb hprefix hP hExtra pre hpre g ⟨hv',hm⟩ hW hT lc ld hlt
      (fun u => by cases u <;> rfl) (fun u => by cases u <;> rfl) ?_
    intro hkl _ u v
    cases hkl
    let left (u : Bool) := if u then leftSlot s t 0 else leftSlot s t 1
    let right (u : Bool) := if u then rightSlot s t 0 else rightSlot s t 1
    have hcross := root_cross H ls Q M hb' term (fun c i => f c (.inl i))
      hT k left right a.property b.property u v
    cases u <;> cases v <;> exact apart _ _ (by simp) (by simp) hcross
  apply no_incompatible H ls hb' I hv M ha k l s t (F pre) c d hcount homM rfl rfl _ _ hbad
  · intro a b ha' _ hb'
    exact corner a b ha' gc hcx hcy hdx' hdy' (Or.inl hb') (Or.inr hgc) hcpos.mp hdpos'.mp
  · intro a b ha' ha'' _
    exact corner a b ha' gd hcx' hcy' hdx hdy (Or.inr hgd) (Or.inl ha'') hcpos'.mp hdpos.mp


include hp hc he hs hv in
/-- The guarded native PRODUCT rule at the root on every reachable
    packet which has a base solution. -/
theorem product_rule (hinj : Function.Injective ls)
    (ho : (assembly H none ls I).Valid o)
    (done : List (Level (A := A))) (hb : ∀ q ∈ done, Before q none) (hprefix : ∀ i, ls i ∈ done)
    (hP : Protected (done.map (config H)) P)
    (hExtra : ∀ e ∈ extra.map Constraint.rel, ProtectedRel ((none :: done).map (config H)) e)
    (hbase : ∃ g, (assembly H none ls I).base g) :
    (assembly H none ls I).ProductRule o := by
  by_contra hbad
  obtain ⟨M,hcount,_,homM,ha⟩ := PrefixProjectedAge.exists_limit H (fun q => ∃ i, ls i = q) Q
  obtain ⟨pre,c,hcm,d,hdm,hpre,hne,hleft,hright,hno⟩ :=
    failure_projected H ls I hv M none P hp extra hc he hs hinj ha o ho hbase hbad
  obtain ⟨gc,hgc⟩ := hleft
  obtain ⟨gd,hgd⟩ := hright
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact incompatible_root H ls I hv M P hp extra hc he hs o hinj ha hcount homM
      ho done hb hprefix hP hExtra pre hpre c d hcm hdm hlt gc gd hgc hgd hno
  · exact incompatible_root H ls I hv M P hp extra hc he hs o hinj ha hcount homM
      ho done hb hprefix hP hExtra pre hpre d c hdm hcm hgt gd gc hgd hgc
      (fun ⟨g,hd,hc⟩ => hno ⟨g,hc,hd⟩)

end NspFormalization.StandardNativeRootProduct
