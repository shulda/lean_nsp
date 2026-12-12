import NspFormalization.StandardNativeProductExactPlacement
import NspFormalization.StandardProjectedProperGuardAlignment

namespace NspFormalization.StandardNativeProductProperPlacement

open Cslib.Complexity BinaryExtraction AgeExtensionSchedule ActualCutForest
open HierarchicalProjectionReadout HierarchicalCopiedAge ProjectedOwnerReadout
open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowSemantics StandardNativeRowFamily
open StandardNativeProductCorner StandardNativeProductProjection StandardNativeProductMotion
open StandardNativeProductExactPlacement
open StandardNativeProductProjectedGuard (guard)
open StandardProjectedGuardCorners StandardProjectedProperGuardAlignment
open StandardRowStateSize (ChildState)
open StandardProtectedLevelMotion (config)
open StandardWindowAudit (Protected ProtectedRel)
open ProjectedGuardObstruction
open SafeBandProjectedAge (Copy copyLanguage)
open Cslib.Logic.PL (Constraint)

universe v a b
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (idx : CutIndex.Kind A)
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)
variable (hv : valid (n+2) (I.1 ++ I.2) = true)
variable (M : Model.{0,v,0} (copyLanguage (Scheme H ls I) A))
local notation "R" => StandardPrefixCopyScheme.Selected H ls
local notation "Q" => Scheme H ls I
local notation "lab" => groupedLabel H ls I hv
local notation "p" => (some idx : Level (A := A))
local notation "cut" => H.rep idx

attribute [local irreducible] StandardPrefixCopyScheme.scheme PrefixProjectedAge.restrict

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)] [∀ s, Nonempty (X s)]
variable (P : Packet A) (hp : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H (some idx)) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs : ChildState (StandardDisplayPacket.compile
  (levelScope H (some idx)) (levelComponent H (some idx)) P extra) I)

variable {E : Copy (Scheme H ls I) → Type v} (term : Assignment E M.Point)
variable {s t : Copy (Scheme H ls I)} {U : Type a} {V : Type b}
variable (D : ParentOrder M.palette s U) (K : ParentOrder M.palette t V)
variable (a : D.Pair) (b : K.Pair)
variable (k l : Component H (some idx)) (c d : Comparison I)
variable (hc' : display (tag I c.1).2 = display (tag I c.2).2)
variable (hd' : display (tag I d.1).2 = display (tag I d.2).2)
variable (x₀ x₁ y₀ y₁ : Sigma E)
local notation "leftReq" => request H p ls I hv M k c hc' x₀ x₁
local notation "rightReq" => request H p ls I hv M l d hd' y₀ y₁
variable (nearL nearR : Part (StandardPrefixCopyScheme.Selected H ls) (Scheme H ls I) M (H.rep idx))
variable (partL : Nonempty (SafeParentChart.ParentMap (H.rep idx).invariant x₀.1.1))
variable (partR : Nonempty (SafeParentChart.ParentMap (H.rep idx).invariant y₀.1.1))

include hp hc he hs in
/-- Matching the two proper owners by one ambient motion suffices to realize
    the guarded native network over the prescribed projected terminal pairs. -/
theorem guard_of_orbit (hinj : Function.Injective ls) (ha : ExactAge R Q M)
    (homM : ∀ J : Copy Q → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (hE : FiniteFamily E)
    (o : Nat → List Nat) (ho : (assembly H p ls I).Valid o)
    (done : List (Level (A := A))) (hb : ∀ q ∈ done, Before q p) (hprefix : ∀ i, ls i ∈ done)
    (hP : Protected (done.map (config H)) P)
    (hExtra : ∀ e ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) e)
    (pre : List (Comparison I)) (hpre : pre ⊆ demands I o)
    (g : (projectedNetwork H ls I hv (StandardNativeAssemblyJ.constraints H p ls I o ++
        pre.map (comparisonList H p I)) M).Solution)
    (hL : Near H idx ls Q M lab g.val term leftReq nearL)
    (hR : Near H idx ls Q M lab g.val term rightReq nearR)
    (horbit : ∃ a : Relabelling M.palette,
      (ownerAction R Q M ha cut).act a (owner R Q M ha cut nearL) =
        owner R Q M ha cut ⟨point H ls Q M term x₀,partL⟩ ∧
      (ownerAction R Q M ha cut).act a (owner R Q M ha cut nearR) =
        owner R Q M ha cut ⟨point H ls Q M term y₀,partR⟩)
    (hbefore : factor c < factor d)
    (hx : ∀ u : Bool, point H ls Q M term (if u then x₀ else x₁) = ⟨s,if u then a.val.1 else a.val.2⟩)
    (hy : ∀ u : Bool, point H ls Q M term (if u then y₀ else y₁) = ⟨t,if u then b.val.1 else b.val.2⟩)
    (hapart : k = l → Together H p ls Q M k ⟨s,a.val.1⟩ ⟨t,b.val.1⟩ →
      ∀ u v : Bool, Less H p ls Q M k ⟨s,if u then a.val.1 else a.val.2⟩
        ⟨t,if v then b.val.1 else b.val.2⟩) :
    let F := StandardNativeAssemblyJ.constraints H p ls I o ++ pre.map (comparisonList H p I)
    (guard H p ls I hv M F c d k l).holds D K a b := by
  obtain ⟨f,hv',hm,hmatch,hterm,⟨lx⟩,⟨ly⟩⟩ := lift_parent_pair H idx ls Q M lab g.val term
    leftReq rightReq nearL nearR partL partR ha (fun i => hb _ (hprefix i)) hE (finite_vars H ls I hv) hL hR horbit
  exact guard_of_lifted H p ls I hv M P hp extra hc he hs term f D K a b k l c d hc' hd' x₀ x₁ y₀ y₁
    hinj ha homM hE o ho done hb hprefix hP hExtra pre hpre g ⟨hv',hm⟩ hmatch hterm lx ly hbefore hx hy hapart

end NspFormalization.StandardNativeProductProperPlacement
