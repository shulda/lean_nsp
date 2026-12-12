import NspFormalization.StandardNativeProductMotion
import NspFormalization.StandardNativeProductProjectedGuard
import NspFormalization.StandardProjectedTwoGuardCorners

namespace NspFormalization.StandardNativeProductExactPlacement

open Cslib.Complexity BinaryExtraction AgeExtensionSchedule
open HierarchicalProjectionReadout SafeBandCorrespondence HierarchicalCopiedAge
open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowReadout StandardNativeRowSemantics StandardNativeRowFamily
open StandardNativeProductCorner StandardNativeProductProjection StandardNativeProductMotion
open StandardNativeRowSignWindow (displayLabel displayLabel_eq displayLabel_lt)
open StandardNativeProductProjectedGuard (guard)
open StandardProjectedGuardMotion StandardProjectedGuardCorners StandardProjectedTwoGuardCorners
open StandardRowStateSize (ChildState)
open StandardProtectedLevelMotion (config)
open StandardWindowAudit (Protected ProtectedRel)
open ProjectedGuardObstruction
open SafeBandProjectedAge (Copy copyLabels Grouped Lift groupAssign copyLanguage)
open Cslib.Logic.PL (Constraint)
attribute [local instance] Atlas.order

universe v a b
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
local notation "lab" => groupedLabel H ls I hv

attribute [local irreducible] StandardPrefixCopyScheme.scheme PrefixProjectedAge.restrict

/-- Put the exact two copied endpoints of a native comparison in its
    native display and attach the designated terminal occurrences. -/
noncomputable def request {E : Copy Q → Type v} (k : Component H p) (e : Comparison I)
    (he : display (tag I e.1).2 = display (tag I e.2).2) (x y : Sigma E) :
    Request H p ls Q lab (E := E) (displayLabel I e.1) where
  component := k
  left := let c := projectedComparison H ls I hv M p e; ⟨c.s,c.left⟩
  right := let c := projectedComparison H ls I hv M p e; ⟨c.t,c.right⟩
  first := x
  second := y
  left_label := by
    change displayLabel I ⟨e.1.1,(grouping H ls I hv e.1.1).symm (grouping H ls I hv e.1.1 e.1.2)⟩ = _
    rw [Equiv.symm_apply_apply]
  right_label := by
    change displayLabel I ⟨e.2.1,(grouping H ls I hv e.2.1).symm (grouping H ls I hv e.2.1 e.2.2)⟩ = _
    rw [Equiv.symm_apply_apply]
    exact (displayLabel_eq I _ _).mpr he.symm

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)] [∀ s, Nonempty (X s)]
variable (P : Packet A) (hp : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)

section Place
variable {E : Copy (Scheme H ls I) → Type v}
variable (term : Assignment E M.Point)
variable (f : Lift (X := X) (Scheme H ls I) (fun c => E c ⊕ Var H ls I hv c))
variable {s t : Copy (Scheme H ls I)} {U : Type a} {V : Type b}
variable (D : ParentOrder M.palette s U) (K : ParentOrder M.palette t V)
variable (a : D.Pair) (b : K.Pair)
variable (k l : Component H p) (c d : Comparison I)
variable (hc' : display (tag I c.1).2 = display (tag I c.2).2)
variable (hd' : display (tag I d.1).2 = display (tag I d.2).2)
variable (x₀ x₁ y₀ y₁ : Sigma E)
local notation "leftReq" => request H p ls I hv M k c hc' x₀ x₁
local notation "rightReq" => request H p ls I hv M l d hd' y₀ y₁

include hp hc he hs in
/-- Placing two packed guards produces a solution of the actual guarded
    native network over the prescribed terminal pairs. -/
theorem guard_of_lifted (hinj : Function.Injective ls) (ha : ExactAge R Q M)
    (homM : ∀ J : Copy Q → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (hE : FiniteFamily E)
    (o : Nat → List Nat) (ho : (assembly H p ls I).Valid o)
    (done : List (Level (A := A))) (hb : ∀ q ∈ done, Before q p) (hprefix : ∀ i, ls i ∈ done)
    (hP : Protected (done.map (config H)) P)
    (hExtra : ∀ e ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) e)
    (pre : List (Comparison I)) (hpre : pre ⊆ demands I o)
    (g : (projectedNetwork H ls I hv (StandardNativeAssemblyJ.constraints H p ls I o ++
        pre.map (comparisonList H p I)) M).Solution)
    (hf : Valid R Q f ∧ Maximal R Q f)
    (hmatch : ∀ c e x y, pairProject R (copyLabels Q c) (copyLabels Q e) (f c (.inr x)) (f e (.inr y)) =
      M.colour c e (g.val c x) (g.val e y))
    (hterm : ∀ c e x y, pairProject R (copyLabels Q c) (copyLabels Q e) (f c (.inl x)) (f e (.inl y)) =
      M.colour c e (term c x) (term e y))
    (lx : LiftedGuard H p ls Q lab leftReq f) (ly : LiftedGuard H p ls Q lab rightReq f)
    (hbefore : factor c < factor d)
    (hx : ∀ u : Bool, point H ls Q M term (if u then x₀ else x₁) = ⟨s,if u then a.val.1 else a.val.2⟩)
    (hy : ∀ u : Bool, point H ls Q M term (if u then y₀ else y₁) = ⟨t,if u then b.val.1 else b.val.2⟩)
    (hapart : k = l → Together H p ls Q M k ⟨s,a.val.1⟩ ⟨t,b.val.1⟩ →
      ∀ u v : Bool, Less H p ls Q M k ⟨s,if u then a.val.1 else a.val.2⟩
        ⟨t,if v then b.val.1 else b.val.2⟩) :
    let F := StandardNativeAssemblyJ.constraints H p ls I o ++ pre.map (comparisonList H p I)
    (guard H p ls I hv M F c d k l).holds D K a b := by
  let F := StandardNativeAssemblyJ.constraints H p ls I o ++ pre.map (comparisonList H p I)
  have hl (u : Bool) : terminalPoint H p ls Q M lab f term lx.packed u =
      ⟨s,if u then a.val.1 else a.val.2⟩ := by
    cases u
    · change at_copy M term lx.packed.second.val = ⟨s,a.val.2⟩
      rw [lx.second_eq]
      exact hx false
    · change at_copy M term lx.packed.first.val = ⟨s,a.val.1⟩
      rw [lx.first_eq]
      exact hx true
  have hr (u : Bool) : terminalPoint H p ls Q M lab f term ly.packed u =
      ⟨t,if u then b.val.1 else b.val.2⟩ := by
    cases u
    · change at_copy M term ly.packed.second.val = ⟨t,b.val.2⟩
      rw [ly.second_eq]
      exact hy false
    · change at_copy M term ly.packed.first.val = ⟨t,b.val.1⟩
      rw [ly.first_eq]
      exact hy true
  obtain ⟨z,hm,_,_,g',_,hcol,hleft,hright⟩ := place_two_guards H p ls Q M lab f
    lx.packed ly.packed term (fun i => hb _ (hprefix i)) hterm ha homM hE (finite_vars H ls I hv)
    hf.1 hf.2 (displayLabel_lt I c.1 d.1 hbefore) (by
      intro hkl ht u v
      rw [hl,hr]
      rw [hl,hr] at ht
      exact hapart hkl ht u v)
  let z' : Assignment PV M.Point := fun c i => g' c (.inr i)
  let near : Lift (X := X) Q PV := fun c i => f c (.inr i)
  have hnear : Valid R Q near ∧ Maximal R Q near := by
    apply (good_iff R Q near).mpr
    intro c e x y
    exact (good_iff R Q f).mp hf c e (.inr x) (.inr y)
  have hsolve := keep_after_copied_move H p ls I hv M P hp extra hc he hs hinj ha o ho done hb hprefix hP
    hExtra pre hpre g near hnear hmatch z hm z' (fun c e x y => hcol c e (.inr x) (.inr y))
  let C := projectedComparison H ls I hv M p c
  let J := projectedComparison H ls I hv M p d
  apply (StandardProjectedGuardAlgebra.exact H p ls Q M k l (projectedNetwork H ls I hv F M).constraints
    ⟨C.s,C.left⟩ ⟨C.t,C.right⟩ ⟨J.s,J.left⟩ ⟨J.t,J.right⟩ D K a b).mpr
  refine ⟨z',hsolve,?_,?_,?_,?_⟩
  · have h := hleft.1
    change Less H p ls Q M k (at_copy M z' lx.packed.left.val)
      (terminalPoint H p ls Q M lab f term lx.packed true) at h
    rw [lx.left_eq,hl] at h
    exact h
  · have h := hleft.2
    change Less H p ls Q M k (terminalPoint H p ls Q M lab f term lx.packed false)
      (at_copy M z' lx.packed.right.val) at h
    rw [lx.right_eq,hl] at h
    exact h
  · have h := hright.1
    change Less H p ls Q M l (at_copy M z' ly.packed.left.val)
      (terminalPoint H p ls Q M lab f term ly.packed true) at h
    rw [ly.left_eq,hr] at h
    exact h
  · have h := hright.2
    change Less H p ls Q M l (terminalPoint H p ls Q M lab f term ly.packed false)
      (at_copy M z' ly.packed.right.val) at h
    rw [ly.right_eq,hr] at h
    exact h

end Place

end NspFormalization.StandardNativeProductExactPlacement
