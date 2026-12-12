import NspFormalization.StandardNativeProductProjection
import NspFormalization.StandardProjectedGuardAlgebra

namespace NspFormalization.StandardNativeProductProjectedGuard

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowReadout StandardNativeProductCorner StandardNativeProductProjection
open HierarchicalProjectionReadout BinaryExtraction Cslib.Complexity AgeExtensionSchedule
open HierarchicalCopiedAge PrefixProjectedAge
open SafeBandGeometry SafeBandCorrespondence
open StandardProjectedGuardMotion StandardProjectedGuardCorners ProjectedGuardObstruction
open SafeBandProjectedAge (Copy copyLabels copyLanguage)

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
variable (hb : ∀ i, Before (ls i) p)

local notation "R" => StandardPrefixCopyScheme.Selected H ls
local notation "Q" => Scheme H ls I
local notation "Wcopy" => Var H ls I hv

include hb in
theorem comparison_of_less (k : Component H p) (e : Comparison I)
    (g : Assignment Wcopy M.Point)
    (h : let c := projectedComparison H ls I hv M p e
         Less H p ls Q M k (point H ls Q M g ⟨c.s,c.left⟩)
           (point H ls Q M g ⟨c.t,c.right⟩)) :
    (projectedComparison H ls I hv M p e).Holds g := by
  let c := projectedComparison H ls I hv M p e
  obtain ⟨x,y,hxy,ho⟩ := h
  obtain ⟨q,hx,hy,_⟩ := (oriented_iff H p k x y).mpr ho
  have hp : SameParent (levelChart H p) x y :=
    ⟨q,(orderedAtlas H p).parent k q _ _ hx,(orderedAtlas H p).parent k q _ _ hy⟩
  have hbefore : ∀ z, (∃ i, ls i = z) → Before z p := by
    rintro z ⟨i,rfl⟩
    exact hb i
  have hvisible := current_parent_visible H p (fun z => ∃ i, ls i = z) hbefore
    (copyLabels Q c.s) (copyLabels Q c.t) hp
  change VisibleAllowed (comparisonList H p I e).allowed (M.colour c.s c.t (g c.s c.left) (g c.t c.right))
  have hcolor : M.colour c.s c.t (g c.s c.left) (g c.t c.right) =
      .inl (A.colour c.s.1 c.t.1 x y) := hxy.symm.trans hvisible
  rw [hcolor]
  exact ⟨x,y,rfl,k,ho⟩


section Guard
attribute [local irreducible] StandardPrefixCopyScheme.scheme PrefixProjectedAge.restrict

variable (F : List (BinaryConstraint A (StandardNativeRowSemantics.RowVar I)))
variable (c d : Comparison I)

local notation "N" => projectedNetwork H ls I hv F M
local notation "C" => projectedComparison H ls I hv M p c
local notation "D'" => projectedComparison H ls I hv M p d

/-- The guarded projection of the common network for the two native comparisons. -/
noncomputable def guard {s t : Copy Q} (k l : Component H p) :
    ListGuard M.palette Wcopy s t :=
  StandardProjectedGuardAlgebra.guard H p ls Q M k l (N).constraints
    ⟨(C).s,(C).left⟩ ⟨(C).t,(C).right⟩ ⟨(D').s,(D').left⟩ ⟨(D').t,(D').right⟩

variable (ha : ExactAge (StandardPrefixCopyScheme.Selected H ls) (Scheme H ls I) M)
variable {U : Type a} {V : Type b}
variable {s t : Copy (Scheme H ls I)}
variable (D : ParentOrder M.palette s U) (E : ParentOrder M.palette t V)

include hb ha in
theorem forbid (k l : Component H p)
    (hd : ∀ q, D.lessList q ↔ lessList H p ls Q M k s s q)
    (he : ∀ q, E.lessList q ↔ lessList H p ls Q M l t t q)
    (hbad : ¬ ∃ g : (N).Solution, (C).Holds g.val ∧ (D').Holds g.val)
    (a : D.Pair) (b : E.Pair) (h : (guard H p ls I hv M F c d k l).holds D E a b)
    (ha' : D.terminals.bit a = true) (hb' : E.terminals.bit b = true) : False := by
  apply StandardProjectedGuardAlgebra.forbid H p ls Q M hb ha k l (N).constraints
    ⟨(C).s,(C).left⟩ ⟨(C).t,(C).right⟩ ⟨(D').s,(D').left⟩ ⟨(D').t,(D').right⟩
    D E hd he _ a b h ha' hb'
  rintro ⟨g,hg,hc,hd'⟩
  exact hbad ⟨⟨g,hg⟩,comparison_of_less H p ls I hv M hb k c g hc,
    comparison_of_less H p ls I hv M hb l d g hd'⟩

end Guard

end NspFormalization.StandardNativeProductProjectedGuard
