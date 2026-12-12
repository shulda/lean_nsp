import NspFormalization.ProjectedListGuard
import NspFormalization.StandardProjectedGuardOrder

namespace NspFormalization.StandardProjectedGuardAlgebra

open AgeExtensionSchedule HierarchicalProjectionReadout SafeBandCorrespondence
open StandardHierarchyPrefix StandardNativeRowReadout
open HierarchicalCopiedAge PrefixProjectedAge
open StandardProjectedGuardMotion StandardProjectedGuardCorners
open ProjectedGuardObstruction Cslib.Complexity
open SafeBandProjectedAge (Scheme Copy copyLanguage)

universe v a b
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A))
variable {bands : (restrict H (fun q => ∃ i, ls i = q)).Rank → Nat}
variable (P : Scheme S bands) (M : Model.{0,v,0} (copyLanguage P A))
variable (hb : ∀ i, Before (ls i) p)
variable (ha : ExactAge (restrict H (fun q => ∃ i, ls i = q)) P M)
variable {W : Copy P → Type v} {s t : Copy P}
variable (k l : Component H p)
variable (F : List (BinaryConstraint M.palette W))
variable (x y z w : Sigma W)

/-- Add two strict comparison spokes per terminal pair to the projected lists of J. -/
def guard : ListGuard M.palette W s t where
  constraints := F
  firstLeft := ⟨x.1,x.2,lessList H p ls P M k x.1 s⟩
  secondLeft := ⟨y.1,y.2,fun c => lessList H p ls P M k s y.1 (M.palette.converse _ _ c)⟩
  firstRight := ⟨z.1,z.2,lessList H p ls P M l z.1 t⟩
  secondRight := ⟨w.1,w.2,fun c => lessList H p ls P M l t w.1 (M.palette.converse _ _ c)⟩

variable {U : Type a} {V : Type b}
variable (D : ParentOrder M.palette s U) (E : ParentOrder M.palette t V)

theorem exact (a : D.Pair) (b : E.Pair) :
    (guard H p ls P M k l F x y z w).holds D E a b ↔
      ∃ g : Assignment W M.Point, (∀ c ∈ F, c.Holds g) ∧
        Less H p ls P M k (point H ls P M g x) ⟨s,a.val.1⟩ ∧
        Less H p ls P M k ⟨s,a.val.2⟩ (point H ls P M g y) ∧
        Less H p ls P M l (point H ls P M g z) ⟨t,b.val.1⟩ ∧
        Less H p ls P M l ⟨t,b.val.2⟩ (point H ls P M g w) := by
  constructor
  · rintro ⟨g,hg,hx,hy,hz,hw⟩
    refine ⟨g,hg,hx,?_,hz,?_⟩
    · change lessList H p ls P M k s y.1 (M.palette.converse _ _ (M.palette.colour _ _ (g _ y.2) a.val.2)) at hy
      rw [← M.palette.colour_converse] at hy
      exact hy
    · change lessList H p ls P M l t w.1 (M.palette.converse _ _ (M.palette.colour _ _ (g _ w.2) b.val.2)) at hw
      rw [← M.palette.colour_converse] at hw
      exact hw
  · rintro ⟨g,hg,hx,hy,hz,hw⟩
    refine ⟨g,hg,hx,?_,hz,?_⟩
    · change lessList H p ls P M k s y.1 (M.palette.converse _ _ (M.palette.colour _ _ (g _ y.2) a.val.2))
      rw [← M.palette.colour_converse]
      exact hy
    · change lessList H p ls P M l t w.1 (M.palette.converse _ _ (M.palette.colour _ _ (g _ w.2) b.val.2))
      rw [← M.palette.colour_converse]
      exact hw

include hb ha in
theorem forbid
    (hd : ∀ q, D.lessList q ↔ lessList H p ls P M k s s q)
    (he : ∀ q, E.lessList q ↔ lessList H p ls P M l t t q)
    (hbad : ¬ ∃ g : Assignment W M.Point, (∀ c ∈ F, c.Holds g) ∧
      Less H p ls P M k (point H ls P M g x) (point H ls P M g y) ∧
      Less H p ls P M l (point H ls P M g z) (point H ls P M g w))
    (a : D.Pair) (b : E.Pair) (h : (guard H p ls P M k l F x y z w).holds D E a b)
    (ha' : D.terminals.bit a = true) (hb' : E.terminals.bit b = true) : False := by
  obtain ⟨g,hg,hx,hy,hz,hw⟩ := (exact H p ls P M k l F x y z w D E a b).mp h
  have hleft : Less H p ls P M k ⟨s,a.val.1⟩ ⟨s,a.val.2⟩ := (hd _).mp ((D.bit_true a).mp ha')
  have hright : Less H p ls P M l ⟨t,b.val.1⟩ ⟨t,b.val.2⟩ := (he _).mp ((E.bit_true b).mp hb')
  exact hbad ⟨g,hg,
    StandardProjectedGuardOrder.projected_less_trans H p ls hb P M ha k hx
      (StandardProjectedGuardOrder.projected_less_trans H p ls hb P M ha k hleft hy),
    StandardProjectedGuardOrder.projected_less_trans H p ls hb P M ha l hz
      (StandardProjectedGuardOrder.projected_less_trans H p ls hb P M ha l hright hw)⟩

end NspFormalization.StandardProjectedGuardAlgebra
