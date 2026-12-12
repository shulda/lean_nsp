import NspFormalization.StandardProjectedGuardCorners

namespace NspFormalization.StandardProjectedProperGuardAlignment

open Cslib.Complexity BinaryExtraction AgeExtensionSchedule ActualCutForest
open HierarchicalProjectionReadout HierarchicalCopiedAge PrefixProjectedAge
open StandardHierarchyPrefix StandardProjectedGuardCorners ProjectedOwnerReadout
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Grouped Lift)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (idx : CutIndex.Kind A)
variable {d : Nat} (ls : Fin d → Level (A := A))
variable {bands : (restrict H (fun q => ∃ i, ls i = q)).Rank → Nat}
variable (P : Scheme S bands) (M : Model.{0,v,0} (copyLanguage P A))
variable {E W : Copy P → Type v} {m : Nat} (label : Sigma (Grouped P W) → Fin m)
variable (g : Assignment W M.Point) (term : Assignment E M.Point)
local notation "R" => restrict H (fun q => ∃ i, ls i = q)
local notation "cut" => H.rep idx
local notation "p" => (some idx : Level (A := A))

/-- The projected near witness supplies participation in a component and
    reads to its selected parent representative, together with the corner order. -/
structure Near {i : Fin m} (r : Request H p ls P label (E := E) i)
    (near : Part R P M cut) : Prop where
  left_self : Together H p ls P M r.component (point H ls P M g r.left) (point H ls P M g r.left)
  right_self : Together H p ls P M r.component (point H ls P M g r.right) (point H ls P M g r.right)
  left_read : Read R P M cut (point H ls P M g r.left) near.val
  right_read : Read R P M cut (point H ls P M g r.right) near.val
  terminal_sign : Less H p ls P M r.component (point H ls P M term r.first) (point H ls P M term r.second) ∨
    Less H p ls P M r.component (point H ls P M term r.second) (point H ls P M term r.first)
  corner_order : Less H p ls P M r.component (point H ls P M term r.second) (point H ls P M term r.first) ∨
    Less H p ls P M r.component (point H ls P M g r.left) (point H ls P M g r.right)

variable {i j : Fin m}
variable (left : Request H (some idx) ls P label (E := E) i)
variable (right : Request H (some idx) ls P label (E := E) j)
variable (nearL nearR : Part (restrict H (fun q => ∃ i, ls i = q)) P M (H.rep idx))
variable (partL : Nonempty (SafeParentChart.ParentMap (H.rep idx).invariant left.first.1.1))
variable (partR : Nonempty (SafeParentChart.ParentMap (H.rep idx).invariant right.first.1.1))

/-- A single ambient motion of the proper parent pair suffices for both
    guard requests. The subsequent lift keeps the complete diagram of each
    of the two subframes. -/
theorem lift_parent_pair (ha : ExactAge R P M) (hb : ∀ i, Before (ls i) p)
    (hE : FiniteFamily E) (hW : FiniteFamily W)
    (hL : Near H idx ls P M label g term left nearL) (hR : Near H idx ls P M label g term right nearR)
    (horbit : ∃ a : Relabelling M.palette,
      (ownerAction R P M ha cut).act a (owner R P M ha cut nearL) =
        owner R P M ha cut ⟨point H ls P M term left.first,partL⟩ ∧
      (ownerAction R P M ha cut).act a (owner R P M ha cut nearR) =
        owner R P M ha cut ⟨point H ls P M term right.first,partR⟩) :
    ∃ f : Lift (X := X) P (fun c => E c ⊕ W c), Valid R P f ∧ Maximal R P f ∧
      (∀ c e x y, pairProject R (copyLabels P c) (copyLabels P e) (f c (.inr x)) (f e (.inr y)) =
        M.colour c e (g c x) (g e y)) ∧
      (∀ c e x y, pairProject R (copyLabels P c) (copyLabels P e) (f c (.inl x)) (f e (.inl y)) =
        M.colour c e (term c x) (term e y)) ∧
      Nonempty (LiftedGuard H p ls P label left f) ∧ Nonempty (LiftedGuard H p ls P label right f) := by
  let picks (b : ULift.{v} Bool) : Part R P M cut := if b.down then nearL else nearR
  let prescribed (b : ULift.{v} Bool) : Sigma E := if b.down then left.first else right.first
  have part (b : ULift.{v} Bool) : Nonempty (SafeParentChart.ParentMap (cut).invariant (prescribed b).1.1) := by
    obtain ⟨b⟩ := b
    cases b
    · exact partR
    · exact partL
  obtain ⟨a,hleft,hright⟩ := horbit
  have whole_orbit : ∃ b : Relabelling M.palette, ∀ e : ULift.{v} Bool,
      (ownerAction R P M ha cut).act b (owner R P M ha cut (picks e)) =
        owner R P M ha cut (target H ls P M cut term prescribed part e) := by
    refine ⟨a,?_⟩
    rintro ⟨e⟩
    cases e
    · exact hright
    · exact hleft
  obtain ⟨f,hv,hm,hw,ht,hreads⟩ := align_and_lift H ls P M cut ha term g picks prescribed part hE hW whole_orbit
  exact ⟨f,hv,hm,hw,ht,
    lift_parent_aligned_guard H p ls P M label left f g term hb hw ht hL.left_self hL.right_self
      (hreads ⟨true⟩ _ _ hL.left_read) (hreads ⟨true⟩ _ _ hL.right_read) hL.terminal_sign hL.corner_order,
    lift_parent_aligned_guard H p ls P M label right f g term hb hw ht hR.left_self hR.right_self
      (hreads ⟨false⟩ _ _ hR.left_read) (hreads ⟨false⟩ _ _ hR.right_read) hR.terminal_sign hR.corner_order⟩

end NspFormalization.StandardProjectedProperGuardAlignment
