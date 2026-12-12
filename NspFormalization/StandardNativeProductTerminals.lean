import NspFormalization.StandardNativeProductMotion
import NspFormalization.StandardProjectedGuardCorners

namespace NspFormalization.StandardNativeProductTerminals

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowReadout StandardNativeRowSemantics StandardNativeRowSignWindow
open StandardNativeProductCorner StandardNativeProductProjection StandardNativeProductMotion
open StandardProjectedGuardCorners Cslib.Complexity BinaryExtraction HierarchicalProjectionReadout
open AgeExtensionSchedule SafeBandCorrespondence HierarchicalCopiedAge PrefixProjectedAge
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Grouped Lift)
open SafeComponentProduct (PairSlots)
open OrderPlacement

universe v

section Frame
variable {S : Type} {X : S → Type v} {s t : S}

/-- A fixed frame keeps all four terminal occurrences, even if the two
    reference sorts coincide. -/
abbrev Frame (s t : S) (u : S) : Type v := PairSlots.{v} s u ⊕ PairSlots.{v} t u

def frame (a : Fin 2 → X s) (b : Fin 2 → X t) : Assignment (Frame s t) X :=
  fun _ => Sum.elim (fun i => unaryAssignment (a i.1) _ i.2)
    (fun i => unaryAssignment (b i.1) _ i.2)

def leftSlot (s t : S) (i : Fin 2) : Sigma (Frame.{v} s t) := ⟨s,.inl (i,⟨⟨rfl⟩⟩)⟩

def rightSlot (s t : S) (i : Fin 2) : Sigma (Frame.{v} s t) := ⟨t,.inr (i,⟨⟨rfl⟩⟩)⟩

theorem finite_frame (s t : S) : FiniteFamily (Frame.{v} s t) :=
  (BooleanCode.copies_finite (refSlot_finite s) 2).sum (BooleanCode.copies_finite (refSlot_finite t) 2)

@[simp] theorem frame_left (a : Fin 2 → X s) (b : Fin 2 → X t) (i : Fin 2) :
    (⟨(leftSlot s t i).1,frame a b _ (leftSlot s t i).2⟩ : Sigma X) = ⟨s,a i⟩ := rfl

@[simp] theorem frame_right (a : Fin 2 → X s) (b : Fin 2 → X t) (i : Fin 2) :
    (⟨(rightSlot s t i).1,frame a b _ (rightSlot s t i).2⟩ : Sigma X) = ⟨t,b i⟩ := rfl

end Frame

section Root

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) {n : Nat} (ls : Fin n → Level (A := A))
variable {bands : (restrict H (fun q => ∃ i, ls i = q)).Rank → Nat} (P : Scheme S bands)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable (hb : ∀ i, Before (ls i) none)
variable {E W : Copy P → Type v} {m : Nat} (label : Sigma (Grouped P W) → Fin m)
variable (g : Assignment W M.Point) (term : Assignment E M.Point)
variable {i : Fin m} (r : Request H none ls P label (E := E) i)
variable (f : Lift (X := X) P (fun c => E c ⊕ W c))

local notation "R" => restrict H (fun q => ∃ i, ls i = q)
local notation "Ksel" => r.component
local notation "LeftPoint" => point H ls P M g r.left
local notation "RightPoint" => point H ls P M g r.right
local notation "FirstPoint" => point H ls P M term r.first
local notation "SecondPoint" => point H ls P M term r.second

include hb in
/-- At the root, a joint lift aligns the two parent coordinates automatically. -/
theorem lift_root_guard
    (hW : ∀ c e x y, pairProject R (copyLabels P c) (copyLabels P e)
      (f c (.inr x)) (f e (.inr y)) = M.colour c e (g c x) (g e y))
    (hE : ∀ c e x y, pairProject R (copyLabels P c) (copyLabels P e)
      (f c (.inl x)) (f e (.inl y)) = M.colour c e (term c x) (term e y))
    (hx : Together H none ls P M Ksel LeftPoint LeftPoint) (hy : Together H none ls P M Ksel RightPoint RightPoint)
    (hterm : Less H none ls P M Ksel FirstPoint SecondPoint ∨ Less H none ls P M Ksel SecondPoint FirstPoint)
    (hcorner : Less H none ls P M Ksel SecondPoint FirstPoint ∨ Less H none ls P M Ksel LeftPoint RightPoint) :
    Nonempty (LiftedGuard H none ls P label r f) := by
  apply lift_parent_aligned_guard H none ls P M label r f g term hb hW hE hx hy
    _ _ hterm hcorner
  · exact ⟨⟨()⟩,rfl,rfl⟩
  · exact ⟨⟨()⟩,rfl,rfl⟩


section RootCross

variable (term : Assignment E M.Point)
variable (f : Lift (X := X) P E)
variable (hread : ∀ c e x y, pairProject (restrict H (fun q => ∃ i, ls i = q)) (copyLabels P c) (copyLabels P e)
      (f c x) (f e y) = M.colour c e (term c x) (term e y))
variable (k : Component H none)
variable (a b : Bool → Sigma E)

include hb hread in
/-- Two ordered pairs in the same root component share its unique chart. -/
theorem root_cross
    (ha : Less H none ls P M k (point H ls P M term (a true)) (point H ls P M term (a false)) ∨
      Less H none ls P M k (point H ls P M term (a false)) (point H ls P M term (a true)))
    (hb' : Less H none ls P M k (point H ls P M term (b true)) (point H ls P M term (b false)) ∨
      Less H none ls P M k (point H ls P M term (b false)) (point H ls P M term (b true)))
    (u w : Bool) : Together H none ls P M k (point H ls P M term (a u)) (point H ls P M term (b w)) := by
  let val (j : Sigma E) := f j.1 j.2
  have self (j l : Sigma E)
      (h : Less H none ls P M k (point H ls P M term j) (point H ls P M term l)) :
      H.Together (atRank H none k) (val j) (val j) ∧ H.Together (atRank H none k) (val l) (val l) := by
    have h' := (less_lift_iff H none ls P M hb k
      (u := point H ls P M term j) (v := point H ls P M term l) (hread _ _ j.2 l.2)).mp h
    obtain ⟨q,hj,hl,_⟩ := (oriented_iff H none k (val j) (val l)).mpr h'
    exact ⟨(together_iff H none k _ _).mp ⟨q,hj,hj⟩,(together_iff H none k _ _).mp ⟨q,hl,hl⟩⟩
  have hpair (p : Bool → Sigma E)
      (h : Less H none ls P M k (point H ls P M term (p true)) (point H ls P M term (p false)) ∨
        Less H none ls P M k (point H ls P M term (p false)) (point H ls P M term (p true)))
      (z : Bool) : H.Together (atRank H none k) (val (p z)) (val (p z)) := by
    cases z
    · exact h.elim (fun h => (self _ _ h).2) (fun h => (self _ _ h).1)
    · exact h.elim (fun h => (self _ _ h).1) (fun h => (self _ _ h).2)
  exact (together_lift_iff H none ls P M hb k
    (u := point H ls P M term (a u)) (v := point H ls P M term (b w))
    (hread _ _ (a u).2 (b w).2)).mpr
    (together_of_same_parent H none (hpair a ha u) (hpair b hb' w) ⟨⟨()⟩,rfl,rfl⟩)

end RootCross

end Root

end NspFormalization.StandardNativeProductTerminals
