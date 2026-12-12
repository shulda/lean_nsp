import NspFormalization.StandardNativeProductProjectedGuard
import NspFormalization.StandardProjectedRootGuardOrder

namespace NspFormalization.StandardNativeRootProductObstruction

open AgeExtensionSchedule HierarchicalProjectionReadout StandardHierarchyPrefix
open StandardIndexEncoding StandardRowQueries StandardNativeProductCorner StandardNativeProductProjection
open HierarchicalCopiedAge StandardProjectedGuardCorners StandardProjectedRootGuardOrder
open ProjectedGuardObstruction AlternatingGuardCopy AlternatingWalks Cslib.Complexity
open SafeBandProjectedAge (Copy copyLanguage copy_finite projected_finite)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}

variable (H : Hierarchy hom normal nonhard) {n : Nat} (ls : Fin n → Level (A := A))
variable (hb : ∀ i, Before (ls i) none)
variable (I : Packet A) (hv : valid (n+2) (I.1 ++ I.2) = true)
variable (M : Model.{0,v,0} (copyLanguage (Scheme H ls I) A))
variable (ha : ExactAge (StandardPrefixCopyScheme.Selected H ls) (Scheme H ls I) M)
variable (k l : Component H none) (c e : Copy (Scheme H ls I))

local notation "Q" => Scheme H ls I
local notation "R" => StandardPrefixCopyScheme.Selected H ls
local notation "D" => parentOrder H ls hb Q M ha k c
local notation "E" => parentOrder H ls hb Q M ha l e

/-- Root terminals sharing a chart can use disjoint windows in the actual order. -/
def Apart (a : (D).Pair) (b : (E).Pair) : Prop :=
  ∀ (x : M.Point c) (y : M.Point e), (x = a.val.1 ∨ x = a.val.2) →
    (y = b.val.1 ∨ y = b.val.2) → Together H none ls Q M l ⟨c,x⟩ ⟨e,y⟩ →
      Less H none ls Q M l ⟨c,x⟩ ⟨e,y⟩

variable (F : List (BinaryConstraint A (StandardNativeRowSemantics.RowVar I)))
variable (left right : Comparison I)

local notation "apart" => Apart H ls hb I M ha k l c e
local notation "N" => projectedNetwork H ls I hv F M
local notation "G" => ListGuard.holds (StandardNativeProductProjectedGuard.guard H none ls I hv M F left right k l) D E

/-- The two calibrated corners of an incompatible root product would give
    pp NAE using a single alternating step over the unique parent. -/
theorem no_incompatible
    (hcount : Countable (Sigma M.Point))
    (homM : ∀ J : Copy Q → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (ck : c.1 = StandardNativeDisplayUniformOrientation.refSort H none k)
    (el : e.1 = StandardNativeDisplayUniformOrientation.refSort H none l)
    (ten : ∀ a b, apart a b → (D).terminals.bit a = true → (E).terminals.bit b = false → G a b)
    (zeroOne : ∀ a b, apart a b → (D).terminals.bit a = false → (E).terminals.bit b = true → G a b)
    (hbad : ¬ ∃ g : (N).Solution, (projectedComparison H ls I hv M none left).Holds g.val ∧
      (projectedComparison H ls I hv M none right).Holds g.val) : False := by
  classical
  let : Finite (Copy Q) := copy_finite Q
  let : Countable (Sigma M.Point) := hcount
  let colours (s t : Copy Q) : Finite (M.palette.Colour s t) := projected_finite s.1 t.1
  let points (s : Copy Q) : Countable (M.Point s) :=
    Function.Injective.countable (f := Sigma.mk s) (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
  obtain ⟨seed,_,_⟩ := reference_pair_after H ls hb Q M ha k c homM ck [] true
  let o := seed.val.1
  let : Nonempty (Sigma M.Point) := ⟨⟨c,o⟩⟩
  let step (_ _ : Unit) : Prop := True
  have walk : Walk step step ((D).parent o) 1 ((D).parent o) := .cons () trivial trivial (.nil _)
  have corners : Corners (D).terminals (E).terminals G apart step step := by
    refine ⟨fun a b _ => ten a b,fun a b _ => zeroOne a b,?_,?_,?_,?_⟩
    · intro a b h x y hx hy ht
      exact h x y hx.symm hy ht
    · intro a b h x y hx hy ht
      exact h x y hx hy.symm ht
    · rintro ⟨⟩ bit
      obtain ⟨a,ha',_⟩ := reference_pair_after H ls hb Q M ha k c homM ck [] bit
      exact ⟨a,rfl,ha'⟩
    · rintro a a' ⟨⟩ bit
      let pins : List (Sigma M.Point) := [⟨c,a.val.1⟩,⟨c,a.val.2⟩,⟨c,a'.val.1⟩,⟨c,a'.val.2⟩]
      obtain ⟨b,hb',hpins⟩ := reference_pair_after H ls hb Q M ha l e homM el pins bit
      refine ⟨b,rfl,hb',?_,?_⟩
      · rintro x y (rfl | rfl) hy ht <;> exact hpins _ (by simp [pins]) y hy ht
      · rintro x y (rfl | rfl) hy ht <;> exact hpins _ (by simp [pins]) y hy ht
  have forbid : ∀ a b, G a b → (D).terminals.bit a = true → (E).terminals.bit b = true → False :=
    StandardNativeProductProjectedGuard.forbid H none ls I hv M hb F left right ha D E k l
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) hbad
  have obstruction := @ProjectedGuardObstruction.obstruction _ _ _ _ _ _ _ D E G apart step step
    inferInstance points colours homM corners forbid
    ((StandardNativeProductProjectedGuard.guard H none ls I hv M F left right k l).closed D E)
    o (reference_triple H ls hb Q M ha k c homM ck o) 1 (by decide) walk walk
  exact @StandardNonhard.no_nae _ _ M.palette inferInstance colours inferInstance
    (HierarchicalListReduction.projected_nonhard R Q M ha)
    (fun _ => relocates_of_homogeneous homM) obstruction

end NspFormalization.StandardNativeRootProductObstruction
