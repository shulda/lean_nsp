import NspFormalization.StandardNativeProductProjectedGuard
import NspFormalization.StandardProjectedGuardRightPlacement

namespace NspFormalization.StandardNativeProductObstruction

open ActualCutForest AgeExtensionSchedule HierarchicalProjectionReadout HierarchicalRankCoverage
open StandardHierarchyPrefix StandardIndexEncoding StandardRowQueries
open StandardNativeProductCorner StandardNativeProductProjection
open HierarchicalCopiedAge PrefixProjectedAge PrefixParentOrbitalReturn
open StandardProjectedGuardCorners StandardProjectedGuardOrder StandardProjectedGuardRightPlacement
open ProjectedGuardObstruction AlternatingGuardCopy Cslib.Complexity
open SafeBandProjectedAge (Copy copyLanguage copy_finite projected_finite)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}

variable (idx : CutIndex.Kind A)
variable {n : Nat} (ls : Fin n → Level (A := A)) (hb : ∀ i, Before (ls i) (some idx))
variable (I : Packet A) (hv : valid (n+2) (I.1 ++ I.2) = true)
variable (M : Model.{0,v,0} (copyLanguage (Scheme (allHierarchy hom normal nonhard) ls I) A))
variable (ha : ExactAge (StandardPrefixCopyScheme.Selected (allHierarchy hom normal nonhard) ls)
  (Scheme (allHierarchy hom normal nonhard) ls I) M)
variable (k l : Component (allHierarchy hom normal nonhard) (some idx))
variable (c e : Copy (Scheme (allHierarchy hom normal nonhard) ls I))
variable (hc : Nonempty (SafeParentChart.ParentMap ((allHierarchy hom normal nonhard).rep idx).invariant c.1))
variable (he : Nonempty (SafeParentChart.ParentMap ((allHierarchy hom normal nonhard).rep idx).invariant e.1))

local notation "H" => allHierarchy hom normal nonhard
local notation "p" => (some idx : Level (A := A))
local notation "d" => Hierarchy.rep H idx
local notation "Q" => Scheme H ls I
local notation "R" => StandardPrefixCopyScheme.Selected H ls
local notation "keep" => (fun q => ∃ i, ls i = q)
local notation "D" => parentOrder idx ls hb Q M ha k c hc
local notation "E" => parentOrder idx ls hb Q M ha l e he

/-- Separation is required only when the endpoints occupy the same actual
    ordered chart. Both pairs retain their endpoints when a bit is swapped. -/
def Apart (a : (D).Pair) (b : (E).Pair) : Prop :=
  ∀ (x : M.Point c) (y : M.Point e), (x = a.val.1 ∨ x = a.val.2) →
    (y = b.val.1 ∨ y = b.val.2) → Together H p ls Q M l ⟨c,x⟩ ⟨e,y⟩ →
      Less H p ls Q M l ⟨c,x⟩ ⟨e,y⟩

variable (F : List (BinaryConstraint A (StandardNativeRowSemantics.RowVar I)))
variable (left right : Comparison I)

local notation "apart" => Apart idx ls hb I M ha k l c e hc he
local notation "N" => projectedNetwork H ls I hv F M
local notation "G" => ListGuard.holds (StandardNativeProductProjectedGuard.guard H p ls I hv M F left right k l) D E

/-- Calibrated 10 and 01 extensions of the actual incompatible native
    comparisons would produce pp NAE on the processed prefix. -/
theorem no_incompatible
    (hcount : Countable (Sigma M.Point))
    (homM : ∀ J : Copy Q → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (ck : c.1 = StandardNativeDisplayUniformOrientation.refSort H p k)
    (el : e.1 = StandardNativeDisplayUniformOrientation.refSort H p l)
    (hk : KeepsAncestors H keep d)
    (rho sigma : ParentImage keep Q M ha d c hc → ParentImage keep Q M ha d e he → Prop)
    (rho_move : ∀ g a b, rho a b → rho (parentMove keep Q M ha d c hc g a) (parentMove keep Q M ha d e he g b))
    (sigma_move : ∀ g a b, sigma a b → sigma (parentMove keep Q M ha d c hc g a) (parentMove keep Q M ha d e he g b))
    (rho_nonempty : ∃ a b, rho a b) (sigma_nonempty : ∃ a b, sigma a b)
    (ten : ∀ a b, rho ((D).terminals.parent a) ((E).terminals.parent b) → apart a b →
      (D).terminals.bit a = true → (E).terminals.bit b = false → G a b)
    (zeroOne : ∀ a b, sigma ((D).terminals.parent a) ((E).terminals.parent b) → apart a b →
      (D).terminals.bit a = false → (E).terminals.bit b = true → G a b)
    (hbad : ¬ ∃ g : (N).Solution, (projectedComparison H ls I hv M p left).Holds g.val ∧
      (projectedComparison H ls I hv M p right).Holds g.val) : False := by
  classical
  let : Finite (Copy Q) := copy_finite Q
  let colours (s t : Copy Q) : Finite (M.palette.Colour s t) := projected_finite s.1 t.1
  let : Countable (Sigma M.Point) := hcount
  let points (s : Copy Q) : Countable (M.Point s) :=
    Function.Injective.countable (f := Sigma.mk s) (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
  obtain ⟨a,b,hrho⟩ := rho_nonempty
  obtain ⟨o,ho⟩ := a.property
  let : Nonempty (Sigma M.Point) := ⟨⟨c,o⟩⟩
  obtain ⟨m,hm,hwalk,hreverse⟩ := alternating_return keep Q M ha d c hc homM e he hk
    rho_move sigma_move ⟨a,b,hrho⟩ sigma_nonempty ((D).parent o)
  have corners : Corners (D).terminals (E).terminals G apart rho sigma := by
    refine ⟨ten,zeroOne,?_,?_,reference_pair idx ls hb Q M ha k c hc homM ck,?_⟩
    · intro a b h x y hx hy ht
      exact h x y hx.symm hy ht
    · intro a b h x y hx hy ht
      exact h x y hx hy.symm ht
    · intro a a' q bit
      let pins : List (Sigma M.Point) := [⟨c,a.val.1⟩,⟨c,a.val.2⟩,⟨c,a'.val.1⟩,⟨c,a'.val.2⟩]
      obtain ⟨b,hbq,hb,hpins⟩ := reference_pair_after idx ls hb Q M ha l e he homM el pins q bit
      refine ⟨b,hbq,hb,?_,?_⟩
      · rintro x y (rfl | rfl) hy ht <;> exact hpins _ (by simp [pins]) y hy ht
      · rintro x y (rfl | rfl) hy ht <;> exact hpins _ (by simp [pins]) y hy ht
  have forbid : ∀ a b, G a b → (D).terminals.bit a = true → (E).terminals.bit b = true → False :=
    StandardNativeProductProjectedGuard.forbid H p ls I hv M hb F left right ha D E k l
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) hbad
  have obstruction := @ProjectedGuardObstruction.obstruction _ _ _ _ _ _ _ D E G apart rho sigma
    inferInstance points colours homM corners forbid
    ((StandardNativeProductProjectedGuard.guard H p ls I hv M F left right k l).closed D E)
    o (reference_triple idx ls hb Q M ha k c hc homM ck o) m hm hwalk hreverse
  exact @StandardNonhard.no_nae _ _ M.palette inferInstance colours inferInstance
    (HierarchicalListReduction.projected_nonhard R Q M ha)
    (fun _ => relocates_of_homogeneous homM) obstruction

end NspFormalization.StandardNativeProductObstruction
