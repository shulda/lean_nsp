import NspFormalization.RelativeSupportAssembly
import NspFormalization.RelativeNativeTransport

set_option maxHeartbeats 1000000
set_option maxRecDepth 2000

namespace NspFormalization.RelativeMatchedStabilizers
noncomputable section
open BinaryExtraction RelativeOperations CoordinateCharts CutGeometry
open FinitaryImplications FinitarySiteTransport FinitaryOwnerTransport
open RelativeKernelGlobalization RelativeSiteRecurrence RelativeNativeTransport
open TransportReturns TransportWitnessImage
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {Y : Type y} {B : Palette Unit (fun _ => Y)}
variable (Q : Coordinate A s B) (E : Setoid Y) (hE : ColourInvariant (B.colour () ()) E) (o : Y)
variable (r t : B.Colour () ()) (hne : r ≠ t)
local notation "L" => classClone Q E o
local notation "W" => classWord E o r t hne
local notation "LS" => LocalSite E o r t hne
local notation "OD" => Global r t hne
local notation "F" => forget E o r t hne
local notation "ACT" => globalAction Q r t hne
local notation "PH" => parentHom Q E hE r t hne
local notation "AK" => ambientKernel Q r t hne

/-- The actual ambient stabilizer of a kernel class refined by its parent. -/
def RefinedFix (g : Relabelling A) (z : OD) : Prop :=
  (AK).r ((ACT).act g z) z ∧ E.r ((ACT).act g z).val.1 z.val.1

/-- A local site, viewed globally, lies over the selected actual parent. -/
theorem parent_forget (z : LS) : (PH) (F z) = Quotient.mk E o :=
  (toFibre Q E hE o r t hne z).property

include hE in
/-- Fixing the parent-refined class forces membership of the real class stabilizer. -/
theorem parent_of_fix (g : Relabelling A) (z : LS) (h : RefinedFix Q E r t hne g (F z)) :
    (parentAction Q E hE).act g (Quotient.mk E o) = Quotient.mk E o := by
  have he : (PH) ((ACT).act g (F z)) = (PH) (F z) := Quotient.sound h.2
  rw [(PH).equivariant, parent_forget Q E hE o r t hne z] at he
  exact he

/-- Restricting the real class stabilizer and then forgetting the local class
    is exactly the original action on the owner domain. -/
theorem forget_classAction (g : ClassStabilizer Q E hE o) (z : LS) :
    F (FinitarySiteTransport.act L W (classAction Q E hE o g) z) = (ACT).act g.val (F z) := by
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg Subtype.val (class_action_eq Q E hE o g z.val.1)
  · exact congrArg Subtype.val (class_action_eq Q E hE o g z.val.2)

variable (inside : ∀ z : Global r t hne, E.r z.val.1 z.val.2) (ht : (full A).EdgeTransitive)

include hE inside ht in
/-- On the real parent stabilizer the two fix predicates are exactly equivalent. -/
theorem fix_iff_local (g : ClassStabilizer Q E hE o) (z : LS) :
    RefinedFix Q E r t hne g.val (F z) ↔
      (kernel L W).r (FinitarySiteTransport.act L W (classAction Q E hE o g) z) z := by
  let z' : LocalSite E o r t hne := FinitarySiteTransport.act L W (classAction Q E hE o g) z
  have hforget : F z' = (ACT).act g.val (F z) := forget_classAction Q E hE o r t hne g z
  have hk : (localKernel Q E o r t hne).r z' z ↔ (AK).r (F z') (F z) :=
    localKernel_iff Q E hE o r t hne inside ht z' z
  have hp : E.r ((ACT).act g.val (F z)).val.1 (F z).val.1 := by
    apply Quotient.exact
    change (PH) ((ACT).act g.val (F z)) = (PH) (F z)
    rw [(PH).equivariant, parent_forget Q E hE o r t hne z]
    exact g.property
  change RefinedFix Q E r t hne g.val (F z) ↔ (localKernel Q E o r t hne).r z' z
  constructor
  · intro h
    apply hk.mpr
    rw [hforget]
    exact h.1
  · intro h
    refine ⟨?_,hp⟩
    rw [← hforget]
    exact hk.mp h

include hE inside ht in
/-- Equal local class stabilizers imply equal refined stabilizers in the
    whole ambient group, not just in the abstract local quotient action. -/
theorem lift_matched (x y : LS)
    (matched : ∀ g : FinitarySiteTransport.Action L,
      (kernel L W).r (FinitarySiteTransport.act L W g x) x ↔
      (kernel L W).r (FinitarySiteTransport.act L W g y) y) :
    ∀ g : Relabelling A, RefinedFix Q E r t hne g (F x) ↔ RefinedFix Q E r t hne g (F y) := by
  intro g
  constructor
  · intro hx
    let a : ClassStabilizer Q E hE o := ⟨g,parent_of_fix Q E hE o r t hne g x hx⟩
    exact (fix_iff_local Q E hE o r t hne inside ht a y).mpr
      ((matched (classAction Q E hE o a)).mp ((fix_iff_local Q E hE o r t hne inside ht a x).mp hx))
  · intro hy
    let a : ClassStabilizer Q E hE o := ⟨g,parent_of_fix Q E hE o r t hne g y hy⟩
    exact (fix_iff_local Q E hE o r t hne inside ht a x).mpr
      ((matched (classAction Q E hE o a)).mpr ((fix_iff_local Q E hE o r t hne inside ht a y).mp hy))

/-- Complementing the presentation changes neither actual action nor kernel. -/
theorem opposite_fix_iff (g : FinitarySiteTransport.Action L) (y : LS) :
    (kernel L (opposite W)).r (FinitarySiteTransport.act L (opposite W) g (oppositeSite W y)) (oppositeSite W y) ↔
    (kernel L W).r (FinitarySiteTransport.act L W g y) y :=
  opposite_kernel L W (FinitarySiteTransport.act L W g y) y

include hE inside ht in
/-- Same-presentation transport gives equality of the ambient stabilizers. -/
theorem straight_same (U V : FinitaryImplications.Witness L W W) (hUV : Conclusion U V)
    (x y : LS) (hxy : rel U x y) (hs : state x = state y) :
    ∀ g : Relabelling A, RefinedFix Q E r t hne g (F x) ↔ RefinedFix Q E r t hne g (F y) := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := hUV
  exact lift_matched Q E hE o r t hne inside ht x y
    (h x y ⟨saturation_contains _ _ hxy,hs⟩)

include hE inside ht in
/-- Opposite-presentation transport gives the same equality on the original
    ordered pair of colours; the parent is not discarded. -/
theorem straight_opposite (U : FinitaryImplications.Witness L W (opposite W))
    (V : FinitaryImplications.Witness L (opposite W) W) (hUV : Conclusion U V)
    (x y : LS) (hxy : rel U x (oppositeSite W y)) (hs : state x = state (oppositeSite W y)) :
    ∀ g : Relabelling A, RefinedFix Q E r t hne g (F x) ↔ RefinedFix Q E r t hne g (F y) := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := hUV
  apply lift_matched Q E hE o r t hne inside ht x y
  intro g
  exact (h x (oppositeSite W y) ⟨saturation_contains _ _ hxy,hs⟩ g).trans
    (opposite_fix_iff Q E o r t hne g y)

/-- The state is complemented, but the ordered owner edge is unchanged. -/
theorem opposite_state (x : LS) : state (oppositeSite W x) = !state x := by
  cases h : state x
  · exact (state_true (oppositeSite W x)).mpr ((state_false x).mp h)
  · exact (state_false (oppositeSite W x)).mpr ((state_true x).mp h)

include hE inside ht in
/-- Each state has a matched site of the other actual state, with equal
    stabilizers in the ambient group. -/
theorem opposite_match (U : FinitaryImplications.Witness L W (opposite W))
    (V : FinitaryImplications.Witness L (opposite W) W) (hUV : Conclusion U V) (b : Bool) :
    ∃ x y : LS, state x = b ∧ state y = !b ∧
      ∀ g : Relabelling A, RefinedFix Q E r t hne g (F x) ↔ RefinedFix Q E r t hne g (F y) := by
  obtain ⟨x,z,hxz,hx,hz⟩ := rel_branches U b
  let y : LS := unoppositeSite W z
  have hy : oppositeSite W y = z := opposite_unopposite W z
  have hb : state y = !b := by
    have he := opposite_state E o r t hne y
    rw [hy,hz] at he
    simpa only [Bool.not_not] using congrArg Bool.not he.symm
  refine ⟨x,y,hx,hb,?_⟩
  apply straight_opposite Q E hE o r t hne inside ht U V hUV x y
  · rw [hy]; exact hxz
  · rw [hy,hx,hz]

end
end NspFormalization.RelativeMatchedStabilizers

