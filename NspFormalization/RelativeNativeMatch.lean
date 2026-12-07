import NspFormalization.TernaryObstructionTransport
import NspFormalization.RelativeSupportOrbits

namespace NspFormalization.RelativeNativeMatch
noncomputable section
open BinaryExtraction RelativeOperations CoordinateCharts CutGeometry
open FinitaryImplications FinitarySiteTransport FinitaryOwnerTransport
open RelativeKernelGlobalization RelativeMatchedStabilizers
open TernaryObstructionTransport
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {Y : Type y} {B : Palette Unit (fun _ => Y)}
variable (Q : Coordinate A s B) (E : Setoid Y) (o : Y)
variable (r t : B.Colour () ()) (hne : r ≠ t)
local notation "LC" => classClone Q E o
local notation "W" => classWord E o r t hne
local notation "LS" => LocalSite E o r t hne
local notation "F" => RelativeKernelGlobalization.forget E o r t hne

/-- Two sites in the actual selected class have the same parent. -/
theorem parent_related (x y : LS) : E.r (F x).val.1 (F y).val.1 :=
  E.iseqv.trans (E.iseqv.symm x.val.1.property) y.val.1.property

/-- Both actual states occur, as witnessed by the first straight corner. -/
theorem actual_test (U : FinitaryImplications.Witness LC W (opposite W)) :
    Nonempty (Test W) := by
  obtain ⟨x,y,_,hx,hy⟩ := U.first_corner
  exact ⟨⟨x,y,hx,hy⟩⟩

/-- Transfer the deletion pins without choosing a particular witness. -/
theorem transfer_pins (b : BooleanTerms.Op (Fin 3)) (M : Finset (Triple W))
    [DecidableEq (Triple W)] (u : Triple W)
    (g g' : Operation (fun _ : Unit => CutClass E o) 3)
    (hg : (LC).allowed 3 g) (hg' : (LC).allowed 3 g')
    (hrest : ∀ z ∈ M.erase u, Hits W b g z)
    (hbits : ∀ z ∈ M, state (FinitarySiteTransport.op LC W g' hg' z) =
      state (FinitarySiteTransport.op LC W g hg z)) :
    ∀ z ∈ M.erase u, Hits W b g' z := by
  intro z hz
  exact (hits_iff W LC b hg' z).mpr
    ((hbits z (Finset.mem_erase.mp hz).2).trans ((hits_iff W LC b hg z).mp (hrest z hz)))

variable (hE : ColourInvariant (B.colour () ()) E)
variable (inside : ∀ z : Global r t hne, E.r z.val.1 z.val.2)
variable (ht : (full A).EdgeTransitive)

include hE inside ht in
/-- A deletion witness has the same refined ambient stabilizer at the
    two output sites. The parent is retained by the actual class lift. -/
theorem deletion_refined (b : BooleanTerms.Op (Fin 3))
    [DecidableEq (Triple W)] (M : Finset (Triple W)) (hM : MinimalBad W LC b M)
    (x y : Triple W) (hx : x ∈ M) (hy : y ∈ M) (hxy : x ≠ y)
    (hre : Recurrent LC W)
    (U : FinitaryImplications.Witness LC W (opposite W))
    (V : FinitaryImplications.Witness LC (opposite W) W)
    (g : Operation (fun _ : Unit => CutClass E o) 3) (hg : (LC).allowed 3 g)
    (hrest : ∀ z ∈ M.erase y, Hits W b g z) :
    ∀ k : Relabelling A,
      RefinedFix Q E r t hne k (F (FinitarySiteTransport.op LC W g hg x)) ↔
      RefinedFix Q E r t hne k (F (FinitarySiteTransport.op LC W g hg y)) := by
  let z : LS := FinitarySiteTransport.op LC W g hg x
  let w : LS := FinitarySiteTransport.op LC W g hg y
  have hm : ∀ a : FinitarySiteTransport.Action LC,
      (kernel LC W).r (FinitarySiteTransport.act LC W a z) z ↔
      (kernel LC W).r (FinitarySiteTransport.act LC W a w) w :=
    matched_deletion W LC b M hM x y hx hy hxy
      (Q.class_edge_transitive E o hE ht) (actual_test Q E o r t hne U) hre U V g hg hrest
  exact lift_matched Q E hE o r t hne inside ht z w hm

end
end NspFormalization.RelativeNativeMatch

namespace NspFormalization.RelativeNativeMatch
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern RelativeSupportAssembly NativeBottomFamily RelativeBottomSites RelativeLowerSlices
open RelativePatternPackaging RelativeSupportOrbits RelativeKernelGlobalization
open TernaryObstructionTransport
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : ∀ t, Data A t) (p : ExternalPair (D s)) (hi : Infinite (X s))
variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (href : Refines (D s).cut E)
variable (r : ParentRead D hi ht hf E hE href) (L : Pattern (D s) hi)
variable (a : X s)
local notation "H" => Data.higherCut (D s) E
local notation "o" => Coordinate.value (Data.coord (D s)) a
local notation "Q" => Data.coord (D s)
local notation "LC" => classClone (Data.coord (D s)) H o
local notation "word" => classWord H o (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "LS" => LocalSite H o (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "F" => RelativeKernelGlobalization.forget H o (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "OD" => OwnerDomain (D s) p
local notation "par" => parentValue D p hi ht hf E hE href r
local notation "pts" => supportPoint D p hi ht hf L
local notation "inv" => Data.higherCut_invariant (D s) E href hE

/-- The two actual output supports agree in order or are exact reversals. -/
def Compared (x y : OD) : Prop :=
  Agrees L p x y ∨ (L.size = 2 ∧ ∀ i, pts x i = pts y (reverseIndex i))

/-- The common support theorem applies to any two local sites with
    matching refined stabilizers. Parent equality is automatic. -/
theorem compare_local (common : CommonSupport D p hi ht hf E hE href r L)
    (x y : LS) (hm : Matched D p E (F x) (F y)) :
    Compared D p hi ht hf L (F x) (F y) := by
  have hp : par (F x) = par (F y) :=
    (parentValue_kernel D p hi ht hf E hE href r (F x) (F y)).mpr
      (parent_related H o (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p) x y)
  exact common.ordered_match (F x) (F y) hp hm


omit [∀ t r, Finite (A.Colour t r)] in
/-- The refined fix predicate from the actual class lift is the native
    parent-refined stabilizer predicate. -/
theorem native_match_of_refined (x y : LS)
    (hm : ∀ k : Relabelling A,
      RelativeMatchedStabilizers.RefinedFix Q H (ownerFirst (D s) p) (ownerSecond (D s) p)
        (read_distinct (D s) p) k (F x) ↔
      RelativeMatchedStabilizers.RefinedFix Q H (ownerFirst (D s) p) (ownerSecond (D s) p)
        (read_distinct (D s) p) k (F y)) :
    Matched D p E (F x) (F y) := hm

/-- Compare actual local outputs given their refined fix predicates. -/
theorem compare_refined (common : CommonSupport D p hi ht hf E hE href r L)
    (x y : LS)
    (hm : ∀ k : Relabelling A,
      RelativeMatchedStabilizers.RefinedFix Q H (ownerFirst (D s) p) (ownerSecond (D s) p)
        (read_distinct (D s) p) k (F x) ↔
      RelativeMatchedStabilizers.RefinedFix Q H (ownerFirst (D s) p) (ownerSecond (D s) p)
        (read_distinct (D s) p) k (F y)) :
    Compared D p hi ht hf L (F x) (F y) :=
  compare_local D p hi ht hf E hE href r L a common x y (native_match_of_refined D p E a x y hm)


end
end NspFormalization.RelativeNativeMatch
