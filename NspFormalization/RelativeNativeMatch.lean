import NspFormalization.TernaryObstructionTransport
import NspFormalization.RelativeSupportOrbits
import NspFormalization.RelativeGlobalCancellation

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

namespace NspFormalization.RelativeNativeMatch
noncomputable section
open BinaryExtraction RelativeOperations CoordinateCharts CutGeometry
open FinitaryImplications FinitarySiteTransport FinitaryOwnerTransport
open RelativeKernelGlobalization RelativeMatchedStabilizers RelativeGlobalCancellation
open TernaryObstructionTransport CanonicalCutOperations SupportFibreTransport
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {Y : Type y} {B : Palette Unit (fun _ => Y)}
variable (Q : Coordinate A s B) (E : Setoid Y) (o : Y)
variable (r t : B.Colour () ()) (hne : r ≠ t)
local notation "LC" => classClone Q E o
local notation "W" => classWord E o r t hne
local notation "LS" => LocalSite E o r t hne
local notation "F" => RelativeKernelGlobalization.forget E o r t hne
local notation "OP" => globalOp Q r t hne

variable (hE : ColourInvariant (B.colour () ()) E)
variable (inside : ∀ z : Global r t hne, E.r z.val.1 z.val.2)
variable (ht : (full A).EdgeTransitive)

include inside ht in
/-- Real output comparison for any genuine operation preserving the
    selected class on the diagonal and satisfying the deletion pins
    through its actual class restriction. -/
theorem real_deletion_refined (b : BooleanTerms.Op (Fin 3))
    [DecidableEq (Triple W)] (M : Finset (Triple W)) (hM : MinimalBad W LC b M)
    (x y : Triple W) (hx : x ∈ M) (hy : y ∈ M) (hxy : x ≠ y)
    (hre : Recurrent LC W)
    (U : FinitaryImplications.Witness LC W (opposite W))
    (V : FinitaryImplications.Witness LC (opposite W) W)
    (f : Operation X 3) (hp : ListPreserving A f) (hd : E.r o (Q.induced f () (fun _ => o)))
    (hrest : ∀ z ∈ M.erase y, Hits W b (weakClassInduced Q E o hp hE hd) z) :
    E.r (OP f hp (fun i => F (x i))).val.1 (OP f hp (fun i => F (y i))).val.1 ∧
    ∀ k : Relabelling A,
      RefinedFix Q E r t hne k (OP f hp (fun i => F (x i))) ↔
      RefinedFix Q E r t hne k (OP f hp (fun i => F (y i))) := by
  let g := weakClassInduced Q E o hp hE hd
  have hg : (LC).allowed 3 g := weak_class_local Q E o hp hE hd
  let z : LS := FinitarySiteTransport.op LC W g hg x
  let w : LS := FinitarySiteTransport.op LC W g hg y
  have he (u : Triple W) : F (FinitarySiteTransport.op LC W g hg u) = OP f hp (fun i => F (u i)) :=
    forget_op_agrees Q E o r t hne hp g hg u
      (weak_class_agrees Q E o hp hE hd _) (weak_class_agrees Q E o hp hE hd _)
  have hz : F z = OP f hp (fun i => F (x i)) := he x
  have hw : F w = OP f hp (fun i => F (y i)) := he y
  have hm := deletion_refined Q E o r t hne hE inside ht b M hM x y hx hy hxy hre U V g hg hrest
  rw [← hz,← hw]
  exact ⟨parent_related E o r t hne z w,hm⟩

/-- Choose an actual enhanced deletion witness; it retains all pins not
    deleted, not only the two displayed tests. -/
theorem enhanced_deletion_lift (j : Operation X 2) (hj : ListPreserving A j) (a : X s) (ha : Q.value a = o)
    (hpin : j s (diagonal a) = a)
    (proj : ∀ x y : Global r t hne, state (OP j hj (two x y)) = state x)
    (b : BooleanTerms.Op (Fin 3)) [DecidableEq (Triple W)]
    (M : Finset (Triple W)) (hM : MinimalBad W LC b M) (y : Triple W) (hy : y ∈ M) :
    ∃ (f : Operation X 3) (hp : ListPreserving A f)
      (hd : E.r o (Q.induced (enhance j 2 f) () (fun _ => o))),
      ∀ z ∈ M.erase y, Hits W b (weakClassInduced Q E o (enhance_preserves hj 2 hp) hE hd) z := by
  obtain ⟨g,hg,hrest⟩ := hM.erased y hy
  obtain ⟨f,hp,hd,hbits⟩ := enhanced_lift Q E o r t hne hE j hj a ha hpin proj 2 g hg M.toList
  let g' := weakClassInduced Q E o (enhance_preserves hj 2 hp) hE hd
  have hg' : (LC).allowed 3 g' := weak_class_local Q E o (enhance_preserves hj 2 hp) hE hd
  refine ⟨f,hp,hd,?_⟩
  exact transfer_pins Q E o r t hne b M y g g' hg hg' hrest
    (fun z hz => hbits z (Finset.mem_toList.mpr hz))

end
end NspFormalization.RelativeNativeMatch

namespace NspFormalization.RelativeNativeMatch
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern RelativeSupportAssembly NativeBottomFamily RelativeBottomSites RelativeLowerSlices
open RelativePatternPackaging RelativeSupportOrbits RelativeKernelGlobalization RelativeMatchedStabilizers
open RelativeGlobalCancellation CanonicalCutOperations
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : ∀ t, Data A t) (p : ExternalPair (D s)) (hi : Infinite (X s))
variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (href : Refines (D s).cut E)
variable (r : ParentRead D hi ht hf E hE href) (L : Pattern (D s) hi)
local notation "H" => Data.higherCut (D s) E
local notation "Q" => Data.coord (D s)
local notation "OD" => OwnerDomain (D s) p
local notation "OP" => globalOp (Data.coord (D s)) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "par" => parentValue D p hi ht hf E hE href r
local notation "fixes" => RefinedFix Q H (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)

/-- Compare the native supports at any two genuine ambient outputs, then
    cancel the common injection on their entire typed argument products. -/
theorem cancel_refined (common : CommonSupport D p hi ht hf E hE href r L)
    {n : Nat} {f : Operation X n} (hp : ListPreserving A f)
    (inj : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f))
    (xs ys : Fin n → OD)
    (hparent : (H).r (OP f hp xs).val.1 (OP f hp ys).val.1)
    (hm : ∀ k : Relabelling A, fixes k (OP f hp xs) ↔ fixes k (OP f hp ys)) :
    AlignedInputs D p hi ht hf L xs ys := by
  let x : OD := OP f hp xs
  let y : OD := OP f hp ys
  have he : par x = par y := (parentValue_kernel D p hi ht hf E hE href r x y).mpr hparent
  have hmatch : Matched D p E x y := hm
  have hcmp := common.ordered_match x y he hmatch
  exact cancel_ordered D p hi ht hf L hp inj xs ys hcmp

end
end NspFormalization.RelativeNativeMatch
