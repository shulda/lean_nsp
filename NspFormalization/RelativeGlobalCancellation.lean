import NspFormalization.TernaryObstructionTransport
import NspFormalization.SupportFibreTransport

set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

namespace NspFormalization.RelativeGlobalCancellation
noncomputable section
open BinaryExtraction RelativeOperations CoordinateCharts CutGeometry
open FinitaryImplications FinitarySiteTransport FinitaryOwnerTransport
open RelativeKernelGlobalization SupportFibreTransport
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {Y : Type y} {B : Palette Unit (fun _ => Y)}
variable (Q : Coordinate A s B) (E : Setoid Y) (o : Y)
variable (r t : B.Colour () ()) (hne : r ≠ t)
local notation "LC" => classClone Q E o
local notation "W" => classWord E o r t hne
local notation "LS" => LocalSite E o r t hne
local notation "F" => forget E o r t hne
local notation "OP" => globalOp Q r t hne

/-- Finite local realizability gives a real operation on all displayed
    endpoint tuples and on one diagonal of the actual parent class. -/
theorem finite_lift {n : Nat} (g : Operation (fun _ : Unit => CutClass E o) n)
    (hg : (LC).allowed n g) (tests : List (Fin n → LS)) :
    ∃ (f : Operation X n) (hf : ListPreserving A f),
      E.r o (Q.induced f () (fun _ => o)) ∧
      ∀ z ∈ tests, F (FinitarySiteTransport.op LC W g hg z) = OP f hf (fun i => F (z i)) := by
  let root : CutClass E o := ⟨o,E.iseqv.refl o⟩
  let diag := realInput Q E o (fun _ : Fin n => root)
  let entries (z : Fin n → LS) := [realInput Q E o (fun i => (z i).val.1),
    realInput Q E o (fun i => (z i).val.2)]
  let ps := diag :: tests.flatMap entries
  obtain ⟨f,hf,ha⟩ := hg ps
  have hd : (Q.classChart E o).Agrees diag f g := ha diag (List.mem_cons_self ..)
  have he := realInput_agrees Q E o (fun _ : Fin n => root) hf g hd
  change Q.induced f () (fun _ : Fin n => o) = (g () (fun _ => root)).val at he
  refine ⟨f,hf,he.symm ▸ (g () (fun _ => root)).property,?_⟩
  intro z hz
  have hm₁ : realInput Q E o (fun i => (z i).val.1) ∈ ps :=
    List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨z,hz,by simp [entries]⟩))
  have hm₂ : realInput Q E o (fun i => (z i).val.2) ∈ ps :=
    List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨z,hz,by simp [entries]⟩))
  exact forget_op_agrees Q E o r t hne hf g hg z (ha _ hm₁) (ha _ hm₂)

/-- Composition descends through a coordinate by choosing representatives
    of the inputs once, and using the actual operation on those inputs. -/
theorem coordinate_compose {n m : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (gs : Fin n → Operation X m) (x : Fin m → Y) :
    Q.induced (compose f gs) () x = Q.induced f () (fun i => Q.induced (gs i) () x) := by
  change Q.value (f s (fun i => gs i s (fun j => Q.rep (x j)))) = _
  exact (Q.induced_eq hf (fun i => gs i s (fun j => Q.rep (x j)))).symm

/-- The descended edge operation respects actual composition. -/
theorem global_compose {n m : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (gs : Fin n → Operation X m) (hgs : ∀ i, ListPreserving A (gs i)) (z : Fin m → Global r t hne) :
    OP (compose f gs) (compose_preserves hf hgs) z = OP f hf (fun i => OP (gs i) (hgs i) z) := by
  exact Subtype.ext (Prod.ext (coordinate_compose Q hf gs (fun i => (z i).val.1))
    (coordinate_compose Q hf gs (fun i => (z i).val.2)))

end
end NspFormalization.RelativeGlobalCancellation

namespace NspFormalization.RelativeGlobalCancellation
noncomputable section
open BinaryExtraction RelativeOperations CoordinateCharts CutGeometry
open FinitaryImplications FinitarySiteTransport FinitaryOwnerTransport
open RelativeKernelGlobalization SupportFibreTransport CanonicalCutOperations
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S}

/-- The diagonal of the iterated actual binary encoding is fixed whenever
    the underlying binary operation fixes that diagonal. -/
theorem iterated_diagonal (j : Operation X 2) (a : X s) (h : j s (diagonal a) = a)
    (n : Nat) : iteratedOp j n s (diagonal a) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change j s (two a (iteratedOp j n s (diagonal a))) = a
    rw [ih]
    have he : two a a = (diagonal a : Fin 2 → X s) := by
      funext i; rcases fin2_cases i with rfl | rfl <;> simp [diagonal]
    rw [he,h]

variable {Y : Type y} {B : Palette Unit (fun _ => Y)}
variable (Q : Coordinate A s B) (E : Setoid Y) (o : Y)
variable (r t : B.Colour () ()) (hne : r ≠ t)
local notation "LC" => classClone Q E o
local notation "W" => classWord E o r t hne
local notation "LS" => LocalSite E o r t hne
local notation "F" => forget E o r t hne
local notation "OP" => globalOp Q r t hne

/-- The enhanced operation fixes the actual parent class diagonally; no
    assertion that the original real lift fixes a representative is needed. -/
theorem enhanced_diagonal (hE : ColourInvariant (B.colour () ()) E)
    (j : Operation X 2) (hj : ListPreserving A j) (a : X s) (ha : Q.value a = o)
    (hpin : j s (diagonal a) = a) (n : Nat)
    (f : Operation X (n+1)) (hdiag : E.r o (Q.induced f () (fun _ => o))) :
    E.r o (Q.induced (enhance j n f) () (fun _ => o)) := by
  have hjd : Q.induced j () (fun _ => o) = o := by
    rw [← ha]
    change Q.induced j () (fun i => Q.value (diagonal a i)) = Q.value a
    rw [Q.induced_eq hj (diagonal a),hpin]
  have hid : Q.induced (iteratedOp j n) () (fun _ => o) = o := by
    rw [← ha]
    change Q.induced (iteratedOp j n) () (fun i => Q.value (diagonal a i)) = Q.value a
    rw [Q.induced_eq (iterated_preserves hj n) (diagonal a),iterated_diagonal j a hpin n]
  unfold enhance
  rw [coordinate_compose Q hj]
  have eq : (fun i => Q.induced (two f (iteratedOp j n) i) () (fun _ => o)) =
      two (Q.induced f () (fun _ => o)) o := by
    funext i; rcases fin2_cases i with rfl | rfl <;> simp only [two_zero,two_one,hid]
  rw [eq]
  have he := Coordinate.preserves_cut E hE (Q.induced_preserves hj)
    (fun _ => o) (two (Q.induced f () (fun _ => o)) o) (by
      intro i
      rcases fin2_cases i with rfl | rfl
      · exact hdiag
      · simp only [two_one]
        exact E.iseqv.refl _)
  rw [hjd] at he
  exact he

/-- On the two-colour domain the enhanced operation has the same bit as
    the original operation, provided the common binary encoding projects
    on the first bit. -/
theorem enhanced_state (j : Operation X 2) (hj : ListPreserving A j)
    (proj : ∀ x y : Global r t hne, state (OP j hj (two x y)) = state x)
    (n : Nat) (f : Operation X (n+1)) (hf : ListPreserving A f) (z : Fin (n+1) → Global r t hne) :
    state (OP (enhance j n f) (enhance_preserves hj n hf) z) = state (OP f hf z) := by
  let gs : Fin 2 → Operation X (n+1) := two f (iteratedOp j n)
  have hgs (i : Fin 2) : ListPreserving A (gs i) := by
    rcases fin2_cases i with rfl | rfl
    · exact hf
    · simpa only [gs,two_one] using iterated_preserves hj n
  have eq : (fun i => OP (gs i) (hgs i) z) = two (OP f hf z) (OP (iteratedOp j n) (iterated_preserves hj n) z) := by
    funext i
    rcases fin2_cases i with rfl | rfl
    · rfl
    · simp only [gs,two_one]
  change state (OP (compose j gs) (compose_preserves hj hgs) z) = _
  rw [global_compose Q r t hne hj gs hgs z,eq]
  exact proj _ _

/-- A genuine real enhanced operation agrees in bit with any locally
    realized operation on all given tests. Its restriction is itself an
    allowed actual relative operation. -/
theorem enhanced_lift (hE : ColourInvariant (B.colour () ()) E)
    (j : Operation X 2) (hj : ListPreserving A j) (a : X s) (ha : Q.value a = o)
    (hpin : j s (diagonal a) = a)
    (proj : ∀ x y : Global r t hne, state (OP j hj (two x y)) = state x)
    (n : Nat) (g : Operation (fun _ : Unit => CutClass E o) (n+1))
    (hg : (LC).allowed (n+1) g) (tests : List (Fin (n+1) → LS)) :
    ∃ (f : Operation X (n+1)) (hf : ListPreserving A f)
      (hd : E.r o (Q.induced (enhance j n f) () (fun _ => o))),
      ∀ z ∈ tests,
        state (FinitarySiteTransport.op LC W (weakClassInduced Q E o (enhance_preserves hj n hf) hE hd)
          (weak_class_local Q E o (enhance_preserves hj n hf) hE hd) z) = state (FinitarySiteTransport.op LC W g hg z) := by
  obtain ⟨f,hf,hd,he⟩ := finite_lift Q E o r t hne g hg tests
  let f' := enhance j n f
  have hf' : ListPreserving A f' := enhance_preserves hj n hf
  have hd' := enhanced_diagonal Q E o hE j hj a ha hpin n f hd
  let g' := weakClassInduced Q E o hf' hE hd'
  have hg' := weak_class_local Q E o hf' hE hd'
  refine ⟨f,hf,hd',?_⟩
  intro z hz
  have hh := forget_op_agrees Q E o r t hne hf' g' hg' z
    (weak_class_agrees Q E o hf' hE hd' _) (weak_class_agrees Q E o hf' hE hd' _)
  change state (F (FinitarySiteTransport.op LC W g' hg' z)) = state (F (FinitarySiteTransport.op LC W g hg z))
  rw [hh,he z hz]
  exact enhanced_state Q r t hne j hj proj n f hf _

end
end NspFormalization.RelativeGlobalCancellation
namespace NspFormalization.RelativeGlobalCancellation
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern RelativeSupportAssembly NativeBottomFamily RelativeBottomSites RelativeLowerSlices
open RelativePatternPackaging RelativeSupportOrbits RelativeKernelGlobalization
open CanonicalCutOperations TransportSupportCancellation
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : ∀ t, Data A t) (p : ExternalPair (D s)) (hi : Infinite (X s))
variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable (L : Pattern (D s) hi)
local notation "OD" => OwnerDomain (D s) p
local notation "pts" => supportPoint D p hi ht hf L
local notation "OP" => globalOp (Data.coord (D s)) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)

/-- Read the whole argument product at one support position, retaining
    its actual canonical type. -/
def readWord {n : Nat} (xs : Fin n → OD) (i : Fin L.size) :
    Σ k : InfiniteKind A, Fin n → (pick k.val).Point :=
  ⟨(L.read i).kind,fun j => readOwner (L.read i) p (xs j)⟩

omit [∀ t r, Finite (A.Colour t r)] in
theorem support_op {n : Nat} {f : Operation X n} (hp : ListPreserving A f)
    (xs : Fin n → OD) (i : Fin L.size) :
    pts (OP f hp xs) i = Point.value (pack (fun k : InfiniteKind A => induced (pick k.val) f) (readWord D p hi L xs i)) := by
  change Point.value ⟨(L.read i).kind,readOwner (L.read i) p (OP f hp xs)⟩ = _
  rw [readOwner_op (L.read i) p ht hp]
  rfl

omit [∀ t r, Finite (A.Colour t r)] in
/-- Equality of possibly different typed output positions cancels the
    entire input product, using the common coordinate injection. -/
theorem cancel_positions {n : Nat} {f : Operation X n} (hp : ListPreserving A f)
    (inj : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f))
    (xs ys : Fin n → OD) (i j : Fin L.size)
    (he : pts (OP f hp xs) i = pts (OP f hp ys) j) :
    ∀ a, pts (xs a) i = pts (ys a) j := by
  rw [support_op D p hi ht hf L hp, support_op D p hi ht hf L hp] at he
  have hw := pack_injective (fun k : InfiniteKind A => induced (pick k.val) f) inj (Point.value.inj he)
  intro a
  exact congrArg Point.value (congrArg (atArgument a) hw)

/-- A single permutation (identity or the genuine two-position reversal)
    works for every argument of the two test words. -/
def AlignedInputs {n : Nat} (xs ys : Fin n → OD) : Prop :=
  (∀ a, Agrees L p (xs a) (ys a)) ∨
    (L.size = 2 ∧ ∀ a i, pts (xs a) i = pts (ys a) (reverseIndex i))

omit [∀ t r, Finite (A.Colour t r)] in
theorem cancel_ordered {n : Nat} {f : Operation X n} (hp : ListPreserving A f)
    (inj : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f)) (xs ys : Fin n → OD)
    (h : Agrees L p (OP f hp xs) (OP f hp ys) ∨
      (L.size = 2 ∧ ∀ i, pts (OP f hp xs) i = pts (OP f hp ys) (reverseIndex i))) :
    AlignedInputs D p hi ht hf L xs ys := by
  rcases h with ha | ⟨hs,hr⟩
  · left
    intro a
    apply (agrees_iff_points D p hi ht hf L _ _).mpr
    intro i
    exact cancel_positions D p hi ht hf L hp inj xs ys i i ((agrees_iff_points D p hi ht hf L _ _).mp ha i) a
  · right
    exact ⟨hs,fun a i => cancel_positions D p hi ht hf L hp inj xs ys i (reverseIndex i) (hr i) a⟩

end
end NspFormalization.RelativeGlobalCancellation

