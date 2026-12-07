import NspFormalization.OwnerOrderedCancellation
import NspFormalization.OwnerSiteOrbit

namespace NspFormalization.OwnerOrderedKernel
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction
open OwnerSupportStabilizers CanonicalCutOperations OwnerSiteCoarsening SiteCoarseningWitness
open OwnerSiteOrbit OwnerOrderedCancellation FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations TransportQuotient
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {p : Word A} (Q : Projection p) (D : Cuts Q)
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable [∀ s t, Finite (A.Colour s t)]
variable {b : Bool} (o : StateFibre Q b)
local notation "P" => Point A ht hf
local notation "Z" => NativeSite Q D ht hf o
local notation "W" => OwnerSiteCoarsening.action ht hf
local notation "T" => siteAction ht hf (OwnerSiteOrbit.readPair Q D ht hf o.val)
local notation "K" => nativeKernel Q D ht hf o
local notation "slot" => siteSlot ht hf (OwnerSiteOrbit.readPair Q D ht hf o.val)

def combine (f : Operation X 2) (h : ListPreserving A f) (x y : Z) : Z :=
  nativeOp Q D ht hf o f h (two x y)

/-- The actual operation on the fixed-state orbit commutes with the
    original owner readouts, without a new quotient operation hypothesis. -/
theorem combine_slots (f : Operation X 2) (h : ListPreserving A f) (x y : Z) (i : Fin 2) :
    Combines f (slot i x) (slot i y) (slot i (combine Q D ht hf o f h x y)) := by
  let a := nativeRep Q D ht hf o x
  let b := nativeRep Q D ht hf o y
  let r : Fin 2 → Domain p := two a b
  have hr (j : Fin 2) : OwnerSiteOrbit.readPair Q D ht hf (Q.project (r j)) = (two x y j).val := by
    rcases fin2_cases j with rfl | rfl
    · exact nativeRep_read Q D ht hf o x
    · simpa only [r,two_one] using nativeRep_read Q D ht hf o y
  have ho := nativeOp_read Q D ht hf o f h (two x y) r hr
  change Combines f (x.val i) (y.val i) ((nativeOp Q D ht hf o f h (two x y)).val i)
  rw [← nativeRep_read Q D ht hf o x, ← nativeRep_read Q D ht hf o y, ho]
  rcases fin2_cases i with rfl | rfl
  · change Combines f
      (encode ht hf (leftIndex Q D) (Quotient.mk Q.left a.val.1))
      (encode ht hf (leftIndex Q D) (Quotient.mk Q.left b.val.1))
      (encode ht hf (leftIndex Q D) (Quotient.mk Q.left (f p.s (fun j => (r j).val.1))))
    have he : (fun j => (r j).val.1) = two a.val.1 b.val.1 := by
      funext j
      rcases fin2_cases j with rfl | rfl <;> simp only [r,two_zero,two_one]
    rw [he]
    exact encode_real_combines h (leftIndex Q D) a.val.1 b.val.1
  · simp only [OwnerSiteOrbit.readPair,two_one]
    change Combines f
      (encode ht hf (rightIndex Q D) (Quotient.mk Q.right a.val.2))
      (encode ht hf (rightIndex Q D) (Quotient.mk Q.right b.val.2))
      (encode ht hf (rightIndex Q D) (Quotient.mk Q.right (f p.t (fun j => (r j).val.2))))
    have he : (fun j => (r j).val.2) = two a.val.2 b.val.2 := by
      funext j
      rcases fin2_cases j with rfl | rfl <;> simp only [r,two_zero,two_one]
    rw [he]
    exact encode_real_combines h (rightIndex Q D) a.val.2 b.val.2

theorem combine_preserves (f : Operation X 2) (h : ListPreserving A f) (a b x y : Z)
    (hab : (K).r a b) (hxy : (K).r x y) :
    (K).r (combine Q D ht hf o f h a x) (combine Q D ht hf o f h b y) := by
  apply nativeKernel_preserved Q D ht hf o f h (two a x) (two b y)
  intro j
  rcases fin2_cases j with rfl | rfl
  · exact hab
  · simpa only [two_one] using hxy

/-- The two precise slice classifications remain inputs. They refer to
    actual owner sites and allow a coarsened first slot in the second test. -/
def SliceInputs : Prop :=
  SliceClassification ht hf T K (slot 1) (slot 0) ∧
  ∀ B : Hom T (W), (∀ x, slot 0 x ≤ B x) →
    (∀ x y, B x = B y → slot 1 x = slot 1 y → (K).r x y) →
    SliceClassification ht hf T K B (slot 1)

/-- The ordered support is either a single cut readout (possibly the root)
    or two distinct nonroot ancestors of the original ordered slots. -/
def Ordered (s : Z) : Prop :=
  (∃ d : Hom T (W), ∀ x y, (K).r x y ↔ d x = d y) ∨
  (∃ B : Fin 2 → Hom T (W), (∀ i, slot i s ≤ B i s) ∧
    (∀ x, Function.Injective (fun i => B i x)) ∧
    (∀ x i, B i x ≠ Point.root) ∧
    (∀ x y, (K).r x y ↔ ∀ i, B i x = B i y))

variable [Finite S] [DecidableEq S] [∀ s, Countable (X s)]
variable (hn : ∀ L : S → Type v, TriangleNormal A L)
variable (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hn hh hno in
theorem ordered_of_injection (s : Z) (slice : SliceInputs Q D ht hf o)
    (f : Operation X 2) (h : ListPreserving A f)
    (hi : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f)) :
    Ordered Q D ht hf o s := by
  exact ordered_dichotomy (ht := ht) (hf := hf)
    (site_transitive ht hf _) s (siteGeometry ht hf hn hh hno _)
    (nativeKernel Q D ht hf o) (nativeKernel_invariant Q D ht hf o)
    (combine Q D ht hf o f h) (fun i x y => combine_slots Q D ht hf o f h x y i)
    (combine_preserves Q D ht hf o f h) h hi slice.1 slice.2

include hn hh hno in
/-- Under native recurrence and nonhardness the same actual injection is
    supplied simultaneously on all canonical owner kinds. -/
theorem ordered_of_recurrentRanks (s : Z) (slice : SliceInputs Q D ht hf o)
    (hr : NativeSiteRecurrence.RecurrentRanks A) : Ordered Q D ht hf o s := by
  obtain ⟨f,h,_,hi⟩ := common_of_recurrentRanks hh hno hr
  exact ordered_of_injection Q D ht hf o hn hh hno s slice f h hi

end
end NspFormalization.OwnerOrderedKernel
