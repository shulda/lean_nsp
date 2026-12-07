import NspFormalization.RelativeSupportOrbits
import NspFormalization.SupportBooleanCode

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

namespace NspFormalization.RelativeSupportFibre
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern RelativeSupportAssembly NativeBottomFamily RelativeBottomSites RelativeLowerSlices
open RelativePatternPackaging RelativeSupportOrbits RelativeKernelGlobalization TransportQuotient
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : Data A s) (hi : Infinite (X s))

/-- Read a retained coordinate from any real point in its original sort. -/
def realRead (R : SlotRead D hi) : Hom (sortAction A s) (pick R.kind.val).action where
  toFun x := R.map (ownerQuotient D hi (D.coord.value x))
  equivariant g x := by
    change R.map (ownerQuotient D hi (D.coord.value (g.forward s x))) = _
    rw [← D.coord.actionMap_eq, ownerQuotient_act, R.map.equivariant]

variable (E : Setoid (X s)) (L : Pattern D hi)

/-- Keep the actual parent in every slot, even when it has no retained
    readout. Multiple readouts on one slot cause no problem. -/
def slotCut (j : Fin 2) : Setoid (X s) where
  r x y := E.r x y ∧ ∀ i, (L.read i).slot = j → realRead D hi (L.read i) x = realRead D hi (L.read i) y
  iseqv := ⟨fun x => ⟨E.iseqv.refl x,fun _ _ => rfl⟩,
    fun h => ⟨E.iseqv.symm h.1,fun i hi' => (h.2 i hi').symm⟩,
    fun h k => ⟨E.iseqv.trans h.1 k.1,fun i hi' => (h.2 i hi').trans (k.2 i hi')⟩⟩

variable (ht : (full A).EdgeTransitive) (hE : ColourInvariant (A.colour s s) E)
include ht hE in
theorem slotCut_invariant (j : Fin 2) : ColourInvariant (A.colour s s) (slotCut D hi E L j) := by
  intro x y z w hc
  constructor
  · intro h
    refine ⟨(hE _ _ _ _ hc).mp h.1,?_⟩
    intro i hj
    exact (real_kernel_invariant _ (realRead D hi (L.read i)) ht _ _ _ _ hc).mp (h.2 i hj)
  · intro h
    refine ⟨(hE _ _ _ _ hc).mpr h.1,?_⟩
    intro i hj
    exact (real_kernel_invariant _ (realRead D hi (L.read i)) ht _ _ _ _ hc).mpr (h.2 i hj)

theorem slotCut_refines (j : Fin 2) : Refines (slotCut D hi E L j) E := fun _ _ h => h.1

/-- A missing slot is exactly the current parent cut, not the universal cut. -/
theorem slotCut_missing (j : Fin 2) (h : ∀ i, (L.read i).slot ≠ j) : slotCut D hi E L j = E := by
  ext x y
  exact ⟨fun he => he.1,fun he => ⟨he,fun i hj => (h i hj).elim⟩⟩

variable (p : ExternalPair D)
local notation "FD" => FineDomain D p
local notation "OD" => OwnerDomain D p
local notation "word" => fineWord D p

/-- Real preimage of the owner fibre, with an actual reference edge. -/
def support (z : FD) : SupportBooleanCode.Support word where
  left := slotCut D hi E L 0
  right := slotCut D hi E L 1
  left_invariant := slotCut_invariant D hi E L ht hE 0
  right_invariant := slotCut_invariant D hi E L ht hE 1
  anchor := z.val

local notation "K" => support D hi E L ht hE p
local notation "own" => realToOwner D p
local notation "H" => D.higherCut E

/-- Readout on the real slot agrees with the actual owner readout. -/
theorem read_at_slot (R : SlotRead D hi) (z : FD) :
    readOwner R p (own z) = realRead D hi R (two z.val.1 z.val.2 R.slot) := by
  rcases fin2_cases R.slot with h | h <;> simp only [readOwner,realToOwner,h,two_zero,two_one,realRead]

/-- The two cuts of the fibre are checked at the actual reference edge. -/
theorem domain_cuts (z x : FD) : (K z).domain x.val ↔
    (slotCut D hi E L 0).r z.val.1 x.val.1 ∧
      (slotCut D hi E L 1).r z.val.2 x.val.2 := by
  change ((slotCut D hi E L 0).r z.val.1 x.val.1 ∧
      (slotCut D hi E L 1).r z.val.2 x.val.2 ∧
      (colour A x.val = p.first ∨ colour A x.val = p.second)) ↔ _
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,x.property⟩⟩

variable (href : Refines D.cut E) (within : ∀ z : FD, E.r z.val.1 z.val.2)

/-- The readout equalities are exactly the coordinate tests at the two slots. -/
theorem agrees_iff_slots (z x : FD) : Agrees L p (own z) (own x) ↔
    (∀ i, (L.read i).slot = 0 → realRead D hi (L.read i) z.val.1 = realRead D hi (L.read i) x.val.1) ∧
    (∀ i, (L.read i).slot = 1 → realRead D hi (L.read i) z.val.2 = realRead D hi (L.read i) x.val.2) := by
  constructor
  · intro h
    constructor <;> intro i hs
    · have he := h i
      simpa only [read_at_slot,hs,two_zero] using he
    · have he := h i
      simpa only [read_at_slot,hs,two_one] using he
  · rintro ⟨h0,h1⟩ i
    rw [read_at_slot D hi p,read_at_slot D hi p]
    rcases fin2_cases (L.read i).slot with hs | hs
    · simpa only [hs,two_zero] using h0 i hs
    · simpa only [hs,two_one] using h1 i hs

/-- The extra parent test on the second endpoint is forced by the first. -/
theorem right_parent (z x : FD) (hz : E.r z.val.1 z.val.2) (hx : E.r x.val.1 x.val.2)
    (h : E.r z.val.1 x.val.1) : E.r z.val.2 x.val.2 :=
  E.iseqv.trans (E.iseqv.symm hz) (E.iseqv.trans h hx)

/-- The two slot tests combine exactly into the real parent and readouts. -/
theorem cuts_iff (z x : FD) (hz : E.r z.val.1 z.val.2) (hx : E.r x.val.1 x.val.2) :
    ((slotCut D hi E L 0).r z.val.1 x.val.1 ∧ (slotCut D hi E L 1).r z.val.2 x.val.2) ↔
    E.r z.val.1 x.val.1 ∧ Agrees L p (own z) (own x) := by
  have ha := agrees_iff_slots D hi L p z x
  constructor
  · intro h
    have hl := h.1
    have hr := h.2
    exact ⟨hl.1,ha.mpr ⟨hl.2,hr.2⟩⟩
  · intro h
    obtain ⟨hl,hr⟩ := ha.mp h.2
    exact ⟨⟨h.1,hl⟩,⟨right_parent D E p z x hz hx h.1,hr⟩⟩

/-- The higher-cut test agrees with the real parent test. -/
theorem parent_iff (z x : FD) (href : Refines D.cut E) :
    E.r z.val.1 x.val.1 ↔ (H).r (own z).val.1 (own x).val.1 :=
  D.higherCut_iff E href z.val.1 x.val.1

/-- Exact preimage of the actual ordered support tuple and parent. -/
theorem domain_iff (href : Refines D.cut E) (z x : FD)
    (hz : E.r z.val.1 z.val.2) (hx : E.r x.val.1 x.val.2) : (K z).domain x.val ↔
    (H).r (own z).val.1 (own x).val.1 ∧ Agrees L p (own z) (own x) := by
  have hc := domain_cuts D hi E L ht hE p z x
  have ha := cuts_iff D hi E L p z x hz hx
  have he := parent_iff D E p z x href
  constructor
  · intro h
    have h' := ha.mp (hc.mp h)
    exact ⟨he.mp h'.1,h'.2⟩
  · intro h
    exact hc.mpr (ha.mpr ⟨he.mpr h.1,h.2⟩)

theorem bit_owner (x : FD) : SupportBooleanCode.Support.bit (p := word) x.val = state (own x) :=
  (realToOwner_state D p x).symm

end
end NspFormalization.RelativeSupportFibre

namespace NspFormalization.RelativeSupportFibre
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern RelativeSupportAssembly NativeBottomFamily RelativeBottomSites RelativeLowerSlices
open RelativePatternPackaging RelativeSupportOrbits RelativeKernelGlobalization TransportQuotient
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : ∀ t, Data A t) (p : ExternalPair (D s)) (hi : Infinite (X s))
variable (ht : (full A).EdgeTransitive)
variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (href : Refines (D s).cut E)
variable (within : ∀ z : FineDomain (D s) p, E.r z.val.1 z.val.2)
variable (L : Pattern (D s) hi)
local notation "FD" => FineDomain (D s) p
local notation "OD" => OwnerDomain (D s) p
local notation "K" => support (D s) hi E L ht hE p
local notation "own" => realToOwner (D s) p
local notation "H" => Data.higherCut (D s) E
local notation "AK" => RelativeKernelGlobalization.ambientKernel (Data.coord (D s)) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "OP" => RelativeKernelGlobalization.globalOp (Data.coord (D s)) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "OPS" => RelativeKernelGlobalization.globalOps (Data.coord (D s)) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "ACT" => RelativeKernelGlobalization.globalAction (Data.coord (D s)) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "bit" => SupportBooleanCode.Support.bit (p := fineWord (D s) p)
variable (common : ∀ x y : OD, Refined D p E x y ↔ state x = state y ∧ (H).r x.val.1 y.val.1 ∧ Agrees L p x y)

/-- Equal bits on one actual support fibre belong to the preserved owner kernel. -/
theorem equal_bit_kernel (href : Refines (D s).cut E)
    (common : ∀ a b : OD, Refined D p E a b ↔ state a = state b ∧ (H).r a.val.1 b.val.1 ∧ Agrees L p a b)
    (z x y : FD) (hz : E.r z.val.1 z.val.2) (hpx : E.r x.val.1 x.val.2) (hpy : E.r y.val.1 y.val.2)
    (hx : (K z).domain x.val) (hy : (K z).domain y.val)
    (he : bit x.val = bit y.val) : (AK).r (own x) (own y) := by
  have h1 := (domain_iff (D s) hi E L ht hE p href z x hz hpx).mp hx
  have h2 := (domain_iff (D s) hi E L ht hE p href z y hz hpy).mp hy
  have hs : state (own x) = state (own y) :=
    (bit_owner (D s) p x).symm.trans (he.trans (bit_owner (D s) p y))
  exact ((common (own x) (own y)).mpr ⟨hs,(H).iseqv.trans ((H).iseqv.symm h1.1) h2.1,
    fun i => (h1.2 i).symm.trans (h2.2 i)⟩).1

/-- Uniformity is proved on real edges for every list-preserving operation;
    it does not require the operation to fix the chosen fibre. -/
theorem uniform (z : FD)
    (ker : ∀ x y : FD, (K z).domain x.val → (K z).domain y.val → bit x.val = bit y.val → (AK).r (own x) (own y))
    {n : Nat} {f : Operation X n} (hf : ListPreserving A f) : (K z).Uniform f := by
  intro es ds hes hds he
  let xs : Fin n → FD := fun i => ⟨es i,(hes i).2.2⟩
  let ys : Fin n → FD := fun i => ⟨ds i,(hds i).2.2⟩
  have hk : ∀ i, (AK).r (own (xs i)) (own (ys i)) := fun i =>
    ker (xs i) (ys i) (hes i) (hds i) (he i)
  have hp := largest_preserved (act := (ACT).act) (ops := OPS) (s := state) n
    (OP f hf) ⟨f,hf,rfl⟩ (fun i => own (xs i)) (fun i => own (ys i)) hk
  let x := FinitarySiteTransport.op (unrestrictedClone A) (fineWord (D s) p) f hf xs
  let y := FinitarySiteTransport.op (unrestrictedClone A) (fineWord (D s) p) f hf ys
  have hp' : (AK).r (own x) (own y) := by
    change (AK).r (own (FinitarySiteTransport.op (unrestrictedClone A) (fineWord (D s) p) f hf xs))
      (own (FinitarySiteTransport.op (unrestrictedClone A) (fineWord (D s) p) f hf ys))
    rw [realToOwner_op,realToOwner_op]
    exact hp
  change bit x.val = bit y.val
  exact (bit_owner (D s) p x).trans ((largest_same_state (own x) (own y) hp').trans (bit_owner (D s) p y).symm)



variable [∀ t r, Finite (A.Colour t r)]
variable (hfree : CutChain.ObstructionFree A)

/-- On the common ordered orbit, each real fibre contains both fine colours. -/
theorem both (href : Refines (D s).cut E) (r : ParentRead D hi ht hfree E hE href)
    (orbit : ∀ x y : OD, OrderedOrbit D p hi ht hfree E hE href r L x y)
    (within : ∀ x : FD, E.r x.val.1 x.val.2) (z : FD) : (K z).Both := by
  intro b
  obtain ⟨y,hy⟩ := state_onto (D s) p b
  obtain ⟨w,hw,hpar,ha⟩ := orbit_realizes D p hi ht hfree E hE href r L (own z) y (orbit (own z) y)
  obtain ⟨x,hx⟩ := realToOwner_surj (D s) p w
  have hpx : E.r x.val.1 x.val.2 := within x
  have hpz : E.r z.val.1 z.val.2 := within z
  have hp : (H).r (own z).val.1 w.val.1 :=
    (parentValue_kernel D p hi ht hfree E hE href r (own z) w).mp hpar.symm
  have hq : (H).r (own z).val.1 (own x).val.1 ∧ Agrees L p (own z) (own x) := by
    rw [hx]
    exact ⟨hp,ha⟩
  exact ⟨x.val,(domain_iff (D s) hi E L ht hE p href z x hpz hpx).mpr hq,
    (bit_owner (D s) p x).trans ((congrArg state hx).trans (hw.trans hy))⟩

variable [Countable S] [∀ t, Countable (X t)] [Finite S] [DecidableEq S]

/-- Nonhardness supplies a genuine pinned cyclic ternary term on every
    real fibre of the common orbit, preserving any additional finite frame. -/
theorem cyclic_term (href : Refines (D s).cut E) (r : ParentRead D hi ht hfree E hE href)
    (orbit : ∀ x y : OD, OrderedOrbit D p hi ht hfree E hE href r L x y)
    (within : ∀ x : FD, E.r x.val.1 x.val.2)
    (common : ∀ x y : OD, Refined D p E x y ↔ state x = state y ∧ (H).r x.val.1 y.val.1 ∧ Agrees L p x y)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (z : FD) {J : S → Type v} (g : Assignment J X) (hJ : FiniteFamily J) :
    ∃ (f : Operation X 3) (b : BooleanTerms.Op (Fin 3)),
      Pins (withFrame g (pairAssignment.{0,v,v} z.val)) f ∧ ListPreserving A f ∧
        BooleanTerms.Induces ((K z).code (both D p hi ht E hE L hfree href r orbit within z)) f b ∧
        BooleanTerms.Idempotent b ∧ BooleanTerms.Cyclic b := by
  have ker (x y : FD) (hx : (K z).domain x.val) (hy : (K z).domain y.val) (he : bit x.val = bit y.val) :
      (AK).r (own x) (own y) :=
    equal_bit_kernel D p hi ht E hE L href common z x y (within z) (within x) (within y) hx hy he
  exact (K z).cyclic_term (both D p hi ht E hE L hfree href r orbit within z) g hJ hh hno
    (fun _ _ _ _ hp => uniform D p hi ht E hE L z ker hp)

end
end NspFormalization.RelativeSupportFibre
