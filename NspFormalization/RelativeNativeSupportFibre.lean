import NspFormalization.RelativeSupportFibre
import NspFormalization.SupportFibreTransport

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

namespace NspFormalization.RelativeNativeSupportFibre
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern RelativeSupportAssembly NativeBottomFamily RelativeBottomSites RelativeLowerSlices
open RelativePatternPackaging RelativeSupportOrbits RelativeKernelGlobalization TransportQuotient
open RelativeSupportFibre SupportFibreTransport
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : ∀ t, Data A t) (p : ExternalPair (D s)) (hi : Infinite (X s))
variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (href : Refines (D s).cut E)
variable (r : ParentRead D hi ht hf E hE href) (L : Pattern (D s) hi)
local notation "FD" => FineDomain (D s) p
local notation "OD" => OwnerDomain (D s) p
local notation "K" => RelativeSupportFibre.support (D s) hi E L ht hE p
local notation "own" => realToOwner (D s) p
local notation "H" => Data.higherCut (D s) E
local notation "par" => parentValue D p hi ht hf E hE href r
local notation "pts" => supportPoint D p hi ht hf L
local notation "ACT" => RelativeKernelGlobalization.globalAction (Data.coord (D s)) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "OP" => RelativeKernelGlobalization.globalOp (Data.coord (D s)) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "AK" => RelativeKernelGlobalization.ambientKernel (Data.coord (D s)) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "bit" => SupportBooleanCode.Support.bit (p := fineWord (D s) p)

/-- The parent and ordered readouts determine the actual support fibre. -/
def SameFibre (x y : OD) : Prop := par x = par y ∧ Agrees L p x y

/-- The reversed ordered fibre retains the parent and is only needed for
    a genuine two-position reversal. -/
def ReverseFibre (x y : OD) : Prop := par x = par y ∧ L.size = 2 ∧
  ∀ i, pts x i = pts y (reverseIndex i)

variable (within : ∀ z : FineDomain (D s) p, E.r z.val.1 z.val.2)

include within in
theorem real_domain (z x : FD) : (K z).domain x.val ↔ SameFibre D p hi ht hf E hE href r L (own z) (own x) := by
  have h := RelativeSupportFibre.domain_iff (D s) hi E L ht hE p href z x (within z) (within x)
  exact h.trans (and_congr (parentValue_kernel D p hi ht hf E hE href r (own z) (own x)).symm Iff.rfl)

/-- All realizations of one reversed tuple lie in the same ordered fibre. -/
theorem reverse_same (x y z : OD)
    (hy : ReverseFibre D p hi ht hf E hE href r L x y)
    (hz : ReverseFibre D p hi ht hf E hE href r L x z) : SameFibre D p hi ht hf E hE href r L y z := by
  refine ⟨hy.1.symm.trans hz.1,?_⟩
  apply (agrees_iff_points D p hi ht hf L y z).mpr
  intro i
  have he := (hy.2.2 (reverseIndex i)).symm.trans (hz.2.2 (reverseIndex i))
  rwa [reverseIndex_involutive] at he

include within in
theorem swapped_domains (z w : FD)
    (hr : ReverseFibre D p hi ht hf E hE href r L (own z) (own w))
    (ho : OrderedOrbit D p hi ht hf E hE href r L (own z) (own w)) :
    ∃ g : Relabelling A,
      (K w).domain (mapEdge g z.val) ∧ (K z).domain (mapEdge g w.val) := by
  obtain ⟨g,hp,hq,ha,hb⟩ := reverse_swap D p hi ht hf E hE href r L (own z) (own w) hr.1 hr.2.2 ho
  let z' : FD := FinitarySiteTransport.act (unrestrictedClone A) (fineWord (D s) p) ⟨g,trivial⟩ z
  let w' : FD := FinitarySiteTransport.act (unrestrictedClone A) (fineWord (D s) p) ⟨g,trivial⟩ w
  have hz' : own z' = (ACT).act g (own z) := realToOwner_move (D s) p g z
  have hw' : own w' = (ACT).act g (own w) := realToOwner_move (D s) p g w
  have hz : SameFibre D p hi ht hf E hE href r L (own w) (own z') := by
    rw [hz']
    exact ⟨hp.symm,fun i => (ha i).symm⟩
  have hw : SameFibre D p hi ht hf E hE href r L (own z) (own w') := by
    rw [hw']
    exact ⟨hq.symm,fun i => (hb i).symm⟩
  exact ⟨g,(real_domain D p hi ht hf E hE href r L within w z').mpr hz,
    (real_domain D p hi ht hf E hE href r L within z w').mpr hw⟩

variable (common : CommonSupport D p hi ht hf E hE href r L)
variable (orbit : ∀ x y : OwnerDomain (D s) p, OrderedOrbit D p hi ht hf E hE href r L x y)

include within common in
theorem fibre_uniform (z : FD) {n : Nat} {f : Operation X n} (hp : ListPreserving A f) : (K z).Uniform f := by
  have ker (x y : FD) (hx : (K z).domain x.val) (hy : (K z).domain y.val) (he : bit x.val = bit y.val) :
      (AK).r (own x) (own y) :=
    RelativeSupportFibre.equal_bit_kernel D p hi ht E hE L href common.kernel z x y
      (within z) (within x) (within y) hx hy he
  exact RelativeSupportFibre.uniform D p hi ht E hE L z ker hp

/-- A real induced bit table gives an exact table on the owner fibre.
    No choice of coherent real representatives is required. -/
def FibreRule (x : OD) {n : Nat} (f : Operation X n) (hf' : ListPreserving A f) (b : BooleanTerms.Op (Fin n)) : Prop :=
  ∀ xs : Fin n → OD, (∀ i, SameFibre D p hi ht hf E hE href r L x (xs i)) →
    state (OP f hf' xs) = b (fun i => state (xs i))

include within in
theorem fibre_rule (z : FD) (hB : (K z).Both) {n : Nat} {f : Operation X n}
    (hf' : ListPreserving A f) {b : BooleanTerms.Op (Fin n)}
    (hb : BooleanTerms.Induces ((K z).code hB) f b) : FibreRule D p hi ht hf E hE href r L (own z) f hf' b := by
  intro xs hxs
  let zs : Fin n → FD := fun i => Classical.choose (realToOwner_surj (D s) p (xs i))
  have he (i : Fin n) : own (zs i) = xs i := Classical.choose_spec (realToOwner_surj (D s) p (xs i))
  have hd (i : Fin n) : (K z).domain (zs i).val := (real_domain D p hi ht hf E hE href r L within z (zs i)).mpr (by rw [he i]; exact hxs i)
  let ts := fun i => pairAssignment.{0,v,v} (zs i).val
  have ht' : ∀ i, ((K z).code hB).domain (ts i) := by
    intro i
    change (K z).domain (SupportBooleanCode.Support.read (ts i))
    rw [SupportBooleanCode.Support.read_write]
    exact hd i
  have hh := (hb ts ht').2
  let out : FD := FinitarySiteTransport.op (unrestrictedClone A) (fineWord (D s) p) f hf' zs
  have hout : own out = OP f hf' xs := by
    have h := realToOwner_op (D s) p f hf' zs
    rw [show (fun i => own (zs i)) = xs from funext he] at h
    exact h
  have hb' : bit out.val = b (fun i => bit (zs i).val) := by
    change bit (SupportBooleanCode.Support.read (evaluate (columns ts) f)) =
      b (fun i => bit (SupportBooleanCode.Support.read (ts i))) at hh
    simpa only [SupportBooleanCode.Support.read_evaluate,SupportBooleanCode.Support.read_write,ts,SupportBooleanCode.Support.out,out,FinitarySiteTransport.op,FinitaryImplications.edgeOp] using hh
  rw [← hout, ← bit_owner (D s) p out,hb']
  congr 1
  funext i
  rw [bit_owner (D s) p,he]

variable [Countable S] [∀ t, Countable (X t)] [Finite S] [DecidableEq S]
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include within common orbit hh hno in
/-- One genuine real operation works on the chosen ordered support fibre
    and on every realization of its reversed tuple, if such a tuple exists. -/
theorem real_common_term (z : FD) :
    ∃ (f : Operation X 3) (b : BooleanTerms.Op (Fin 3)) (hp : ListPreserving A f),
      BooleanTerms.Idempotent b ∧ BooleanTerms.Cyclic b ∧ (K z).Fixes f ∧
      FibreRule D p hi ht hf E hE href r L (own z) f hp b ∧
      ∀ y : OD, ReverseFibre D p hi ht hf E hE href r L (own z) y →
        FibreRule D p hi ht hf E hE href r L y f hp b := by
  have hz : (K z).Both := RelativeSupportFibre.both D p hi ht E hE L hf href r orbit within z
  by_cases hex : ∃ y : OD, ReverseFibre D p hi ht hf E hE href r L (own z) y
  · obtain ⟨y,hy⟩ := hex
    obtain ⟨w,hw⟩ := realToOwner_surj (D s) p y
    have hrev : ReverseFibre D p hi ht hf E hE href r L (own z) (own w) := hw.symm ▸ hy
    have hbw : (K w).Both := RelativeSupportFibre.both D p hi ht E hE L hf href r orbit within w
    obtain ⟨a,hzw,hwz⟩ := swapped_domains D p hi ht hf E hE href r L within z w hrev (orbit (own z) (own w))
    have hcd := code_transport (K z) (K w) hz hbw a rfl rfl hzw
    have hdc := code_transport (K w) (K z) hbw hz a rfl rfl hwz
    obtain ⟨f,b,hp,hz',hw',hidem,hcy,hfix,_⟩ := simultaneous (K z) (K w) hz hbw a hcd hdc hh hno
      (fun _ _ hp' => fibre_uniform D p hi ht hf E hE href r L within common z hp')
      (fun _ _ hp' => fibre_uniform D p hi ht hf E hE href r L within common w hp')
    refine ⟨f,b,hp,hidem,hcy,hfix,fibre_rule D p hi ht hf E hE href r L within z hz hp hz',?_⟩
    intro u hu xs hxs
    have he := reverse_same D p hi ht hf E hE href r L (own z) (own w) u hrev hu
    have hxs' (i : Fin 3) : SameFibre D p hi ht hf E hE href r L (own w) (xs i) :=
      ⟨he.1.trans (hxs i).1,fun j => (he.2 j).trans ((hxs i).2 j)⟩
    exact fibre_rule D p hi ht hf E hE href r L within w hbw hp hw' xs hxs'
  · let g := pairAssignment.{0,v,v} z.val
    have hJ : FiniteFamily (PairSlots.{0,v} s s) := pairSlots_finite s s
    obtain ⟨f,b,_,hp,hi',hidem,hcy⟩ := RelativeSupportFibre.cyclic_term D p hi ht E hE L hf href r orbit within common.kernel hh hno z g hJ
    refine ⟨f,b,hp,hidem,hcy,fixes_of_induces (K z) hz hp hi',fibre_rule D p hi ht hf E hE href r L within z hz hp hi',?_⟩
    intro y hy
    exact (hex ⟨y,hy⟩).elim

variable (a : X s)
local notation "o" => Coordinate.value (Data.coord (D s)) a
local notation "LC" => classClone (Data.coord (D s)) H o
local notation "word" => classWord H o (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "LS" => LocalSite H o (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "F" => RelativeKernelGlobalization.forget H o (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)

omit [∀ t r, Finite (A.Colour t r)] [Countable S] [∀ t, Countable (X t)] [Finite S] [DecidableEq S] in
include href in
/-- A real term fixing the anchor cut values preserves the whole actual
    parent class even if it moves all representatives of that class. -/
theorem parent_diagonal (z : FD) (hz : (H).r o (own z).val.1)
    {n : Nat} {f : Operation X n} (hp : ListPreserving A f) (hfix : (K z).Fixes f) :
    (H).r o ((D s).coord.induced f () (fun _ => o)) := by
  have h : E.r z.val.1 (f s (diagonal z.val.1)) := hfix.1.1
  have h' := ((D s).higherCut_iff E href z.val.1 (f s (diagonal z.val.1))).mp h
  exact weak_diag_of_point (D s).coord H o hp ((D s).higherCut_invariant E href hE) z.val.1 hz h'

omit [Countable S] [∀ t, Countable (X t)] [Finite S] [DecidableEq S] in
/-- Exact owner evaluation after restricting the ambient operation to
    the actual parent class. -/
theorem restrict_rule (x : LS) {n : Nat} {f : Operation X n}
    (hp : ListPreserving A f) (hdiag : (H).r o ((D s).coord.induced f () (fun _ => o)))
    (b : BooleanTerms.Op (Fin n)) (hr : FibreRule D p hi ht hf E hE href r L (F x) f hp b) :
    ∀ xs : Fin n → LS, (∀ i, SameFibre D p hi ht hf E hE href r L (F x) (F (xs i))) →
      state (FinitarySiteTransport.op LC word
        (weakClassInduced (D s).coord H o hp ((D s).higherCut_invariant E href hE) hdiag)
        (weak_class_local (D s).coord H o hp ((D s).higherCut_invariant E href hE) hdiag) xs) = b (fun i => state (xs i)) := by
  intro xs hxs
  let he := (D s).higherCut_invariant E href hE
  let g := weakClassInduced (D s).coord H o hp he hdiag
  have hg : (LC).allowed n g := weak_class_local (D s).coord H o hp he hdiag
  have hv := forget_op_agrees (D s).coord H o (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
    hp g hg xs (weak_class_agrees (D s).coord H o hp he hdiag _) (weak_class_agrees (D s).coord H o hp he hdiag _)
  change state (FinitarySiteTransport.op LC word g hg xs) = _
  rw [← RelativeNativeTransport.forget_state (D s) p E a, hv, hr (fun i => F (xs i)) hxs]
  rfl

include within common orbit hh hno in
/-- Native one-or-two-fibre term on the actual local owner palette. Its
    table is the same on the original tuple and on any realized reversal. -/
theorem native_fibre_term (x : LS) :
    ∃ (g : Operation (fun _ : Unit => CutClass H o) 3) (b : BooleanTerms.Op (Fin 3)) (hg : (LC).allowed 3 g),
      BooleanTerms.Idempotent b ∧ BooleanTerms.Cyclic b ∧
      ∀ y : LS, (SameFibre D p hi ht hf E hE href r L (F x) (F y) ∨ ReverseFibre D p hi ht hf E hE href r L (F x) (F y)) →
        ∀ xs : Fin 3 → LS, (∀ i, SameFibre D p hi ht hf E hE href r L (F y) (F (xs i))) →
          state (FinitarySiteTransport.op LC word g hg xs) = b (fun i => state (xs i)) := by
  obtain ⟨z,hz⟩ := realToOwner_surj (D s) p (F x)
  obtain ⟨f,b,hp,hi',hc,hfix,horig,hrev⟩ := real_common_term D p hi ht hf E hE href r L within common orbit hh hno z
  have hparent : (H).r o (own z).val.1 := by
    rw [hz]; exact x.val.1.property
  have hdiag := parent_diagonal D p hi ht E hE href L a z hparent hp hfix
  let he := (D s).higherCut_invariant E href hE
  let g := weakClassInduced (D s).coord H o hp he hdiag
  have hg : (LC).allowed 3 g := weak_class_local (D s).coord H o hp he hdiag
  refine ⟨g,b,hg,hi',hc,?_⟩
  intro y hy
  have hr : FibreRule D p hi ht hf E hE href r L (F y) f hp b := by
    rcases hy with heq | hre
    · intro xs hxs
      apply horig
      intro i
      rw [hz]
      exact ⟨heq.1.trans (hxs i).1,fun j => (heq.2 j).trans ((hxs i).2 j)⟩
    · exact hrev (F y) (hz.symm ▸ hre)
  exact restrict_rule D p hi ht hf E hE href r L a y hp hdiag b hr

end
end NspFormalization.RelativeNativeSupportFibre
