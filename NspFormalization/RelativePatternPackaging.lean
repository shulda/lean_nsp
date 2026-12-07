import NspFormalization.RelativeSupportAssembly
import NspFormalization.RelativeNativeTransport
import NspFormalization.RelativeReducedReadouts

namespace NspFormalization.RelativePatternPackaging
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern RelativeSupportAssembly NativeBottomFamily RelativeBottomSites RelativeLowerSlices OwnerBoundedCoarsening CanonicalCutOperations Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {D : Data A s} {hi : Infinite (X s)}

/-- The empty family has no readout obligations. -/
abbrev empty : Pattern D hi := ⟨0,by decide,Fin.elim0⟩

/-- A singleton retains its actual readout, with its type tag. -/
abbrev single (R : SlotRead D hi) : Pattern D hi := ⟨1,by decide,fun _ => R⟩

/-- The two original positions are kept in order. -/
abbrev pair (R U : SlotRead D hi) : Pattern D hi := ⟨2,by decide,two R U⟩

variable (p : ExternalPair D)

theorem agrees_empty (x y : OwnerDomain D p) : Agrees (empty (D := D) (hi := hi)) p x y := by
  intro i
  exact Fin.elim0 i

variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable {b : Bool} (o : StateFibre (RelativeBottomSites.projection D p) b)
local notation "Q" => RelativeBottomSites.projection D p
local notation "C" => RelativeBottomSites.cuts D p hi
local notation "Z" => NativeSite Q C ht hf o
local notation "T" => siteAction ht hf (OwnerSiteOrbit.readPair Q C ht hf o.val)
local notation "W" => OwnerSiteCoarsening.action ht hf
local notation "P" => Point A ht hf
local instance : PartialOrder P := OwnerSiteCoarsening.instPartialOrderPointOfFiniteColour ht hf
variable (K : Setoid (NativeSite (RelativeBottomSites.projection D p) (RelativeBottomSites.cuts D p hi) ht hf o))
variable (par : Hom (siteAction ht hf (OwnerSiteOrbit.readPair (RelativeBottomSites.projection D p) (RelativeBottomSites.cuts D p hi) ht hf o.val)) (OwnerSiteCoarsening.action ht hf))
variable (z : NativeSite (RelativeBottomSites.projection D p) (RelativeBottomSites.cuts D p hi) ht hf o)

/-- The empty reduced kernel is exactly equality of the parent. -/
theorem native_empty (kernel : ∀ x y, K.r x y ↔ par x = par y) :
    NativePattern (empty (D := D) (hi := hi)) p ht hf o K par z := by
  refine ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
  intro x y
  rw [kernel]
  exact ⟨fun h => ⟨h,agrees_empty p _ _⟩,And.left⟩

/-- Package a single actual readout, retaining the already established
    parent equality of the refined kernel. -/
theorem native_single (R : SlotRead D hi) (below : nativeHom R p ht hf o z < par z)
    (parent_respected : ∀ x y, K.r x y → par x = par y)
    (kernel : ∀ x y, K.r x y ↔ nativeHom R p ht hf o x = nativeHom R p ht hf o y) :
    NativePattern (single R) p ht hf o K par z := by
  refine ⟨fun _ => below,?_,?_⟩
  · intro i j hne
    exact (hne (Subsingleton.elim i j)).elim
  · intro x y
    have he := agrees_iff_native (single R) p ht hf o x y
    constructor
    · intro h
      exact ⟨parent_respected x y h,he.mpr (fun _ => (kernel x y).mp h)⟩
    · rintro ⟨_,h⟩
      exact (kernel x y).mpr (he.mp h (0 : Fin 1))

/-- Package an incomparable ordered pair, not just two distinct values. -/
theorem native_pair (R U : SlotRead D hi)
    (belowR : nativeHom R p ht hf o z < par z) (belowU : nativeHom U p ht hf o z < par z)
    (incRU : ¬ nativeHom R p ht hf o z ≤ nativeHom U p ht hf o z)
    (incUR : ¬ nativeHom U p ht hf o z ≤ nativeHom R p ht hf o z)
    (parent_respected : ∀ x y, K.r x y → par x = par y)
    (kernel : ∀ x y, K.r x y ↔ nativeHom R p ht hf o x = nativeHom R p ht hf o y ∧ nativeHom U p ht hf o x = nativeHom U p ht hf o y) :
    NativePattern (pair R U) p ht hf o K par z := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rcases fin2_cases i with rfl | rfl
    · simpa only [pair,two_zero] using belowR
    · simpa only [pair,two_one] using belowU
  · intro i j hne
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · exact (hne rfl).elim
    · simpa only [pair,two_zero,two_one] using incRU
    · simpa only [pair,two_zero,two_one] using incUR
    · exact (hne rfl).elim
  · intro x y
    have he := agrees_iff_native (pair R U) p ht hf o x y
    constructor
    · intro h
      refine ⟨parent_respected x y h,he.mpr ?_⟩
      intro i
      rcases fin2_cases i with rfl | rfl
      · simpa only [pair,two_zero] using ((kernel x y).mp h).1
      · simpa only [pair,two_one] using ((kernel x y).mp h).2
    · rintro ⟨_,h⟩
      have h' := he.mp h
      apply (kernel x y).mpr
      exact ⟨by simpa only [pair,two_zero] using h' 0,by simpa only [pair,two_one] using h' 1⟩

end
end NspFormalization.RelativePatternPackaging

namespace NspFormalization.RelativePatternPackaging
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern RelativeSupportAssembly NativeBottomFamily RelativeBottomSites RelativeLowerSlices OwnerBoundedCoarsening CanonicalCutOperations Cslib.Complexity
universe v u w
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
local notation "P" => Point A ht hf
local instance : PartialOrder P := OwnerSiteCoarsening.instPartialOrderPointOfFiniteColour ht hf
local notation "W" => OwnerSiteCoarsening.action ht hf

section Recovery
variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)]
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hn hh hno in
/-- A fixed value is above a member of its actual finite named frame.
    Keeping the parent in the frame also handles an empty support. -/
theorem ancestor_of_fixed_frame (L : List P) (hne : L ≠ []) (y : P)
    (fixed : ∀ g, (∀ a ∈ L, (W).act g a = a) → (W).act g y = y) :
    ∃ a ∈ L, a ≤ y := by
  let O := (W).Orbit ((W).fixing (· ∈ L)) y
  have all (z : O) : z.val = y := by
    obtain ⟨g,hg,hz⟩ := z.property
    exact hz.symm.trans (fixed g hg)
  have fin : Finite O := Finite.of_injective (fun _ : O => ()) (by
    intro a b _; exact Subtype.ext ((all a).trans (all b).symm))
  exact unary ht hf hn hh hno L hne y fin

include hn hh hno in
/-- An irredundant support is recovered even when the comparison frame
    has redundant entries. Both frames have the same actual parent. -/
theorem support_subset {n m : Nat} (par : P) (a : Fin n → P) (b : Fin m → P)
    (belowA : ∀ i, a i < par) (belowB : ∀ j, b j < par)
    (indA : ∀ i j, i ≠ j → ¬ a i ≤ a j)
    (same : ∀ g, ((W).act g par = par ∧ ∀ i, (W).act g (a i) = a i) ↔
      ((W).act g par = par ∧ ∀ j, (W).act g (b j) = b j)) :
    Set.range a ⊆ Set.range b := by
  have fromB (y : P) (hy : y < par)
      (fixed : ∀ g, (W).act g par = par → (∀ j, (W).act g (b j) = b j) → (W).act g y = y) :
      ∃ j, b j ≤ y := by
    obtain ⟨q,hq,hqy⟩ := ancestor_of_fixed_frame ht hf hn hh hno (par :: List.ofFn b) (by simp) y (by
      intro g hg
      apply fixed g (hg par (by simp))
      intro j
      exact hg (b j) (by simp [List.mem_ofFn]))
    rcases List.mem_cons.mp hq with he | hb
    · exact ((not_le_of_gt hy) (he ▸ hqy)).elim
    · obtain ⟨j,hj⟩ := List.mem_ofFn.mp hb
      exact ⟨j,hj ▸ hqy⟩
  have fromA (y : P) (hy : y < par)
      (fixed : ∀ g, (W).act g par = par → (∀ i, (W).act g (a i) = a i) → (W).act g y = y) :
      ∃ i, a i ≤ y := by
    obtain ⟨q,hq,hqy⟩ := ancestor_of_fixed_frame ht hf hn hh hno (par :: List.ofFn a) (by simp) y (by
      intro g hg
      apply fixed g (hg par (by simp))
      intro i
      exact hg (a i) (by simp [List.mem_ofFn]))
    rcases List.mem_cons.mp hq with he | ha
    · exact ((not_le_of_gt hy) (he ▸ hqy)).elim
    · obtain ⟨i,hi⟩ := List.mem_ofFn.mp ha
      exact ⟨i,hi ▸ hqy⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := fromB (a i) (belowA i) (fun g hp hb => ((same g).mpr ⟨hp,hb⟩).2 i)
  obtain ⟨k,hk⟩ := fromA (b j) (belowB j) (fun g hp ha => ((same g).mp ⟨hp,ha⟩).2 j)
  have he : k = i := by
    by_contra hne
    exact indA k i hne (le_trans hk hj)
  subst k
  exact ⟨j,le_antisymm hj hk⟩

include hn hh hno in
/-- Equality of actual stabilizers recovers equal sets of strict,
    irredundant support values, also for the empty pattern. -/
theorem support_equal {n m : Nat} (par : P) (a : Fin n → P) (b : Fin m → P)
    (belowA : ∀ i, a i < par) (belowB : ∀ j, b j < par)
    (indA : ∀ i j, i ≠ j → ¬ a i ≤ a j) (indB : ∀ i j, i ≠ j → ¬ b i ≤ b j)
    (same : ∀ g, ((W).act g par = par ∧ ∀ i, (W).act g (a i) = a i) ↔
      ((W).act g par = par ∧ ∀ j, (W).act g (b j) = b j)) :
    Set.range a = Set.range b :=
  Set.Subset.antisymm (support_subset ht hf hn hh hno par a b belowA belowB indA same)
    (support_subset ht hf hn hh hno par b a belowB belowA indB (fun g => (same g).symm))

end Recovery
end
end NspFormalization.RelativePatternPackaging

namespace NspFormalization.RelativePatternPackaging
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern RelativeSupportAssembly NativeBottomFamily RelativeBottomSites RelativeLowerSlices OwnerBoundedCoarsening CanonicalCutOperations Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : ∀ t, Data A t) (p : ExternalPair (D s)) (hi : Infinite (X s))
variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
local notation "P" => Point A ht hf
local instance : PartialOrder P := OwnerSiteCoarsening.instPartialOrderPointOfFiniteColour ht hf
local notation "W" => OwnerSiteCoarsening.action ht hf
local notation "OD" => OwnerDomain (D s) p
local notation "ACT" => RelativeKernelGlobalization.globalAction (Data.coord (D s)) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (href : Refines (D s).cut E)
variable (r : ParentRead D hi ht hf E hE href)

/-- The selected parent is read on the whole owner domain, not only one
    native fixed-state site. -/
def parentValue (x : OD) : P := r.read (ownerQuotient (D s) hi x.val.1)

theorem parentValue_move (g : Relabelling A) (x : OD) :
    parentValue D p hi ht hf E hE href r ((ACT).act g x) =
      (W).act g (parentValue D p hi ht hf E hE href r x) := by
  change r.read (ownerQuotient (D s) hi ((D s).coord.actionMap g x.val.1)) = _
  rw [ownerQuotient_act,r.read.equivariant]
  rfl

/-- The global parent-value equality is the actual higher-cut relation. -/
theorem parentValue_kernel (x y : OD) :
    parentValue D p hi ht hf E hE href r x = parentValue D p hi ht hf E hE href r y ↔
    ((D s).higherCut E).r x.val.1 y.val.1 := by
  obtain ⟨a,ha⟩ := (D s).coord.onto x.val.1
  obtain ⟨b,hb⟩ := (D s).coord.onto y.val.1
  unfold parentValue
  rw [← ha,← hb,ownerQuotient_value,ownerQuotient_value,r.kernel]
  change Quotient.mk E a = Quotient.mk E b ↔ ((D s).higherCut E).r ((D s).coord.value a) ((D s).coord.value b)
  exact ⟨fun h => ((D s).higherCut_iff E href _ _).mp (Quotient.exact h),
    fun h => Quotient.sound (((D s).higherCut_iff E href _ _).mpr h)⟩

variable (L : Pattern (D s) hi)

/-- A pattern is read as typed canonical values in the actual forest. -/
def supportPoint (x : OD) (i : Fin L.size) : P := Point.value (valueOwner (L.read i) p x)

omit [∀ t r, Finite (A.Colour t r)] in
theorem supportPoint_move (g : Relabelling A) (x : OD) (i : Fin L.size) :
    supportPoint D p hi ht hf L ((ACT).act g x) i = (W).act g (supportPoint D p hi ht hf L x i) :=
  congrArg Point.value (valueOwner_move (L.read i) p g x)

omit [∀ t r, Finite (A.Colour t r)] in
theorem agrees_iff_points (x y : OD) : Agrees L p x y ↔
    ∀ i, supportPoint D p hi ht hf L x i = supportPoint D p hi ht hf L y i := by
  constructor
  · intro h i
    exact congrArg (fun q => (Point.value ⟨(L.read i).kind,q⟩ : P)) (h i)
  · intro h i
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Point.value.inj (h i))).2

/-- The actual two-state parent-refined class stabilizer is the pointwise
    fixer of the parent together with the actual retained readouts. -/
theorem pattern_stabilizer (b : Bool) (pat : HasPattern D p hi E L b) (x : OD) (hx : state x = b)
    (g : Relabelling A) :
    Refined D p E ((ACT).act g x) x ↔
    (W).act g (parentValue D p hi ht hf E hE href r x) = parentValue D p hi ht hf E hE href r x ∧
      ∀ i, (W).act g (supportPoint D p hi ht hf L x i) = supportPoint D p hi ht hf L x i := by
  have hs : state ((ACT).act g x) = state x := by
    apply (state_eq _ _).mpr
    exact (D s).coord.actionMap_preserves g x.val.1 x.val.2
  change (((RelativeKernelGlobalization.ambientKernel (D s).coord (ownerFirst (D s) p) (ownerSecond (D s) p)
    (read_distinct (D s) p)).r ((ACT).act g x) x) ∧ ((D s).higherCut E).r ((ACT).act g x).val.1 x.val.1) ↔ _
  rw [pat _ _ (hs.trans hx) hx, ← parentValue_kernel D p hi ht hf E hE href r,
    parentValue_move,agrees_iff_points]
  exact and_congr_right (fun _ => forall_congr' (fun i => by rw [supportPoint_move]))

variable {b : Bool} (o : StateFibre (RelativeBottomSites.projection (D s) p) b)
local notation "Q" => RelativeBottomSites.projection (D s) p
local notation "C" => RelativeBottomSites.cuts (D s) p hi
local notation "Z" => NativeSite Q C ht hf o
local notation "T" => siteAction ht hf (OwnerSiteOrbit.readPair Q C ht hf o.val)
local notation "pr" => parent D p hi ht hf o E hE href r

theorem parentValue_native (z : Z) : parentValue D p hi ht hf E hE href r (nativeOwner (D s) p hi ht hf o z) = pr z := by
  unfold parentValue
  rw [nativeOwner_rep]
  change r.read (ownerQuotient (D s) hi ((D s).coord.value (nativeRep Q C ht hf o z).val.1)) =
    r.read (readSlot (D s) p hi ht hf o 0 z)
  rw [ownerQuotient_value,readSlot_rep,two_zero]

/-- The reduced support bounds, proved at a base site, hold on its whole
    actual owner state orbit. -/
theorem native_bounds (z : Z) (K : Setoid (NativeSite (RelativeBottomSites.projection (D s) p) (RelativeBottomSites.cuts (D s) p hi) ht hf o))
    (pat : NativePattern L p ht hf o K pr z) (x : OD) (hx : state x = b) :
    (∀ i, supportPoint D p hi ht hf L x i < parentValue D p hi ht hf E hE href r x) ∧
    (∀ i j, i ≠ j → ¬ supportPoint D p hi ht hf L x i ≤ supportPoint D p hi ht hf L x j) := by
  let t := toNative (D s) p hi ht hf o x hx
  obtain ⟨g,hg⟩ := site_transitive ht hf (OwnerSiteOrbit.readPair Q C ht hf o.val) z t
  have hread (i : Fin L.size) : supportPoint D p hi ht hf L x i = nativeHom (L.read i) p ht hf o t := by
    rw [nativeHom_owner,nativeOwner_toNative]
    rfl
  have hp : parentValue D p hi ht hf E hE href r x = pr t := by
    rw [← parentValue_native D p hi ht hf E hE href r o t,nativeOwner_toNative]
  constructor
  · intro i
    rw [hread,hp,← hg,(nativeHom (L.read i) p ht hf o).equivariant,(pr).equivariant]
    exact lt_of_le_of_ne ((order_move ht hf g _ _).mpr (le_of_lt (pat.1 i)))
      (fun h => (not_le_of_gt (pat.1 i)) ((order_move ht hf g _ _).mp (le_of_eq h.symm)))
  · intro i j hne h
    rw [hread,hread,← hg,(nativeHom (L.read i) p ht hf o).equivariant,(nativeHom (L.read j) p ht hf o).equivariant] at h
    exact pat.2.1 i j hne ((order_move ht hf g _ _).mp h)

end
end NspFormalization.RelativePatternPackaging

namespace NspFormalization.RelativePatternPackaging
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern RelativeSupportAssembly NativeBottomFamily RelativeBottomSites RelativeLowerSlices OwnerBoundedCoarsening CanonicalCutOperations Cslib.Complexity
open RelativeReducedReadouts
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {D : Data A s} {hi : Infinite (X s)} (p : ExternalPair D)
variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable {b : Bool} (o : StateFibre (RelativeBottomSites.projection D p) b)
local notation "P" => Point A ht hf
local instance : PartialOrder P := OwnerSiteCoarsening.instPartialOrderPointOfFiniteColour ht hf
variable (K : Setoid (NativeSite (RelativeBottomSites.projection D p) (RelativeBottomSites.cuts D p hi) ht hf o))
variable (par : Hom (siteAction ht hf (OwnerSiteOrbit.readPair (RelativeBottomSites.projection D p) (RelativeBottomSites.cuts D p hi) ht hf o.val)) (OwnerSiteCoarsening.action ht hf))
variable (z : NativeSite (RelativeBottomSites.projection D p) (RelativeBottomSites.cuts D p hi) ht hf o)

/-- The actual reduced readout classification gives the corresponding
    native pattern without any dependent choice of its length. -/
theorem pack_reduced
    (h : ReducedSpec (fun R : SlotRead D hi => nativeHom R p ht hf o) K par z)
    (parent_respected : ∀ x y, K.r x y → par x = par y) :
    ∃ L : Pattern D hi, NativePattern L p ht hf o K par z := by
  cases h with
  | empty ker => exact ⟨empty,native_empty p ht hf o K par z ker⟩
  | single R hb ker => exact ⟨single R,native_single p ht hf o K par z R hb parent_respected ker⟩
  | pair R U hbR hbU hiR hiU ker =>
    exact ⟨pair R U,native_pair p ht hf o K par z R U hbR hbU hiR hiU parent_respected ker⟩

end
end NspFormalization.RelativePatternPackaging

namespace NspFormalization.RelativePatternPackaging
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern RelativeSupportAssembly NativeBottomFamily RelativeBottomSites RelativeLowerSlices OwnerBoundedCoarsening CanonicalCutOperations Cslib.Complexity
open RelativeReducedReadouts
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : ∀ t, Data A t) (p : ExternalPair (D s)) (hi : Infinite (X s))
variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
local notation "P" => Point A ht hf
local instance : PartialOrder P := OwnerSiteCoarsening.instPartialOrderPointOfFiniteColour ht hf
local notation "OD" => OwnerDomain (D s) p
local notation "Q" => RelativeBottomSites.projection (D s) p
local notation "C" => RelativeBottomSites.cuts (D s) p hi
variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (href : Refines (D s).cut E)
variable (r : ParentRead D hi ht hf E hE href)

/-- The irredundancy and strict height conditions hold on actual owner
    values, not just on a chosen quotient representative. -/
def ReducedAt (L : Pattern (D s) hi) (x : OD) : Prop :=
    (∀ i, supportPoint D p hi ht hf L x i < parentValue D p hi ht hf E hE href r x) ∧
    (∀ i j, i ≠ j → ¬ supportPoint D p hi ht hf L x i ≤ supportPoint D p hi ht hf L x j)

variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)]
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (within : ∀ a : FineDomain (D s) p, E.r a.val.1 a.val.2)
variable {j : Operation X 2} (hj : ListPreserving A j) (hc : Canonical A j)
variable (hinj : ∀ t, Function.Injective ((D t).coord.induced j ()))
variable (hforest : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) j))
variable (lower : LowerAlign D E)

include hn hh hno within hj hc hinj hforest lower in
/-- Existence of an actual reduced state-wise pattern. Its readouts are
    available on the whole two-colour domain. -/
theorem state_pattern (b : Bool) : ∃ L : Pattern (D s) hi,
    HasPattern D p hi E L b ∧ ∀ x : OD, state x = b → ReducedAt D p hi ht hf E hE href r L x := by
  obtain ⟨x,hx⟩ := state_onto (D s) p b
  let q := (siteOwnerEquiv (D s) p).symm x
  have hq : siteToOwner (D s) p q = x := (siteOwnerEquiv (D s) p).apply_symm_apply x
  let o : StateFibre Q b := ⟨q,(siteToOwner_state (D s) p q).symm.trans
    ((congrArg (fun z : OD => state z) hq).trans hx)⟩
  let z := toNative (D s) p hi ht hf o x hx
  let par := parent D p hi ht hf o E hE href r
  let K := parentKernel Q C ht hf o par
  have spec := native_reduced D p hi ht hf o E hE href r hn hh hno within hj hc hinj lower z hforest
  obtain ⟨L,hL⟩ := pack_reduced p ht hf o K par z spec (fun _ _ h => h.2)
  exact ⟨L,hasPattern_of_native D p hi ht hf o E hE href r L z hL,
    fun y hy => native_bounds D p hi ht hf E hE href r L o z K hL y hy⟩

variable (a : X s)
local notation "H" => Data.higherCut (D s) E
local notation "owner" => Coordinate.value (Data.coord (D s)) a
local notation "LC" => classClone (Data.coord (D s)) H owner
local notation "word" => RelativeKernelGlobalization.classWord H owner (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)

include hn hh hno within hj hc hinj hforest lower in
/-- In the rigid case there is one ordered readout pattern that works on
    either state of the actual parent-refined domain. The two initial
    reduced patterns are retained for comparison of their stabilizers. -/
theorem native_common_pattern (rigid : ¬ RelativeNativeTransport.MixedConstant LC word) :
    ∃ L : Bool → Pattern (D s) hi,
      (∀ b, HasPattern D p hi E (L b) b ∧ ∀ x : OD, state x = b → ReducedAt D p hi ht hf E hE href r (L b) x) ∧
      ∀ b (x y : OD), Refined D p E x y ↔ state x = state y ∧ (H).r x.val.1 y.val.1 ∧ Agrees (L b) p x y := by
  classical
  have hex := state_pattern D p hi ht hf E hE href r hn hh hno within hj hc hinj hforest lower
  let L : Bool → Pattern (D s) hi := fun b => Classical.choose (hex b)
  have hL (b : Bool) := Classical.choose_spec (hex b)
  obtain ⟨f,hf',_,_,hin,proj⟩ := RelativeNativeTransport.normalized_projecting (D s) p E hE href a hh hj hc hforest rigid
  exact ⟨L,hL,common_pattern D p hi ht E hE href hf' L (fun b => (hL b).1) hin proj⟩

end
end NspFormalization.RelativePatternPackaging
