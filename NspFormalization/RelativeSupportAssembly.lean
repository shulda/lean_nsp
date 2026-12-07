import NspFormalization.RelativeSupportPattern

set_option maxHeartbeats 1000000

namespace NspFormalization.RelativeSupportAssembly
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern NativeBottomFamily RelativeBottomSites RelativeLowerSlices OwnerBoundedCoarsening CanonicalCutOperations Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : Data A s) (hi : Infinite (X s))

/-- An ordered family of at most two actual same-sort support readouts. -/
structure Pattern where
  size : Nat
  small : size ≤ 2
  read : Fin size → SlotRead D hi

variable {D hi} (L : Pattern D hi) (p : ExternalPair D)

def Agrees (x y : OwnerDomain D p) : Prop :=
  ∀ i, readOwner (L.read i) p x = readOwner (L.read i) p y

variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable {b : Bool} (o : StateFibre (RelativeBottomSites.projection D p) b)
local notation "Q" => RelativeBottomSites.projection D p
local notation "C" => RelativeBottomSites.cuts D p hi
local notation "Z" => NativeSite Q C ht hf o
local notation "T" => siteAction ht hf (OwnerSiteOrbit.readPair Q C ht hf o.val)
local notation "slot" => siteSlot ht hf (OwnerSiteOrbit.readPair Q C ht hf o.val)
local notation "W" => OwnerSiteCoarsening.action ht hf
local notation "P" => Point A ht hf

/-- The irredundant support pattern, measured at one base site. Its readouts
    are already defined on both states of the actual bottom domain. -/
def NativePattern (K : Setoid Z) (par : Hom T W) (z : Z) : Prop :=
  (∀ i, nativeHom (L.read i) p ht hf o z < par z) ∧
  (∀ i j, i ≠ j → ¬ nativeHom (L.read i) p ht hf o z ≤ nativeHom (L.read j) p ht hf o z) ∧
  ∀ x y, K.r x y ↔ par x = par y ∧ Agrees L p (nativeOwner D p hi ht hf o x) (nativeOwner D p hi ht hf o y)

theorem agrees_iff_native (x y : Z) :
    Agrees L p (nativeOwner D p hi ht hf o x) (nativeOwner D p hi ht hf o y) ↔
    ∀ i, nativeHom (L.read i) p ht hf o x = nativeHom (L.read i) p ht hf o y := by
  constructor
  · intro h i
    rw [nativeHom_owner,nativeHom_owner]
    exact congrArg (fun q => (Point.value ⟨(L.read i).kind,q⟩ : P)) (h i)
  · intro h i
    have e := h i
    rw [nativeHom_owner,nativeHom_owner] at e
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Point.value.inj e)).2

variable (K : Setoid Z) (par : Hom T W) (z : Z)

theorem nonroot_of_below {a b : P} (h : a < b) : a ≠ Point.root := by
  intro e
  have he : b ≤ a := by rw [e]; trivial
  exact (not_le_of_gt h) he


end
end NspFormalization.RelativeSupportAssembly

namespace NspFormalization.RelativeSupportAssembly
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern NativeBottomFamily RelativeBottomSites RelativeLowerSlices OwnerBoundedCoarsening CanonicalCutOperations Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : ∀ t, Data A t) (p : ExternalPair (D s)) (hi : Infinite (X s))
variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable {b : Bool} (o : StateFibre (RelativeBottomSites.projection (D s) p) b)
local notation "Q" => RelativeBottomSites.projection (D s) p
local notation "C" => RelativeBottomSites.cuts (D s) p hi
local notation "Z" => NativeSite Q C ht hf o
local notation "W" => OwnerSiteCoarsening.action ht hf
variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (href : Refines (D s).cut E)
variable (r : ParentRead D hi ht hf E hE href)
local notation "pr" => parent D p hi ht hf o E hE href r
local notation "OD" => OwnerDomain (D s) p
local notation "AK" => RelativeKernelGlobalization.ambientKernel (Data.coord (D s)) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)

/-- The state kernel refined by equality of the actual parent, now on the
    whole two-colour owner domain. -/
def HasPattern (L : Pattern (D s) hi) (b : Bool) : Prop :=
  ∀ x y : OD, state x = b → state y = b →
    (((AK).r x y ∧ ((D s).higherCut E).r x.val.1 y.val.1) ↔
    ((D s).higherCut E).r x.val.1 y.val.1 ∧ Agrees L p x y)

/-- Transfer the native reduced support to the original owner-edge domain,
    with parent equality retained rather than a new quotient kernel. -/
theorem hasPattern_of_native (L : Pattern (D s) hi) (z : Z)
    (h : NativePattern L p ht hf o (parentKernel Q C ht hf o pr) pr z) :
    HasPattern D p hi E L b := by
  intro x y hx hy
  let x' := toNative (D s) p hi ht hf o x hx
  let y' := toNative (D s) p hi ht hf o y hy
  have hk := nativeOwner_kernel (D s) p hi ht hf o x' y'
  have hp := parent_kernel D p hi ht hf o E hE href r x' y'
  have he := h.2.2 x' y'
  change ((nativeKernel Q C ht hf o).r x' y' ∧ pr x' = pr y') ↔
    pr x' = pr y' ∧ Agrees L p (nativeOwner (D s) p hi ht hf o x') (nativeOwner (D s) p hi ht hf o y') at he
  rw [hk,hp] at he
  simpa only [x',y',nativeOwner_toNative] using he

end
end NspFormalization.RelativeSupportAssembly

namespace NspFormalization.RelativeSupportAssembly
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern NativeBottomFamily RelativeBottomSites RelativeLowerSlices OwnerBoundedCoarsening CanonicalCutOperations Cslib.Complexity
open TransportQuotient
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : Data A s) (p : ExternalPair D) (hi : Infinite (X s))
local notation "OD" => OwnerDomain D p
local notation "Q" => RelativeBottomSites.projection D p
local notation "AK" => RelativeKernelGlobalization.ambientKernel (Data.coord D) (ownerFirst D p) (ownerSecond D p) (read_distinct D p)

/-- Both states are realized on the actual owner domain. -/
theorem state_onto : Function.Surjective (state : OD → Bool) := by
  intro b
  cases b
  · obtain ⟨x,y,h⟩ := p.realizedFirst
    let z : FineDomain D p := ⟨(x,y),Or.inl h⟩
    exact ⟨realToOwner D p z,(realToOwner_state D p z).trans ((state_false z).mpr h)⟩
  · obtain ⟨x,y,h⟩ := p.realizedSecond
    let z : FineDomain D p := ⟨(x,y),Or.inr h⟩
    exact ⟨realToOwner D p z,(realToOwner_state D p z).trans ((state_true z).mpr h)⟩

end
end NspFormalization.RelativeSupportAssembly

namespace NspFormalization.RelativeSupportAssembly
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern NativeBottomFamily RelativeBottomSites RelativeLowerSlices OwnerBoundedCoarsening CanonicalCutOperations Cslib.Complexity
open TransportQuotient
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : ∀ t, Data A t) (p : ExternalPair (D s)) (hi : Infinite (X s))
variable (ht : (full A).EdgeTransitive)
variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (href : Refines (D s).cut E)
local notation "OD" => OwnerDomain (D s) p
local notation "H" => Data.higherCut (D s) E
local notation "AK" => RelativeKernelGlobalization.ambientKernel (Data.coord (D s)) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "OP" => RelativeKernelGlobalization.globalOp (Data.coord (D s)) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "OPS" => RelativeKernelGlobalization.globalOps (Data.coord (D s)) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "ACT" => RelativeKernelGlobalization.globalAction (Data.coord (D s)) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)

/-- The actual two-state kernel with equality of the current parent. -/
def Refined (x y : OD) : Prop := (AK).r x y ∧ (H).r x.val.1 y.val.1

variable {f : Operation X 2} (hpoly : ListPreserving A f)

/-- Padding with one fixed site is a genuine operation on the owner domain. -/
def pad (a x : OD) : OD := OP f hpoly (two a x)

include hE href in
/-- Padding preserves the parent relation, also for inputs from different
    classes. -/
theorem pad_parent (a x y : OD) (h : (H).r x.val.1 y.val.1) :
    (H).r (pad D p hpoly a x).val.1 (pad D p hpoly a y).val.1 := by
  have eq := RelativeKernelGlobalization.parent_preserved (D s).coord H ((D s).higherCut_invariant E href hE)
    (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p) hpoly (two a x) (two a y) (by
      intro i
      rcases fin2_cases i with rfl | rfl
      · rfl
      · exact Quotient.sound h)
  exact Quotient.exact eq

include hE href in
theorem pad_preserved (a x y : OD) (h : Refined D p E x y) :
    Refined D p E (pad D p hpoly a x) (pad D p hpoly a y) := by
  refine ⟨?_,pad_parent D p E hE href hpoly a x y h.2⟩
  exact largest_preserved (act := (ACT).act) (ops := OPS) (s := state) 2 _ ⟨f,hpoly,rfl⟩ (two a x) (two a y) (by
    intro i
    rcases fin2_cases i with rfl | rfl
    · exact (AK).iseqv.refl a
    · exact h.1)

include ht in
/-- A common injective operation cancels an entire support after padding. -/
theorem pad_agrees (L : Pattern (D s) hi)
    (hforest : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f)) (a x y : OD) :
    Agrees L p (pad D p hpoly a x) (pad D p hpoly a y) ↔ Agrees L p x y := by
  constructor
  · intro h i
    have he := h i
    change readOwner (L.read i) p (OP f hpoly (two a x)) = readOwner (L.read i) p (OP f hpoly (two a y)) at he
    rw [readOwner_op (L.read i) p ht hpoly,readOwner_op (L.read i) p ht hpoly] at he
    have eq := congrFun (hforest (L.read i).kind he) 1
    simpa only [two_one] using eq
  · intro h i
    change readOwner (L.read i) p (OP f hpoly (two a x)) = readOwner (L.read i) p (OP f hpoly (two a y))
    rw [readOwner_op (L.read i) p ht hpoly,readOwner_op (L.read i) p ht hpoly]
    congr 1
    funext j
    rcases fin2_cases j with rfl | rfl
    · rfl
    · exact h i

variable (L : Bool → Pattern (D s) hi)
variable (patterns : ∀ b, HasPattern D p hi E (L b) b)
variable (hforest : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f))
def ProjectsFirst : Prop := ∀ a x : OwnerDomain (D s) p, state (pad D p hpoly a x) = state a
variable (projects : ProjectsFirst D p hpoly)

include ht hE href patterns hforest projects in
/-- Transfer a related pair to the readouts of either state by padding. -/
theorem pad_transfer (x y : OD) (h : Refined D p E x y) (b : Bool) : Agrees (L b) p x y := by
  obtain ⟨a,ha⟩ := state_onto (D s) p b
  have he := pad_preserved D p E hE href hpoly a x y h
  have hpa : state (pad D p hpoly a x) = b := (projects a x).trans ha
  have hpb : state (pad D p hpoly a y) = b := (projects a y).trans ha
  have hread := ((patterns b) _ _ hpa hpb).mp he
  exact (pad_agrees D p hi ht hpoly (L b) hforest a x y).mp hread.2

include ht hE href patterns hforest projects in
/-- Equality of either pattern, in the same state and parent, suffices. -/
theorem pad_reflect (x y : OD) (same : state x = state y) (par : (H).r x.val.1 y.val.1)
    (b : Bool) (agree : Agrees (L b) p x y) : Refined D p E x y := by
  obtain ⟨a,ha⟩ := state_onto (D s) p b
  have hpa : state (pad D p hpoly a x) = b := (projects a x).trans ha
  have hpb : state (pad D p hpoly a y) = b := (projects a y).trans ha
  have hp := pad_parent D p E hE href hpoly a x y par
  have he : Refined D p E (pad D p hpoly a x) (pad D p hpoly a y) :=
    ((patterns b) _ _ hpa hpb).mpr ⟨hp,(pad_agrees D p hi ht hpoly (L b) hforest a x y).mpr agree⟩
  have back := pad_transfer D p hi ht E hE href hpoly L patterns hforest projects _ _ he (state x)
  exact ((patterns (state x)) x y rfl same.symm).mpr ⟨par,(pad_agrees D p hi ht hpoly (L (state x)) hforest a x y).mp back⟩

include ht hE href patterns hforest projects in
/-- One actual ordered family of readout functions works on both states,
    after retaining equality of their parent and their bit. -/
theorem common_pattern (b : Bool) (x y : OD) : Refined D p E x y ↔
    state x = state y ∧ (H).r x.val.1 y.val.1 ∧ Agrees (L b) p x y := by
  constructor
  · intro h
    exact ⟨largest_same_state x y h.1,h.2,pad_transfer D p hi ht E hE href hpoly L patterns hforest projects x y h b⟩
  · rintro ⟨hs,hp,ha⟩
    exact pad_reflect D p hi ht E hE href hpoly L patterns hforest projects x y hs hp b ha

end
end NspFormalization.RelativeSupportAssembly
