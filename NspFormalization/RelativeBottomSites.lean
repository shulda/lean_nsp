import NspFormalization.NativeBottomFamily
import NspFormalization.OwnerRootedSlices
import NspFormalization.RelativeKernelGlobalization

namespace NspFormalization.RelativeBottomSites
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerSiteOrbit
open FinitaryImplications FinitarySiteTransport FinitaryOwnerTransport TransportQuotient
open RelativeOperations NativeBottomFamily
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : Data A s)

/-- Two distinct realized fine self colours outside the selected bottom cut. -/
structure ExternalPair where
  first : A.Colour s s
  second : A.Colour s s
  distinct : first ≠ second
  realizedFirst : ∃ x y, A.colour s s x y = first
  realizedSecond : ∃ x y, A.colour s s x y = second
  external : ∀ x y, A.colour s s x y = first ∨ A.colour s s x y = second → ¬ D.cut.r x y

variable (p : ExternalPair D)

abbrev fineWord : Word A := ⟨s,s,p.first,p.second,p.distinct⟩

/-- Any realized external colour has a unique fine lift on this owner palette. -/
theorem read_first_ne_id : D.coord.read p.first ≠ D.palette.identity () := by
  obtain ⟨x,y,h⟩ := p.realizedFirst
  intro he
  have hh : D.palette.colour () () (D.coord.value x) (D.coord.value y) = D.palette.identity () := by
    rw [D.coord.reads,h,he]
  exact p.external x y (Or.inl h) ((D.kernel x y).mpr ((D.palette.identity_iff () _ _).mp hh))

theorem read_second_ne_id : D.coord.read p.second ≠ D.palette.identity () := by
  obtain ⟨x,y,h⟩ := p.realizedSecond
  intro he
  have hh : D.palette.colour () () (D.coord.value x) (D.coord.value y) = D.palette.identity () := by
    rw [D.coord.reads,h,he]
  exact p.external x y (Or.inr h) ((D.kernel x y).mpr ((D.palette.identity_iff () _ _).mp hh))

theorem read_distinct : D.coord.read p.first ≠ D.coord.read p.second := by
  obtain ⟨x,y,hx⟩ := p.realizedFirst
  obtain ⟨z,w,hz⟩ := p.realizedSecond
  intro he
  have eq := D.readExternal x y z w (p.external x y (Or.inl hx)) (p.external z w (Or.inr hz)) (by rw [hx,hz,he])
  exact p.distinct (hx.symm.trans (eq.trans hz))

abbrev ownerFirst := D.coord.read p.first
abbrev ownerSecond := D.coord.read p.second
abbrev OwnerDomain := RelativeKernelGlobalization.Global (ownerFirst D p) (ownerSecond D p) (read_distinct D p)
abbrev FineDomain := FinitarySiteTransport.Domain (fineWord D p)

/-- Readback is exact for every real representative of a selected owner edge. -/
theorem first_iff (x y : X s) : D.palette.colour () () (D.coord.value x) (D.coord.value y) = ownerFirst D p ↔
    A.colour s s x y = p.first := by
  constructor
  · intro he
    obtain ⟨a,b,hab⟩ := p.realizedFirst
    have hx : ¬ D.cut.r x y := by
      intro h
      exact read_first_ne_id D p (he.symm.trans ((D.palette.identity_iff () _ _).mpr ((D.kernel x y).mp h)))
    have e := D.readExternal x y a b hx (p.external a b (Or.inl hab)) (by rw [← D.coord.reads,he,hab])
    exact e.trans hab
  · intro he
    rw [D.coord.reads,he]

theorem second_iff (x y : X s) : D.palette.colour () () (D.coord.value x) (D.coord.value y) = ownerSecond D p ↔
    A.colour s s x y = p.second := by
  constructor
  · intro he
    obtain ⟨a,b,hab⟩ := p.realizedSecond
    have hx : ¬ D.cut.r x y := by
      intro h
      exact read_second_ne_id D p (he.symm.trans ((D.palette.identity_iff () _ _).mpr ((D.kernel x y).mp h)))
    have e := D.readExternal x y a b hx (p.external a b (Or.inr hab)) (by rw [← D.coord.reads,he,hab])
    exact e.trans hab
  · intro he
    rw [D.coord.reads,he]

def realToOwner (x : FineDomain D p) : OwnerDomain D p :=
  ⟨(D.coord.value x.val.1,D.coord.value x.val.2),x.property.elim
    (fun h => Or.inl ((first_iff D p _ _).mpr h)) (fun h => Or.inr ((second_iff D p _ _).mpr h))⟩

theorem realToOwner_surj : Function.Surjective (realToOwner D p) := by
  intro z
  obtain ⟨a,ha⟩ := D.coord.onto z.val.1
  obtain ⟨b,hb⟩ := D.coord.onto z.val.2
  have hp : A.colour s s a b = p.first ∨ A.colour s s a b = p.second := by
    rcases z.property with h | h
    · apply Or.inl; apply (first_iff D p _ _).mp; rw [ha,hb]; exact h
    · apply Or.inr; apply (second_iff D p _ _).mp; rw [ha,hb]; exact h
  exact ⟨⟨(a,b),hp⟩,Subtype.ext (Prod.ext ha hb)⟩

theorem realToOwner_state (x : FineDomain D p) : state (realToOwner D p x) = state x := by
  rcases h : state x with _ | _
  · apply (state_false _).mpr
    exact (first_iff D p _ _).mpr ((state_false x).mp h)
  · apply (state_true _).mpr
    exact (second_iff D p _ _).mpr ((state_true x).mp h)

abbrev projection : Projection (fineWord D p) where
  left := D.cut
  right := D.cut
  left_inv := D.invariant
  right_inv := D.invariant
  inactive x y h₁ h₂ := by
    have he : realToOwner D p x = realToOwner D p y := Subtype.ext (Prod.ext ((D.kernel _ _).mp h₁) ((D.kernel _ _).mp h₂))
    rw [← realToOwner_state D p x,← realToOwner_state D p y,he]

theorem cuts (hi : Infinite (X s)) : OwnerSiteOrbit.Cuts (projection D p) where
  leftFloor := D.floor
  rightFloor := D.floor
  leftProper := D.proper hi
  rightProper := D.proper hi
  leftInfinite := D.index_infinite hi
  rightInfinite := D.index_infinite hi

def siteToOwner : (projection D p).Sites → OwnerDomain D p :=
  Quotient.lift (realToOwner D p) (fun _x _y h => Subtype.ext (Prod.ext ((D.kernel _ _).mp h.1) ((D.kernel _ _).mp h.2)))

@[simp] theorem siteToOwner_project (x : FineDomain D p) :
    siteToOwner D p ((projection D p).project x) = realToOwner D p x := rfl

theorem siteToOwner_bijective : Function.Bijective (siteToOwner D p) := by
  constructor
  · intro x y he
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Quotient.mk_surjective y
    apply Quotient.sound
    exact ⟨(D.kernel _ _).mpr (congrArg (fun z : OwnerDomain D p => z.val.1) he),
      (D.kernel _ _).mpr (congrArg (fun z : OwnerDomain D p => z.val.2) he)⟩
  · intro z
    obtain ⟨x,hx⟩ := realToOwner_surj D p z
    exact ⟨(projection D p).project x,hx⟩

def siteOwnerEquiv : (projection D p).Sites ≃ OwnerDomain D p :=
  Equiv.ofBijective (siteToOwner D p) (siteToOwner_bijective D p)

theorem siteToOwner_state (x : (projection D p).Sites) : state (siteToOwner D p x) =
    (projection D p).siteState (unrestrictedClone A) x := by
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  exact realToOwner_state D p a

theorem realToOwner_move (g : Relabelling A) (x : FineDomain D p) :
    realToOwner D p (FinitarySiteTransport.act (unrestrictedClone A) (fineWord D p) ⟨g,trivial⟩ x) =
      (RelativeKernelGlobalization.globalAction D.coord (ownerFirst D p) (ownerSecond D p) (read_distinct D p)).act g (realToOwner D p x) :=
  Subtype.ext (Prod.ext (D.coord.actionMap_eq g x.val.1).symm (D.coord.actionMap_eq g x.val.2).symm)

theorem siteToOwner_move (g : Relabelling A) (x : (projection D p).Sites) :
    siteToOwner D p (OwnerSiteOrbit.move (projection D p) g x) =
      (RelativeKernelGlobalization.globalAction D.coord (ownerFirst D p) (ownerSecond D p) (read_distinct D p)).act g (siteToOwner D p x) := by
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  exact realToOwner_move D p g a

theorem realToOwner_op {n : Nat} (f : Operation X n) (hf : ListPreserving A f) (xs : Fin n → FineDomain D p) :
    realToOwner D p (FinitarySiteTransport.op (unrestrictedClone A) (fineWord D p) f hf xs) =
      RelativeKernelGlobalization.globalOp D.coord (ownerFirst D p) (ownerSecond D p) (read_distinct D p) f hf (fun i => realToOwner D p (xs i)) :=
  Subtype.ext (Prod.ext (D.coord.induced_eq hf (fun i => (xs i).val.1)).symm (D.coord.induced_eq hf (fun i => (xs i).val.2)).symm)

theorem siteToOwner_op {n : Nat} (f : Operation X n) (hf : ListPreserving A f) (xs : Fin n → (projection D p).Sites) :
    siteToOwner D p (OwnerSiteOrbit.siteOp (projection D p) f hf xs) =
      RelativeKernelGlobalization.globalOp D.coord (ownerFirst D p) (ownerSecond D p) (read_distinct D p) f hf (fun i => siteToOwner D p (xs i)) := by
  let r (i : Fin n) : FineDomain D p := (xs i).out
  have hr : (fun i => (projection D p).project (r i)) = xs := funext (fun i => Quotient.out_eq _)
  rw [← hr,OwnerSiteOrbit.siteOp_project]
  exact realToOwner_op D p f hf r

/-- At the bottom, changing either representative preserves the actual
    external fine spoke, not just its owner colour. -/
theorem constant_spoke (a b : X s) (hab : ¬ D.cut.r a b) (x z : X s)
    (hax : D.cut.r a x) (he : A.colour s s x z = A.colour s s a b) :
    A.colour s s a z = A.colour s s a b := by
  have hxz : ¬ D.cut.r x z := fun h => hab ((D.invariant _ _ _ _ he).mp h)
  have haz : ¬ D.cut.r a z := fun h => hxz (D.cut.iseqv.trans (D.cut.iseqv.symm hax) h)
  apply D.readExternal a z a b haz hab
  rw [← D.coord.reads,(D.kernel a x).mp hax,D.coord.reads,he]

end
end NspFormalization.RelativeBottomSites

namespace NspFormalization.RelativeBottomSites
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerSiteOrbit
open FinitaryImplications FinitarySiteTransport FinitaryOwnerTransport TransportQuotient
open RelativeOperations NativeBottomFamily
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : Data A s) (p : ExternalPair D)
local notation "P" => projection D p
local notation "C" => unrestrictedClone A
local notation "G" => OwnerDomain D p
local notation "R" => siteToOwner D p
local notation "U" => RelativeKernelGlobalization.globalAction D.coord (ownerFirst D p) (ownerSecond D p) (read_distinct D p)
local notation "O" => RelativeKernelGlobalization.globalOps D.coord (ownerFirst D p) (ownerSecond D p) (read_distinct D p)
local notation "K" => RelativeKernelGlobalization.ambientKernel D.coord (ownerFirst D p) (ownerSecond D p) (read_distinct D p)
local notation "L" => Projection.siteKernel (projection D p) (unrestrictedClone A)

/-- The bijection identifies the two *largest* kernels, not just selected
    preserved equivalences. The operations used on both sides come from the
    same actual real list-preserving operation. -/
theorem kernel_iff (a b : (P).Sites) : (L).r a b ↔ (K).r (R a) (R b) := by
  let e := siteOwnerEquiv D p
  have eq (z : (P).Sites) : e z = R z := rfl
  constructor
  · intro h
    let T : Setoid G := ⟨fun x y => (L).r (e.symm x) (e.symm y),
      ⟨fun _ => (L).iseqv.refl _,(L).iseqv.symm,(L).iseqv.trans⟩⟩
    have he : Eligible (U).act O state T := by
      constructor
      · intro g x y hxy
        have move_eq (z : G) : e.symm ((U).act g z) = OwnerSiteOrbit.move P g (e.symm z) := by
          apply e.injective
          rw [Equiv.apply_symm_apply,eq,siteToOwner_move D p,← eq,Equiv.apply_symm_apply]
        change (L).r (e.symm ((U).act g x)) (e.symm ((U).act g y))
        rw [move_eq,move_eq]
        exact largest_invariant (⟨g,trivial⟩ : FinitarySiteTransport.Action C) _ _ hxy
      · rintro n op ⟨f,hf,rfl⟩ x y hxy
        have op_eq (z : Fin n → G) : e.symm (RelativeKernelGlobalization.globalOp D.coord (ownerFirst D p) (ownerSecond D p) (read_distinct D p) f hf z) =
            OwnerSiteOrbit.siteOp P f hf (fun i => e.symm (z i)) := by
          apply e.injective
          rw [Equiv.apply_symm_apply,eq,siteToOwner_op D p]
          congr 1
          funext i
          exact (e.apply_symm_apply (z i)).symm
        change (L).r (e.symm _) (e.symm _)
        rw [op_eq,op_eq]
        exact largest_preserved (ops := (P).siteOps C) n (OwnerSiteOrbit.siteOp P f hf)
          ⟨_,⟨f,hf,rfl⟩,rfl⟩ _ _ hxy
      · intro x y he
        have hxy := largest_same_state (e.symm x) (e.symm y) he
        rw [← siteToOwner_state D p,← siteToOwner_state D p,← eq,← eq,e.apply_symm_apply,e.apply_symm_apply] at hxy
        exact hxy
    apply le_largest he
    change (L).r (e.symm (R a)) (e.symm (R b))
    rw [← eq,← eq,e.symm_apply_apply,e.symm_apply_apply]
    exact h
  · intro h
    let T : Setoid (P).Sites := ⟨fun x y => (K).r (R x) (R y),
      ⟨fun _ => (K).iseqv.refl _,(K).iseqv.symm,(K).iseqv.trans⟩⟩
    have he : Eligible ((P).siteAct C) ((P).siteOps C) ((P).siteState C) T := by
      constructor
      · intro g x y hxy
        change (K).r (R (OwnerSiteOrbit.move P g.val x)) (R (OwnerSiteOrbit.move P g.val y))
        rw [siteToOwner_move D p,siteToOwner_move D p]
        exact largest_invariant g.val _ _ hxy
      · rintro n op ⟨g,⟨f,hf,rfl⟩,rfl⟩ x y hxy
        change ListPreserving A f at hf
        change (K).r (R (OwnerSiteOrbit.siteOp P f hf x)) (R (OwnerSiteOrbit.siteOp P f hf y))
        rw [siteToOwner_op D p,siteToOwner_op D p]
        exact largest_preserved (ops := O) n _ ⟨f,hf,rfl⟩ _ _ hxy
      · intro x y hxy
        rw [← siteToOwner_state D p,← siteToOwner_state D p]
        exact largest_same_state _ _ hxy
    exact le_largest he h

end
end NspFormalization.RelativeBottomSites

namespace NspFormalization.RelativeBottomSites
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerSiteOrbit
open FinitaryImplications FinitarySiteTransport FinitaryOwnerTransport TransportQuotient
open RelativeOperations NativeBottomFamily
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : Data A s) (p : ExternalPair D) (hi : Infinite (X s))
variable [∀ a b, Finite (A.Colour a b)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable {b : Bool} (o : StateFibre (projection D p) b)
local notation "P" => projection D p
local notation "C" => cuts D p hi
local notation "Z" => NativeSite (projection D p) (cuts D p hi) ht hf o
local notation "T" => siteAction ht hf (OwnerSiteOrbit.readPair (projection D p) (cuts D p hi) ht hf o.val)
local notation "slot" => siteSlot ht hf (OwnerSiteOrbit.readPair (projection D p) (cuts D p hi) ht hf o.val)
local notation "W" => OwnerSiteCoarsening.action ht hf
local notation "I" => Data.index D hi
local instance : Infinite (Data.index D hi).Point := D.index_infinite hi

/-- On each fixed-state native orbit the owner edge is still the actual
    edge on the chosen bottom coordinate. -/
def nativeOwner (x : Z) : OwnerDomain D p :=
  siteToOwner D p ((siteEquiv P C ht hf o).symm x).val

theorem nativeOwner_rep (x : Z) : nativeOwner D p hi ht hf o x = realToOwner D p (nativeRep P C ht hf o x) := by
  rw [← siteToOwner_project D p,nativeRep_project]
  rfl

theorem nativeOwner_kernel (x y : Z) : (nativeKernel P C ht hf o).r x y ↔
    (RelativeKernelGlobalization.ambientKernel D.coord (ownerFirst D p) (ownerSecond D p) (read_distinct D p)).r
      (nativeOwner D p hi ht hf o x) (nativeOwner D p hi ht hf o y) :=
  kernel_iff D p ((siteEquiv P C ht hf o).symm x).val ((siteEquiv P C ht hf o).symm y).val

/-- Choose the native orbit representative of an actual bottom site in
    the given state; this is an inverse, not an arbitrary matching. -/
def toNative (x : OwnerDomain D p) (hx : state x = b) : Z := by
  let q := (siteOwnerEquiv D p).symm x
  have hq : siteToOwner D p q = x := (siteOwnerEquiv D p).apply_symm_apply x
  have h : (P).siteState (unrestrictedClone A) q = b :=
    (siteToOwner_state D p q).symm.trans ((congrArg (fun z : OwnerDomain D p => state z) hq).trans hx)
  exact siteEquiv P C ht hf o ⟨q,h⟩

@[simp] theorem nativeOwner_toNative (x : OwnerDomain D p) (hx : state x = b) :
    nativeOwner D p hi ht hf o (toNative D p hi ht hf o x hx) = x := by
  unfold nativeOwner toNative
  rw [Equiv.symm_apply_apply]
  exact (siteOwnerEquiv D p).apply_symm_apply x

def readSlot (i : Fin 2) (x : Z) : (I).Point :=
  two ((P).readPair ((siteEquiv P C ht hf o).symm x).val).1
    ((P).readPair ((siteEquiv P C ht hf o).symm x).val).2 i

theorem readSlot_encode (i : Fin 2) (x : Z) : encode ht hf I (readSlot D p hi ht hf o i x) = slot i x := by
  have h := nativeRep_read P C ht hf o x
  rw [nativeRep_project] at h
  have e := congrFun h i
  rcases fin2_cases i with rfl | rfl
  · exact e
  · change encode ht hf (rightIndex P C) ((P).readPair ((siteEquiv P C ht hf o).symm x).val).2 = x.val 1
    simpa only [OwnerSiteOrbit.readPair,two_one] using e

theorem readSlot_rep (i : Fin 2) (x : Z) : readSlot D p hi ht hf o i x =
    Quotient.mk D.cut (two (nativeRep P C ht hf o x).val.1 (nativeRep P C ht hf o x).val.2 i) := by
  unfold readSlot
  rw [← nativeRep_project]
  rcases fin2_cases i with rfl | rfl
  · rfl
  · change Quotient.mk D.cut (nativeRep P C ht hf o x).val.2 =
      Quotient.mk D.cut (two (nativeRep P C ht hf o x).val.1 (nativeRep P C ht hf o x).val.2 1)
    rw [two_one]

def slotHom (i : Fin 2) : Hom T (I).action where
  toFun := readSlot D p hi ht hf o i
  equivariant g x := by
    apply encode_injective ht hf I
    exact (readSlot_encode D p hi ht hf o i ((T).act g x)).trans
      (((slot i).equivariant g x).trans
        ((congrArg ((W).act g) (readSlot_encode D p hi ht hf o i x).symm).trans
          ((encode ht hf I).equivariant g (readSlot D p hi ht hf o i x)).symm))

theorem slotHom_encode (i : Fin 2) : (encode ht hf I).comp (slotHom D p hi ht hf o i) = slot i := by
  exact Hom.ext (readSlot_encode D p hi ht hf o i)

variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (href : Refines D.cut E)
variable (within : ∀ a : FineDomain D p, E.r a.val.1 a.val.2)

include hE href within in
/-- An actual class readout in the canonical forest; its equality is the
    higher cut on the actual owner coordinate. -/
theorem parent_exists : ∃ parent : Hom T W,
    (∀ x i, slot i x ≤ parent x) ∧
    ∀ x y, parent x = parent y ↔
      (D.higherCut E).r (nativeOwner D p hi ht hf o x).val.1 (nativeOwner D p hi ht hf o y).val.1 := by
  obtain ⟨r,hr,hker⟩ := cut_readout ht hf I E hE href
  let parent := r.comp (slotHom D p hi ht hf o 0)
  have rp (i : Fin 2) (x : Z) : r (readSlot D p hi ht hf o i x) =
      r (Quotient.mk D.cut (two (nativeRep P C ht hf o x).val.1 (nativeRep P C ht hf o x).val.2 i)) :=
    congrArg r (readSlot_rep D p hi ht hf o i x)
  have equal (x : Z) : r (readSlot D p hi ht hf o 0 x) = r (readSlot D p hi ht hf o 1 x) := by
    rw [rp,rp]
    apply (hker _ _).mpr
    change Quotient.mk E (nativeRep P C ht hf o x).val.1 = Quotient.mk E (nativeRep P C ht hf o x).val.2
    exact Quotient.sound (within (nativeRep P C ht hf o x))
  refine ⟨parent,?_,?_⟩
  · intro x i
    rw [← readSlot_encode D p hi ht hf o i x]
    rcases fin2_cases i with rfl | rfl
    · exact hr _
    · change encode ht hf I (readSlot D p hi ht hf o 1 x) ≤ r (readSlot D p hi ht hf o 0 x)
      rw [equal]
      exact hr _
  · intro x y
    change r (readSlot D p hi ht hf o 0 x) = r (readSlot D p hi ht hf o 0 y) ↔ _
    rw [hker,readSlot_rep D p hi ht hf o 0 x,readSlot_rep D p hi ht hf o 0 y,
      nativeOwner_rep D p hi ht hf o x,nativeOwner_rep D p hi ht hf o y]
    change Quotient.mk E (nativeRep P C ht hf o x).val.1 = Quotient.mk E (nativeRep P C ht hf o y).val.1 ↔
      (D.higherCut E).r (D.coord.value (nativeRep P C ht hf o x).val.1) (D.coord.value (nativeRep P C ht hf o y).val.1)
    exact ⟨fun h => (D.higherCut_iff E href _ _).mp (Quotient.exact h),
      fun h => Quotient.sound ((D.higherCut_iff E href _ _).mpr h)⟩

end
end NspFormalization.RelativeBottomSites

namespace NspFormalization.RelativeBottomSites
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerSiteOrbit OwnerRootedSlices
open FinitaryImplications FinitarySiteTransport FinitaryOwnerTransport TransportQuotient
open RelativeOperations NativeBottomFamily Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : Data A s) (p : ExternalPair D)
variable (E : Setoid (X s)) (href : Refines D.cut E)

include href in
theorem inside_owner (within : ∀ a : FineDomain D p, E.r a.val.1 a.val.2) (z : OwnerDomain D p) :
    (D.higherCut E).r z.val.1 z.val.2 := by
  obtain ⟨a,rfl⟩ := realToOwner_surj D p z
  exact (D.higherCut_iff E href _ _).mp (within a)

variable (hi : Infinite (X s))
variable [∀ a b, Finite (A.Colour a b)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable {b : Bool} (o : StateFibre (projection D p) b)
local notation "P" => projection D p
local notation "C" => cuts D p hi
local notation "Z" => NativeSite (projection D p) (cuts D p hi) ht hf o
local notation "T" => siteAction ht hf (OwnerSiteOrbit.readPair (projection D p) (cuts D p hi) ht hf o.val)
local notation "slot" => siteSlot ht hf (OwnerSiteOrbit.readPair (projection D p) (cuts D p hi) ht hf o.val)
local notation "W" => OwnerSiteCoarsening.action ht hf
local notation "I" => Data.index D hi
local instance : Infinite (Data.index D hi).Point := D.index_infinite hi

section Local
variable (a₀ : X s) (hE : ColourInvariant (A.colour s s) E)
local notation "LS" => RelativeKernelGlobalization.LocalSite (D.higherCut E) (D.coord.value a₀) (ownerFirst D p) (ownerSecond D p) (read_distinct D p)
variable (within : ∀ a : FineDomain D p, E.r a.val.1 a.val.2)
local notation "forget" => RelativeKernelGlobalization.forget (D.higherCut E) (D.coord.value a₀) (ownerFirst D p) (ownerSecond D p) (read_distinct D p)

include href hE within in
/-- The actual relative kernel on a fixed state is exactly the native
    kernel on the corresponding ordered orbit. No class extension of an
    entire relative operation is required. -/
theorem localKernel_native (x y : LS) (hx : state (forget x) = b) (hy : state (forget y) = b) :
    (RelativeKernelGlobalization.localKernel D.coord (D.higherCut E) (D.coord.value a₀) (ownerFirst D p) (ownerSecond D p) (read_distinct D p)).r x y ↔
    (nativeKernel P C ht hf o).r (toNative D p hi ht hf o (forget x) hx) (toNative D p hi ht hf o (forget y) hy) := by
  rw [nativeOwner_kernel D p hi ht hf o,nativeOwner_toNative,nativeOwner_toNative]
  exact RelativeKernelGlobalization.localKernel_iff D.coord (D.higherCut E) (D.higherCut_invariant E href hE)
    (D.coord.value a₀) (ownerFirst D p) (ownerSecond D p) (read_distinct D p) (inside_owner D p E href within) ht x y

end Local

variable [Finite S] [DecidableEq S] [∀ a, Countable (X a)]
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

omit [∀ a, Countable (X a)] in
/-- A bottom coordinate supplies the exact matching/equality alternative
    used by the native rooted classification. -/
def bottomSpec : BottomSpec (fun t => (chooseData t hh hno).coord) s where
  cut := (chooseData s hh hno).cut
  invariant := (chooseData s hh hno).invariant
  kernel := (chooseData s hh hno).kernel
  bottom := (chooseData s hh hno).bottom hi

include hn hh hno in
/-- Either original slot is already an inactive bottom parameter, so
    neither original slice needs any hidden alignment. -/
theorem original_slice (z : Z) (K : Setoid Z) (hK : SiteCoarseningWitness.Invariant T K)
    (i j : Fin 2) (hne : i ≠ j) : SliceClassification ht hf T K (slot j) (slot i) := by
  let a := nativeRep P C ht hf o z
  let v (k : Fin 2) := two a.val.1 a.val.2 k
  have he : ¬ D.cut.r (v j) (v i) := by
    rcases fin2_cases i with rfl | rfl
    · have h : j = 1 := by omega
      subst j
      change ¬ D.cut.r a.val.2 a.val.1
      exact fun he => p.external a.val.1 a.val.2 a.property (D.cut.iseqv.symm he)
    · have h : j = 0 := by omega
      subst j
      change ¬ D.cut.r a.val.1 a.val.2
      exact p.external a.val.1 a.val.2 a.property
  have base : OrbitCuts I ((W).stabilizer (slot j z)) (slotHom D p hi ht hf o i z) := by
    change OrbitCuts I ((W).stabilizer (slot j z)) (readSlot D p hi ht hf o i z)
    rw [← readSlot_encode D p hi ht hf o j z,stabilizer_encode,readSlot_rep,readSlot_rep]
    exact constant_orbit hn hh hno I I (v i) (v j) (constant_spoke D (v j) (v i) he)
  have ker (x y : Z) (hopp : slot j x = slot j y)
      (hvar : slotHom D p hi ht hf o i x = slotHom D p hi ht hf o i y) : K.r x y := by
    have hv : slot i x = slot i y := by
      rw [← slotHom_encode D p hi ht hf o i,Hom.comp_apply,Hom.comp_apply,hvar]
    have heq : x = y := Subtype.ext (funext fun k => by
      have hk : k = i ∨ k = j := by omega
      rcases hk with rfl | rfl
      · exact hv
      · exact hopp)
    rw [heq]
  have h := slice_of_base ht hf T (site_transitive ht hf _) K hK I (slotHom D p hi ht hf o i) (slot j) z ker base
  rw [slotHom_encode] at h
  exact h

end
end NspFormalization.RelativeBottomSites
