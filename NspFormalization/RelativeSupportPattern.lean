import NspFormalization.RelativeLowerSlices

namespace NspFormalization.RelativeSupportPattern
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open NativeBottomFamily RelativeBottomSites RelativeLowerSlices OwnerBoundedCoarsening CanonicalCutOperations Cslib.Complexity
universe v u
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Reduction
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable [∀ t r, Finite (A.Colour t r)]
variable {Z : Type u} (T : Action (Relabelling A) Z)
variable (htrans : Hom.Transitive T) (z : Z)
local notation "W" => OwnerSiteCoarsening.action ht hf

include htrans in
/-- Comparable readouts on a transitive site orbit are redundant. -/
theorem reduce_pair (B : Fin 2 → Hom T W) :
    (∃ i : Fin 2, ∀ x y, (∀ j, B j x = B j y) ↔ B i x = B i y) ∨
    (¬ B 0 z ≤ B 1 z) ∧ (¬ B 1 z ≤ B 0 z) := by
  by_cases h01 : B 0 z ≤ B 1 z
  · refine Or.inl ⟨0,fun x y => ⟨fun h => h 0,?_⟩⟩
    intro h j
    rcases fin2_cases j with rfl | rfl
    · exact h
    · exact kernel_mono ht hf T htrans z (B 0) (B 1) h01 _ _ h
  by_cases h10 : B 1 z ≤ B 0 z
  · refine Or.inl ⟨1,fun x y => ⟨fun h => h 1,?_⟩⟩
    intro h j
    rcases fin2_cases j with rfl | rfl
    · exact kernel_mono ht hf T htrans z (B 1) (B 0) h10 _ _ h
    · exact h
  exact Or.inr ⟨h01,h10⟩

end Reduction

section Readout
variable {s : S} (D : Data A s) (hi : Infinite (X s))

/-- Exact inverse of the actual bottom-coordinate quotient, shared by
    both colour states. -/
def ownerQuotient : D.carrier ≃ (D.index hi).Point :=
  (Equiv.ofBijective D.quotientMap D.quotientMap_bijective).symm

theorem ownerQuotient_value (a : X s) : ownerQuotient D hi (D.coord.value a) = Quotient.mk D.cut a :=
  (Equiv.ofBijective D.quotientMap D.quotientMap_bijective).symm_apply_apply (Quotient.mk D.cut a)

theorem ownerQuotient_act (g : Relabelling A) (q : D.carrier) :
    ownerQuotient D hi (D.coord.actionMap g q) = ((D.index hi).action).act g (ownerQuotient D hi q) := by
  obtain ⟨x,rfl⟩ := D.coord.onto q
  rw [D.coord.actionMap_eq,ownerQuotient_value,ownerQuotient_value]
  rfl

theorem ownerQuotient_induced {n : Nat} {f : Operation X n} (h : ListPreserving A f) (xs : Fin n → D.carrier) :
    ownerQuotient D hi (D.coord.induced f () xs) =
      induced (D.index hi) f (fun i => ownerQuotient D hi (xs i)) := by
  apply (ownerQuotient D hi).symm.injective
  rw [Equiv.symm_apply_apply]
  change D.coord.induced f () xs = D.quotientMap (induced (D.index hi) f (fun i => ownerQuotient D hi (xs i)))
  rw [D.quotient_induced hi h]
  congr 1
  funext i
  exact ((ownerQuotient D hi).symm_apply_apply (xs i)).symm

/-- A support coordinate is an actual ancestor map out of one of the two
    bottom slots, with its canonical target type retained. It can be read
    on either colour, not just the orbit from which it was extracted. -/
structure SlotRead where
  slot : Fin 2
  kind : InfiniteKind A
  map : CutIndex.Map (D.index hi) (pick kind.val)

variable {D hi} (R : SlotRead D hi)
variable (p : ExternalPair D)

def readOwner (z : OwnerDomain D p) : (pick R.kind.val).Point :=
  R.map (ownerQuotient D hi (two z.val.1 z.val.2 R.slot))

def valueOwner (z : OwnerDomain D p) : Value A := ⟨R.kind,readOwner R p z⟩

theorem readOwner_move (g : Relabelling A) (z : OwnerDomain D p) :
    readOwner R p ((RelativeKernelGlobalization.globalAction D.coord (ownerFirst D p) (ownerSecond D p)
      (read_distinct D p)).act g z) =
      ((pick R.kind.val).action).act g (readOwner R p z) := by
  unfold readOwner
  rcases fin2_cases R.slot with h | h
  · simp only [h,two_zero]
    change R.map (ownerQuotient D hi (D.coord.actionMap g z.val.1)) = _
    rw [ownerQuotient_act,R.map.equivariant]
  · simp only [h,two_one]
    change R.map (ownerQuotient D hi (D.coord.actionMap g z.val.2)) = _
    rw [ownerQuotient_act,R.map.equivariant]

theorem valueOwner_move (g : Relabelling A) (z : OwnerDomain D p) :
    valueOwner R p ((RelativeKernelGlobalization.globalAction D.coord (ownerFirst D p) (ownerSecond D p)
      (read_distinct D p)).act g z) = (OwnerSupportStabilizers.action A).act g (valueOwner R p z) :=
  congrArg (fun q => (⟨R.kind,q⟩ : Value A)) (readOwner_move R p g z)

/-- Naturality on the entire two-state domain, for every actual operation
    and every arity. No canonicality of the operation is needed. -/
theorem readOwner_op (ht : (full A).EdgeTransitive) {n : Nat} {f : Operation X n}
    (h : ListPreserving A f) (zs : Fin n → OwnerDomain D p) :
    readOwner R p (RelativeKernelGlobalization.globalOp D.coord (ownerFirst D p) (ownerSecond D p)
      (read_distinct D p) f h zs) =
      induced (pick R.kind.val) f (fun i => readOwner R p (zs i)) := by
  unfold readOwner
  rcases fin2_cases R.slot with he | he
  · simp only [he,two_zero]
    change R.map (ownerQuotient D hi (D.coord.induced f () (fun i => (zs i).val.1))) = _
    rw [ownerQuotient_induced D hi h,map_commutes (D.index hi) ht R.map h]
  · simp only [he,two_one]
    change R.map (ownerQuotient D hi (D.coord.induced f () (fun i => (zs i).val.2))) = _
    rw [ownerQuotient_induced D hi h,map_commutes (D.index hi) ht R.map h]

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
local instance : Infinite (D.index hi).Point := D.index_infinite hi

/-- The extension is an actual equivariant forest readout on the original
    fixed-state native orbit. -/
def nativeHom : Hom T W where
  toFun z := Point.value ⟨R.kind,R.map (RelativeBottomSites.slotHom D p hi ht hf o R.slot z)⟩
  equivariant g z := by
    change Point.value ⟨R.kind,R.map (RelativeBottomSites.slotHom D p hi ht hf o R.slot ((T).act g z))⟩ =
      Point.value ⟨R.kind,(pick R.kind.val).action.act g (R.map (RelativeBottomSites.slotHom D p hi ht hf o R.slot z))⟩
    rw [(RelativeBottomSites.slotHom D p hi ht hf o R.slot).equivariant,R.map.equivariant]

/-- The very same readout is obtained on the actual owner edge. -/
theorem nativeHom_owner (z : Z) : nativeHom R p ht hf o z =
    Point.value (valueOwner R p (nativeOwner D p hi ht hf o z)) := by
  unfold nativeHom valueOwner readOwner
  rw [nativeOwner_rep]
  change Point.value ⟨R.kind,R.map (readSlot D p hi ht hf o R.slot z)⟩ = _
  rw [readSlot_rep]
  rcases fin2_cases R.slot with h | h
  · simp only [h,two_zero,realToOwner,ownerQuotient_value]
  · simp only [h,two_one,realToOwner,ownerQuotient_value]

/-- Extend an arbitrary native readout above an original slot, provided it
    is nonroot, to one real same-sort map on both colour states. -/
theorem extend_readout (z : Z) (i : Fin 2) (U : Hom T W) (ha : slot i z ≤ U z)
    (hroot : U z ≠ Point.root) :
    ∃ r : SlotRead D hi, r.slot = i ∧ nativeHom r p ht hf o = U := by
  cases he : U z with
  | root => exact False.elim (hroot he)
  | value v =>
    let a := RelativeBottomSites.slotHom D p hi ht hf o i z
    have hb : encode ht hf (D.index hi) a ≤ Point.value v := by
      rw [← he]
      change encode ht hf (D.index hi) (readSlot D p hi ht hf o i z) ≤ U z
      rw [readSlot_encode]
      exact ha
    obtain ⟨m,hm⟩ := ancestorRead_value ht hf (D.index hi) a v hb
    let r : SlotRead D hi := ⟨i,v.1,m⟩
    refine ⟨r,rfl,Hom.ext_at (site_transitive ht hf _) z ?_⟩
    have hbase := ancestorRead_base ht hf (D.index hi) a (Point.value v) hb
    rw [hm] at hbase
    change Point.value ⟨v.1,m a⟩ = U z
    exact hbase.trans he.symm

end Readout
end
end NspFormalization.RelativeSupportPattern
