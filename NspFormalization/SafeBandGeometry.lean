import NspFormalization.SafeBandCorrespondence

set_option maxHeartbeats 1500000

namespace NspFormalization.SafeBandGeometry
open TopSlice CutGeometry CoordinateForest OrbitAvoidance RankTransversal RankOrdered
open SafeBandCharts SafeBandCorrespondence SafeComponentIndependence
open OrderPlacement OrderPlacement.LocalOrder Cslib.Complexity TransversalRecurrence
open TopCuts ReferenceRankPlacement BinaryExtraction ActualCutForest SafeSpokeGeometry
open ExteriorSpokeExtrema

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
section Transport
variable [∀ t u, Finite (A.Colour t u)]
variable {s t : S} {E : Setoid (X s)} {F : Setoid (X t)}
variable (hE : ColourInvariant (A.colour s s) E) (hF : ColourInvariant (A.colour t t) F)
variable (e : CutEquiv hE hF)
variable (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
variable (floorE : AboveFloor A s E) (floorF : AboveFloor A t F)
include hh hno floorE floorF

/-- Equivariantly isomorphic above-floor cuts define precisely the same
    active real sorts and parent fibres, with the indicated change of value. -/
theorem chart_transport (u : S) (x : X u) :
    (SafeParentChart.chart hF).value u x =
      ((SafeParentChart.chart hE).value u x).map e.equiv := by
  by_cases he : Nonempty (SafeParentChart.ParentMap hE u)
  · let f := he.some
    rw [SafeParentChart.chart_value hE hh hno floorE f x,
        SafeParentChart.chart_value hF hh hno floorF (e.hom.comp f) x]
    rfl
  · have hf : ¬ Nonempty (SafeParentChart.ParentMap hF u) := by
      rintro ⟨f⟩
      exact he ⟨e.symm.hom.comp f⟩
    rw [SafeParentChart.chart_absent hE he x,SafeParentChart.chart_absent hF hf x]
    rfl

theorem chart_fibre_transport (u : S) (x : X u) (q : Quotient E) :
    (SafeParentChart.chart hF).value u x = some (e.equiv q) ↔
      (SafeParentChart.chart hE).value u x = some q := by
  rw [chart_transport hE hF e hh hno floorE floorF u x]
  cases h : (SafeParentChart.chart hE).value u x with
  | none => simp
  | some p => simp only [Option.map_some,Option.some.injEq,Equiv.apply_eq_iff_eq]

end Transport

/-- An original adjacent ordered rank; its parent chart is not part
    of the input. -/
structure RankSpec (A : Palette.{0,v,0} S X) where
  ref : S
  lower : Setoid (X ref)
  upper : Setoid (X ref)
  adjacent : Adjacent (A := A) lower upper
  floor : AboveFloor A ref lower
  colour : A.Colour ref ref
  rank : RankColour lower upper colour
  acyclic : ¬ Returns (fun x y : X ref => A.colour ref ref x y = colour)

namespace RankSpec
variable (B : RankSpec A)

theorem upper_floor : AboveFloor A B.ref B.upper :=
  fun F hi hm x y he => B.adjacent.refines x y (B.floor F hi hm x y he)

/-- The upper coordinate is a genuine forest index when it is proper. -/
def parentIndex (hp : Proper B.upper) : CutIndex A :=
  ⟨⟨B.ref,⟨B.upper,B.adjacent.upper⟩⟩,B.upper_floor,hp⟩

variable [∀ t u, Finite (A.Colour t u)]
variable (c : CutIndex A) (hp : Proper B.upper)
variable (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)

/-- A match of parent kinds in the actual forest yields an actual
    equivariant bijection of parent quotients. -/
noncomputable def parentEquiv (hk : (B.parentIndex hp).kind = c.kind) :
    CutEquiv B.adjacent.upper c.invariant :=
  let hm := (CutIndex.kind_eq_iff (B.parentIndex hp) c).mp hk
  CutIndex.cutEquiv_of_maps hh hno hm.1.some hm.2.some

noncomputable def select (hk : (B.parentIndex hp).kind = c.kind) (q : c.Point) :
    SelectedRank (SafeParentChart.chart c.invariant) q := by
  let e := B.parentEquiv c hp hh hno hk
  let o := Classical.choose (Quotient.mk_surjective (e.equiv.symm q))
  have ho : e.equiv (Quotient.mk B.upper o) = q := by
    rw [Classical.choose_spec (Quotient.mk_surjective (e.equiv.symm q)),e.equiv.apply_symm_apply]
  have hf (x : X B.ref) :
      (SafeParentChart.chart c.invariant).value B.ref x = some q ↔ B.upper.r o x := by
    rw [← ho,chart_fibre_transport B.adjacent.upper c.invariant e hh hno B.upper_floor c.floor]
    exact SafeParentChart.reference_fibre B.adjacent.upper hh hno B.upper_floor o x
  exact ⟨B.ref,B.lower,B.upper,B.adjacent,⟨o,(hf o).mpr (B.upper.iseqv.refl o)⟩,
    hf,B.floor,B.colour,B.rank,B.acyclic⟩

end RankSpec

section Selected
variable {Y : Type v} {C : Chart A Y} {q₀ : Y}
variable (R : SelectedRank C q₀)
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (trans : Hom.Transitive C.action)
include hom

/-- The reference sort carries a total real parent coordinate. -/
theorem reference_total (x : X R.ref) : ∃ q, C.value R.ref x = some q := by
  obtain ⟨a,ha⟩ := sort_transitive (full_edge_transitive hom) R.ref R.anchor.val x
  change a.forward R.ref R.anchor.val = x at ha
  exact ⟨C.action.act a q₀,ha ▸ C.forward_value a R.anchor.property⟩

noncomputable def realParent : Hom (sortAction A R.ref) C.action where
  toFun x := Classical.choose (reference_total R hom x)
  equivariant a x := by
    change Classical.choose (reference_total R hom (a.forward R.ref x)) =
      C.action.act a (Classical.choose (reference_total R hom x))
    apply Option.some.inj
    rw [← Classical.choose_spec (reference_total R hom (a.forward R.ref x)),
        C.forward_value a (Classical.choose_spec (reference_total R hom x))]

theorem real_parent_value (x : X R.ref) :
    C.value R.ref x = some (realParent R hom x) :=
  Classical.choose_spec (reference_total R hom x)

theorem real_parent_kernel (x y : X R.ref) :
    realParent R hom x = realParent R hom y ↔ R.upper.r x y := by
  rw [← R.kernel hom]
  change _ ↔ C.value R.ref x = C.value R.ref y
  rw [real_parent_value R hom x,real_parent_value R hom y,Option.some.injEq]

/-- The selected upper cut and the given actual parent coordinate have
    the same quotient, not just corresponding named classes. -/
noncomputable def quotientHom :
    Hom (RootedMaps.cutAction R.upper R.adjacent.upper) C.action where
  toFun := Quotient.lift (fun x => realParent R hom x)
    (fun x y h => (real_parent_kernel R hom x y).mpr h)
  equivariant a q := Quotient.inductionOn q (fun x => (realParent R hom).equivariant a x)

theorem quotient_read (x : X R.ref) :
    C.value R.ref x = some (quotientHom R hom (Quotient.mk R.upper x)) :=
  real_parent_value R hom x

noncomputable def quotientEquiv : Quotient R.upper ≃ Y :=
  Equiv.ofBijective (quotientHom R hom) ⟨by
    intro x y he
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
    exact Quotient.sound ((real_parent_kernel R hom a b).mp he),
    (quotientHom R hom).surjective trans (Quotient.mk R.upper R.anchor.val)⟩

theorem quotient_equivariant (a : Relabelling A) (q : Quotient R.upper) :
    quotientEquiv R hom trans ((RootedMaps.cutAction R.upper R.adjacent.upper).act a q) =
      C.action.act a (quotientEquiv R hom trans q) :=
  (quotientHom R hom).equivariant a q

theorem quotient_value (x : X R.ref) :
    C.value R.ref x = some (quotientEquiv R hom trans (Quotient.mk R.upper x)) :=
  quotient_read R hom x

omit hom in
theorem upper_floor : AboveFloor A R.ref R.upper :=
  fun F hi hm x y he => R.adjacent.refines x y (R.floor F hi hm x y he)

end Selected

section Geometry
variable {Y : Type v} {C : Chart A Y} {q₀ : Y}
variable (R : SelectedRank C q₀)
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (trans : Hom.Transitive C.action)
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

/-- The existing native menu theorem supplies the geometric package
    once the actual outside-parent condition is established. -/
noncomputable def geometry (q : Y)
    (outside : ∀ t (a : X R.ref) (z : X t),
      R.upper.r (R.representative trans q).val a → C.value t z ≠ some q →
      HasEnd (R.ambientData hom trans normal nonhard q) (A.colour R.ref t a z) z true) :
    let _ := R.chartOrder hom trans normal nonhard q;
    Geometry (R.localChart hom trans normal nonhard q) R.ref := by
  let _ := R.chartOrder hom trans normal nonhard q
  exact Classical.choice (show Nonempty (Geometry (R.localChart hom trans normal nonhard q) R.ref) from by
    obtain ⟨⟨link⟩,htri,⟨d,hd,hm⟩,hdense⟩ := SafeNativeMenu.placement_inputs C q R.adjacent
      (R.representative trans q).val (R.representative_fibre hom trans q) hom
      (R.sliceData hom trans normal nonhard q) normal nonhard trans
      (R.ambientData hom trans normal nonhard q) R.floor outside
    exact ⟨⟨link,htri,d,hd,hm,hdense⟩⟩)

theorem completion_dense (q : Y) :
    let _ := R.chartOrder hom trans normal nonhard q;
    DenselyOrdered (R.Value hom trans normal nonhard q) := by
  let _ := R.childOrder hom trans normal nonhard q
  let _ := (R.sliceData hom trans normal nonhard q).dense
  let _ := (R.sliceData hom trans normal nonhard q).noMin
  infer_instance

theorem completion_noMin (q : Y) :
    let _ := R.chartOrder hom trans normal nonhard q;
    NoMinOrder (R.Value hom trans normal nonhard q) := by
  let _ := R.childOrder hom trans normal nonhard q
  let _ := (R.sliceData hom trans normal nonhard q).dense
  let _ := (R.sliceData hom trans normal nonhard q).noMin
  infer_instance

theorem completion_noMax (q : Y) :
    let _ := R.chartOrder hom trans normal nonhard q;
    NoMaxOrder (R.Value hom trans normal nonhard q) := by
  let _ := R.childOrder hom trans normal nonhard q
  let _ := (R.sliceData hom trans normal nonhard q).dense
  let _ := (R.sliceData hom trans normal nonhard q).noMin
  let _ := (R.sliceData hom trans normal nonhard q).noMax
  infer_instance

theorem completion_nonempty (q : Y) : Nonempty (R.Value hom trans normal nonhard q) :=
  ⟨(R.localChart hom trans normal nonhard q).value R.ref (R.representative trans q).val⟩

end Geometry

section Canonical
variable (c : CutIndex A) {q₀ : c.Point}
variable (R : SelectedRank (SafeParentChart.chart c.invariant) q₀)
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

abbrev parentTrans : Hom.Transitive (SafeParentChart.chart c.invariant).action :=
  SafeParentChart.chart_transitive c.invariant (full_edge_transitive hom)

/-- Identify the selected rank's upper quotient with the canonical
    parent by its actual readout, for every selection of representatives. -/
noncomputable def canonicalEquiv : CutEquiv R.adjacent.upper c.invariant where
  equiv := quotientEquiv R hom (parentTrans c hom)
  equivariant := quotient_equivariant R hom (parentTrans c hom)

/-- Points outside the common actual parent have the required open direction
    in the selected original rank. No outside-state assumption. -/
theorem canonical_outside (q : c.Point) (t : S) (a : X R.ref) (z : X t)
    (ha : R.upper.r (R.representative (parentTrans c hom) q).val a)
    (hz : (SafeParentChart.chart c.invariant).value t z ≠ some q) :
    HasEnd (R.ambientData hom (parentTrans c hom) normal nonhard q) (A.colour R.ref t a z) z true := by
  let e := canonicalEquiv c R hom
  let o := (R.representative (parentTrans c hom) q).val
  have he : e.equiv (Quotient.mk R.upper o) = q :=
    Option.some.inj ((quotient_value R hom (parentTrans c hom) o).symm.trans
      (R.representative (parentTrans c hom) q).property)
  have ho : (SafeParentChart.chart R.adjacent.upper).value t z ≠ some (Quotient.mk R.upper o) := by
    intro ht
    have hh := (chart_fibre_transport R.adjacent.upper c.invariant e (full_edge_transitive hom)
      (StandardNonhard.obstructionFree nonhard hom) (upper_floor R) c.floor t z (Quotient.mk R.upper o)).mpr ht
    exact hz (hh.trans (congrArg some he))
  exact SafeNativeMenu.parent_outside R.adjacent o normal hom nonhard
    (R.ambientData hom (parentTrans c hom) normal nonhard q) R.floor (upper_floor R) t a z ha ho

/-- All placement inputs in every selected rank at every parent of this
    actual forest kind, obtained from the native ordered-rank theorem. -/
noncomputable def canonicalGeometry (q : c.Point) :
    let _ := R.chartOrder hom (parentTrans c hom) normal nonhard q;
    Geometry (R.localChart hom (parentTrans c hom) normal nonhard q) R.ref :=
  geometry R hom (parentTrans c hom) normal nonhard q
    (canonical_outside c R hom normal nonhard q)

end Canonical

section Root
/-- Universe-polymorphic version of the genuine one-point root. -/
def rootChart (A : Palette.{0,v,0} S X) : Chart A (ULift.{v} Unit) where
  action := ⟨fun _ _ => ⟨()⟩,fun x => by cases x; rfl,fun _ _ _ => rfl⟩
  value := fun _ _ => some ⟨()⟩
  equivariant _ _ _ := rfl

theorem root_trans (A : Palette.{0,v,0} S X) : Hom.Transitive (rootChart A).action := by
  rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩
  exact ⟨1,rfl⟩

namespace RankSpec
variable (B : RankSpec A)

/-- A rank with universal upper cut is selected at the actual root. -/
noncomputable def selectRoot (hall : ∀ a b, B.upper.r a b) :
    SelectedRank (rootChart A) ⟨()⟩ := by
  let o := Classical.choose B.rank
  exact ⟨B.ref,B.lower,B.upper,B.adjacent,⟨o,rfl⟩,
    fun x => ⟨fun _ => hall o x,fun _ => rfl⟩,B.floor,B.colour,B.rank,B.acyclic⟩

end RankSpec

variable {q₀ : ULift.{v} Unit} (R : SelectedRank (rootChart A) q₀)
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

noncomputable def rootGeometry (q : ULift.{v} Unit) :
    let _ := R.chartOrder hom (root_trans A) normal nonhard q;
    Geometry (R.localChart hom (root_trans A) normal nonhard q) R.ref :=
  geometry R hom (root_trans A) normal nonhard q (fun _ _ _ _ hz =>
    (hz (by cases q; rfl)).elim)

end Root

section Family
variable {Y T : Type v} {C : Chart A Y} {q₀ : Y}
variable (R : T → SelectedRank C q₀)
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (trans : Hom.Transitive C.action)
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {W : Bool → S → Type v} (w : ∀ d, Assignment (W d) X)

abbrev FamilyIndex := ChartIndex (C := C) (T := T) w

/-- All of the finite-family arguments use these exact dependent instances
    from the actual selected slice. -/
theorem family_dense (k : FamilyIndex (C := C) (T := T) w) :
    let _ := chartOrders R hom trans normal nonhard w k;
    DenselyOrdered (ChartValue R hom trans normal nonhard w k) :=
  completion_dense (R k.1) hom trans normal nonhard k.2.val

theorem family_noMin (k : FamilyIndex (C := C) (T := T) w) :
    let _ := chartOrders R hom trans normal nonhard w k;
    NoMinOrder (ChartValue R hom trans normal nonhard w k) :=
  completion_noMin (R k.1) hom trans normal nonhard k.2.val

theorem family_noMax (k : FamilyIndex (C := C) (T := T) w) :
    let _ := chartOrders R hom trans normal nonhard w k;
    NoMaxOrder (ChartValue R hom trans normal nonhard w k) :=
  completion_noMax (R k.1) hom trans normal nonhard k.2.val

theorem family_nonempty (k : FamilyIndex (C := C) (T := T) w) :
    Nonempty (ChartValue R hom trans normal nonhard w k) :=
  completion_nonempty (R k.1) hom trans normal nonhard k.2.val

omit [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] in
theorem finite_frame (k : FamilyIndex (C := C) (T := T) w) : FiniteFamily (ChartFrame R w k) :=
  refSlot_finite (R k.1).ref

end Family

section CanonicalFamily
variable (c : CutIndex A) {q₀ : c.Point} {T : Type v}
variable (R : T → SelectedRank (SafeParentChart.chart c.invariant) q₀)
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {W : Bool → S → Type v} (w : ∀ d, Assignment (W d) X)

/-- The finite family of actual selected ranks at all displayed parents
    has geometry, with no placement or exterior-state oracle. -/
noncomputable def canonicalFamilyGeometry (k : ChartIndex (C := SafeParentChart.chart c.invariant) (T := T) w) :
    let _ := chartOrders R hom (parentTrans c hom) normal nonhard w k;
    Geometry (charts R hom (parentTrans c hom) normal nonhard w k) (R k.1).ref :=
  canonicalGeometry c (R k.1) hom normal nonhard k.2.val

end CanonicalFamily

section RootFamily
variable {q₀ : ULift.{v} Unit} {T : Type v}
variable (R : T → SelectedRank (rootChart A) q₀)
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {W : Bool → S → Type v} (w : ∀ d, Assignment (W d) X)

noncomputable def rootFamilyGeometry (k : ChartIndex (C := rootChart A) (T := T) w) :
    let _ := chartOrders R hom (root_trans A) normal nonhard w k;
    Geometry (charts R hom (root_trans A) normal nonhard w k) (R k.1).ref :=
  rootGeometry (R k.1) hom normal nonhard k.2.val

end RootFamily

end NspFormalization.SafeBandGeometry
