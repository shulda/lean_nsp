import NspFormalization.NativeBottomFamily
import NspFormalization.HierarchicalAncestorSchedule

namespace NspFormalization.HierarchicalBottomAlgebraicity
open OrbitAvoidance CoordinateForest CutGeometry RootedMaps BinaryExtraction
open ActualCutForest TopCuts OwnerFrameAlgebraicity PacketSwaps
open HierarchicalBracketAvoidance HierarchicalCoherentAvoidance HierarchicalLevelPlacement
open Cslib.Complexity HierarchicalAncestorSchedule SafeBandGeometry SafeBandCharts

universe g u v i

section OrbitMaps
variable {G : Type g} [Group G] {U : Type u} {Z : Type v}
variable {R : Action G U} {T : Action G Z} (f : Hom R T)
variable (H : SubgroupData G) (x : U)

def orbitMap (z : R.Orbit H x) : T.Orbit H (f x) :=
  ⟨f z.val,by
    obtain ⟨a,ha,he⟩ := z.property
    exact ⟨a,ha,(f.equivariant a x).symm.trans (congrArg f he)⟩⟩

theorem orbitMap_surjective : Function.Surjective (orbitMap f H x) := by
  intro z
  obtain ⟨a,ha,he⟩ := z.property
  exact ⟨⟨R.act a x,a,ha,rfl⟩,Subtype.ext ((f.equivariant a x).trans he)⟩

theorem finite_image (hf : Finite (R.Orbit H x)) : Finite (T.Orbit H (f x)) := by
  let _ := hf
  exact Finite.of_surjective (orbitMap f H x) (orbitMap_surjective f H x)

theorem finite_of_fibres (hf : ∀ z : Z, Finite {u : U // f u = z})
    (ht : Finite (T.Orbit H (f x))) : Finite (R.Orbit H x) := by
  let _ := ht
  let (z : T.Orbit H (f x)) : Finite {u : U // f u = z.val} := hf z.val
  let e (z : R.Orbit H x) : Sigma (fun t : T.Orbit H (f x) => {u : U // f u = t.val}) :=
    ⟨orbitMap f H x z,⟨z.val,rfl⟩⟩
  exact Finite.of_injective e (fun a b he => Subtype.ext
    (congrArg (fun z : Sigma (fun t : T.Orbit H (f x) => {u : U // f u = t.val}) => z.2.val) he))

theorem finite_iff (hf : ∀ z : Z, Finite {u : U // f u = z}) :
    Finite (R.Orbit H x) ↔ Finite (T.Orbit H (f x)) :=
  ⟨finite_image f H x,finite_of_fibres f H x hf⟩

theorem finite_top_iff (htrans : Hom.Transitive T) (z : Z) :
    Finite (T.Orbit SubgroupData.top z) ↔ Finite Z := by
  constructor
  · intro h
    let _ := h
    exact Finite.of_surjective (fun a : T.Orbit SubgroupData.top z => a.val) (fun y => by
      obtain ⟨a,ha⟩ := htrans z y
      exact ⟨⟨y,a,trivial,ha⟩,rfl⟩)
  · intro h
    let _ := h
    exact Finite.of_injective Subtype.val Subtype.val_injective

end OrbitMaps

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Bottom
variable {s : S} (D : NativeBottomFamily.Data A s) (hi : Infinite (X s))

include hi in
/-- The selected infinite-sort bottom cut is a proper above-floor cut,
    and each actual fibre has one or two points. -/
theorem bottom_finite_fibre (q : Quotient D.cut) :
    Finite {x : X s // Quotient.mk D.cut x = q} := by
  classical
  obtain ⟨o,rfl⟩ := Quotient.mk_surjective q
  rcases D.bottom hi with hm | ⟨he,_⟩
  · obtain ⟨p,_,hp,cover⟩ := hm o
    let code (z : {x : X s // Quotient.mk D.cut x = Quotient.mk D.cut o}) : Bool := decide (z.val = o)
    apply Finite.of_injective code
    intro a b hab
    apply Subtype.ext
    have ha := cover a.val (D.cut.symm (Quotient.exact a.property))
    have hb := cover b.val (D.cut.symm (Quotient.exact b.property))
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact ha.trans hb.symm
    · exfalso; simp [code,ha,hb,hp] at hab
    · exfalso; simp [code,ha,hb,hp] at hab
    · exact ha.trans hb.symm
  · apply Finite.of_injective (fun _ : {x : X s // Quotient.mk D.cut x = Quotient.mk D.cut o} => ())
    intro a b _
    exact Subtype.ext (((he _ _).mp (Quotient.exact a.property)).trans
      ((he _ _).mp (Quotient.exact b.property)).symm)

/-- The actual orbit of a real point is finite exactly when that of its
    selected bottom value is finite. No assumption on the stabilizer. -/
theorem bottom_orbit_iff (H : SubgroupData (Relabelling A)) (x : X s) :
    Finite ((sortAction A s).Orbit H x) ↔
      Finite ((D.index hi).action.Orbit H (Quotient.mk D.cut x)) :=
  finite_iff (toCut D.cut D.invariant) H x (bottom_finite_fibre D hi)

/-- Any invariant cut refining the bottom cut has the same finiteness of
    orbit, even when it is below the matching floor. -/
theorem finer_orbit_iff (H : SubgroupData (Relabelling A))
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (href : Refines E D.cut) (x : X s) :
    Finite ((cutAction E hE).Orbit H (Quotient.mk E x)) ↔
      Finite ((D.index hi).action.Orbit H (Quotient.mk D.cut x)) := by
  let f := toCut E hE
  let g := toCut D.cut D.invariant
  have hker : ∀ a b, f a = f b → g a = g b :=
    fun a b he => Quotient.sound (href a b (Quotient.exact he))
  let m := Hom.factor f g (toCut_surjective E hE) hker
  constructor
  · intro h
    have he := Hom.factor_apply f g (toCut_surjective E hE) hker x
    change m (Quotient.mk E x) = Quotient.mk D.cut x at he
    rw [← he]
    exact finite_image m H (Quotient.mk E x) h
  · intro h
    exact finite_image f H x ((bottom_orbit_iff D hi H x).mpr h)

end Bottom

section Ancestry
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (normal : ∀ J : S → Type v, TriangleNormal A J)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {I : Type i} [Finite I] (F : I → FramePoint A)

include hom normal nonhard in
/-- The original mixed-frame algebraicity theorem, in exact map form.
    An infinite above-floor carrier has no algebraicity over the empty
    frame, so a finite orbit is determined by one actual frame entry. -/
theorem owner_frame_iff (d : CutIndex A) (hd : Infinite d.Point) (y : d.Point) :
    Finite (d.action.Orbit (FramePoint.stabilizer F) y) ↔
      ∃ j : I, ∃ f : Hom (F j).action d.action, f (F j).val = y := by
  let : Infinite (X d.sort) := Infinite.of_surjective (Quotient.mk d.cut) Quotient.mk_surjective
  constructor
  · intro alg
    rcases UnaryOwnerAlgebraicity.unary_algebraicity normal hom nonhard
      (fun j => (F j).sort) (fun j => (F j).cut) (fun j => (F j).invariant)
      d.cut d.invariant (fun j => (F j).val) y alg with h | ⟨j,hj⟩
    · exact (hd.not_finite ((finite_top_iff (d.transitive (full_edge_transitive hom)) y).mp h)).elim
    · exact ⟨j,(unary_owner_iff_map normal hom nonhard (F j).cut (F j).invariant
          d.cut d.invariant d.floor (F j).val y).mp hj⟩
  · rintro ⟨j,f,hf⟩
    apply orbit_finite_mono d.action (H := FramePoint.stabilizer F) (K := (F j).action.stabilizer (F j).val) (fun _ h => h j) y
    exact (unary_owner_iff_map normal hom nonhard (F j).cut (F j).invariant
      d.cut d.invariant d.floor (F j).val y).mpr ⟨f,hf⟩

include hom normal nonhard in
/-- Real algebraicity over an arbitrary finite mixed frame is exactly
    ancestry of the selected bottom value, including packet partners. -/
theorem real_frame_iff {s : S} (D : NativeBottomFamily.Data A s) (hi : Infinite (X s)) (x : X s) :
    Finite ((sortAction A s).Orbit (FramePoint.stabilizer F) x) ↔
      ∃ j : I, ∃ f : Hom (F j).action (D.index hi).action, f (F j).val = Quotient.mk D.cut x := by
  rw [bottom_orbit_iff D hi]
  exact owner_frame_iff hom normal nonhard F (D.index hi) (D.index_infinite hi) _

end Ancestry

section Separation
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)]
variable (hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (normal : ∀ J : S → Type v, TriangleNormal A J)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {K : Type v} {W : K → S → Type v} {V : S → Type v}
variable (base : Assignment V X) (w : Lifts (W := W) (X := X))

/-- Separation for arbitrary actual invariant cut targets and arbitrary
    real-to-cut equivariant maps, including cuts below the matching floor. -/
def AllCutSeparated : Prop :=
  ∀ k l, k ≠ l → ∀ (i : Sigma (W k)) (j : Sigma (W l))
    (s : S) (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (f : SafeParentChart.ParentMap hE i.1) (g : SafeParentChart.ParentMap hE j.1)
    (y : Quotient E), f (w k i.1 i.2) = y → g (w l j.1 j.2) = y →
    Finite ((cutAction E hE).Orbit (FramePoint.stabilizer (baseFrame (A := A) base)) y)

/-- Distinct diagrams may share a real point only if it is algebraic
    over the actual common real base. -/
def RealSeparated : Prop :=
  ∀ k l, k ≠ l → ∀ s (i : W k s) (j : W l s), w k s i = w l s j →
    Finite ((sortAction A s).Orbit (FramePoint.stabilizer (baseFrame (A := A) base)) (w k s i))

variable (D : ∀ s, NativeBottomFamily.Data A s)
variable (sep : ∀ d : CutIndex A, Separated base d w)

include hom nonhard D sep in
/-- Every shared actual cut value is algebraic. Above the bottom this
    follows directly from the placement; below it finite bottom fibres
    suffice. Finite sorts and the indiscrete cut need no avoidance. -/
theorem all_cut_separation : AllCutSeparated (A := A) base w := by
  intro k l hn i j s E hE f g y hf hg
  let H := FramePoint.stabilizer (baseFrame (A := A) base)
  change Finite ((cutAction E hE).Orbit H y)
  have hh := full_edge_transitive hom
  have hno := StandardNonhard.obstructionFree nonhard hom
  by_cases hi : Infinite (X s)
  · let B := D s
    have halign : PointAlign (A.colour s s) := by
      intro x z
      obtain ⟨a,ha⟩ := sort_transitive hh s x z
      exact ⟨⟨a.forward s,a.backward s,a.backward_forward s,a.forward_backward s⟩,ha,a.preserves s s⟩
    rcases CutChain.comparable hno B.cut E B.invariant hE halign with hb | he
    · have hfloor : AboveFloor A s E := fun F hF htwo x z hz => hb x z (B.floor F hF htwo x z hz)
      by_cases hp : Proper E
      · let d : CutIndex A := ⟨⟨s,⟨E,hE⟩⟩,hfloor,hp⟩
        have readf : (SafeParentChart.chart d.invariant).value i.1 (w k i.1 i.2) = some y := by
          rw [SafeParentChart.chart_value d.invariant hh hno d.floor f,hf]
        have readg : (SafeParentChart.chart d.invariant).value j.1 (w l j.1 j.2) = some y := by
          rw [SafeParentChart.chart_value d.invariant hh hno d.floor g,hg]
        exact not_infinite_iff_finite.mp (sep d k l hn i j y readf readg)
      · let : Subsingleton (Quotient E) := ⟨fun a b => Quotient.inductionOn₂ a b (fun x z =>
          Quotient.sound (Classical.byContradiction (fun h => hp ⟨x,z,h⟩)))⟩
        let : Finite (Quotient E) := Finite.of_subsingleton
        exact Finite.of_injective Subtype.val Subtype.val_injective
    · let d := B.index hi
      let a := toCut E hE
      let b := toCut B.cut B.invariant
      have hker : ∀ x z, a x = a z → b x = b z :=
        fun x z h => Quotient.sound (he x z (Quotient.exact h))
      let m := Hom.factor a b (toCut_surjective E hE) hker
      have readf : (SafeParentChart.chart d.invariant).value i.1 (w k i.1 i.2) = some (m y) := by
        rw [SafeParentChart.chart_value d.invariant hh hno d.floor (m.comp f)]
        change some (m (f (w k i.1 i.2))) = some (m y)
        rw [hf]
      have readg : (SafeParentChart.chart d.invariant).value j.1 (w l j.1 j.2) = some (m y) := by
        rw [SafeParentChart.chart_value d.invariant hh hno d.floor (m.comp g)]
        change some (m (g (w l j.1 j.2))) = some (m y)
        rw [hg]
      have hfin : Finite (d.action.Orbit H (m y)) := not_infinite_iff_finite.mp (sep d k l hn i j _ readf readg)
      obtain ⟨x,rfl⟩ := Quotient.mk_surjective y
      have hm := Hom.factor_apply a b (toCut_surjective E hE) hker x
      change m (Quotient.mk E x) = Quotient.mk B.cut x at hm
      rw [hm] at hfin
      exact (finer_orbit_iff B hi H E hE he x).mpr hfin
  · let : Finite (X s) := not_infinite_iff_finite.mp hi
    let : Finite (Quotient E) := Finite.of_surjective (Quotient.mk E) Quotient.mk_surjective
    exact Finite.of_injective Subtype.val Subtype.val_injective

include hom nonhard D sep in
/-- In particular, actual equalities of real points require algebraicity;
    no additional final motion at real or packet level is needed. -/
theorem real_separation : RealSeparated (A := A) base w := by
  intro k l hn s i j he
  let H := FramePoint.stabilizer (baseFrame (A := A) base)
  change Finite ((sortAction A s).Orbit H (w k s i))
  by_cases hi : Infinite (X s)
  · let B := D s
    let d := B.index hi
    have hh := full_edge_transitive hom
    have hno := StandardNonhard.obstructionFree nonhard hom
    have hread (x : X s) : (SafeParentChart.chart d.invariant).value s x = some (Quotient.mk B.cut x) :=
      SafeParentChart.self_value d.invariant hh hno d.floor x
    have h := sep d k l hn ⟨s,i⟩ ⟨s,j⟩ (Quotient.mk B.cut (w k s i))
      (hread (w k s i)) ((hread (w l s j)).trans (congrArg (fun x => some (Quotient.mk B.cut x)) he.symm))
    exact (bottom_orbit_iff B hi H (w k s i)).mpr (not_infinite_iff_finite.mp h)
  · let : Finite (X s) := not_infinite_iff_finite.mp hi
    exact Finite.of_injective Subtype.val Subtype.val_injective

end Separation

section Global
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (normal : ∀ J : S → Type v, TriangleNormal A J)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {K : Type v} [Finite K] [Nonempty K] {W : K → S → Type v} {V : S → Type v}
variable (base : Assignment V X) (idx : ∀ k s, V s → W k s)
variable (hV : FiniteFamily V) (hW : ∀ k, FiniteFamily (W k))
variable (rep : CutIndex.Kind A → CutIndex A)
variable (root : Level hom normal nonhard base idx (rootChart A) (root_trans A))
variable (levels : ∀ p, Level hom normal nonhard base idx (SafeParentChart.chart (rep p).invariant) (parentTrans (rep p) hom))
variable (hrep : ∀ p, (rep p).kind = p)

include hV hW hrep in
/-- Global placement with separation at every original invariant cut and
    at real points, not only the above-floor representative coordinates.
    The bottom family is selected by the native classification. -/
theorem global_placement_all (w : Lifts (W := W) (X := X)) (hw : Shared base idx w)
    (hr : root.Eligible w) (he : ∀ p, (levels p).Eligible w) :
    ∃ a : K → Relabelling A, (∀ k, FixesBase base (a k)) ∧
      root.Placed (moved a w) ∧ (∀ p, (levels p).Placed (moved a w)) ∧
      (∀ d : CutIndex A, Separated base d (moved a w)) ∧
      AllCutSeparated (A := A) base (moved a w) ∧ RealSeparated (A := A) base (moved a w) := by
  obtain ⟨a,ha,hroot,hlevels,hsep⟩ := global_placement hom normal nonhard base idx hV hW rep root levels hrep w hw hr he
  let D (s : S) := NativeBottomFamily.chooseData s hom nonhard
  exact ⟨a,ha,hroot,hlevels,hsep,all_cut_separation hom nonhard base (moved a w) D hsep,
    real_separation hom nonhard base (moved a w) D hsep⟩

end Global

section RealAncestry
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (normal : ∀ J : S → Type v, TriangleNormal A J)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {V : S → Type v} (base : Assignment V X) (hV : FiniteFamily V)

include hV hom normal nonhard in
/-- Over a real base, an infinite proper owner value is algebraic iff it
    is actually read by one of the base points. The converse is fixation
    by an equivariant map, not a further compactness assumption. -/
theorem base_value_iff (d : CutIndex A) (hd : Infinite d.Point) (y : d.Point) :
    Finite (d.action.Orbit (FramePoint.stabilizer (baseFrame (A := A) base)) y) ↔
      ∃ i : Sigma V, (SafeParentChart.chart d.invariant).value i.1 (base i.1 i.2) = some y := by
  let : Finite (Sigma V) := hV.to_finite
  let hh := full_edge_transitive hom
  let hno := StandardNonhard.obstructionFree nonhard hom
  rw [owner_frame_iff hom normal nonhard (baseFrame (A := A) base) d hd]
  constructor
  · rintro ⟨i,f,hf⟩
    let g : SafeParentChart.ParentMap d.invariant i.1 :=
      f.comp (toCut (FramePoint.equalityCut i.1) (FramePoint.equality_inv i.1))
    refine ⟨i,?_⟩
    rw [SafeParentChart.chart_value d.invariant hh hno d.floor g]
    exact congrArg some hf
  · rintro ⟨i,hi⟩
    classical
    by_cases h : Nonempty (SafeParentChart.ParentMap d.invariant i.1)
    · let g := h.some
      have hg := SafeParentChart.chart_value d.invariant hh hno d.floor g (base i.1 i.2)
      have he : g (base i.1 i.2) = y := Option.some.inj (hg.symm.trans hi)
      let f : Hom (baseFrame (A := A) base i).action d.action := {
        toFun := Quotient.lift (fun x => g x) (fun _ _ h => congrArg g h)
        equivariant a q := Quotient.inductionOn q (fun x => g.equivariant a x) }
      exact ⟨i,f,he⟩
    · rw [SafeParentChart.chart_absent d.invariant h] at hi
      contradiction

include hV hom normal nonhard in
/-- No empty-frame exceptional case is possible for a proper cut of an
    infinite original sort, by the native finite-section obstruction. -/
theorem proper_base_value_iff (d : CutIndex A) (hi : Infinite (X d.sort)) (y : d.Point) :
    Finite (d.action.Orbit (FramePoint.stabilizer (baseFrame (A := A) base)) y) ↔
      ∃ i : Sigma V, (SafeParentChart.chart d.invariant).value i.1 (base i.1 i.2) = some y := by
  let _ := hi
  have hh := full_edge_transitive hom
  have ha : PointAlign (A.colour d.sort d.sort) := by
    intro x z
    obtain ⟨a,he⟩ := sort_transitive hh d.sort x z
    exact ⟨⟨a.forward d.sort,a.backward d.sort,a.backward_forward d.sort,a.forward_backward d.sort⟩,
      he,a.preserves d.sort d.sort⟩
  exact base_value_iff hom normal nonhard base hV d
    (proper_quotient_infinite (StandardNonhard.obstructionFree nonhard hom) ha d.cut d.invariant d.proper) y

include hV hom normal nonhard in
/-- Real algebraicity over the base is equivalent to having the selected
    bottom value in that base, even if the represented packet partner
    rather than the point itself is the one occurring in the base. -/
theorem real_base_value_iff {s : S} (D : NativeBottomFamily.Data A s) (hi : Infinite (X s)) (x : X s) :
    Finite ((sortAction A s).Orbit (FramePoint.stabilizer (baseFrame (A := A) base)) x) ↔
      ∃ i : Sigma V, (SafeParentChart.chart (D.index hi).invariant).value i.1 (base i.1 i.2) =
        some (Quotient.mk D.cut x) :=
  (bottom_orbit_iff D hi _ x).trans
    (base_value_iff hom normal nonhard base hV (D.index hi) (D.index_infinite hi) _)

end RealAncestry

end NspFormalization.HierarchicalBottomAlgebraicity
