import NspFormalization.SafeBandUnion

set_option maxHeartbeats 1500000

namespace NspFormalization.SafeBandCharts
open TopSlice CutGeometry CoordinateForest OrbitAvoidance RankTransversal RankOrdered
open SafeComponentOrder SafeBandUniform SafeNativeRowCompiler CutRigidity
open OrderPlacement OrderPlacement.LocalOrder Cslib.Complexity TransversalRecurrence
open TopCuts ReferenceRankPlacement BinaryExtraction CutMapFactorization
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y : Type v} (C : Chart A Y)

/-- A selected adjacent rank over one actual representative of the parent
    type. Only the original rank and its acyclic colour are specified. -/
structure SelectedRank (q₀ : Y) where
  ref : S
  lower : Setoid (X ref)
  upper : Setoid (X ref)
  adjacent : Adjacent (A := A) lower upper
  anchor : C.Point q₀ ref
  fibre : ∀ x : X ref, C.value ref x = some q₀ ↔ upper.r anchor.val x
  floor : AboveFloor A ref lower
  colour : A.Colour ref ref
  rank : RankColour lower upper colour
  acyclic : ¬ Returns (fun x y : X ref => A.colour ref ref x y = colour)

namespace SelectedRank
variable {C} {q₀ : Y} (R : SelectedRank C q₀)
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (trans : Hom.Transitive C.action)

include hom in
/-- The upper cut is the actual kernel of the common parent coordinate. -/
theorem kernel : C.kernel R.ref = R.upper :=
  SafeSliceRank.kernel_eq C q₀ R.adjacent R.anchor.val R.fibre (full_edge_transitive hom)

/-- Each actual parent admits a reference point, by actual parent motion. -/
noncomputable def representative (q : Y) : C.Point q R.ref :=
  let g := Classical.choose (trans q₀ q)
  ⟨g.forward R.ref R.anchor.val, (C.forward_value g R.anchor.property).trans
    (congrArg some (Classical.choose_spec (trans q₀ q)))⟩

include hom in
theorem representative_fibre (q : Y) (x : X R.ref) :
    C.value R.ref x = some q ↔ R.upper.r (R.representative trans q).val x := by
  rw [← R.kernel hom]
  change _ ↔ C.value R.ref (R.representative trans q).val = C.value R.ref x
  rw [(R.representative trans q).property,eq_comm]

variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

/-- The rank certificate is derived afresh in the actual parent. -/
noncomputable def ambientData (q : Y) : Data R.adjacent (R.representative trans q).val :=
  Classical.choice (ordered_rank normal hom nonhard R.adjacent (R.representative trans q).val
    R.floor R.colour R.rank R.acyclic)

/-- No independent choice of a component domain or child relation is needed. -/
noncomputable def sliceData (q : Y) :
    SafeSliceAnchorApplication.SliceData C q R.adjacent (R.representative trans q).val
      (R.representative_fibre hom trans q) hom :=
  SafeSliceAnchorApplication.sliceData C q R.adjacent (R.representative trans q).val
    (R.representative_fibre hom trans q) hom normal nonhard
    (R.ambientData hom trans normal nonhard q) R.floor trans

abbrev sliceTop (q : Y) :=
  SafeSliceRank.top C q R.adjacent (R.representative trans q).val
    (R.representative_fibre hom trans q) hom

noncomputable abbrev sliceBase (q : Y) :=
  SafeSliceRank.base C q (R.representative trans q).val (R.representative_fibre hom trans q)

abbrev Child (q : Y) := Owner (topAdjacent (R.sliceTop hom trans q)) (R.sliceBase hom trans q)

noncomputable abbrev childOrder (q : Y) : LinearOrder (R.Child hom trans q) :=
  (R.sliceData hom trans normal nonhard q).ownerOrder

noncomputable abbrev Value (q : Y) := @OpenCut (R.Child hom trans q)
  (R.childOrder hom trans normal nonhard q)

noncomputable abbrev chartOrder (q : Y) : LinearOrder (R.Value hom trans normal nonhard q) :=
  letI := R.childOrder hom trans normal nonhard q
  inferInstance

noncomputable def localChart (q : Y) :
    let _ := R.chartOrder hom trans normal nonhard q;
    LocalOrder A (unaryAssignment (R.representative trans q).val)
      (R.Value hom trans normal nonhard q) :=
  SafeNativeMenu.component C q R.adjacent (R.representative trans q).val
    (R.representative_fibre hom trans q) hom (R.sliceData hom trans normal nonhard q)


noncomputable def reader (q : Y) :
    let _ := R.chartOrder hom trans normal nonhard q;
    DomainReader (R.localChart hom trans normal nonhard q) :=
  SafeBandProfiles.componentReader C q R.adjacent (R.representative trans q).val
    (R.representative_fibre hom trans q) hom (R.sliceData hom trans normal nonhard q)

theorem parent_of_domain (q : Y) (t : S) (x : X t)
    (hx : (R.localChart hom trans normal nonhard q).Domain t x) :
    C.value t x = some q := by
  let _ := R.childOrder hom trans normal nonhard q
  exact ((SafeComponentOrder.local_domain C q (nativeAct C q (R.sliceTop hom trans q) (R.sliceBase hom trans q)
      (R.sliceData hom trans normal nonhard q))
    (nativeBase C q (R.sliceTop hom trans q) (R.sliceBase hom trans q)
      (R.sliceData hom trans normal nonhard q)) hom (R.sliceBase hom trans q) t x).mp hx).1

theorem reference_in_domain (q : Y) :
    (R.localChart hom trans normal nonhard q).Domain R.ref (R.representative trans q).val :=
  (SafeNativeMenu.reference_domain C q R.adjacent (R.representative trans q).val
    (R.representative_fibre hom trans q) hom (R.sliceData hom trans normal nonhard q) _).mpr
      (R.upper.iseqv.refl _)

/-- The transport works for any prescribed actual parent motion, not
    merely for a separately chosen relabelling for each component. -/
theorem motion (q r : Y) (a : Relabelling A) (ha : C.action.act a q = r) :
    let _ := R.chartOrder hom trans normal nonhard q;
    let _ := R.chartOrder hom trans normal nonhard r;
    ComponentMotion (R.localChart hom trans normal nonhard q)
      (R.localChart hom trans normal nonhard r) a := by
  let U := R.sliceData hom trans normal nonhard q
  let V := R.sliceData hom trans normal nonhard r
  let K := R.sliceTop hom trans q
  let H := R.sliceTop hom trans r
  let p := R.sliceBase hom trans q
  let z := R.sliceBase hom trans r
  have hk (x y : C.Point q R.ref) :
      (SafeSliceRank.cut C r (E := R.lower)).r (pointMove C a ha R.ref x) (pointMove C a ha R.ref y) ↔
      (SafeSliceRank.cut C q (E := R.lower)).r x y :=
    R.adjacent.lower _ _ _ _ (a.preserves R.ref R.ref x.val y.val)
  exact native_motion C K H p z a ha hk U V hom normal nonhard trans

/-- Different selected ranks at the same actual parent give equal or
    disjoint real domains by native synchronization. -/
theorem equal_or_disjoint (R' : SelectedRank C q₀) (q : Y) :
    (∀ t (x : X t), (R.localChart hom trans normal nonhard q).Domain t x ↔
      (R'.localChart hom trans normal nonhard q).Domain t x) ∨
    (∀ t (x : X t), (R.localChart hom trans normal nonhard q).Domain t x →
      ¬ (R'.localChart hom trans normal nonhard q).Domain t x) :=
  SafeComponentIndependence.native_equal_or_disjoint C q
    (R.sliceTop hom trans q) (R'.sliceTop hom trans q)
    (R.sliceBase hom trans q) (R'.sliceBase hom trans q)
    (R.sliceData hom trans normal nonhard q) (R'.sliceData hom trans normal nonhard q)
    hom normal nonhard trans

end SelectedRank


section FiniteParents
variable {C} {W : Bool → S → Type v} (w : ∀ d, Assignment (W d) X)

/-- The parent values appearing in either actual lift. In particular a
    value absent from the shared base is not identified with a base value. -/
abbrev Parent := {q : Y // ∃ (d : Bool) (i : Sigma (W d)), C.value i.1 (w d i.1 i.2) = some q}

theorem finite_parents (hW : ∀ d, FiniteFamily (W d)) : Finite (Parent (C := C) w) := by
  let : ∀ d, Finite (Sigma (W d)) := fun d => (hW d).to_finite
  let J := {i : Σ d : Bool, Sigma (W d) // ∃ q, C.value i.2.1 (w i.1 i.2.1 i.2.2) = some q}
  let : Finite J := inferInstanceAs (Finite {i : Σ d : Bool, Sigma (W d) // ∃ q, C.value i.2.1 (w i.1 i.2.1 i.2.2) = some q})
  classical
  let f (i : J) : Parent (C := C) w :=
    ⟨Classical.choose i.property,⟨i.val.1,i.val.2,Classical.choose_spec i.property⟩⟩
  apply Finite.of_surjective f
  intro q
  obtain ⟨d,i,hi⟩ := q.property
  let j : J := ⟨⟨d,i⟩,⟨q.val,hi⟩⟩
  exact ⟨j,Subtype.ext (Option.some.inj ((Classical.choose_spec j.property).symm.trans hi))⟩

end FiniteParents

section Family
variable {C} {q₀ : Y} {T : Type v} (R : T → SelectedRank C q₀)
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (trans : Hom.Transitive C.action)
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {W : Bool → S → Type v} (w : ∀ d, Assignment (W d) X)

abbrev ChartIndex := T × Parent (C := C) w

omit [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] in
theorem finite_charts [Finite T] (hW : ∀ d, FiniteFamily (W d)) :
    Finite (ChartIndex (C := C) (T := T) w) := by
  let : Finite (Parent (C := C) w) := finite_parents (C := C) w hW
  infer_instance

abbrev ChartFrame (k : ChartIndex (C := C) (T := T) w) :=
  RefSlot.{0,v} (R k.1).ref

noncomputable def chartFrame (k : ChartIndex (C := C) (T := T) w) :
    Assignment (ChartFrame R w k) X :=
  unaryAssignment ((R k.1).representative trans k.2.val).val

noncomputable abbrev ChartValue (k : ChartIndex (C := C) (T := T) w) :=
  (R k.1).Value hom trans normal nonhard k.2.val

noncomputable abbrev chartOrders (k : ChartIndex (C := C) (T := T) w) :
    LinearOrder (ChartValue R hom trans normal nonhard w k) :=
  (R k.1).chartOrder hom trans normal nonhard k.2.val

noncomputable def charts (k : ChartIndex (C := C) (T := T) w) :
    let _ := chartOrders R hom trans normal nonhard w k;
    LocalOrder A (chartFrame R trans w k) (ChartValue R hom trans normal nonhard w k) :=
  (R k.1).localChart hom trans normal nonhard k.2.val

noncomputable def readers (k : ChartIndex (C := C) (T := T) w) :
    let _ := chartOrders R hom trans normal nonhard w k;
    DomainReader (charts R hom trans normal nonhard w k) :=
  (R k.1).reader hom trans normal nonhard k.2.val

/-- Selection of different component types is tested at just one parent.
    The actual reference point of one type is not in the other type. -/
def DistinctTypes : Prop :=
  ∀ t u, t ≠ u →
    ¬ ((R u).localChart hom trans normal nonhard q₀).Domain (R t).ref
      ((R t).representative trans q₀).val

theorem disjoint_at_base (hd : DistinctTypes R hom trans normal nonhard)
    (t u : T) (hne : t ≠ u) (s : S) (x : X s)
    (hx : ((R t).localChart hom trans normal nonhard q₀).Domain s x) :
    ¬ ((R u).localChart hom trans normal nonhard q₀).Domain s x := by
  rcases (R t).equal_or_disjoint hom trans normal nonhard (R u) q₀ with he | hsep
  · exact (hd t u hne ((he _ _).mp ((R t).reference_in_domain hom trans normal nonhard q₀))).elim
  · exact hsep s x hx

/-- Different chart indices are genuinely disjoint: either the parent
    values differ or the component types were different at the base. -/
theorem disjoint_charts (hd : DistinctTypes R hom trans normal nonhard)
    (k l : ChartIndex (C := C) (T := T) w) (hne : k ≠ l) (s : S) (x : X s)
    (hx : (charts R hom trans normal nonhard w k).Domain s x) :
    ¬ (charts R hom trans normal nonhard w l).Domain s x := by
  intro hy
  have hp := (R k.1).parent_of_domain hom trans normal nonhard k.2.val s x hx
  have hq := (R l.1).parent_of_domain hom trans normal nonhard l.2.val s x hy
  have he : k.2 = l.2 := Subtype.ext (Option.some.inj (hp.symm.trans hq))
  have ht : k.1 ≠ l.1 := fun ht => hne (Prod.ext ht he)
  obtain ⟨a,ha⟩ := trans k.2.val q₀
  have hm := (R k.1).motion hom trans normal nonhard k.2.val q₀ a ha
  have hn := (R l.1).motion hom trans normal nonhard l.2.val q₀ a (by rw [← he]; exact ha)
  exact disjoint_at_base R hom trans normal nonhard hd k.1 l.1 ht s (a.forward s x)
    ((hm.domain s x).mpr hx) ((hn.domain s x).mpr hy)

/-- Every active displayed point has a chart index in the finite family,
    regardless of whether its parent occurs in the base or on the other side. -/
theorem cover_chart (t : T) (q : Y) (d : Bool) (i : Sigma (W d))
    (hi : ((R t).localChart hom trans normal nonhard q).Domain i.1 (w d i.1 i.2)) :
    ∃ k : ChartIndex (C := C) (T := T) w, k.1 = t ∧ k.2.val = q ∧
      (charts R hom trans normal nonhard w k).Domain i.1 (w d i.1 i.2) :=
  ⟨⟨t,⟨q,⟨d,i,(R t).parent_of_domain hom trans normal nonhard q _ _ hi⟩⟩⟩,rfl,rfl,hi⟩

end Family


section Classification
open SafeBandAlignmentFamily SafeBandPlacementFamily
variable {K : Type v} {W : Bool → S → Type v} {Q : K → Type v}
variable [∀ k, LinearOrder (Q k)]
variable {J : K → S → Type v} {g : ∀ k, Assignment (J k) X}
variable (L : ∀ k, LocalOrder A (g k) (Q k))
variable (w : ∀ d, Assignment (W d) X)

/-- Child blocks are precisely represented real readouts. -/
abbrev InternalPoint (k : K) (d : Bool) :=
  {i : Sigma (W d) // (L k).Domain i.1 (w d i.1 i.2)}

abbrev ChildBlock (k : K) (d : Bool) :=
  {q : Q k // ∃ i : InternalPoint L w k d, (L k).value i.val.1 (w d i.val.1 i.val.2) = q}

def childBlock (k : K) (d : Bool) (i : InternalPoint L w k d) : ChildBlock L w k d :=
  ⟨(L k).value i.val.1 (w d i.val.1 i.val.2),⟨i,rfl⟩⟩

noncomputable def classify (k : K) (d : Bool) (i : Sigma (W d)) : Option (ChildBlock L w k d) := by
  classical
  exact if h : (L k).Domain i.1 (w d i.1 i.2) then some (childBlock L w k d ⟨i,h⟩) else none

theorem classify_none (k : K) (d : Bool) (i : Sigma (W d))
    (h : ¬ (L k).Domain i.1 (w d i.1 i.2)) : classify L w k d i = none := by
  classical
  simp [classify,h]

theorem classify_some (k : K) (d : Bool) (i : InternalPoint L w k d) :
    classify L w k d i.val = some (childBlock L w k d i) := by
  classical
  simp [classify,i.property]

theorem classified (k : K) (d : Bool) (i : Sigma (W d)) (b : ChildBlock L w k d)
    (h : classify L w k d i = some b) :
    (L k).Domain i.1 (w d i.1 i.2) ∧ (L k).value i.1 (w d i.1 i.2) = b.val := by
  by_cases hd : (L k).Domain i.1 (w d i.1 i.2)
  · have hb := Option.some.inj ((classify_some L w k d ⟨i,hd⟩).symm.trans h)
    exact ⟨hd,congrArg Subtype.val hb⟩
  · rw [classify_none L w k d i hd] at h
    cases h

theorem finite_children (hW : ∀ d, FiniteFamily (W d)) (k : K) (d : Bool) :
    Finite (ChildBlock L w k d) := by
  let : Finite (Sigma (W d)) := (hW d).to_finite
  let : Finite (InternalPoint L w k d) := inferInstance
  exact Finite.of_surjective (childBlock L w k d) (by
    intro b
    obtain ⟨i,hi⟩ := b.property
    exact ⟨i,Subtype.ext hi⟩)

theorem represented_children (k : K) (d : Bool) (b : ChildBlock L w k d) :
    ∃ i : Sigma (W d), classify L w k d i = some b := by
  obtain ⟨i,hi⟩ := b.property
  exact ⟨i.val,(classify_some L w k d i).trans (congrArg some (Subtype.ext hi))⟩

variable {n : K → Nat} (labels : ∀ k d, Sigma (W d) → Fin (n k))

/-- The actual lifted band comparisons, as prescribed on vertices. -/
def BandValid : Prop :=
  ∀ k d (i j : InternalPoint L w k d), labels k d i.val < labels k d j.val →
    (childBlock L w k d i).val < (childBlock L w k d j).val

theorem same_value_band (hv : BandValid L w labels) (k : K) (d : Bool)
    (i j : InternalPoint L w k d) (he : childBlock L w k d i = childBlock L w k d j) :
    labels k d i.val = labels k d j.val := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact (ne_of_lt (hv k d i j h)) (congrArg Subtype.val he)
  · exact (ne_of_lt (hv k d j i h)) (congrArg Subtype.val he.symm)

noncomputable def blockBand (k : K) (d : Bool) (b : ChildBlock L w k d) : Fin (n k) :=
  labels k d (Classical.choose b.property).val

theorem block_band (hv : BandValid L w labels) (k : K) (d : Bool)
    (i : InternalPoint L w k d) :
    blockBand L w labels k d (childBlock L w k d i) = labels k d i.val := by
  let b := childBlock L w k d i
  exact same_value_band L w labels hv k d (Classical.choose b.property) i
    (Subtype.ext (Classical.choose_spec b.property))

theorem band_of_classified (hv : BandValid L w labels) (k : K) (d : Bool)
    (i : Sigma (W d)) (b : ChildBlock L w k d) (h : classify L w k d i = some b) :
    blockBand L w labels k d b = labels k d i := by
  have hd := (classified L w k d i b h).1
  have hb := Option.some.inj ((classify_some L w k d ⟨i,hd⟩).symm.trans h)
  rw [← hb]
  exact block_band L w labels hv k d ⟨i,hd⟩

/-- The actual child partition and its band labels satisfy the existing
    simultaneous placement interface. No extra block-order choice. -/
theorem classified_good (hv : BandValid L w labels) :
    SafeBandPlacementFamily.Good L (classify L w) (blockBand L w labels) w := by
  intro d k
  refine ⟨?_,Subtype.val,Subtype.val_injective,?_,?_⟩
  · intro s i hi hd
    change classify L w k d ⟨s,i⟩ = none at hi
    rw [classify_some L w k d ⟨⟨s,i⟩,hd⟩] at hi
    cases hi
  · intro b c hbc
    obtain ⟨i,hi⟩ := b.property
    obtain ⟨j,hj⟩ := c.property
    have hb : childBlock L w k d i = b := Subtype.ext hi
    have hc : childBlock L w k d j = c := Subtype.ext hj
    have he := block_band L w labels hv k d i
    have hf := block_band L w labels hv k d j
    rw [hb] at he
    rw [hc] at hf
    have hlt : labels k d i.val < labels k d j.val := by
      change (blockBand L w labels k d b).val < (blockBand L w labels k d c).val at hbc
      rw [he,hf] at hbc
      exact hbc
    exact hb ▸ hc ▸ hv k d i j hlt
  · intro s i b hb
    exact classified L w k d ⟨s,i⟩ b hb

variable {I : S → Type v} (idx : ∀ d s, I s → W d s)

theorem shared_bands (hv : BandValid L w labels)
    (hs : ∀ k (i : Sigma I), labels k false ⟨i.1,idx false i.1 i.2⟩ =
      labels k true ⟨i.1,idx true i.1 i.2⟩) :
    SharedBands (classify L w) (blockBand L w labels) idx := by
  intro k i b c hb hc
  rw [band_of_classified L w labels hv k false _ _ hb,
    band_of_classified L w labels hv k true _ _ hc,hs]

end Classification

end NspFormalization.SafeBandCharts
