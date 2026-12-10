import NspFormalization.StandardNativeRowPlacement

namespace NspFormalization.StandardNativeRowAtlas
open SafeBandCharts SafeBandGeometry SafeBandProjectedAP SafeBandCorrespondence
open HierarchicalProjectionReadout CoordinateForest BinaryExtraction
open OrderPlacement OrderPlacement.LocalOrder
open TopSlice SafeBandUniform SafeNativeRowCompiler SafeComponentIndependence
open StandardNativeRowPlacement
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Chart
variable {J W : S → Type v} {e : Assignment J X} {Q : Type v} [LinearOrder Q]
variable {L : LocalOrder A e Q} {n : Nat} {label : Sigma W → Fin n}
variable {centre : Option (Fin n)} {tested : Fin n → Prop}

theorem windowMove {w z : Assignment W X} (h : ChartMove L label centre tested w z) :
    StandardNativeDisplayWindows.ChartMove L label w z :=
  ⟨h.domain,h.exterior,fun i j he => h.colour i j (he.imp (fun he => Or.inl he) id)⟩

theorem tests_of_windows {w : Assignment W X}
    (h : StandardNativeDisplayWindows.Windows L label w) : StrictTests L label centre tested w := by
  intro i j hi hj _ _ _
  exact ⟨h i j hi hj,h j i hj hi⟩

end Chart

section Atlas
variable {Y T : Type v} {C : Chart A Y} (B : Atlas C T)
variable {W : S → Type v} {n : Nat} (label : Sigma W → Fin n)
variable (centre : Option (Fin n)) (tested : Fin n → Prop)
attribute [local instance] Atlas.order

/-- Every protected row edge, including tested spokes, survives at the level. -/
structure RowMove (w z : Assignment W X) : Prop where
  level : StandardNativeDisplayWindows.LevelMove B label w z
  fixedCentre : ∀ i : Sigma W, centre = some (label i) → z i.1 i.2 = w i.1 i.2
  kept : ∀ i j : Sigma W, Kept label centre tested i j →
    A.colour i.1 j.1 (z i.1 i.2) (z j.1 j.2) = A.colour i.1 j.1 (w i.1 i.2) (w j.1 j.2)

theorem row_refl (w : Assignment W X) : RowMove B label centre tested w w :=
  ⟨StandardNativeDisplayWindows.level_refl B label w,fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem row_trans {w z u : Assignment W X} (h : RowMove B label centre tested w z)
    (h' : RowMove B label centre tested z u) : RowMove B label centre tested w u :=
  ⟨StandardNativeDisplayWindows.level_trans B label h.level h'.level,
    fun i hi => (h'.fixedCentre i hi).trans (h.fixedCentre i hi),
    fun i j he => (h'.kept i j he).trans (h.kept i j he)⟩

theorem row_of_chart (t : T) (q : Y) {w z : Assignment W X}
    (h : ChartMove (B.chart t q) label centre tested w z) : RowMove B label centre tested w z :=
  ⟨StandardNativeDisplayWindows.level_of_chart B label t q (windowMove h),
    h.fixedCentre,fun i j he => h.colour i j (Or.inl he)⟩

theorem tied_other {t u : T} {q r : Y} (hne : (t,q) ≠ (u,r))
    {w z : Assignment W X} (h : ChartMove (B.chart t q) label centre tested w z)
    (ht : Tied (B.chart u r) label w) : Tied (B.chart u r) label z := by
  intro i j hi hj he
  have hi' := StandardNativeDisplayWindows.chart_other_fixed B label hne (windowMove h) i.1 i.2 hi
  have hj' := StandardNativeDisplayWindows.chart_other_fixed B label hne (windowMove h) j.1 j.2 hj
  rw [hi',hj']
  exact ht i j (hi' ▸ hi) (hj' ▸ hj) he

theorem tests_other {t u : T} {q r : Y} (hne : (t,q) ≠ (u,r))
    {w z : Assignment W X} (h : ChartMove (B.chart t q) label centre tested w z)
    (hs : StrictTests (B.chart u r) label centre tested w) :
    StrictTests (B.chart u r) label centre tested z := by
  intro i j hi hj hc ht he
  have hi' := StandardNativeDisplayWindows.chart_other_fixed B label hne (windowMove h) i.1 i.2 hi
  have hj' := StandardNativeDisplayWindows.chart_other_fixed B label hne (windowMove h) j.1 j.2 hj
  rw [hi',hj']
  exact hs i j (hi' ▸ hi) (hj' ▸ hj) hc ht he

variable [∀ t q, DenselyOrdered (B.Value t q)] [∀ t q, NoMinOrder (B.Value t q)]
variable [∀ t q, NoMaxOrder (B.Value t q)] [∀ t q, Nonempty (B.Value t q)]
variable (ref : T → S) (G : ∀ t q, Geometry (B.chart t q) (ref t))
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)

include G hom normal in
/-- Sequentially place all selected actual charts, never losing a previously
    established window or the witness hypotheses at a yet unprocessed chart. -/
theorem place_keys (hW : FiniteFamily W) (ks : List (T × Y)) (w : Assignment W X)
    (ht : ∀ t q, Tied (B.chart t q) label w)
    (hs : ∀ t q, StrictTests (B.chart t q) label centre tested w) :
    ∃ z, RowMove B label centre tested w z ∧
      (∀ t q, Tied (B.chart t q) label z) ∧
      (∀ t q, StrictTests (B.chart t q) label centre tested z) ∧
      ∀ k ∈ ks, StandardNativeDisplayWindows.Windows (B.chart k.1 k.2) label z := by
  induction ks generalizing w with
  | nil => exact ⟨w,row_refl B label centre tested w,ht,hs,by simp⟩
  | cons k ks ih =>
    obtain ⟨z,hz,hzt,hzs,hwin⟩ := ih w ht hs
    obtain ⟨u,hu,hut,huw⟩ := StandardNativeRowPlacement.place_chart (B.chart k.1 k.2)
      label centre tested (ref k.1) (G k.1 k.2) hom normal z hW (hzt _ _) (hzs _ _)
    refine ⟨u,row_trans B label centre tested hz (row_of_chart B label centre tested k.1 k.2 hu),?_,?_,?_⟩
    · intro t q
      by_cases he : (t,q) = k
      · cases k; cases he; exact hut
      · exact tied_other B label centre tested (Ne.symm he) hu (hzt t q)
    · intro t q
      by_cases he : (t,q) = k
      · cases k; cases he; exact tests_of_windows huw
      · exact tests_other B label centre tested (Ne.symm he) hu (hzs t q)
    · intro j hj
      by_cases he : j = k
      · subst j; exact huw
      · exact StandardNativeDisplayWindows.windows_kept B label (Ne.symm he) (windowMove hu)
          (hwin j ((List.mem_cons.mp hj).resolve_left he))

variable [Finite T]
include G hom normal in
/-- The list of old represented parent values covers every nonempty new chart. -/
theorem place_level (hW : FiniteFamily W) (w : Assignment W X)
    (ht : ∀ t q, Tied (B.chart t q) label w)
    (hs : ∀ t q, StrictTests (B.chart t q) label centre tested w) :
    ∃ z, RowMove B label centre tested w z ∧
      (∀ t q, Tied (B.chart t q) label z) ∧
      ∀ t q, StandardNativeDisplayWindows.Windows (B.chart t q) label z := by
  classical
  let : Finite (Sigma W) := hW.to_finite
  let : Fintype (Sigma W) := Fintype.ofFinite _
  let : Fintype T := Fintype.ofFinite _
  let qs := (Finset.univ : Finset (Sigma W)).image (fun i => C.value i.1 (w i.1 i.2))
  let ks := ((Finset.univ : Finset T).product qs).toList.filterMap (fun k => k.2.map (fun q => (k.1,q)))
  obtain ⟨z,hz,hzt,_,hwin⟩ := place_keys B label centre tested ref G hom normal hW ks w ht hs
  refine ⟨z,hz,hzt,?_⟩
  intro t q i j hi hj hij
  have hp := B.parent t q i.1 _ ((hz.level.domain t q _ _).mpr hi)
  have hk : (t,q) ∈ ks := by
    apply List.mem_filterMap.mpr
    refine ⟨(t,some q),?_,rfl⟩
    have hq : some q ∈ qs := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hp⟩
    exact Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,hq⟩)
  exact hwin (t,q) hk i j hi hj hij

end Atlas

section Coherent
variable {Y T : Type v} {C : Chart A Y} (B : Atlas C T)
variable (q₀ : Y) (trans : Hom.Transitive C.action)
variable {W : S → Type v} {n : Nat} (label : Sigma W → Fin n)
variable (centre : Option (Fin n)) (tested : Fin n → Prop)
attribute [local instance] Atlas.order

/-- The witness has no strict comparison inside a tentative child block. -/
def TiedAt (w : Assignment W X) : Prop :=
  ∀ t (i j : Sigma W), label i = label j → ¬ StrictAt B t (w i.1 i.2) (w j.1 j.2)

/-- The tested strict spokes have their required coherent directions. -/
def TestsAt (w : Assignment W X) : Prop :=
  ∀ t (i j : Sigma W), TogetherAt B t (w i.1 i.2) (w j.1 j.2) →
    centre = some (label i) → tested (label j) → label i ≠ label j →
    (label i < label j → LtAt (coherentAtlas B q₀ trans) t (w i.1 i.2) (w j.1 j.2)) ∧
    (label j < label i → LtAt (coherentAtlas B q₀ trans) t (w j.1 j.2) (w i.1 i.2))

theorem tied_coherent_iff (w : Assignment W X) : TiedAt B label w ↔
    ∀ t q, Tied ((coherentAtlas B q₀ trans).chart t q) label w := by
  constructor
  · intro ht t q i j hi hj he
    by_contra hn
    exact ht t i j he ((coherent_strictAt B q₀ trans t _ _).mp ⟨q,hi,hj,hn,rfl⟩)
  · intro ht t i j he hn
    obtain ⟨q,hi,hj,hn',_⟩ := (coherent_strictAt B q₀ trans t _ _).mpr hn
    exact hn' (ht t q i j hi hj he)

theorem tests_coherent (w : Assignment W X) (hs : TestsAt B q₀ trans label centre tested w) :
    ∀ t q, StrictTests ((coherentAtlas B q₀ trans).chart t q) label centre tested w := by
  intro t q i j hi hj hc ht he
  let B' := coherentAtlas B q₀ trans
  have h := hs t i j ((coherent_togetherAt B q₀ trans t _ _).mp ⟨q,hi,hj⟩) hc ht he
  constructor
  · intro hlt
    obtain ⟨r,hir,_,hlt'⟩ := h.1 hlt
    have eq := (B'.same_chart hi hir).2
    subst r
    exact hlt'
  · intro hlt
    obtain ⟨r,hjr,_,hlt'⟩ := h.2 hlt
    have eq := (B'.same_chart hj hjr).2
    subst r
    exact hlt'

theorem read_coherent_row {w z : Assignment W X}
    (h : RowMove (coherentAtlas B q₀ trans) label centre tested w z) :
    RowMove B label centre tested w z :=
  ⟨StandardNativeDisplayWindows.read_coherent_move B q₀ trans label h.level,h.fixedCentre,h.kept⟩

variable [Finite T]
variable [∀ t, DenselyOrdered (B.Value t q₀)] [∀ t, NoMinOrder (B.Value t q₀)]
variable [∀ t, NoMaxOrder (B.Value t q₀)] [∀ t, Nonempty (B.Value t q₀)]
variable (ref : T → S) (G : ∀ t, Geometry (B.chart t q₀) (ref t))
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)

include G hom normal in
/-- Actual simultaneous row placement with the common transported orientation. -/
theorem place_coherent (hW : FiniteFamily W) (w : Assignment W X)
    (ht : TiedAt B label w) (hs : TestsAt B q₀ trans label centre tested w) :
    ∃ z, RowMove B label centre tested w z ∧ TiedAt B label z ∧ ∀ t (i j : Sigma W),
      TogetherAt B t (z i.1 i.2) (z j.1 j.2) → label i < label j →
      LtAt (coherentAtlas B q₀ trans) t (z i.1 i.2) (z j.1 j.2) := by
  let B' := coherentAtlas B q₀ trans
  let : ∀ t q, DenselyOrdered (B'.Value t q) := fun t _ => inferInstanceAs (DenselyOrdered (B.Value t q₀))
  let : ∀ t q, NoMinOrder (B'.Value t q) := fun t _ => inferInstanceAs (NoMinOrder (B.Value t q₀))
  let : ∀ t q, NoMaxOrder (B'.Value t q) := fun t _ => inferInstanceAs (NoMaxOrder (B.Value t q₀))
  let : ∀ t q, Nonempty (B'.Value t q) := fun t _ => inferInstanceAs (Nonempty (B.Value t q₀))
  obtain ⟨z,hz,hzt,hw⟩ := place_level B' label centre tested ref
    (fun t q => coherentGeometry B q₀ trans t q (ref t) (G t)) hom normal hW w
    ((tied_coherent_iff B q₀ trans label w).mp ht) (tests_coherent B q₀ trans label centre tested w hs)
  refine ⟨z,read_coherent_row B q₀ trans label centre tested hz,
    (tied_coherent_iff B q₀ trans label z).mpr hzt,?_⟩
  intro t i j ht hij
  obtain ⟨q,hi,hj⟩ := (coherent_togetherAt B q₀ trans t _ _).mpr ht
  exact ⟨q,hi,hj,hw t q i j hi hj hij⟩

end Coherent

section Native
attribute [local instance] Atlas.order
open StandardHierarchyPrefix ActualCutForest RankTransversal SafeComponentOrder Cslib.Complexity
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable {W : S → Type v} {n : Nat} (label : Sigma W → Fin n)
variable (centre : Option (Fin n)) (tested : Fin n → Prop)

/-- No geometric hypothesis beyond the actual hierarchy. Witness ties and
    tested signs refer to the native rank readouts, including the root. -/
theorem native_place (p : Level (A := A)) (hW : FiniteFamily W) (w : Assignment W X)
    (ht : ∀ k : Component H p, ∀ i j : Sigma W, label i = label j →
      ¬ H.Strict (atRank H p k) (w i.1 i.2) (w j.1 j.2))
    (hs : ∀ k : Component H p, ∀ i j : Sigma W,
      H.Together (atRank H p k) (w i.1 i.2) (w j.1 j.2) →
      centre = some (label i) → tested (label j) → label i ≠ label j →
      (label i < label j → H.Oriented (atRank H p k) (w i.1 i.2) (w j.1 j.2)) ∧
      (label j < label i → H.Oriented (atRank H p k) (w j.1 j.2) (w i.1 i.2))) :
    ∃ z, RowMove (levelAtlas H p) label centre tested w z ∧
      (∀ k : Component H p, ∀ i j : Sigma W, label i = label j →
        ¬ H.Strict (atRank H p k) (z i.1 i.2) (z j.1 j.2)) ∧
      ∀ k : Component H p, ∀ i j : Sigma W,
        H.Together (atRank H p k) (z i.1 i.2) (z j.1 j.2) → label i < label j →
        H.Oriented (atRank H p k) (z i.1 i.2) (z j.1 j.2) := by
  cases p with
  | none =>
    let : ∀ k, DenselyOrdered (H.rootAtlas.Value k H.rootBase) :=
      fun k => completion_dense (H.rootRanks k) hom (root_trans A) normal nonhard H.rootBase
    let : ∀ k, NoMinOrder (H.rootAtlas.Value k H.rootBase) :=
      fun k => completion_noMin (H.rootRanks k) hom (root_trans A) normal nonhard H.rootBase
    let : ∀ k, NoMaxOrder (H.rootAtlas.Value k H.rootBase) :=
      fun k => completion_noMax (H.rootRanks k) hom (root_trans A) normal nonhard H.rootBase
    let : ∀ k, Nonempty (H.rootAtlas.Value k H.rootBase) :=
      fun k => completion_nonempty (H.rootRanks k) hom (root_trans A) normal nonhard H.rootBase
    exact place_coherent H.rootAtlas H.rootBase (root_trans A) label centre tested
      (fun k => (H.rootRanks k).ref)
      (fun k => rootGeometry (H.rootRanks k) hom normal nonhard H.rootBase) hom normal hW w ht hs
  | some p =>
    let : ∀ k, DenselyOrdered ((H.properAtlas p).Value k (H.properBase p)) :=
      fun k => completion_dense (H.properRanks p k) hom (parentTrans (H.rep p) hom) normal nonhard (H.properBase p)
    let : ∀ k, NoMinOrder ((H.properAtlas p).Value k (H.properBase p)) :=
      fun k => completion_noMin (H.properRanks p k) hom (parentTrans (H.rep p) hom) normal nonhard (H.properBase p)
    let : ∀ k, NoMaxOrder ((H.properAtlas p).Value k (H.properBase p)) :=
      fun k => completion_noMax (H.properRanks p k) hom (parentTrans (H.rep p) hom) normal nonhard (H.properBase p)
    let : ∀ k, Nonempty ((H.properAtlas p).Value k (H.properBase p)) :=
      fun k => completion_nonempty (H.properRanks p k) hom (parentTrans (H.rep p) hom) normal nonhard (H.properBase p)
    exact place_coherent (H.properAtlas p) (H.properBase p) (parentTrans (H.rep p) hom)
      label centre tested (fun k => (H.properRanks p k).ref)
      (fun k => canonicalGeometry (H.rep p) (H.properRanks p k) hom normal nonhard (H.properBase p))
      hom normal hW w ht hs

omit [Finite H.RootType] [∀ k, Finite (H.ProperType k)] in
/-- The placed row labels give precisely the new letter of the indexed mask,
    even for sorts not participating in an ordered component. -/
theorem fits_of_orders (p : Level (A := A)) (z : Assignment W X)
    (ht : ∀ k : Component H p, ∀ i j : Sigma W, label i = label j →
      ¬ H.Strict (atRank H p k) (z i.1 i.2) (z j.1 j.2))
    (hw : ∀ k : Component H p, ∀ i j : Sigma W,
      H.Together (atRank H p k) (z i.1 i.2) (z j.1 j.2) → label i < label j →
      H.Oriented (atRank H p k) (z i.1 i.2) (z j.1 j.2)) (i j : Sigma W) :
    FitsLevel H p (StandardIndexEncoding.cmp (label i).val (label j).val) (z i.1 i.2) (z j.1 j.2) := by
  intro k hk
  obtain ⟨c,rfl⟩ : ∃ c : Component H p, atRank H p c = k := by
    rw [← hk]
    exact rankLevel_exists H k
  unfold FitsRank
  rcases lt_trichotomy (label i) (label j) with hl | he | hg
  · have hc : StandardIndexEncoding.cmp (label i).val (label j).val = .lt := by
      simp [StandardIndexEncoding.cmp,show (label i).val < (label j).val from hl]
    rw [hc]
    refine ⟨?_,?_,?_⟩
    · intro h _; exact hw c i j h hl
    · intro _ h; contradiction
    · intro _ h; contradiction
  · rw [he,StandardIndexEncoding.cmp_self]
    refine ⟨?_,?_,?_⟩
    · intro _ h; contradiction
    · intro _ h; contradiction
    · intro h; exact (ht c i j he h).elim
  · have hc : StandardIndexEncoding.cmp (label i).val (label j).val = .gt := by
      simp [StandardIndexEncoding.cmp,show (label j).val < (label i).val from hg,
        show ¬ (label i).val < (label j).val from not_lt_of_ge hg.le]
    rw [hc]
    refine ⟨?_,?_,?_⟩
    · intro _ h; contradiction
    · intro h _; exact hw c j i h hg
    · intro _ h; contradiction

end Native
end NspFormalization.StandardNativeRowAtlas
