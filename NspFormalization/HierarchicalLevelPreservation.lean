import NspFormalization.HierarchicalLevelPlacement
import NspFormalization.SafeBandListReduction

namespace NspFormalization.HierarchicalLevelPreservation
open SafeBandCharts SafeBandGeometry HierarchicalPlacementMotion HierarchicalLevelPlacement
open SafeBandCorrespondence SafeBandProjectedAP SafeBandListReduction
open TopSlice CutGeometry CoordinateForest OrbitAvoidance RankTransversal BinaryExtraction
open OrderPlacement OrderPlacement.LocalOrder SafeBandUniform Cslib.Complexity
open ActualCutForest TopCuts SafeComponentOrder SafeComponentIndependence SafeNativeRowCompiler

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
attribute [local instance] Atlas.order

section Eligibility
variable {Y T : Type v} {C : Chart A Y} (H : Atlas C T)
variable {W : S → Type v} {n : T → Nat} (labels : ∀ t, Sigma W → Fin (n t))

/-- Eligibility is a property of the labelled diagram, not a particular
    enumeration of the currently represented parents. -/
def AllEligible (w : Assignment W X) : Prop :=
  ∀ t q, Eligible (H.chart t q) (labels t) w

/-- Actual automorphisms preserve the band inequalities of a coherently
    oriented atlas even if the represented parents change. -/
theorem allEligible_move (hc : OrderCoherent H) (a : Relabelling A)
    {w : Assignment W X} (hw : AllEligible H labels w) :
    AllEligible H labels (move a w) := by
  intro t q i j hij
  let r := C.action.act a⁻¹ q
  have hr : C.action.act a r = q := C.action.act_inv a q
  have hm := H.motion t r q a hr
  have hi := (hm.domain i.val.1 (w i.val.1 i.val.2)).mp i.property
  have hj := (hm.domain j.val.1 (w j.val.1 j.val.2)).mp j.property
  exact (hc t r q a hr _ _ _ _ hi hj).mpr (hw t r ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij)

end Eligibility

section FiniteAtlas
variable {Y T K : Type v} {C : Chart A Y} (H : Atlas C T)
variable {W : K → S → Type v} {V : S → Type v}
variable (w₀ : Lifts (W := W) (X := X))

noncomputable abbrev levelOrder (i : NativeIndex w₀ C T) := H.order i.1 i.2.val

noncomputable abbrev levelChart (i : NativeIndex w₀ C T) := H.chart i.1 i.2.val

/-- Distinct indices of the actual finite atlas have disjoint domains. -/
theorem level_disjoint (i j : NativeIndex w₀ C T) (hne : i ≠ j) (s : S) (x : X s)
    (hx : (levelChart H w₀ i).Domain s x) : ¬ (levelChart H w₀ j).Domain s x := by
  intro hy
  obtain ⟨ht,hq⟩ := H.same_chart hx hy
  exact hne (Prod.ext ht (Subtype.ext hq))

/-- Every relative motion keeps all current parent readings. -/
theorem trace_parent {w z : Lifts (W := W) (X := X)}
    (h : let _ := levelOrder H w₀; Trace (levelChart H w₀) w z) :
    ∀ k s i, C.value s (z k s i) = C.value s (w k s i) := by
  let (j : NativeIndex w₀ C T) := levelOrder H w₀ j
  apply Trace.invariant _ h (fun u => ∀ k s i, C.value s (u k s i) = C.value s (w k s i))
  · intro j u a hu ha k s i
    by_cases hx : (levelChart H w₀ j).Domain s (u k s i)
    · have h₁ := H.parent j.1 j.2.val s _ hx
      have h₂ := H.parent j.1 j.2.val s _ ((ha k).interior s i hx)
      exact h₂.trans (h₁.symm.trans (hu k s i))
    · change C.value s ((a k).forward s (u k s i)) = _
      rw [(ha k).exterior s i hx,hu k s i]
  · intro k s i; rfl

variable {n : T → Nat} (labels : ∀ t k, Sigma (W k) → Fin (n t))
variable (base : Assignment V X) (baseLabels : ∀ t, Sigma V → Fin (n t))

/-- All-parent common placement includes charts which happen to have no
    displayed points; these charts are not enumerated by the finite step. -/
def AllPlaced (z : Lifts (W := W) (X := X)) : Prop :=
  ∀ t q, Placed (H.chart t q) (labels t) z base (baseLabels t)

variable [Finite S] [Finite K] [Finite T]
variable [∀ t q, DenselyOrdered (H.Value t q)] [∀ t q, NoMinOrder (H.Value t q)]
variable [∀ t q, NoMaxOrder (H.Value t q)] [∀ t q, Nonempty (H.Value t q)]
variable (ref : T → S) (G : ∀ t q, Geometry (H.chart t q) (ref t))
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)

include G hom normal in
/-- Coherent atlas placement over all actual parents, with an explicit
    trace and no hypothesis of local feasibility. An anchor diagram
    ensures the finite atlas also covers the shared base. -/
theorem place_level [Nonempty K] (hV : FiniteFamily V) (hW : ∀ k, FiniteFamily (W k))
    (idx : ∀ k s, V s → W k s) (hs : Shared base idx w₀)
    (htag : ∀ t k s i, labels t k ⟨s,idx k s i⟩ = baseLabels t ⟨s,i⟩)
    (hb : AllEligible H baseLabels base)
    (hw : ∀ k, AllEligible H (fun t => labels t k) (w₀ k)) :
    ∃ a : K → Relabelling A, (∀ k s i, (a k).forward s (base s i) = base s i) ∧
      (let _ := levelOrder H w₀; Trace (levelChart H w₀) w₀ (moved a w₀)) ∧
      AllPlaced H labels base baseLabels (moved a w₀) := by
  let (j : NativeIndex w₀ C T) := levelOrder H w₀ j
  let : ∀ j : NativeIndex w₀ C T, DenselyOrdered (H.Value j.1 j.2.val) := fun _ => inferInstance
  let : ∀ j : NativeIndex w₀ C T, NoMinOrder (H.Value j.1 j.2.val) := fun _ => inferInstance
  let : ∀ j : NativeIndex w₀ C T, NoMaxOrder (H.Value j.1 j.2.val) := fun _ => inferInstance
  let : ∀ j : NativeIndex w₀ C T, Nonempty (H.Value j.1 j.2.val) := fun _ => inferInstance
  let : Finite (Parents w₀ C) := finite_parents w₀ hW
  obtain ⟨a,ha,_,ht,hp⟩ := place_atlas (levelChart H w₀)
    (fun j => labels j.1) base (fun j => baseLabels j.1) idx (fun j => ref j.1)
    (fun j => G j.1 j.2.val) (fun j => H.reader j.1 j.2.val) hom normal
    (level_disjoint H w₀) hV hW w₀ (fun j k => hw k j.1 j.2.val)
    (fun j => hb j.1 j.2.val) hs (fun j => htag j.1)
  refine ⟨a,ha,ht,?_⟩
  intro t q
  by_cases hq : q ∈ Set.range (fun p : Parents w₀ C => p.val)
  · obtain ⟨p,hp'⟩ := hq
    subst q
    exact hp (t,p)
  · have hn (k : K) (s : S) (i : W k s) : C.value s (moved a w₀ k s i) ≠ some q := by
      intro he
      have h := (trace_parent H w₀ ht k s i).symm.trans he
      exact hq ⟨⟨q,⟨k,⟨s,i⟩,h⟩⟩,rfl⟩
    have hb' (i : InChart (H.chart t q) base) : False := by
      obtain ⟨k⟩ := (inferInstance : Nonempty K)
      have h := H.parent t q i.val.1 _ i.property
      apply hn k i.val.1 (idx k i.val.1 i.val.2)
      change C.value i.val.1 ((a k).forward i.val.1 (w₀ k i.val.1 (idx k i.val.1 i.val.2))) = _
      rw [hs,ha,h]
    obtain ⟨bot,top,hbt,_⟩ := SafeBandIntervals.envelope_list (Q := H.Value t q) []
    let : Finite (Sigma V) := hV.to_finite
    let : Fintype (InChart (H.chart t q) base) := Fintype.ofFinite _
    -- Use the already checked interval construction for the empty anchor list.
    obtain ⟨lo,hi,hbnd,hsep,_⟩ := SafeBandIntervals.band_intervals
      (fun i : InChart (H.chart t q) base => baseLabels t i.val)
      (fun i => (H.chart t q).value i.val.1 (base i.val.1 i.val.2)) bot top hbt
      (fun i => (hb' i).elim) (fun i => (hb' i).elim)
    exact ⟨lo,hi,fun b => (hbnd b).2.1,hsep,fun i => (hb' i).elim,
      fun k i => (hn k i.val.1 i.val.2 (H.parent t q _ _ i.property)).elim⟩

end FiniteAtlas

section Native
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {Y T : Type v} {C : Chart A Y} {q₀ : Y}
variable (trans : Hom.Transitive C.action) (R : T → SelectedRank C q₀)
variable (hd : DistinctTypes R hom trans normal nonhard)

/-- Use one orientation per type, transported from the selected base parent.
    Raw native chart domains and child equalities are unchanged. -/
noncomputable abbrev coherentNative :=
  coherentAtlas (nativeAtlas R hom trans normal nonhard hd) q₀ trans

theorem native_eligible_move {W : S → Type v} {n : T → Nat}
    (labels : ∀ t, Sigma W → Fin (n t)) (w : Assignment W X) (a : Relabelling A)
    (hw : AllEligible (coherentNative hom normal nonhard trans R hd) labels w) :
    AllEligible (coherentNative hom normal nonhard trans R hd) labels (move a w) :=
  allEligible_move _ labels (coherent_order _ q₀ trans) a hw

/-- The transported chart has exactly the native real domain. -/
theorem coherentNative_domain (t : T) (q : Y) (s : S) (x : X s) :
    ((coherentNative hom normal nonhard trans R hd).chart t q).Domain s x ↔
      ((R t).localChart hom trans normal nonhard q).Domain s x :=
  coherent_domain (nativeAtlas R hom trans normal nonhard hd) q₀ trans t q s x

/-- A relative motion in the coherent chart is an actual relative motion
    in the native chart. No orientation agreement of raw charts is used. -/
theorem coherent_local_native (t : T) (q : Y) {W : S → Type v}
    (w : Assignment W X) (a : Relabelling A)
    (h : LocalMove ((coherentNative hom normal nonhard trans R hd).chart t q) w a) :
    LocalMove ((R t).localChart hom trans normal nonhard q) w a := by
  refine ⟨?_,?_⟩
  · intro s i hn
    exact h.exterior s i (fun hi => hn ((coherentNative_domain hom normal nonhard trans R hd t q s _).mp hi))
  · intro s i hi
    exact (coherentNative_domain hom normal nonhard trans R hd t q s _).mp
      (h.interior s i ((coherentNative_domain hom normal nonhard trans R hd t q s _).mpr hi))

/-- Earlier exact native membership and value equality imply exact
    membership and value equality in the coherent chart as well. -/
theorem coherent_keeps (t : T) (q : Y) {W : S → Type v}
    (w : Assignment W X) (a : Relabelling A)
    (h : KeepsReadout ((R t).localChart hom trans normal nonhard q) w a) :
    KeepsReadout ((coherentNative hom normal nonhard trans R hd).chart t q) w a := by
  intro s i
  have h₁ := coherentNative_domain hom normal nonhard trans R hd t q s (w s i)
  have h₂ := coherentNative_domain hom normal nonhard trans R hd t q s (a.forward s (w s i))
  have he := h₁.trans ((h s i).1.trans h₂.symm)
  refine ⟨he,fun hi => ?_⟩
  by_contra hn
  have hneq := (chartAt_distinct (nativeAtlas R hom trans normal nonhard hd) q₀ trans t q hi (he.mp hi)).mp hn
  exact hneq ((h s i).2 (h₁.mp hi))

variable {K : Type v} {W : K → S → Type v} {V : S → Type v}
variable [Finite K] [Finite T] [Nonempty K]
variable (w₀ : Lifts (W := W) (X := X)) (base : Assignment V X)
variable {n : T → Nat} (labels : ∀ t k, Sigma (W k) → Fin (n t))
variable (baseLabels : ∀ t, Sigma V → Fin (n t))

/-- Actual coherent level placement, using only native geometry at the
    representative parent and transporting that geometry. -/
theorem coherent_place_level (hV : FiniteFamily V) (hW : ∀ k, FiniteFamily (W k))
    (G : ∀ t, let _ := (R t).chartOrder hom trans normal nonhard q₀;
      Geometry ((R t).localChart hom trans normal nonhard q₀) (R t).ref)
    (idx : ∀ k s, V s → W k s) (hs : Shared base idx w₀)
    (htag : ∀ t k s i, labels t k ⟨s,idx k s i⟩ = baseLabels t ⟨s,i⟩)
    (hb : AllEligible (coherentNative hom normal nonhard trans R hd) baseLabels base)
    (hw : ∀ k, AllEligible (coherentNative hom normal nonhard trans R hd) (fun t => labels t k) (w₀ k)) :
    ∃ a : K → Relabelling A, (∀ k s i, (a k).forward s (base s i) = base s i) ∧
      (let H := coherentNative hom normal nonhard trans R hd;
       let _ := levelOrder H w₀; Trace (levelChart H w₀) w₀ (moved a w₀)) ∧
      AllPlaced (coherentNative hom normal nonhard trans R hd) labels base baseLabels (moved a w₀) := by
  let H := coherentNative hom normal nonhard trans R hd
  let : ∀ t q, DenselyOrdered (H.Value t q) := fun t _ => completion_dense (R t) hom trans normal nonhard q₀
  let : ∀ t q, NoMinOrder (H.Value t q) := fun t _ => completion_noMin (R t) hom trans normal nonhard q₀
  let : ∀ t q, NoMaxOrder (H.Value t q) := fun t _ => completion_noMax (R t) hom trans normal nonhard q₀
  let : ∀ t q, Nonempty (H.Value t q) := fun t _ => completion_nonempty (R t) hom trans normal nonhard q₀
  exact place_level H w₀ labels base baseLabels (fun t => (R t).ref)
    (fun t q => coherentGeometry (nativeAtlas R hom trans normal nonhard hd) q₀ trans t q (R t).ref (G t))
    hom normal hV hW idx hs htag hb hw

end Native

section Earlier
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (d : CutIndex A) {r₀ : d.Point} {T K : Type v}
variable (B : T → SelectedRank (SafeParentChart.chart d.invariant) r₀)
variable (hd : DistinctTypes B hom (parentTrans d hom) normal nonhard)
variable {W : K → S → Type v}
variable (w₀ : Lifts (W := W) (X := X))

/-- The trace of the finite coherent proper level, with the original
    parent enumeration fixed for this step. -/
abbrev ProperTrace (w z : Lifts (W := W) (X := X)) : Prop :=
  let H := coherentNative hom normal nonhard (parentTrans d hom) B hd;
  let _ := levelOrder H w₀;
  Trace (levelChart H w₀) w z

/-- Earlier represented owner values survive an entire actual level. -/
theorem trace_keeps_owner {w z : Lifts (W := W) (X := X)}
    (h : ProperTrace hom normal nonhard d B hd w₀ w z) (p : CutIndex A)
    (horder : CutIndex.Ancestor d p ∨ ¬ CutIndex.Ancestor p d) :
    ∀ k s i (g : SafeParentChart.ParentMap p.invariant s), g (z k s i) = g (w k s i) := by
  let H := coherentNative hom normal nonhard (parentTrans d hom) B hd
  let (j : NativeIndex w₀ (SafeParentChart.chart d.invariant) T) := levelOrder H w₀ j
  apply Trace.invariant _ h (fun u => ∀ k s i (g : SafeParentChart.ParentMap p.invariant s), g (u k s i) = g (w k s i))
  · intro j u a hu ha k s i g
    have hl := coherent_local_native hom normal nonhard (parentTrans d hom) B hd j.1 j.2.val (u k) (a k) (ha k)
    exact (move_keeps_owner hom normal nonhard d (B j.1) j.2.val (u k) (a k) hl p horder s i g).trans (hu k s i g)
  · intro k s i g; rfl

variable {J : S → Type v} {e : Assignment J X} {Q : Type v} [LinearOrder Q]

/-- Exact earlier membership and value equality are transitive along a
    native level trace. This also covers earlier charts not represented
    in the current parent enumeration. -/
theorem trace_readout (L : LocalOrder A e Q) {w z : Lifts (W := W) (X := X)}
    (h : ProperTrace hom normal nonhard d B hd w₀ w z)
    (step : ∀ (j : NativeIndex w₀ (SafeParentChart.chart d.invariant) T) (u : Lifts (W := W) (X := X)) (a : K → Relabelling A),
      (∀ k, LocalMove ((B j.1).localChart hom (parentTrans d hom) normal nonhard j.2.val) (u k) (a k)) →
      ∀ k, KeepsReadout L (u k) (a k)) :
    ∀ k s i, (L.Domain s (w k s i) ↔ L.Domain s (z k s i)) ∧
      (L.Domain s (w k s i) → L.value s (w k s i) = L.value s (z k s i)) := by
  let H := coherentNative hom normal nonhard (parentTrans d hom) B hd
  let (j : NativeIndex w₀ (SafeParentChart.chart d.invariant) T) := levelOrder H w₀ j
  apply Trace.invariant _ h (fun u => ∀ k s i, (L.Domain s (w k s i) ↔ L.Domain s (u k s i)) ∧
    (L.Domain s (w k s i) → L.value s (w k s i) = L.value s (u k s i)))
  · intro j u a hu ha k s i
    have hk := step j u a (fun k => coherent_local_native hom normal nonhard (parentTrans d hom) B hd
      j.1 j.2.val (u k) (a k) (ha k)) k s i
    exact ⟨(hu k s i).1.trans hk.1,fun hi => ((hu k s i).2 hi).trans (hk.2 ((hu k s i).1.mp hi))⟩
  · intro k s i; exact ⟨Iff.rfl,fun _ => rfl⟩

/-- Proper earlier charts keep exact coherently oriented readouts. -/
theorem trace_keeps_chart {w z : Lifts (W := W) (X := X)}
    (h : ProperTrace hom normal nonhard d B hd w₀ w z) (p : CutIndex A)
    (hn : ¬ CutIndex.Ancestor p d) {q₀ : p.Point} {U : Type v}
    (R : U → SelectedRank (SafeParentChart.chart p.invariant) q₀)
    (hr : DistinctTypes R hom (parentTrans p hom) normal nonhard) (t : U) (q : p.Point) :
    let L := (coherentNative hom normal nonhard (parentTrans p hom) R hr).chart t q;
    ∀ k s i, (L.Domain s (w k s i) ↔ L.Domain s (z k s i)) ∧
      (L.Domain s (w k s i) → L.value s (w k s i) = L.value s (z k s i)) := by
  let L := (coherentNative hom normal nonhard (parentTrans p hom) R hr).chart t q
  apply trace_readout hom normal nonhard d B hd w₀ L h
  intro j u a hl k
  exact coherent_keeps hom normal nonhard (parentTrans p hom) R hr t q (u k) (a k)
    (move_keeps_chart hom normal nonhard d (B j.1) j.2.val (u k) (a k) (hl k) p (R t) q hn)

/-- Root chart readouts survive every proper level. -/
theorem trace_keeps_root {w z : Lifts (W := W) (X := X)}
    (h : ProperTrace hom normal nonhard d B hd w₀ w z) {q₀ : ULift.{v} Unit} {U : Type v}
    (R : U → SelectedRank (rootChart A) q₀)
    (hr : DistinctTypes R hom (root_trans A) normal nonhard) (t : U) (q : ULift.{v} Unit) :
    let L := (coherentNative hom normal nonhard (root_trans A) R hr).chart t q;
    ∀ k s i, (L.Domain s (w k s i) ↔ L.Domain s (z k s i)) ∧
      (L.Domain s (w k s i) → L.value s (w k s i) = L.value s (z k s i)) := by
  let L := (coherentNative hom normal nonhard (root_trans A) R hr).chart t q
  apply trace_readout hom normal nonhard d B hd w₀ L h
  intro j u a hl k
  exact coherent_keeps hom normal nonhard (root_trans A) R hr t q (u k) (a k)
    (move_keeps_root hom normal nonhard d (B j.1) j.2.val (u k) (a k) (hl k) (R t) q)

end Earlier

section Bands
variable {Y T K : Type v} {C : Chart A Y} (H : Atlas C T)
variable {W : K → S → Type v} {V : S → Type v} {n : T → Nat}
variable (labels : ∀ t k, Sigma (W k) → Fin (n t))
variable (base : Assignment V X) (baseLabels : ∀ t, Sigma V → Fin (n t))

/-- Exact chart readouts transport common intervals without any choice
    of new intervals or comparison of unrelated parent orders. -/
theorem allPlaced_kept {w z : Lifts (W := W) (X := X)}
    (hp : AllPlaced H labels base baseLabels w)
    (hk : ∀ t q k s i, let L := H.chart t q;
      (L.Domain s (w k s i) ↔ L.Domain s (z k s i)) ∧
      (L.Domain s (w k s i) → L.value s (w k s i) = L.value s (z k s i))) :
    AllPlaced H labels base baseLabels z := by
  intro t q
  obtain ⟨lo,hi,hlt,hsep,hb,hw⟩ := hp t q
  refine ⟨lo,hi,hlt,hsep,hb,?_⟩
  intro k i
  have h := hk t q k i.val.1 i.val.2
  have ho := h.1.mpr i.property
  change lo (labels t k i.val) < (H.chart t q).value i.val.1 (z k i.val.1 i.val.2) ∧
    (H.chart t q).value i.val.1 (z k i.val.1 i.val.2) < hi (labels t k i.val)
  rw [← h.2 ho]
  exact hw k ⟨i.val,ho⟩

end Bands

section Instances
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {K T : Type v} {W : K → S → Type v} {V : S → Type v}
variable [Finite K] [Finite T] [Nonempty K]
variable (w₀ : Lifts (W := W) (X := X)) (base : Assignment V X)
variable {n : T → Nat} (labels : ∀ t k, Sigma (W k) → Fin (n t))
variable (baseLabels : ∀ t, Sigma V → Fin (n t))
variable (hV : FiniteFamily V) (hW : ∀ k, FiniteFamily (W k))
variable (idx : ∀ k s, V s → W k s) (hs : Shared base idx w₀)
variable (htag : ∀ t k s i, labels t k ⟨s,idx k s i⟩ = baseLabels t ⟨s,i⟩)
include hV hW hs htag

/-- Proper levels use native geometry and the coherent chart orientation. -/
theorem canonical_coherent_level (d : CutIndex A) {r₀ : d.Point}
    (R : T → SelectedRank (SafeParentChart.chart d.invariant) r₀)
    (hd : DistinctTypes R hom (parentTrans d hom) normal nonhard)
    (hb : AllEligible (coherentNative hom normal nonhard (parentTrans d hom) R hd) baseLabels base)
    (hw : ∀ k, AllEligible (coherentNative hom normal nonhard (parentTrans d hom) R hd)
      (fun t => labels t k) (w₀ k)) :
    ∃ a : K → Relabelling A, (∀ k s i, (a k).forward s (base s i) = base s i) ∧
      ProperTrace hom normal nonhard d R hd w₀ w₀ (moved a w₀) ∧
      AllPlaced (coherentNative hom normal nonhard (parentTrans d hom) R hd)
        labels base baseLabels (moved a w₀) :=
  coherent_place_level hom normal nonhard (parentTrans d hom) R hd w₀ base labels baseLabels
    hV hW (fun t => canonicalGeometry d (R t) hom normal nonhard r₀) idx hs htag hb hw

/-- The singleton root admits the same coherent level step. -/
theorem root_coherent_level {r₀ : ULift.{v} Unit}
    (R : T → SelectedRank (rootChart A) r₀)
    (hd : DistinctTypes R hom (root_trans A) normal nonhard)
    (hb : AllEligible (coherentNative hom normal nonhard (root_trans A) R hd) baseLabels base)
    (hw : ∀ k, AllEligible (coherentNative hom normal nonhard (root_trans A) R hd)
      (fun t => labels t k) (w₀ k)) :
    ∃ a : K → Relabelling A, (∀ k s i, (a k).forward s (base s i) = base s i) ∧
      (let H := coherentNative hom normal nonhard (root_trans A) R hd;
       let _ := levelOrder H w₀; Trace (levelChart H w₀) w₀ (moved a w₀)) ∧
      AllPlaced (coherentNative hom normal nonhard (root_trans A) R hd)
        labels base baseLabels (moved a w₀) :=
  coherent_place_level hom normal nonhard (root_trans A) R hd w₀ base labels baseLabels
    hV hW (fun t => rootGeometry (R t) hom normal nonhard r₀) idx hs htag hb hw

end Instances

end NspFormalization.HierarchicalLevelPreservation
