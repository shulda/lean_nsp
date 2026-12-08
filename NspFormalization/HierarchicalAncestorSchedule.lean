import NspFormalization.HierarchicalLevelPreservation
import NspFormalization.HierarchicalCoherentAvoidance

namespace NspFormalization.HierarchicalAncestorSchedule
open ActualCutForest CutGeometry CoordinateForest OrbitAvoidance BinaryExtraction TopCuts
open SafeBandCharts SafeBandGeometry HierarchicalLevelPlacement HierarchicalLevelPreservation
open HierarchicalPlacementMotion SafeBandListReduction SafeBandCorrespondence
open HierarchicalCoherentAvoidance HierarchicalBracketAvoidance
open TopSlice OrderPlacement OrderPlacement.LocalOrder SafeBandUniform Cslib.Complexity
open RankTransversal SafeComponentOrder SafeComponentIndependence SafeNativeRowCompiler

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section FiniteOrder
variable {P : Type v} [PartialOrder P]

/-- An ancestor-first ordering of any finite subset of a partial order.
    Earlier elements cannot be below (or equal to) later elements. -/
theorem ordered_enumeration (F : Finset P) :
    ∃ L : List P, (∀ p, p ∈ L ↔ p ∈ F) ∧ L.Pairwise (fun p q => ¬ p ≤ q) := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases h : F.Nonempty
    · obtain ⟨p,hp⟩ := F.exists_maximal h
      obtain ⟨L,hL,horder⟩ := ih (F.erase p) (Finset.erase_ssubset hp.1)
      refine ⟨p :: L,?_,List.pairwise_cons.mpr ⟨?_,horder⟩⟩
      · intro q
        rw [List.mem_cons,hL,Finset.mem_erase]
        exact ⟨fun hq => hq.elim (fun e => e ▸ hp.1) And.right,
          fun hq => if he : q = p then Or.inl he else Or.inr ⟨he,hq⟩⟩
      · intro q hq hle
        have he := Finset.mem_erase.mp ((hL q).mp hq)
        exact he.1 (le_antisymm (hp.2 he.2 hle) hle)
    · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst F
      exact ⟨[],by simp,by simp⟩

/-- The order on the whole finite type, without duplicate elements. -/
theorem finite_enumeration [Finite P] :
    ∃ L : List P, (∀ p, p ∈ L) ∧ L.Pairwise (fun p q => ¬ p ≤ q) := by
  classical
  let : Fintype P := Fintype.ofFinite P
  obtain ⟨L,hL,hp⟩ := ordered_enumeration (Finset.univ : Finset P)
  exact ⟨L,fun p => (hL p).mpr (Finset.mem_univ _),hp⟩

theorem pairwise_nodup {L : List P} (h : L.Pairwise (fun p q => ¬ p ≤ q)) : L.Nodup :=
  h.imp (fun hp he => hp (le_of_eq he))

/-- Moving through an ancestor-first list exposes exactly the
    non-ancestry premises of the local avoidance lemma. -/
theorem earlier_not_le {L M : List P} {p : P} (h : (L ++ p :: M).Pairwise (fun x y => ¬ x ≤ y))
    {q : P} (hq : q ∈ L) : ¬ q ≤ p :=
  (List.pairwise_append.mp h).2.2 q hq p List.mem_cons_self

end FiniteOrder

section Kinds
variable (A)

/-- A representative of every actual cut kind. -/
noncomputable def representative (k : CutIndex.Kind A) : CutIndex A :=
  Classical.choose (Quotient.mk_surjective k)

theorem representative_kind (k : CutIndex.Kind A) : (representative A k).kind = k :=
  Classical.choose_spec (Quotient.mk_surjective k)

theorem representative_injective : Function.Injective (representative A) := by
  intro p q he
  exact (representative_kind A p).symm.trans ((congrArg CutIndex.kind he).trans (representative_kind A q))

/-- The order on selected representatives is the actual equivariant-map order. -/
theorem representative_le (p q : CutIndex.Kind A) :
    CutIndex.Ancestor (representative A p) (representative A q) ↔ p ≤ q := by
  change (representative A p).kind ≤ (representative A q).kind ↔ p ≤ q
  rw [representative_kind,representative_kind]

variable [Finite S] [∀ s, Finite (A.Colour s s)]

/-- A finite schedule visiting every actual kind exactly once. -/
theorem ancestor_schedule : ∃ L : List (CutIndex.Kind A), (∀ k, k ∈ L) ∧
    L.Pairwise (fun p q => ¬ CutIndex.Ancestor (representative A p) (representative A q)) := by
  let : Finite (CutIndex.Kind A) := CutIndex.kind_finite
  obtain ⟨L,hL,hp⟩ := finite_enumeration (P := CutIndex.Kind A)
  exact ⟨L,hL,hp.imp (fun h hn => h ((representative_le A _ _).mp hn))⟩

end Kinds

section Transport
variable [∀ s, Finite (A.Colour s s)]
variable (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
variable {c d : CutIndex A}

/-- Same kinds give actual equivariant bijections of owner values. -/
noncomputable def kindEquiv (h : c.kind = d.kind) : CutEquiv c.invariant d.invariant :=
  CutIndex.cutEquiv_of_maps hh hno ((CutIndex.kind_eq_iff c d).mp h).1.some
    ((CutIndex.kind_eq_iff c d).mp h).2.some

/-- Exact optional owner readings transport across an actual kind
    equivalence, including absence of a map on the real sort. -/
theorem kind_read (h : c.kind = d.kind) (s : S) (x : X s) :
    (SafeParentChart.chart d.invariant).value s x =
      ((SafeParentChart.chart c.invariant).value s x).map (kindEquiv hh hno h).equiv := by
  classical
  let e := kindEquiv hh hno h
  by_cases hc : Nonempty (SafeParentChart.ParentMap c.invariant s)
  · let f := hc.some
    rw [SafeParentChart.chart_value c.invariant hh hno c.floor f,
      SafeParentChart.chart_value d.invariant hh hno d.floor (e.hom.comp f)]
    rfl
  · have hd : ¬ Nonempty (SafeParentChart.ParentMap d.invariant s) := by
      intro hd
      exact hc ⟨e.symm.hom.comp hd.some⟩
    rw [SafeParentChart.chart_absent c.invariant hc,SafeParentChart.chart_absent d.invariant hd]
    rfl

include hh hno in
/-- Exact owner preservation on one representative suffices for every
    other cut of the same kind. -/
theorem kind_kept (h : c.kind = d.kind) {s : S} {x y : X s}
    (he : (SafeParentChart.chart c.invariant).value s x = (SafeParentChart.chart c.invariant).value s y) :
    (SafeParentChart.chart d.invariant).value s x = (SafeParentChart.chart d.invariant).value s y := by
  simp only [kind_read hh hno h,he]

variable {V : S → Type v} (base : Assignment V X)

/-- Infinite base orbits are intrinsic to the actual coordinate kind. -/
theorem kind_free_iff (h : c.kind = d.kind) (y : c.Point) :
    Free base d ((kindEquiv hh hno h).equiv y) ↔ Free base c y := by
  let E := kindEquiv hh hno h
  let H := FramePoint.stabilizer (baseFrame (A := A) base)
  have fw (z : c.action.Orbit H y) : ∃ a, H.mem a ∧ d.action.act a (E.equiv y) = E.equiv z.val := by
    obtain ⟨a,ha,hz⟩ := z.property
    exact ⟨a,ha,(E.equivariant a y).symm.trans (congrArg E.equiv hz)⟩
  have bw (z : d.action.Orbit H (E.equiv y)) : ∃ a, H.mem a ∧ c.action.act a y = E.equiv.symm z.val := by
    obtain ⟨a,ha,hz⟩ := z.property
    refine ⟨a,ha,E.equiv.injective ?_⟩
    exact (E.equivariant a y).trans (hz.trans (E.equiv.apply_symm_apply z.val).symm)
  let e : c.action.Orbit H y ≃ d.action.Orbit H (E.equiv y) :=
    ⟨fun z => ⟨E.equiv z.val,fw z⟩,fun z => ⟨E.equiv.symm z.val,bw z⟩,
      fun z => Subtype.ext (E.equiv.symm_apply_apply _),fun z => Subtype.ext (E.equiv.apply_symm_apply _)⟩
  exact ⟨fun h => let _ := h; Infinite.of_injective e.symm e.symm.injective,
    fun h => let _ := h; Infinite.of_injective e e.injective⟩

end Transport

section Separation
variable {K : Type v} {W : K → S → Type v} {V : S → Type v}
variable (base : Assignment V X) (d : CutIndex A)

/-- Distinct diagrams only share values of finite orbit over the base. -/
def Separated (w : Lifts (W := W) (X := X)) : Prop :=
  ∀ k l, k ≠ l → ∀ i : Sigma (W k), ∀ j : Sigma (W l), ∀ y : d.Point,
    (SafeParentChart.chart d.invariant).value i.1 (w k i.1 i.2) = some y →
    (SafeParentChart.chart d.invariant).value j.1 (w l j.1 j.2) = some y → ¬ Free base d y

/-- Readout preservation suffices to retain the separation invariant. -/
theorem separated_kept {w z : Lifts (W := W) (X := X)} (h : Separated base d w)
    (hk : ∀ k s i, (SafeParentChart.chart d.invariant).value s (z k s i) =
      (SafeParentChart.chart d.invariant).value s (w k s i)) : Separated base d z := by
  intro k l hn i j y hi hj
  exact h k l hn i j y ((hk k i.1 i.2).symm.trans hi) ((hk l j.1 j.2).symm.trans hj)

variable [∀ s, Finite (A.Colour s s)]
variable (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)

include hh hno in
/-- Separation at a representative is separation at every cut of its kind. -/
theorem kind_separated {c : CutIndex A} (h : c.kind = d.kind)
    {w : Lifts (W := W) (X := X)} (hs : Separated base c w) : Separated base d w := by
  intro k l hn i j y hi hj hf
  let e := (kindEquiv hh hno h).equiv
  have read (k : K) (i : Sigma (W k)) (hi : (SafeParentChart.chart d.invariant).value i.1 (w k i.1 i.2) = some y) :
      (SafeParentChart.chart c.invariant).value i.1 (w k i.1 i.2) = some (e.symm y) := by
    rw [kind_read hh hno h] at hi
    cases he : (SafeParentChart.chart c.invariant).value i.1 (w k i.1 i.2) with
    | none => rw [he] at hi; contradiction
    | some x =>
      rw [he] at hi
      have hx : e x = y := Option.some.inj hi
      exact congrArg some (e.injective (hx.trans (e.apply_symm_apply y).symm))
  apply hs k l hn i j (e.symm y) (read k i hi) (read l j hj)
  apply (kind_free_iff hh hno base h (e.symm y)).mp
  change Free base d (e (e.symm y))
  rw [e.apply_symm_apply]
  exact hf

end Separation

section LevelData
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {K : Type v} {W : K → S → Type v} {V : S → Type v}
variable (base : Assignment V X) (idx : ∀ k s, V s → W k s)
variable {Y : Type v} (C : Chart A Y) (trans : Hom.Transitive C.action)

/-- Input data for one selected parent kind. The family of selected ranks
    can be empty, so an avoidance-only kind is included in the schedule. -/
structure Level where
  Index : Type v
  finite : Finite Index
  parent : Y
  ranks : Index → SelectedRank C parent
  distinct : DistinctTypes ranks hom trans normal nonhard
  size : Index → Nat
  labels : ∀ t k, Sigma (W k) → Fin (size t)
  baseLabels : ∀ t, Sigma V → Fin (size t)
  compatible : ∀ t k s i, labels t k ⟨s,idx k s i⟩ = baseLabels t ⟨s,i⟩
  baseEligible : AllEligible (coherentNative hom normal nonhard trans ranks distinct) baseLabels base

variable {hom normal nonhard base idx C trans}
variable (L : Level hom normal nonhard base idx C trans)

noncomputable abbrev Level.atlas := coherentNative hom normal nonhard trans L.ranks L.distinct

def Level.Eligible (w : Lifts (W := W) (X := X)) : Prop :=
  ∀ k, AllEligible L.atlas (fun t => L.labels t k) (w k)

def Level.Placed (w : Lifts (W := W) (X := X)) : Prop :=
  AllPlaced L.atlas L.labels base L.baseLabels w

theorem Level.eligible_move {w : Lifts (W := W) (X := X)} (h : L.Eligible w)
    (a : K → Relabelling A) : L.Eligible (moved a w) :=
  fun k => native_eligible_move hom normal nonhard trans L.ranks L.distinct
    (fun t => L.labels t k) (w k) (a k) (h k)

/-- Choose the actual common intervals of a previously placed level. -/
noncomputable def Level.bands (w : Lifts (W := W) (X := X)) (h : L.Placed w) :
    NativeBands (W := W) hom normal nonhard trans base where
  TypeIndex := L.Index
  finite := L.finite
  refParent := L.parent
  ranks := L.ranks
  distinct := L.distinct
  size := L.size
  labels := L.labels
  baseLabels := L.baseLabels
  bands := (commonBands_of_placed (H := L.atlas) (base := base) (baseLabels := L.baseLabels) L.labels w h).choose

theorem Level.bands_inside (w : Lifts (W := W) (X := X)) (h : L.Placed w) :
    (L.bands w h).Inside w :=
  (commonBands_of_placed (H := L.atlas) (base := base) (baseLabels := L.baseLabels) L.labels w h).choose_spec

theorem Level.placed_of_inside (w : Lifts (W := W) (X := X)) (h : L.Placed w)
    (z : Lifts (W := W) (X := X)) (hz : (L.bands w h).Inside z) : L.Placed z :=
  (L.bands w h).bands.placed L.labels hz

end LevelData

section Motions
variable {K : Type v} {W : K → S → Type v} {V : S → Type v}
variable (base : Assignment V X) (idx : ∀ k s, V s → W k s)

theorem moved_mul (a b : K → Relabelling A) (w : Lifts (W := W) (X := X)) :
    moved (fun k => a k * b k) w = moved a (moved b w) := rfl

theorem moved_one (w : Lifts (W := W) (X := X)) : moved (fun _ => (1 : Relabelling A)) w = w := rfl

theorem fixes_mul (a b : K → Relabelling A) (ha : ∀ k, FixesBase base (a k))
    (hb : ∀ k, FixesBase base (b k)) : ∀ k, FixesBase base (a k * b k) := by
  intro k s i
  change (a k).forward s ((b k).forward s (base s i)) = base s i
  rw [hb k,ha k]

theorem shared_move {w : Lifts (W := W) (X := X)} (h : Shared base idx w)
    (a : K → Relabelling A) (ha : ∀ k, FixesBase base (a k)) : Shared base idx (moved a w) := by
  intro k s i
  change (a k).forward s (w k s (idx k s i)) = base s i
  rw [h,ha k]

end Motions

section TraceReads
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {K : Type v} {W : K → S → Type v} {V : S → Type v}
variable {base : Assignment V X} {idx : ∀ k s, V s → W k s}
variable (d : CutIndex A)
variable (L : Level hom normal nonhard base idx (SafeParentChart.chart d.invariant) (parentTrans d hom))
variable {w z : Lifts (W := W) (X := X)}

/-- The actual proper trace retains optional readouts on all earlier
    or current owner kinds. -/
theorem trace_owner_value (h : ProperTrace hom normal nonhard d L.ranks L.distinct w w z)
    (p : CutIndex A) (hp : CutIndex.Ancestor d p ∨ ¬ CutIndex.Ancestor p d) :
    ∀ k s i, (SafeParentChart.chart p.invariant).value s (z k s i) =
      (SafeParentChart.chart p.invariant).value s (w k s i) := by
  intro k s i
  classical
  by_cases hn : Nonempty (SafeParentChart.ParentMap p.invariant s)
  · rw [SafeParentChart.chart_value p.invariant (full_edge_transitive hom)
      (StandardNonhard.obstructionFree nonhard hom) p.floor hn.some,
      SafeParentChart.chart_value p.invariant (full_edge_transitive hom)
      (StandardNonhard.obstructionFree nonhard hom) p.floor hn.some]
    exact congrArg some (trace_keeps_owner hom normal nonhard d L.ranks L.distinct w h p hp k s i hn.some)
  · rw [SafeParentChart.chart_absent p.invariant hn,SafeParentChart.chart_absent p.invariant hn]

/-- Relative placement at a later kind preserves every earlier proper
    level, without keeping any obsolete enumeration of current parents. -/
theorem trace_keeps_level (h : ProperTrace hom normal nonhard d L.ranks L.distinct w w z)
    (p : CutIndex A) (hp : ¬ CutIndex.Ancestor p d)
    (B : Level hom normal nonhard base idx (SafeParentChart.chart p.invariant) (parentTrans p hom))
    (hB : B.Placed w) : B.Placed z := by
  exact allPlaced_kept B.atlas B.labels base B.baseLabels hB
    (fun t q => trace_keeps_chart hom normal nonhard d L.ranks L.distinct w h p hp B.ranks B.distinct t q)

/-- All proper placement traces preserve the root level. -/
theorem trace_keeps_root_level (h : ProperTrace hom normal nonhard d L.ranks L.distinct w w z)
    (B : Level hom normal nonhard base idx (rootChart A) (root_trans A))
    (hB : B.Placed w) : B.Placed z := by
  exact allPlaced_kept B.atlas B.labels base B.baseLabels hB
    (fun t q => trace_keeps_root hom normal nonhard d L.ranks L.distinct w h B.ranks B.distinct t q)

end TraceReads

section Global
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {K : Type v} [Finite K] [Nonempty K] {W : K → S → Type v} {V : S → Type v}
variable (base : Assignment V X) (idx : ∀ k s, V s → W k s)
variable (hV : FiniteFamily V) (hW : ∀ k, FiniteFamily (W k))
variable (rep : CutIndex.Kind A → CutIndex A)
variable (root : Level hom normal nonhard base idx (rootChart A) (root_trans A))
variable (levels : ∀ p, Level hom normal nonhard base idx (SafeParentChart.chart (rep p).invariant) (parentTrans (rep p) hom))

/-- The state after an actual initial segment of the coordinate schedule.
    All future level eligibilities survive the previous relabellings. -/
structure State (done : List (CutIndex.Kind A)) (w : Lifts (W := W) (X := X)) : Prop where
  shared : Shared base idx w
  rootPlaced : root.Placed w
  placed : ∀ p ∈ done, (levels p).Placed w
  separated : ∀ p ∈ done, Separated base (rep p) w
  eligible : ∀ p, (levels p).Eligible w

include hV hW in
/-- At the next kind, avoid first and then place in the newly represented
    actual parents. Both operations preserve all earlier state invariants. -/
theorem step (done : List (CutIndex.Kind A)) (p : CutIndex.Kind A)
    (horder : ∀ q ∈ done, ¬ CutIndex.Ancestor (rep q) (rep p))
    (w : Lifts (W := W) (X := X)) (st : State hom normal nonhard base idx rep root levels done w) :
    ∃ a : K → Relabelling A, (∀ k, FixesBase base (a k)) ∧
      State hom normal nonhard base idx rep root levels (done ++ [p]) (moved a w) := by
  let : Finite (CutIndex.Kind A) := CutIndex.kind_finite
  let J := {q : CutIndex.Kind A // q ∈ done}
  let P (j : J) := rep j.val
  let B (j : J) := (levels j.val).bands w (st.placed j.val j.property)
  let R (_ : ULift.{v} Unit) := root.bands w st.rootPlaced
  obtain ⟨a,ha,ho,_,hp,hr,hs⟩ := native_avoidance hom normal nonhard base hV w hW (rep p)
    P (fun j => horder j.val j.property) P (fun j => horder j.val j.property)
    B (fun j => (levels j.val).bands_inside w (st.placed j.val j.property))
    R (fun _ => root.bands_inside w st.rootPlaced)
  let z := moved a w
  have hz : Shared base idx z := shared_move base idx st.shared a ha
  have hzp (q : CutIndex.Kind A) (hq : q ∈ done) : (levels q).Placed z :=
    (levels q).placed_of_inside w (st.placed q hq) z (hp ⟨q,hq⟩)
  have hzr : root.Placed z := root.placed_of_inside w st.rootPlaced z (hr ⟨()⟩)
  have hzs (q : CutIndex.Kind A) (hq : q ∈ done) : Separated base (rep q) z :=
    separated_kept base (rep q) (st.separated q hq) (fun k s i => ho ⟨q,hq⟩ k ⟨s,i⟩)
  have hnewsep : Separated base (rep p) z := hs
  have hze (q : CutIndex.Kind A) : (levels q).Eligible z := (levels q).eligible_move (st.eligible q) a
  let L := levels p
  let : Finite L.Index := L.finite
  obtain ⟨b,hb,ht,hplaced⟩ := canonical_coherent_level hom normal nonhard z base L.labels L.baseLabels
    hV hW idx hz L.compatible (rep p) L.ranks L.distinct L.baseEligible (hze p)
  refine ⟨fun k => b k * a k,fixes_mul base b a hb ha,?_⟩
  rw [moved_mul]
  change State hom normal nonhard base idx rep root levels (done ++ [p]) (moved b z)
  refine ⟨shared_move base idx hz b hb,trace_keeps_root_level hom normal nonhard (rep p) L ht root hzr,?_,?_,
    fun q => (levels q).eligible_move (hze q) b⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact trace_keeps_level hom normal nonhard (rep p) L ht (rep q) (horder q hq) (levels q) (hzp q hq)
    · have he : q = p := List.mem_singleton.mp hq
      subst q
      exact hplaced
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact separated_kept base (rep q) (hzs q hq)
        (trace_owner_value hom normal nonhard (rep p) L ht (rep q) (Or.inr (horder q hq)))
    · have he : q = p := List.mem_singleton.mp hq
      subst q
      exact separated_kept base (rep p) hnewsep
        (trace_owner_value hom normal nonhard (rep p) L ht (rep p) (Or.inl (CutIndex.ancestor_refl _)))

include hV hW in
/-- Execute a finite suffix of the actual ancestor-first schedule, with
    no supplied local placement or avoidance oracle. -/
theorem run (todo : List (CutIndex.Kind A)) : ∀ (done : List (CutIndex.Kind A))
    (w : Lifts (W := W) (X := X)),
    (done ++ todo).Pairwise (fun p q => ¬ CutIndex.Ancestor (rep p) (rep q)) →
    State hom normal nonhard base idx rep root levels done w →
    ∃ a : K → Relabelling A, (∀ k, FixesBase base (a k)) ∧
      State hom normal nonhard base idx rep root levels (done ++ todo) (moved a w) := by
  induction todo with
  | nil =>
    intro done w _ st
    exact ⟨fun _ => 1,fun _ _ _ => rfl,by simpa only [List.append_nil,moved_one] using st⟩
  | cons p todo ih =>
    intro done w h st
    have ho (q : CutIndex.Kind A) (hq : q ∈ done) : ¬ CutIndex.Ancestor (rep q) (rep p) :=
      (List.pairwise_append.mp h).2.2 q hq p List.mem_cons_self
    obtain ⟨a,ha,st'⟩ := step hom normal nonhard base idx hV hW rep root levels done p ho w st
    have ht : ((done ++ [p]) ++ todo).Pairwise (fun p q => ¬ CutIndex.Ancestor (rep p) (rep q)) := by
      simpa only [List.append_assoc,List.singleton_append] using h
    obtain ⟨b,hb,st''⟩ := ih (done ++ [p]) (moved a w) ht st'
    refine ⟨fun k => b k * a k,fixes_mul base b a hb ha,?_⟩
    simpa only [moved_mul,List.append_assoc,List.singleton_append] using st''

variable (hrep : ∀ p, (rep p).kind = p)

include hV hW hrep in
/-- Global placement with prescribed avoidance at every actual above-floor
    proper cut, in all the supplied coherently oriented rank bands.
    The root is processed first, and each actual kind is visited once.
    Selection of chart ranks and eligible band labels is genuine input;
    their placement and avoidance are consequences of the native geometry. -/
theorem global_placement (w : Lifts (W := W) (X := X)) (hw : Shared base idx w)
    (hr : root.Eligible w) (he : ∀ p, (levels p).Eligible w) :
    ∃ a : K → Relabelling A, (∀ k, FixesBase base (a k)) ∧
      root.Placed (moved a w) ∧ (∀ p, (levels p).Placed (moved a w)) ∧
      ∀ d : CutIndex A, Separated base d (moved a w) := by
  let : Finite root.Index := root.finite
  obtain ⟨a,ha,_,hp⟩ := root_coherent_level hom normal nonhard w base root.labels root.baseLabels
    hV hW idx hw root.compatible root.ranks root.distinct root.baseEligible hr
  have st : State hom normal nonhard base idx rep root levels [] (moved a w) :=
    ⟨shared_move base idx hw a ha,hp,fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim,fun p => (levels p).eligible_move (he p) a⟩
  let : Finite (CutIndex.Kind A) := CutIndex.kind_finite
  obtain ⟨L,hL,horder⟩ := finite_enumeration (P := CutIndex.Kind A)
  have hs : (([] : List (CutIndex.Kind A)) ++ L).Pairwise (fun p q => ¬ CutIndex.Ancestor (rep p) (rep q)) := by
    rw [List.nil_append]
    apply horder.imp
    intro p q hn hpq
    apply hn
    have hh : (rep p).kind ≤ (rep q).kind := hpq
    rwa [hrep,hrep] at hh
  obtain ⟨b,hb,st'⟩ := run hom normal nonhard base idx hV hW rep root levels L [] (moved a w) hs st
  refine ⟨fun k => b k * a k,fixes_mul base b a hb ha,?_⟩
  rw [moved_mul]
  refine ⟨st'.rootPlaced,fun p => st'.placed p (by simpa only [List.nil_append] using hL p),?_⟩
  intro d
  exact kind_separated base d (full_edge_transitive hom) (StandardNonhard.obstructionFree nonhard hom)
    (hrep d.kind) (st'.separated d.kind (by simpa only [List.nil_append] using hL d.kind))

end Global

end NspFormalization.HierarchicalAncestorSchedule
