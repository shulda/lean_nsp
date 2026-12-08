import NspFormalization.SafeBandSelfComparison

namespace NspFormalization.HierarchicalRankReadout
open SafeBandCharts SafeBandSelfComparison SafeBandSelfRefinement SafeBandGeometry
open TopSlice CutGeometry CoordinateForest OrbitAvoidance RankTransversal BinaryExtraction
open OrderPlacement OrderPlacement.LocalOrder SafeBandUniform Cslib.Complexity
open ActualCutForest TopCuts

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Cuts
variable {s : S}

/-- The immediate predecessor of a given cut is unique. -/
theorem lower_unique {E F H : Setoid (X s)}
    (a : Adjacent (A := A) E H) (b : Adjacent (A := A) F H) : E = F := by
  apply Setoid.ext
  intro x y
  exact ⟨fun h => b.maximal E a.lower a.refines a.strict x y h,
    fun h => a.maximal F b.lower b.refines b.strict x y h⟩

/-- An actual pair can cross at most one adjacent rank in a cut chain. -/
theorem interval_unique (hno : CutChain.ObstructionFree A) (ha : PointAlign (A.colour s s))
    {E H F K : Setoid (X s)} (a : Adjacent (A := A) E H) (b : Adjacent (A := A) F K)
    {x y : X s} (hx : H.r x y ∧ ¬ E.r x y) (hy : K.r x y ∧ ¬ F.r x y) :
    E = F ∧ H = K := by
  have hHK : Refines H K := by
    rcases CutChain.comparable hno H K a.upper b.upper ha with h | h
    · exact h
    · by_contra hn
      exact hx.2 (a.maximal K b.upper h hn x y hy.1)
  have hKH : Refines K H := by
    by_contra hn
    exact hy.2 (b.maximal H a.upper hHK hn x y hx.1)
  have he : H = K := Setoid.ext (fun x y => ⟨hHK x y,hKH x y⟩)
  subst K
  exact ⟨lower_unique a b,rfl⟩

end Cuts

section Readout
variable {Y : Type v} {C : Chart A Y} {q₀ : Y} (R : SelectedRank C q₀)
variable [Finite S] [DecidableEq S] [∀ i j, Finite (A.Colour i j)] [∀ i, Countable (X i)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (trans : Hom.Transitive C.action)

/-- Every participating real sort has a single actual adjacent rank, with
    lower-cut equality reading the child tie at every parent. -/
theorem participating_rank (q : Y) (s : S) (x : X s)
    (hx : (R.localChart hom trans normal nonhard q).Domain s x) :
    ∃ E : Setoid (X s), Adjacent (A := A) E (C.kernel s) ∧ AboveFloor A s E ∧
      ∀ r y z, (R.localChart hom trans normal nonhard r).Domain s y →
        (R.localChart hom trans normal nonhard r).Domain s z →
        ((R.localChart hom trans normal nonhard r).value s y =
          (R.localChart hom trans normal nonhard r).value s z ↔ E.r y z) := by
  let _ := R.chartOrder hom trans normal nonhard q
  obtain ⟨B,he,hB⟩ := exists_reref R hom normal nonhard trans q s x hx
  subst s
  let _ := B.chartOrder hom trans normal nonhard q
  refine ⟨B.lower,?_,B.floor,?_⟩
  · rw [B.kernel hom]
    exact B.adjacent
  · intro r y z hy hz
    let _ := R.chartOrder hom trans normal nonhard r
    obtain ⟨a,ha⟩ := trans r q
    have hm := R.motion hom trans normal nonhard r q a ha
    have hy' := (hm.domain B.ref y).mpr hy
    have hz' := (hm.domain B.ref z).mpr hz
    have hb := Agreement.tie (R.localChart hom trans normal nonhard q)
      (B.localChart hom trans normal nonhard q) hB hy' hz'
    have ht := native_reference_tied B hom trans normal nonhard q _ _
      ((hB.domain _ _).mp hy') ((hB.domain _ _).mp hz')
    have hmove : ((R.localChart hom trans normal nonhard q).value B.ref (a.forward B.ref y) =
        (R.localChart hom trans normal nonhard q).value B.ref (a.forward B.ref z)) ↔
        ((R.localChart hom trans normal nonhard r).value B.ref y =
        (R.localChart hom trans normal nonhard r).value B.ref z) := by
      simpa only [not_not] using not_congr (hm.distinct B.ref B.ref y z hy hz)
    exact hmove.symm.trans (hb.trans (ht.trans (B.adjacent.lower _ _ _ _ (a.preserves B.ref B.ref y z))))

/-- A strict pair in a native chart crosses its actual participant rank. -/
theorem strict_pair_rank (q : Y) (s : S) (x y : X s)
    (hx : (R.localChart hom trans normal nonhard q).Domain s x)
    (hy : (R.localChart hom trans normal nonhard q).Domain s y)
    (hne : (R.localChart hom trans normal nonhard q).value s x ≠
      (R.localChart hom trans normal nonhard q).value s y) :
    ∃ E : Setoid (X s), Adjacent (A := A) E (C.kernel s) ∧ AboveFloor A s E ∧
      (C.kernel s).r x y ∧ ¬ E.r x y := by
  obtain ⟨E,hE,hfloor,hread⟩ := participating_rank R hom normal nonhard trans q s x hx
  refine ⟨E,hE,hfloor,?_,fun h => hne ((hread q x y hx hy).mpr h)⟩
  change C.value s x = C.value s y
  exact (R.parent_of_domain hom trans normal nonhard q s x hx).trans
    (R.parent_of_domain hom trans normal nonhard q s y hy).symm

/-- Strict self pairs in two actual charts, even with different parent
    actions, must cross the same original upper cut. -/
theorem strict_same_kernel {Z : Type v} {D : Chart A Z} {r₀ : Z}
    (B : SelectedRank D r₀) (trans' : Hom.Transitive D.action)
    (q : Y) (r : Z) (s : S) (x y : X s)
    (hx : (R.localChart hom trans normal nonhard q).Domain s x)
    (hy : (R.localChart hom trans normal nonhard q).Domain s y)
    (hne : (R.localChart hom trans normal nonhard q).value s x ≠
      (R.localChart hom trans normal nonhard q).value s y)
    (hx' : (B.localChart hom trans' normal nonhard r).Domain s x)
    (hy' : (B.localChart hom trans' normal nonhard r).Domain s y)
    (hne' : (B.localChart hom trans' normal nonhard r).value s x ≠
      (B.localChart hom trans' normal nonhard r).value s y) : C.kernel s = D.kernel s := by
  obtain ⟨E,he,_,hxy⟩ := strict_pair_rank R hom normal nonhard trans q s x y hx hy hne
  obtain ⟨F,hf,_,hxy'⟩ := strict_pair_rank B hom normal nonhard trans' r s x y hx' hy' hne'
  exact (interval_unique (StandardNonhard.obstructionFree nonhard hom)
    (BinarySections.pointAlign_of_homogeneous hom s) he hf hxy hxy').2

end Readout

section Canonical
variable [∀ i j, Finite (A.Colour i j)]
variable (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)

include hh hno in
/-- Two genuine parent coordinates with the same kernel on a common
    real sort are the same kind in the original forest. -/
theorem parent_kind_of_kernel (c d : CutIndex A) (s : S) (x : X s)
    (f : SafeParentChart.ParentMap c.invariant s)
    (g : SafeParentChart.ParentMap d.invariant s)
    (he : (SafeParentChart.chart c.invariant).kernel s = (SafeParentChart.chart d.invariant).kernel s) :
    c.kind = d.kind := by
  have hc (a b : X s) : ((SafeParentChart.chart c.invariant).kernel s).r a b ↔ f a = f b := by
    change (SafeParentChart.chart c.invariant).value s a = (SafeParentChart.chart c.invariant).value s b ↔ _
    rw [SafeParentChart.chart_value c.invariant hh hno c.floor f a,
      SafeParentChart.chart_value c.invariant hh hno c.floor f b,Option.some.injEq]
  have hd (a b : X s) : ((SafeParentChart.chart d.invariant).kernel s).r a b ↔ g a = g b := by
    change (SafeParentChart.chart d.invariant).value s a = (SafeParentChart.chart d.invariant).value s b ↔ _
    rw [SafeParentChart.chart_value d.invariant hh hno d.floor g a,
      SafeParentChart.chart_value d.invariant hh hno d.floor g b,Option.some.injEq]
  have hfg (a b : X s) : f a = f b ↔ g a = g b := by
    rw [← hc a b,← hd a b,he]
  exact (CutIndex.kind_eq_iff c d).mpr
    ⟨⟨Hom.factor f g (f.surjective (c.transitive hh) x) (fun a b h => (hfg a b).mp h)⟩,
      ⟨Hom.factor g f (g.surjective (d.transitive hh) x) (fun a b h => (hfg a b).mpr h)⟩⟩

end Canonical

section Native
variable [Finite S] [DecidableEq S] [∀ i j, Finite (A.Colour i j)] [∀ i, Countable (X i)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

omit [Finite S] [DecidableEq S] [∀ i j, Finite (A.Colour i j)] [∀ i, Countable (X i)] in
/-- If a real sort has a point in a parent chart, its actual equivariant
    map to the parent is present. -/
theorem parent_map_exists (c : CutIndex A) (s : S) (x : X s) (q : c.Point)
    (hx : (SafeParentChart.chart c.invariant).value s x = some q) :
    Nonempty (SafeParentChart.ParentMap c.invariant s) := by
  by_contra hn
  rw [SafeParentChart.chart_absent c.invariant hn x] at hx
  cases hx

/-- An actual self pair cannot be strict at two distinct canonical parent
    kinds. This is the native uniqueness of the self erasure level. -/
theorem canonical_strict_same_kind (c d : CutIndex A) {q₀ : c.Point} {r₀ : d.Point}
    (R : SelectedRank (SafeParentChart.chart c.invariant) q₀)
    (B : SelectedRank (SafeParentChart.chart d.invariant) r₀)
    (q : c.Point) (r : d.Point) (s : S) (x y : X s)
    (hx : (R.localChart hom (parentTrans c hom) normal nonhard q).Domain s x)
    (hy : (R.localChart hom (parentTrans c hom) normal nonhard q).Domain s y)
    (hne : (R.localChart hom (parentTrans c hom) normal nonhard q).value s x ≠
      (R.localChart hom (parentTrans c hom) normal nonhard q).value s y)
    (hx' : (B.localChart hom (parentTrans d hom) normal nonhard r).Domain s x)
    (hy' : (B.localChart hom (parentTrans d hom) normal nonhard r).Domain s y)
    (hne' : (B.localChart hom (parentTrans d hom) normal nonhard r).value s x ≠
      (B.localChart hom (parentTrans d hom) normal nonhard r).value s y) : c.kind = d.kind := by
  let f := (parent_map_exists c s x q (R.parent_of_domain hom (parentTrans c hom) normal nonhard q s x hx)).some
  let g := (parent_map_exists d s x r (B.parent_of_domain hom (parentTrans d hom) normal nonhard r s x hx')).some
  exact parent_kind_of_kernel (full_edge_transitive hom) (StandardNonhard.obstructionFree nonhard hom)
    c d s x f g
    (strict_same_kernel R hom normal nonhard (parentTrans c hom) B (parentTrans d hom) q r s x y hx hy hne hx' hy' hne')

end Native

end NspFormalization.HierarchicalRankReadout
