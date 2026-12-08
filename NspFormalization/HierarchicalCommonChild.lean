import NspFormalization.SafeBandSelfComparison

namespace NspFormalization.HierarchicalCommonChild
open SafeBandCharts SafeBandSelfComparison SafeBandSelfRefinement SafeBandGeometry
open TopSlice CutGeometry CoordinateForest OrbitAvoidance RankTransversal BinaryExtraction
open OrderPlacement OrderPlacement.LocalOrder SafeBandUniform Cslib.Complexity
open ActualCutForest TopCuts

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y : Type v} {C : Chart A Y} {q₀ : Y} (R : SelectedRank C q₀)
variable [Finite S] [DecidableEq S] [∀ i j, Finite (A.Colour i j)] [∀ i, Countable (X i)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (trans : Hom.Transitive C.action)

/-- A fine colour witnessing a tie reads a tie in every actual realization. -/
theorem matched_tie (q : Y) (s t : S) (x : X s) (y : X t)
    (hx : (R.localChart hom trans normal nonhard q).Domain s x)
    (hy : (R.localChart hom trans normal nonhard q).Domain t y)
    (ht : (R.localChart hom trans normal nonhard q).value s x =
      (R.localChart hom trans normal nonhard q).value t y)
    (a : X s) (b : X t) (he : A.colour s t a b = A.colour s t x y) :
    ∃ r : Y, (R.localChart hom trans normal nonhard r).Domain s a ∧
      (R.localChart hom trans normal nonhard r).Domain t b ∧
      (R.localChart hom trans normal nonhard r).value s a =
        (R.localChart hom trans normal nonhard r).value t b := by
  obtain ⟨g,_,hg⟩ := (full_edge_transitive hom) s t (x,y) (a,b) he.symm
  have ha : g.forward s x = a := congrArg Prod.fst hg
  have hb : g.forward t y = b := congrArg Prod.snd hg
  let r := C.action.act g q
  have hm := R.motion hom trans normal nonhard q r g rfl
  have hd := (hm.domain s x).mpr hx
  have hd' := (hm.domain t y).mpr hy
  have ht' : (R.localChart hom trans normal nonhard r).value s (g.forward s x) =
      (R.localChart hom trans normal nonhard r).value t (g.forward t y) := by
    by_contra hn
    exact ((hm.distinct s t x y hx hy).mp hn) ht
  exact ⟨r,ha ▸ hd,hb ▸ hd',ha ▸ hb ▸ ht'⟩

/-- A realized tie with the reference sort gives a genuine global child
    map on the other sort. Its equality readout holds at every parent. -/
theorem reference_child_map (q : Y) (t : S) (x : X R.ref) (y : X t)
    (hx : (R.localChart hom trans normal nonhard q).Domain R.ref x)
    (hy : (R.localChart hom trans normal nonhard q).Domain t y)
    (ht : (R.localChart hom trans normal nonhard q).value R.ref x =
      (R.localChart hom trans normal nonhard q).value t y) :
    ∃ f : SafeParentChart.ParentMap R.adjacent.lower t,
      ∀ r (a : X R.ref) (b : X t), (R.localChart hom trans normal nonhard r).Domain R.ref a →
        (R.localChart hom trans normal nonhard r).Domain t b →
        ((R.localChart hom trans normal nonhard r).value R.ref a =
          (R.localChart hom trans normal nonhard r).value t b ↔ Quotient.mk R.lower a = f b) := by
  have single (a a' : X R.ref) (b : X t) (ha : A.colour R.ref t a b = A.colour R.ref t x y)
      (ha' : A.colour R.ref t a' b = A.colour R.ref t x y) : R.lower.r a a' := by
    obtain ⟨r,h1,h2,h3⟩ := matched_tie R hom normal nonhard trans q R.ref t x y hx hy ht a b ha
    obtain ⟨r',h1',h2',h3'⟩ := matched_tie R hom normal nonhard trans q R.ref t x y hx hy ht a' b ha'
    have he : r = r' := Option.some.inj ((R.parent_of_domain hom trans normal nonhard r t b h2).symm.trans
      (R.parent_of_domain hom trans normal nonhard r' t b h2'))
    subst r'
    exact (native_reference_tied R hom trans normal nonhard r a a' h1 h1').mp (h3.trans h3'.symm)
  obtain ⟨f,hf⟩ := SafeParentChart.single_parent_map R.adjacent.lower (full_edge_transitive hom) rfl single
  refine ⟨f,?_⟩
  intro r a b ha hb
  obtain ⟨g,hg⟩ := sort_transitive (full_edge_transitive hom) t y b
  change g.forward t y = b at hg
  let a' := g.forward R.ref x
  have hc : A.colour R.ref t a' b = A.colour R.ref t x y := by
    rw [← hg]
    exact g.preserves R.ref t x y
  obtain ⟨r',h1,h2,h3⟩ := matched_tie R hom normal nonhard trans q R.ref t x y hx hy ht a' b hc
  have he : r' = r := Option.some.inj ((R.parent_of_domain hom trans normal nonhard r' t b h2).symm.trans
    (R.parent_of_domain hom trans normal nonhard r t b hb))
  subst r'
  rw [hf a' b hc]
  constructor
  · intro h
    apply Quotient.sound
    exact (native_reference_tied R hom trans normal nonhard r a a' ha h1).mp (h.trans h3.symm)
  · intro h
    exact ((native_reference_tied R hom trans normal nonhard r a a' ha h1).mpr (Quotient.exact h)).trans h3

/-- A realized mixed tie identifies a common original cut coordinate.
    Both maps are actual equivariant maps, and their equality reads every
    pair of the participating sorts within the component, at any parent. -/
theorem common_child (q : Y) (s t : S) (x : X s) (y : X t)
    (hx : (R.localChart hom trans normal nonhard q).Domain s x)
    (hy : (R.localChart hom trans normal nonhard q).Domain t y)
    (ht : (R.localChart hom trans normal nonhard q).value s x =
      (R.localChart hom trans normal nonhard q).value t y) :
    ∃ c : CutIndex A, ∃ f : SafeParentChart.ParentMap c.invariant s,
      ∃ g : SafeParentChart.ParentMap c.invariant t,
        Adjacent (A := A) (Hom.kernel f) (C.kernel s) ∧
        ∀ r (a : X s) (b : X t), (R.localChart hom trans normal nonhard r).Domain s a →
          (R.localChart hom trans normal nonhard r).Domain t b →
          ((R.localChart hom trans normal nonhard r).value s a =
            (R.localChart hom trans normal nonhard r).value t b ↔ f a = g b) := by
  let _ := R.chartOrder hom trans normal nonhard q
  obtain ⟨B,he,hB⟩ := exists_reref R hom normal nonhard trans q s x hx
  subst s
  let _ := B.chartOrder hom trans normal nonhard q
  have hxB := (hB.domain B.ref x).mp hx
  have hyB := (hB.domain t y).mp hy
  have htB := (Agreement.tie (R.localChart hom trans normal nonhard q)
    (B.localChart hom trans normal nonhard q) hB hx hy).mp ht
  obtain ⟨g,hg⟩ := reference_child_map B hom normal nonhard trans q t x y hxB hyB htB
  have hp : Proper B.lower := by
    by_contra hn
    apply B.adjacent.strict
    intro a b _
    by_contra h
    exact hn ⟨a,b,h⟩
  let c : CutIndex A := ⟨⟨B.ref,⟨B.lower,B.adjacent.lower⟩⟩,B.floor,hp⟩
  let f : SafeParentChart.ParentMap c.invariant B.ref := toCut B.lower B.adjacent.lower
  have hk : Hom.kernel f = B.lower := Setoid.ext (fun a b =>
    ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩)
  refine ⟨c,f,g,?_,?_⟩
  · rw [hk,B.kernel hom]
    exact B.adjacent
  · intro r a b ha hb
    let _ := R.chartOrder hom trans normal nonhard r
    let _ := B.chartOrder hom trans normal nonhard r
    obtain ⟨m,hm⟩ := trans r q
    have hR := R.motion hom trans normal nonhard r q m hm
    have hM := B.motion hom trans normal nonhard r q m hm
    have ha' := (hR.domain B.ref a).mpr ha
    have hb' := (hR.domain t b).mpr hb
    have haB := (hM.domain B.ref a).mp ((hB.domain B.ref _).mp ha')
    have hbB := (hM.domain t b).mp ((hB.domain t _).mp hb')
    have h₁ : ((R.localChart hom trans normal nonhard r).value B.ref a =
        (R.localChart hom trans normal nonhard r).value t b) ↔
        ((R.localChart hom trans normal nonhard q).value B.ref (m.forward B.ref a) =
          (R.localChart hom trans normal nonhard q).value t (m.forward t b)) := by
      simpa only [not_not] using (not_congr (hR.distinct B.ref t a b ha hb)).symm
    have h₂ : ((B.localChart hom trans normal nonhard q).value B.ref (m.forward B.ref a) =
        (B.localChart hom trans normal nonhard q).value t (m.forward t b)) ↔
        ((B.localChart hom trans normal nonhard r).value B.ref a =
          (B.localChart hom trans normal nonhard r).value t b) := by
      simpa only [not_not] using not_congr (hM.distinct B.ref t a b haB hbB)
    exact h₁.trans ((Agreement.tie (R.localChart hom trans normal nonhard q)
      (B.localChart hom trans normal nonhard q) hB ha' hb').trans
      (h₂.trans (hg r a b haB hbB)))

/-- The shared child coordinate of a canonical parent has an actual
    ancestor map to that parent, with both real maps commuting. -/
theorem canonical_child_parent (p : CutIndex A) {r₀ : p.Point}
    (B : SelectedRank (SafeParentChart.chart p.invariant) r₀)
    (q : p.Point) (s t : S) (x : X s) (y : X t)
    (hx : (B.localChart hom (parentTrans p hom) normal nonhard q).Domain s x)
    (hy : (B.localChart hom (parentTrans p hom) normal nonhard q).Domain t y)
    (ht : (B.localChart hom (parentTrans p hom) normal nonhard q).value s x =
      (B.localChart hom (parentTrans p hom) normal nonhard q).value t y) :
    ∃ c : CutIndex A, ∃ f : SafeParentChart.ParentMap c.invariant s,
      ∃ g : SafeParentChart.ParentMap c.invariant t, ∃ k : CutIndex.Map c p,
        Adjacent (A := A) (Hom.kernel f) ((SafeParentChart.chart p.invariant).kernel s) ∧
        ∀ r (a : X s) (b : X t), (B.localChart hom (parentTrans p hom) normal nonhard r).Domain s a →
          (B.localChart hom (parentTrans p hom) normal nonhard r).Domain t b →
          k (f a) = r ∧ k (g b) = r ∧
          ((B.localChart hom (parentTrans p hom) normal nonhard r).value s a =
            (B.localChart hom (parentTrans p hom) normal nonhard r).value t b ↔ f a = g b) := by
  obtain ⟨c,f,g,hadj,hread⟩ := common_child B hom normal nonhard (parentTrans p hom) q s t x y hx hy ht
  have hno := StandardNonhard.obstructionFree nonhard hom
  have hh := full_edge_transitive hom
  have hm (i : S) (z : X i) (hz : (B.localChart hom (parentTrans p hom) normal nonhard q).Domain i z) :
      Nonempty (SafeParentChart.ParentMap p.invariant i) := by
    by_contra hn
    have he := B.parent_of_domain hom (parentTrans p hom) normal nonhard q i z hz
    rw [SafeParentChart.chart_absent p.invariant hn z] at he
    cases he
  let F := (hm s x hx).some
  let G := (hm t y hy).some
  have hk (a b : X s) (he : f a = f b) : F a = F b := by
    have hr := hadj.refines a b he
    change (SafeParentChart.chart p.invariant).value s a =
      (SafeParentChart.chart p.invariant).value s b at hr
    rw [SafeParentChart.chart_value p.invariant hh hno p.floor F a,
      SafeParentChart.chart_value p.invariant hh hno p.floor F b] at hr
    exact Option.some.inj hr
  let k : CutIndex.Map c p := Hom.factor f F (f.surjective (c.transitive hh) x) hk
  have kf (a : X s) : k (f a) = F a := Hom.factor_apply f F (f.surjective (c.transitive hh) x) hk a
  have kg : k.comp g = G := SafeParentChart.real_map_unique p.invariant hh hno p.floor _ _
  refine ⟨c,f,g,k,hadj,?_⟩
  intro r a b ha hb
  have hF := B.parent_of_domain hom (parentTrans p hom) normal nonhard r s a ha
  have hG := B.parent_of_domain hom (parentTrans p hom) normal nonhard r t b hb
  rw [SafeParentChart.chart_value p.invariant hh hno p.floor F a] at hF
  rw [SafeParentChart.chart_value p.invariant hh hno p.floor G b] at hG
  have kgb : k (g b) = G b := congrArg (fun h : SafeParentChart.ParentMap p.invariant t => h b) kg
  exact ⟨(kf a).trans (Option.some.inj hF),kgb.trans (Option.some.inj hG),hread r a b ha hb⟩

end NspFormalization.HierarchicalCommonChild
