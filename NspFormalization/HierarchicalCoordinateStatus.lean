import NspFormalization.HierarchicalCommonChild
import NspFormalization.HierarchicalRankReadout

namespace NspFormalization.HierarchicalCoordinateStatus
open SafeBandCharts SafeBandSelfComparison SafeBandSelfRefinement SafeBandGeometry
open TopSlice CutGeometry CoordinateForest OrbitAvoidance RankTransversal BinaryExtraction
open OrderPlacement OrderPlacement.LocalOrder SafeBandUniform Cslib.Complexity
open ActualCutForest TopCuts SafeComponentOrder RankOrdered CutMapFactorization

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Factor
variable (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
include hh hno

/-- A common coordinate lies above the parent or at or below its adjacent child.
    The comparison uses actual kernels on one real sort. -/
theorem factor_alternatives (s : S) (x : X s) (c p d : CutIndex A)
    (f : SafeParentChart.ParentMap c.invariant s)
    (F : SafeParentChart.ParentMap p.invariant s)
    (h : SafeParentChart.ParentMap d.invariant s)
    (adj : Adjacent (A := A) (Hom.kernel f) (Hom.kernel F)) :
    CutIndex.Ancestor p d ∨ CutIndex.Ancestor d c := by
  have hd := real_kernel_invariant _ h hh
  have ha : PointAlign (A.colour s s) := by
    intro a b
    obtain ⟨r,hr⟩ := sort_transitive hh s a b
    exact ⟨⟨r.forward _,r.backward _,r.backward_forward _,r.forward_backward _⟩,hr,r.preserves _ _⟩
  by_cases hcoarse : Refines (Hom.kernel F) (Hom.kernel h)
  · exact Or.inl ⟨Hom.factor F h (F.surjective (p.transitive hh) x) hcoarse⟩
  · have href : Refines (Hom.kernel h) (Hom.kernel F) :=
      (CutChain.comparable hno _ _ adj.upper hd ha).resolve_left hcoarse
    exact Or.inr ⟨Hom.factor h f (h.surjective (d.transitive hh) x)
      (adj.maximal _ hd href hcoarse)⟩

variable [∀ i j, Finite (A.Colour i j)]

/-- Equality on a shared coordinate is preserved by passing to any ancestor. -/
theorem agrees_up (c d : CutIndex A) (k : CutIndex.Map c d) {s t : S}
    (f : SafeParentChart.ParentMap c.invariant s) (g : SafeParentChart.ParentMap c.invariant t)
    (F : SafeParentChart.ParentMap d.invariant s) (G : SafeParentChart.ParentMap d.invariant t)
    {x : X s} {y : X t} (he : f x = g y) : F x = G y := by
  have hf : k.comp f = F := SafeParentChart.real_map_unique d.invariant hh hno d.floor _ _
  have hg : k.comp g = G := SafeParentChart.real_map_unique d.invariant hh hno d.floor _ _
  exact (congrArg (fun m : SafeParentChart.ParentMap d.invariant s => m x) hf).symm.trans
    ((congrArg k he).trans (congrArg (fun m : SafeParentChart.ParentMap d.invariant t => m y) hg))

end Factor

section Native
variable {Y : Type v} {C : Chart A Y} {q₀ : Y} (R : SelectedRank C q₀)
variable [Finite S] [DecidableEq S] [∀ i j, Finite (A.Colour i j)] [∀ i, Countable (X i)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (trans : Hom.Transitive C.action)

/-- A genuine global child map whose values stay in the actual parent fibre
    must read the chosen local completion by principal cuts.  No tie of the
    two sorts is assumed. -/
theorem reference_map_tie {t : S} (f : SafeParentChart.ParentMap R.adjacent.lower t)
    (parent : ∀ (a : X R.ref) (b : X t), Quotient.mk R.lower a = f b →
      C.value R.ref a = C.value t b)
    (q : Y) (a : X R.ref) (b : X t)
    (ha : (R.localChart hom trans normal nonhard q).Domain R.ref a)
    (he : Quotient.mk R.lower a = f b) :
    (R.localChart hom trans normal nonhard q).Domain t b ∧
      (R.localChart hom trans normal nonhard q).value R.ref a =
        (R.localChart hom trans normal nonhard q).value t b := by
  classical
  let U := R.sliceData hom trans normal nonhard q
  let K := R.sliceTop hom trans q
  let p := R.sliceBase hom trans q
  let _ := U.ownerOrder
  let _ := U.dense
  let _ := U.noMin
  let act := nativeAct C q K p U
  let base := nativeBase C q K p U
  let L := nativeOrder C q K p U hom
  change L.Domain R.ref a at ha
  obtain ⟨hpa,_⟩ := (local_domain C q act base hom p R.ref a).mp ha
  have hpb : C.value t b = some q := (parent a b he).symm.trans hpa
  let a' : C.Point q R.ref := ⟨a,hpa⟩
  let b' : C.Point q t := ⟨b,hpb⟩
  have exists_rep (z : C.Point q t) : ∃ w : C.Point q R.ref, Quotient.mk R.lower w.val = f z.val := by
    obtain ⟨w,hw⟩ := Quotient.mk_surjective (f z.val)
    exact ⟨⟨w,(parent w z.val hw).trans z.property⟩,hw⟩
  let rep (z : C.Point q t) : C.Point q R.ref := Classical.choose (exists_rep z)
  have hrep (z : C.Point q t) : Quotient.mk R.lower (rep z).val = f z.val := Classical.choose_spec (exists_rep z)
  let read (z : C.Point q t) := OpenCut.principal (topValue K p (rep z))
  have equiv (g : Relabelling (C.palette q)) (z : C.Point q t) :
      read (g.forward t z) = CutRigidity.cutAction act g (read z) := by
    obtain ⟨m,_,hm⟩ := (full_edge_transitive hom) R.ref t
      ((rep z).val,z.val) ((g.forward R.ref (rep z)).val,(g.forward t z).val)
      (g.preserves R.ref t (rep z) z).symm
    have h₁ : m.forward R.ref (rep z).val = (g.forward R.ref (rep z)).val := congrArg Prod.fst hm
    have h₂ : m.forward t z.val = (g.forward t z).val := congrArg Prod.snd hm
    have hmatch : Quotient.mk R.lower (g.forward R.ref (rep z)).val = f (g.forward t z).val := by
      rw [← h₁,← h₂]
      calc
        Quotient.mk R.lower (m.forward R.ref (rep z).val) =
            (RootedMaps.cutAction R.lower R.adjacent.lower).act m (Quotient.mk R.lower (rep z).val) := rfl
        _ = (RootedMaps.cutAction R.lower R.adjacent.lower).act m (f z.val) := congrArg _ (hrep z)
        _ = f (m.forward t z.val) := (f.equivariant m z.val).symm
    have hcut : R.lower.r (rep (g.forward t z)).val (g.forward R.ref (rep z)).val :=
      Quotient.exact ((hrep (g.forward t z)).trans hmatch.symm)
    have ht : topValue K p (rep (g.forward t z)) = topValue K p (g.forward R.ref (rep z)) :=
      (topValue_eq K p _ _).mpr hcut
    exact (congrArg OpenCut.principal ht).trans
      (SafeReferenceCompletion.principal_reading K p U g (rep z))
  let : ∀ i, Countable (C.Point q i) := fun _ => Function.Injective.countable Subtype.val_injective
  have hnC : ∀ I : S → Type v, TriangleNormal (C.palette q) I := fun I => C.triangleNormal trans normal (full_edge_transitive hom) q I
  have hhC := C.homogeneous hom q
  have hnoC := StandardTopSlice.nonhard C q p (full_edge_transitive hom) nonhard
  have hr : HasReading C q act t := ⟨read,equiv⟩
  have hb : L.Domain t b := (local_domain C q act base hom p t b).mpr ⟨hpb,hr⟩
  have hread := SafeTopAnchor.reading_unique U (fun _ _ => trivial) hnC hhC hnoC b'
    (sliceValue C q act base t) read (sliceValue_equivariant C q act base hr) equiv
  have hc : R.lower.r a (rep b').val := Quotient.exact (he.trans (hrep b').symm)
  have ht : topValue K p a' = topValue K p (rep b') := (topValue_eq K p _ _).mpr hc
  refine ⟨hb,?_⟩
  change L.value R.ref a'.val = L.value t b'.val
  rw [native_reference_value C q K p U hom normal nonhard trans a']
  change OpenCut.principal (topValue K p a') = value C q act base t b'.val
  rw [value_of_slice C q act base b',congrFun hread b']
  exact congrArg OpenCut.principal ht

end Native

section Canonical
variable [Finite S] [DecidableEq S] [∀ i j, Finite (A.Colour i j)] [∀ i, Countable (X i)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

/-- For a strict pair in a canonical parent chart, a common original cut
    coordinate agrees exactly when it is an ancestor of the parent.
    No separate common-image or realized mixed-tie premise is needed. -/
theorem reference_status (p : CutIndex A) {q₀ : p.Point}
    (B : SelectedRank (SafeParentChart.chart p.invariant) q₀)
    (q : p.Point) (t : S) (x : X B.ref) (y : X t)
    (hx : (B.localChart hom (parentTrans p hom) normal nonhard q).Domain B.ref x)
    (hy : (B.localChart hom (parentTrans p hom) normal nonhard q).Domain t y)
    (hne : (B.localChart hom (parentTrans p hom) normal nonhard q).value B.ref x ≠
      (B.localChart hom (parentTrans p hom) normal nonhard q).value t y)
    (d : CutIndex A) (f : SafeParentChart.ParentMap d.invariant B.ref)
    (g : SafeParentChart.ParentMap d.invariant t) :
    f x = g y ↔ CutIndex.Ancestor p d := by
  let hh := full_edge_transitive hom
  let hno := StandardNonhard.obstructionFree nonhard hom
  let F := (HierarchicalRankReadout.parent_map_exists p B.ref x q
    (B.parent_of_domain hom (parentTrans p hom) normal nonhard q B.ref x hx)).some
  let G := (HierarchicalRankReadout.parent_map_exists p t y q
    (B.parent_of_domain hom (parentTrans p hom) normal nonhard q t y hy)).some
  have hF : F x = q := by
    have h := B.parent_of_domain hom (parentTrans p hom) normal nonhard q B.ref x hx
    rw [SafeParentChart.chart_value p.invariant hh hno p.floor F x] at h
    exact Option.some.inj h
  have hG : G y = q := by
    have h := B.parent_of_domain hom (parentTrans p hom) normal nonhard q t y hy
    rw [SafeParentChart.chart_value p.invariant hh hno p.floor G y] at h
    exact Option.some.inj h
  have hp : Proper B.lower := by
    by_contra hn
    apply B.adjacent.strict
    intro a b _
    by_contra h
    exact hn ⟨a,b,h⟩
  let c : CutIndex A := ⟨⟨B.ref,⟨B.lower,B.adjacent.lower⟩⟩,B.floor,hp⟩
  let e : SafeParentChart.ParentMap c.invariant B.ref := toCut B.lower B.adjacent.lower
  have hk : Hom.kernel e = B.lower := Setoid.ext (fun a b =>
    ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩)
  have hK : Hom.kernel F = B.upper := by
    rw [← B.kernel hom]
    apply Setoid.ext
    intro a b
    change F a = F b ↔ (SafeParentChart.chart p.invariant).value B.ref a =
      (SafeParentChart.chart p.invariant).value B.ref b
    rw [SafeParentChart.chart_value p.invariant hh hno p.floor F a,
      SafeParentChart.chart_value p.invariant hh hno p.floor F b,Option.some.injEq]
  have adj : Adjacent (A := A) (Hom.kernel e) (Hom.kernel F) := by
    rw [hk,hK]
    exact B.adjacent
  constructor
  · intro he
    rcases factor_alternatives hh hno B.ref x c p d e F f adj with h | h
    · exact h
    · exfalso
      let m : CutIndex.Map d c := h.some
      let k : CutIndex.Map c p := Hom.factor e F (e.surjective (c.transitive hh) x) adj.refines
      have ke (a : X B.ref) : k (e a) = F a := Hom.factor_apply e F (e.surjective (c.transitive hh) x) adj.refines a
      have mf : m.comp f = e := SafeParentChart.real_map_unique c.invariant hh hno c.floor _ _
      let j : SafeParentChart.ParentMap c.invariant t := m.comp g
      have kj : k.comp j = G := SafeParentChart.real_map_unique p.invariant hh hno p.floor _ _
      have parent (a : X B.ref) (b : X t) (h : Quotient.mk B.lower a = j b) :
          (SafeParentChart.chart p.invariant).value B.ref a = (SafeParentChart.chart p.invariant).value t b := by
        rw [SafeParentChart.chart_value p.invariant hh hno p.floor F a,
          SafeParentChart.chart_value p.invariant hh hno p.floor G b]
        exact congrArg some ((ke a).symm.trans ((congrArg k h).trans
          (congrArg (fun z : SafeParentChart.ParentMap p.invariant t => z b) kj)))
      have he' : Quotient.mk B.lower x = j y :=
        (congrArg (fun z : SafeParentChart.ParentMap c.invariant B.ref => z x) mf).symm.trans (congrArg m he)
      exact hne (reference_map_tie B hom normal nonhard (parentTrans p hom) j parent q x y hx he').2
  · rintro ⟨m⟩
    exact agrees_up hh hno p d m F G f g (hF.trans hG.symm)

/-- Strict pairs of arbitrary participating sorts have the same exact
    coordinate equality readout; rereferencing does not change it. -/
theorem canonical_status (p : CutIndex A) {q₀ : p.Point}
    (B : SelectedRank (SafeParentChart.chart p.invariant) q₀)
    (q : p.Point) (s t : S) (x : X s) (y : X t)
    (hx : (B.localChart hom (parentTrans p hom) normal nonhard q).Domain s x)
    (hy : (B.localChart hom (parentTrans p hom) normal nonhard q).Domain t y)
    (hne : (B.localChart hom (parentTrans p hom) normal nonhard q).value s x ≠
      (B.localChart hom (parentTrans p hom) normal nonhard q).value t y)
    (d : CutIndex A) (f : SafeParentChart.ParentMap d.invariant s)
    (g : SafeParentChart.ParentMap d.invariant t) :
    f x = g y ↔ CutIndex.Ancestor p d := by
  let _ := B.chartOrder hom (parentTrans p hom) normal nonhard q
  obtain ⟨R,hr,hB⟩ := exists_reref B hom normal nonhard (parentTrans p hom) q s x hx
  subst s
  let _ := R.chartOrder hom (parentTrans p hom) normal nonhard q
  have hx' := (hB.domain R.ref x).mp hx
  have hy' := (hB.domain t y).mp hy
  have hn' := fun h => hne ((Agreement.tie (B.localChart hom (parentTrans p hom) normal nonhard q)
    (R.localChart hom (parentTrans p hom) normal nonhard q) hB hx hy).mpr h)
  exact reference_status hom normal nonhard p R q t x y hx' hy' hn' d f g

/-- The equality status on every shared original coordinate is independent
    of the chosen strict pair at the same selected parent kind. -/
theorem canonical_status_invariant (p : CutIndex A) {q₀ : p.Point}
    (B : SelectedRank (SafeParentChart.chart p.invariant) q₀)
    (q r : p.Point) (s t : S) (x a : X s) (y b : X t)
    (hx : (B.localChart hom (parentTrans p hom) normal nonhard q).Domain s x)
    (hy : (B.localChart hom (parentTrans p hom) normal nonhard q).Domain t y)
    (hne : (B.localChart hom (parentTrans p hom) normal nonhard q).value s x ≠
      (B.localChart hom (parentTrans p hom) normal nonhard q).value t y)
    (ha : (B.localChart hom (parentTrans p hom) normal nonhard r).Domain s a)
    (hb : (B.localChart hom (parentTrans p hom) normal nonhard r).Domain t b)
    (hn' : (B.localChart hom (parentTrans p hom) normal nonhard r).value s a ≠
      (B.localChart hom (parentTrans p hom) normal nonhard r).value t b)
    (d : CutIndex A) (f : SafeParentChart.ParentMap d.invariant s)
    (g : SafeParentChart.ParentMap d.invariant t) :
    f x = g y ↔ f a = g b :=
  (canonical_status hom normal nonhard p B q s t x y hx hy hne d f g).trans
    (canonical_status hom normal nonhard p B r s t a b ha hb hn' d f g).symm

end Canonical

section Root
variable [Finite S] [DecidableEq S] [∀ i j, Finite (A.Colour i j)] [∀ i, Countable (X i)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

/-- At the singleton root, a strict pair agrees on no proper shared
    original coordinate. This also covers sorts without a realized mixed tie. -/
theorem root_reference_status {q₀ : ULift.{v} Unit}
    (B : SelectedRank (SafeBandGeometry.rootChart A) q₀)
    (q : ULift.{v} Unit) (t : S) (x : X B.ref) (y : X t)
    (hx : (B.localChart hom (root_trans A) normal nonhard q).Domain B.ref x)
    (hne : (B.localChart hom (root_trans A) normal nonhard q).value B.ref x ≠
      (B.localChart hom (root_trans A) normal nonhard q).value t y)
    (d : CutIndex A) (f : SafeParentChart.ParentMap d.invariant B.ref)
    (g : SafeParentChart.ParentMap d.invariant t) : f x ≠ g y := by
  intro he
  let hh := full_edge_transitive hom
  have hall (a b : X B.ref) : B.upper.r a b := by
    rw [← B.kernel hom]
    rfl
  have hp : ¬ Refines B.upper (Hom.kernel f) := by
    intro h
    obtain ⟨a,b,hab⟩ := d.proper
    obtain ⟨u,hu⟩ := f.surjective (d.transitive hh) x (Quotient.mk d.cut a)
    obtain ⟨w,hw⟩ := f.surjective (d.transitive hh) x (Quotient.mk d.cut b)
    exact hab (Quotient.exact (hu.symm.trans ((h u w (hall u w)).trans hw)))
  have href : Refines (Hom.kernel f) B.lower := B.adjacent.maximal _
    (real_kernel_invariant _ f hh) (fun a b _ => hall a b) hp
  let e := toCut B.lower B.adjacent.lower
  have hk (a b : X B.ref) (h : f a = f b) : e a = e b := Quotient.sound (href a b h)
  let m := Hom.factor f e (f.surjective (d.transitive hh) x) hk
  let j : SafeParentChart.ParentMap B.adjacent.lower t := m.comp g
  have he' : Quotient.mk B.lower x = j y :=
    (Hom.factor_apply f e (f.surjective (d.transitive hh) x) hk x).symm.trans (congrArg m he)
  exact hne (reference_map_tie B hom normal nonhard (root_trans A) j
    (fun _ _ _ => rfl) q x y hx he').2

/-- Root coordinate status for arbitrary participating endpoint sorts. -/
theorem root_status {q₀ : ULift.{v} Unit}
    (B : SelectedRank (SafeBandGeometry.rootChart A) q₀)
    (q : ULift.{v} Unit) (s t : S) (x : X s) (y : X t)
    (hx : (B.localChart hom (root_trans A) normal nonhard q).Domain s x)
    (hy : (B.localChart hom (root_trans A) normal nonhard q).Domain t y)
    (hne : (B.localChart hom (root_trans A) normal nonhard q).value s x ≠
      (B.localChart hom (root_trans A) normal nonhard q).value t y)
    (d : CutIndex A) (f : SafeParentChart.ParentMap d.invariant s)
    (g : SafeParentChart.ParentMap d.invariant t) : f x ≠ g y := by
  let _ := B.chartOrder hom (root_trans A) normal nonhard q
  obtain ⟨R,hr,hB⟩ := exists_reref B hom normal nonhard (root_trans A) q s x hx
  subst s
  let _ := R.chartOrder hom (root_trans A) normal nonhard q
  have hx' := (hB.domain R.ref x).mp hx
  have hn' := fun h => hne ((Agreement.tie (B.localChart hom (root_trans A) normal nonhard q)
    (R.localChart hom (root_trans A) normal nonhard q) hB hx hy).mpr h)
  exact root_reference_status hom normal nonhard R q t x y hx' hn' d f g

end Root

section Unique
variable [Finite S] [DecidableEq S] [∀ i j, Finite (A.Colour i j)] [∀ i, Countable (X i)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

/-- The selected parent kind of a strict mixed pair is unique, without
    any global hierarchy of charts or assumptions about shared child images. -/
theorem strict_parent_unique (p d : CutIndex A) {q₀ : p.Point} {r₀ : d.Point}
    (B : SelectedRank (SafeParentChart.chart p.invariant) q₀)
    (R : SelectedRank (SafeParentChart.chart d.invariant) r₀)
    (q : p.Point) (r : d.Point) (s t : S) (x : X s) (y : X t)
    (hx : (B.localChart hom (parentTrans p hom) normal nonhard q).Domain s x)
    (hy : (B.localChart hom (parentTrans p hom) normal nonhard q).Domain t y)
    (hne : (B.localChart hom (parentTrans p hom) normal nonhard q).value s x ≠
      (B.localChart hom (parentTrans p hom) normal nonhard q).value t y)
    (hx' : (R.localChart hom (parentTrans d hom) normal nonhard r).Domain s x)
    (hy' : (R.localChart hom (parentTrans d hom) normal nonhard r).Domain t y)
    (hn' : (R.localChart hom (parentTrans d hom) normal nonhard r).value s x ≠
      (R.localChart hom (parentTrans d hom) normal nonhard r).value t y) : p.kind = d.kind := by
  let hh := full_edge_transitive hom
  let hno := StandardNonhard.obstructionFree nonhard hom
  have eq_at (c : CutIndex A) (z : c.Point)
      (h₁ : (SafeParentChart.chart c.invariant).value s x = some z)
      (h₂ : (SafeParentChart.chart c.invariant).value t y = some z) :
      ∃ (f : SafeParentChart.ParentMap c.invariant s) (g : SafeParentChart.ParentMap c.invariant t), f x = g y := by
    let f := (HierarchicalRankReadout.parent_map_exists c s x z h₁).some
    let g := (HierarchicalRankReadout.parent_map_exists c t y z h₂).some
    rw [SafeParentChart.chart_value c.invariant hh hno c.floor f x] at h₁
    rw [SafeParentChart.chart_value c.invariant hh hno c.floor g y] at h₂
    exact ⟨f,g,Option.some.inj (h₁.trans h₂.symm)⟩
  obtain ⟨F,G,hFG⟩ := eq_at p q (B.parent_of_domain hom (parentTrans p hom) normal nonhard q s x hx)
    (B.parent_of_domain hom (parentTrans p hom) normal nonhard q t y hy)
  obtain ⟨f,g,hfg⟩ := eq_at d r (R.parent_of_domain hom (parentTrans d hom) normal nonhard r s x hx')
    (R.parent_of_domain hom (parentTrans d hom) normal nonhard r t y hy')
  exact (CutIndex.kind_eq_iff p d).mpr
    ⟨(canonical_status hom normal nonhard p B q s t x y hx hy hne d f g).mp hfg,
      (canonical_status hom normal nonhard d R r s t x y hx' hy' hn' p F G).mp hFG⟩

/-- The root and a proper parent cannot both erase the same mixed pair. -/
theorem root_proper_disjoint (p : CutIndex A) {q₀ : p.Point} {r₀ : ULift.{v} Unit}
    (B : SelectedRank (SafeParentChart.chart p.invariant) q₀)
    (R : SelectedRank (SafeBandGeometry.rootChart A) r₀)
    (q : p.Point) (r : ULift.{v} Unit) (s t : S) (x : X s) (y : X t)
    (hx : (B.localChart hom (parentTrans p hom) normal nonhard q).Domain s x)
    (hy : (B.localChart hom (parentTrans p hom) normal nonhard q).Domain t y)
    (hx' : (R.localChart hom (root_trans A) normal nonhard r).Domain s x)
    (hy' : (R.localChart hom (root_trans A) normal nonhard r).Domain t y) :
    (R.localChart hom (root_trans A) normal nonhard r).value s x =
      (R.localChart hom (root_trans A) normal nonhard r).value t y := by
  by_contra hn
  let hh := full_edge_transitive hom
  let hno := StandardNonhard.obstructionFree nonhard hom
  have h₁ := B.parent_of_domain hom (parentTrans p hom) normal nonhard q s x hx
  have h₂ := B.parent_of_domain hom (parentTrans p hom) normal nonhard q t y hy
  let f := (HierarchicalRankReadout.parent_map_exists p s x q h₁).some
  let g := (HierarchicalRankReadout.parent_map_exists p t y q h₂).some
  rw [SafeParentChart.chart_value p.invariant hh hno p.floor f x] at h₁
  rw [SafeParentChart.chart_value p.invariant hh hno p.floor g y] at h₂
  exact root_status hom normal nonhard R r s t x y hx' hy' hn p f g (Option.some.inj (h₁.trans h₂.symm))

end Unique

end NspFormalization.HierarchicalCoordinateStatus
