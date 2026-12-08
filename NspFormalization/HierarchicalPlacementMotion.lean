import NspFormalization.HierarchicalCoordinateStatus
import NspFormalization.SafeBandIntervals

namespace NspFormalization.HierarchicalPlacementMotion
open SafeBandCharts SafeBandGeometry HierarchicalCoordinateStatus
open TopSlice CutGeometry CoordinateForest OrbitAvoidance RankTransversal BinaryExtraction
open OrderPlacement OrderPlacement.LocalOrder SafeBandUniform Cslib.Complexity
open ActualCutForest TopCuts SafeComponentOrder RankOrdered CutMapFactorization
open SafeBandSelfComparison

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Coordinate
variable (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
include hh hno

/-- The actual maps of any one real sort to two original coordinates
    compare by factorization, even when the sort is not a forest index. -/
theorem common_maps (c d : CutIndex A) (s : S) (x : X s)
    (f : SafeParentChart.ParentMap c.invariant s)
    (g : SafeParentChart.ParentMap d.invariant s) :
    CutIndex.Ancestor c d ∨ CutIndex.Ancestor d c := by
  have ha : PointAlign (A.colour s s) := by
    intro a b
    obtain ⟨r,hr⟩ := sort_transitive hh s a b
    exact ⟨⟨r.forward _,r.backward _,r.backward_forward _,r.forward_backward _⟩,hr,r.preserves _ _⟩
  rcases CutChain.comparable hno (Hom.kernel f) (Hom.kernel g)
      (real_kernel_invariant _ f hh) (real_kernel_invariant _ g hh) ha with h | h
  · exact Or.inl ⟨Hom.factor f g (f.surjective (c.transitive hh) x) h⟩
  · exact Or.inr ⟨Hom.factor g f (g.surjective (d.transitive hh) x) h⟩

variable [∀ i j, Finite (A.Colour i j)]

/-- A motion within a current parent preserves every shared earlier
    coordinate, provided the latter is not strictly finer. -/
theorem earlier_owner (c d : CutIndex A) {s : S} {x y : X s}
    (f : SafeParentChart.ParentMap c.invariant s)
    (g : SafeParentChart.ParentMap d.invariant s)
    (horder : CutIndex.Ancestor c d ∨ ¬ CutIndex.Ancestor d c)
    (he : f x = f y) : g x = g y := by
  have h : CutIndex.Ancestor c d := horder.elim id (fun hn =>
    (common_maps hh hno c d s x f g).resolve_right hn)
  exact agrees_up hh hno c d h.some f f g g he

end Coordinate

section Native
variable [Finite S] [DecidableEq S] [∀ i j, Finite (A.Colour i j)] [∀ i, Countable (X i)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

/-- A point moving within a shared finer parent keeps its exact earlier
    component membership and, when internal, its child value. -/
theorem earlier_chart (p d : CutIndex A) {q₀ : p.Point}
    (R : SelectedRank (SafeParentChart.chart p.invariant) q₀)
    (q : p.Point) (s : S) (x y : X s)
    (f : SafeParentChart.ParentMap d.invariant s)
    (hn : ¬ CutIndex.Ancestor p d) (he : f x = f y) :
    let _ := R.chartOrder hom (parentTrans p hom) normal nonhard q;
    let L := R.localChart hom (parentTrans p hom) normal nonhard q;
    (L.Domain s x ↔ L.Domain s y) ∧
      (L.Domain s x → L.value s x = L.value s y) := by
  let hh := full_edge_transitive hom
  let hno := StandardNonhard.obstructionFree nonhard hom
  let _ := R.chartOrder hom (parentTrans p hom) normal nonhard q
  let L := R.localChart hom (parentTrans p hom) normal nonhard q
  dsimp only
  have move (u w : X s) (hu : L.Domain s u) (huw : f u = f w) :
      L.Domain s w ∧ L.value s u = L.value s w := by
    have hp := R.parent_of_domain hom (parentTrans p hom) normal nonhard q s u hu
    let g := (HierarchicalRankReadout.parent_map_exists p s u q hp).some
    have hg : g u = g w := earlier_owner hh hno d p f g (Or.inr hn) huw
    have hq : (SafeParentChart.chart p.invariant).value s w = some q := by
      rw [SafeParentChart.chart_value p.invariant hh hno p.floor g u] at hp
      rw [SafeParentChart.chart_value p.invariant hh hno p.floor g w,← hg]
      exact hp
    obtain ⟨a,ha⟩ := sort_transitive hh s u w
    change a.forward s u = w at ha
    have hm := (SafeParentChart.chart p.invariant).forward_value a
      (R.parent_of_domain hom (parentTrans p hom) normal nonhard q s u hu)
    rw [ha,hq] at hm
    have hfix := (Option.some.inj hm).symm
    have hw : L.Domain s w := by
      rw [← ha]
      exact ((R.motion hom (parentTrans p hom) normal nonhard q q a hfix).domain s u).mpr hu
    refine ⟨hw,?_⟩
    by_contra hne
    exact hn ((canonical_status hom normal nonhard p R q s s u w hu hw hne d f f).mp huw)
  exact ⟨⟨fun h => (move x y h he).1,fun h => (move y x h he.symm).1⟩,
    fun h => (move x y h he).2⟩

/-- The singleton root has the same exact preservation for every
    proper current parent; it needs no comparison of kinds. -/
theorem earlier_root (d : CutIndex A) {q₀ : ULift.{v} Unit}
    (R : SelectedRank (rootChart A) q₀) (q : ULift.{v} Unit)
    (s : S) (x y : X s) (f : SafeParentChart.ParentMap d.invariant s)
    (he : f x = f y) :
    let _ := R.chartOrder hom (root_trans A) normal nonhard q;
    let L := R.localChart hom (root_trans A) normal nonhard q;
    (L.Domain s x ↔ L.Domain s y) ∧
      (L.Domain s x → L.value s x = L.value s y) := by
  let _ := R.chartOrder hom (root_trans A) normal nonhard q
  let L := R.localChart hom (root_trans A) normal nonhard q
  dsimp only
  obtain ⟨a,ha⟩ := sort_transitive (full_edge_transitive hom) s x y
  change a.forward s x = y at ha
  have hm := (R.motion hom (root_trans A) normal nonhard q q a (Subsingleton.elim _ _)).domain s x
  rw [ha] at hm
  refine ⟨hm.symm,fun hx => ?_⟩
  by_contra hn
  exact root_status hom normal nonhard R q s s x y hx (hm.mpr hx) hn d f f he

end Native

section Motion
variable {J W : S → Type v} {e : Assignment J X} {Q : Type v} [LinearOrder Q]

/-- A relative local move fixes the real exterior and keeps the original
    internal display inside its selected component. -/
structure LocalMove (L : LocalOrder A e Q) (w : Assignment W X)
    (a : Relabelling A) : Prop where
  exterior : ∀ s i, ¬ L.Domain s (w s i) → a.forward s (w s i) = w s i
  interior : ∀ s i, L.Domain s (w s i) → L.Domain s (a.forward s (w s i))

/-- Exact earlier membership and value, not just preservation of the
    ordering relation among the displayed points. -/
def KeepsReadout (L : LocalOrder A e Q) (w : Assignment W X) (a : Relabelling A) : Prop :=
  ∀ s i, (L.Domain s (w s i) ↔ L.Domain s (a.forward s (w s i))) ∧
    (L.Domain s (w s i) → L.value s (w s i) = L.value s (a.forward s (w s i)))

/-- Disjoint components at the same level are protected even when the
    current component is at the singleton root. -/
theorem disjoint_move {J' : S → Type v} {e' : Assignment J' X} {Q' : Type v} [LinearOrder Q']
    (L : LocalOrder A e Q) (L' : LocalOrder A e' Q')
    (w : Assignment W X) (a : Relabelling A) (ha : LocalMove L w a)
    (hsep : ∀ s x, L.Domain s x → ¬ L'.Domain s x) : KeepsReadout L' w a := by
  intro s i
  by_cases hx : L.Domain s (w s i)
  · exact ⟨⟨fun h => (hsep s _ hx h).elim,fun h => (hsep s _ (ha.interior s i hx) h).elim⟩,
      fun h => (hsep s _ hx h).elim⟩
  · rw [ha.exterior s i hx]
    exact ⟨Iff.rfl,fun _ => rfl⟩

end Motion

section NativeMotion
variable [Finite S] [DecidableEq S] [∀ i j, Finite (A.Colour i j)] [∀ i, Countable (X i)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (d : CutIndex A) {r₀ : d.Point}
variable (B : SelectedRank (SafeParentChart.chart d.invariant) r₀)
variable (r : d.Point) {W : S → Type v} (w : Assignment W X) (a : Relabelling A)
variable (ha : LocalMove (B.localChart hom (parentTrans d hom) normal nonhard r) w a)
include ha

/-- An internal display point keeps its actual current parent coordinate. -/
theorem moved_parent (s : S) (i : W s)
    (hx : (B.localChart hom (parentTrans d hom) normal nonhard r).Domain s (w s i)) :
    ∃ f : SafeParentChart.ParentMap d.invariant s, f (w s i) = f (a.forward s (w s i)) := by
  have h₁ := B.parent_of_domain hom (parentTrans d hom) normal nonhard r s _ hx
  have h₂ := B.parent_of_domain hom (parentTrans d hom) normal nonhard r s _ (ha.interior s i hx)
  let f := (HierarchicalRankReadout.parent_map_exists d s (w s i) r h₁).some
  rw [SafeParentChart.chart_value d.invariant (full_edge_transitive hom)
    (StandardNonhard.obstructionFree nonhard hom) d.floor f _] at h₁ h₂
  exact ⟨f,Option.some.inj (h₁.trans h₂.symm)⟩

/-- Every old owner value read from the display is fixed under a proper
    local move, if its type has already been processed in ancestor order. -/
theorem move_keeps_owner (p : CutIndex A)
    (horder : CutIndex.Ancestor d p ∨ ¬ CutIndex.Ancestor p d)
    (s : S) (i : W s) (g : SafeParentChart.ParentMap p.invariant s) :
    g (a.forward s (w s i)) = g (w s i) := by
  by_cases hx : (B.localChart hom (parentTrans d hom) normal nonhard r).Domain s (w s i)
  · obtain ⟨f,hf⟩ := moved_parent hom normal nonhard d B r w a ha s i hx
    exact (earlier_owner (full_edge_transitive hom) (StandardNonhard.obstructionFree nonhard hom)
      d p f g horder hf).symm
  · rw [ha.exterior s i hx]

/-- All earlier proper charts with different, non-finer parent kind
    keep their exact memberships and child values. -/
theorem move_keeps_chart (p : CutIndex A) {q₀ : p.Point}
    (R : SelectedRank (SafeParentChart.chart p.invariant) q₀) (q : p.Point)
    (hn : ¬ CutIndex.Ancestor p d) :
    KeepsReadout (R.localChart hom (parentTrans p hom) normal nonhard q) w a := by
  intro s i
  by_cases hx : (B.localChart hom (parentTrans d hom) normal nonhard r).Domain s (w s i)
  · obtain ⟨f,hf⟩ := moved_parent hom normal nonhard d B r w a ha s i hx
    exact earlier_chart hom normal nonhard p d R q s (w s i) _ f hn hf
  · rw [ha.exterior s i hx]
    exact ⟨Iff.rfl,fun _ => rfl⟩

/-- All earlier root charts keep their exact memberships and values. -/
theorem move_keeps_root {q₀ : ULift.{v} Unit}
    (R : SelectedRank (rootChart A) q₀) (q : ULift.{v} Unit) :
    KeepsReadout (R.localChart hom (root_trans A) normal nonhard q) w a := by
  intro s i
  by_cases hx : (B.localChart hom (parentTrans d hom) normal nonhard r).Domain s (w s i)
  · obtain ⟨f,hf⟩ := moved_parent hom normal nonhard d B r w a ha s i hx
    exact earlier_root hom normal nonhard d R q s (w s i) _ f hf
  · rw [ha.exterior s i hx]
    exact ⟨Iff.rfl,fun _ => rfl⟩

end NativeMotion

section FamilyPlacement
open SafeComponentIndependence SafeNativeRowCompiler
variable {J V W : S → Type v} {e : Assignment J X} {Q : Type v} [LinearOrder Q]
variable (L : LocalOrder A e Q) (base : Assignment V X) (w : Assignment W X)

abbrev InChart := {i : Sigma W // L.Domain i.1 (w i.1 i.2)}
abbrev Frame (V' : S → Type v) (s : S) := V' s ⊕ {i : W s // ¬ L.Domain s (w s i)}
def frame : Assignment (Frame L w V) X := fun s => Sum.elim (base s) (fun i => w s i.val)

/-- The enlarged real frame is exactly the common base and exterior
    display. No earlier chart is assumed disjoint from the moving one. -/
theorem finite_frame [Finite S] (hV : FiniteFamily V) (hW : FiniteFamily W) :
    FiniteFamily (Frame L w V) := by
  let : Finite (Sigma V) := hV.to_finite
  let : Finite (Sigma W) := hW.to_finite
  let : ∀ s, Finite (V s) := fun s => Finite.of_injective
    (fun i : V s => (⟨s,i⟩ : Sigma V)) (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  let : ∀ s, Finite (W s) := fun s => Finite.of_injective
    (fun i : W s => (⟨s,i⟩ : Sigma W)) (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  let : ∀ s, Finite (Frame L w V s) := fun _ => inferInstanceAs (Finite (_ ⊕ _))
  exact FiniteFamily.of_finite

/-- The supplied block data describe the actual child values, and the
    prescribed bands respect all comparisons with the actual base. -/
structure BandDisplay (n : Nat) (ab : InChart L base → Fin n) where
  Block : Type v
  finite : Finite Block
  group : InChart L w → Block
  pos : Block → Q
  band : Block → Fin n
  reads : ∀ i, L.value i.val.1 (w i.val.1 i.val.2) = pos (group i)
  injective : Function.Injective pos
  ordered : ∀ b c, band b < band c → pos b < pos c
  left : ∀ b f, ab f < band b → L.value f.val.1 (base f.val.1 f.val.2) < pos b
  right : ∀ b f, band b < ab f → pos b < L.value f.val.1 (base f.val.1 f.val.2)

variable [Finite S] [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q] [Nonempty Q]
variable (ref : S) (P : Geometry L ref) (D : DomainReader L)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable {K : Type v} [Finite K] {W' : K → S → Type v}

include P D hom normal in
/-- Simultaneous placement of an arbitrary finite family of actual
    diagrams at one component, with common intervals and base, using
    one real automorphism per diagram. -/
theorem place_family (hV : FiniteFamily V) (hW : ∀ k, FiniteFamily (W' k))
    (w' : ∀ k, Assignment (W' k) X) {n : Nat} (ab : InChart L base → Fin n)
    (hb : ∀ f g, ab f < ab g → L.value f.val.1 (base f.val.1 f.val.2) <
      L.value g.val.1 (base g.val.1 g.val.2))
    (T : ∀ k, BandDisplay L base (w' k) n ab) :
    ∃ lo hi : Fin n → Q, (∀ b, lo b < hi b) ∧ (∀ b c, b < c → hi b ≤ lo c) ∧
      (∀ f, lo (ab f) < L.value f.val.1 (base f.val.1 f.val.2) ∧
        L.value f.val.1 (base f.val.1 f.val.2) < hi (ab f)) ∧
      ∃ a : K → Relabelling A,
        (∀ k s i, (a k).forward s (base s i) = base s i) ∧
        (∀ k, LocalMove L (w' k) (a k)) ∧
        ∀ k (i : InChart L (w' k)),
          lo ((T k).band ((T k).group i)) < L.value i.val.1 ((a k).forward i.val.1 (w' k i.val.1 i.val.2)) ∧
          L.value i.val.1 ((a k).forward i.val.1 (w' k i.val.1 i.val.2)) < hi ((T k).band ((T k).group i)) := by
  classical
  let : Finite (Sigma V) := hV.to_finite
  let : ∀ k, Finite (Sigma (W' k)) := fun k => (hW k).to_finite
  let : Fintype (InChart L base) := Fintype.ofFinite _
  let : ∀ k, Finite (InChart L (w' k)) := fun _ => inferInstance
  let : Fintype K := Fintype.ofFinite _
  let : ∀ k, Finite (T k).Block := fun k => (T k).finite
  let (k : K) : Fintype (T k).Block := Fintype.ofFinite _
  let x (f : InChart L base) := L.value f.val.1 (base f.val.1 f.val.2)
  let xs := (Finset.univ : Finset (InChart L base)).toList.map x ++
    (Finset.univ : Finset (Σ k : K, (T k).Block)).toList.map (fun b => (T b.1).pos b.2)
  obtain ⟨bot,top,hbt,hbounds⟩ := SafeBandIntervals.envelope_list xs
  have ha (f : InChart L base) : bot < x f ∧ x f < top :=
    hbounds _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨f,by simp,rfl⟩)))
  have hp (k : K) (b : (T k).Block) : bot < (T k).pos b ∧ (T k).pos b < top :=
    hbounds _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨⟨k,b⟩,by simp,rfl⟩)))
  obtain ⟨lo,hi,hb',hs,hanc⟩ := SafeBandIntervals.band_intervals ab x bot top hbt ha hb
  have coverage (k : K) (s : S) (i : Frame L (w' k) V s)
      (hd : L.Domain s (frame L base (w' k) s i)) : ∃ f, L.value s (frame L base (w' k) s i) = x f := by
    cases i with
    | inl i => exact ⟨⟨⟨s,i⟩,hd⟩,rfl⟩
    | inr i => exact (i.property hd).elim
  have represented (k : K) (f : InChart L base) :
      ∃ (s : S) (i : Frame L (w' k) V s), L.Domain s (frame L base (w' k) s i) ∧
        L.value s (frame L base (w' k) s i) = x f :=
    ⟨f.val.1,Sum.inl f.val.2,f.property,rfl⟩
  choose a hfix hm using fun k => SafeBandIntervals.place_blocks L ref P normal hom
    (frame L base (w' k)) (finite_frame L (w' k) hV (hW k)) D ab x
    (coverage k) (represented k) (fun i : InChart L (w' k) => i.val.1)
    (fun i => w' k i.val.1 i.val.2) (T k).group (T k).band (T k).pos bot top lo hi
    (fun i => i.property) (T k).reads hb' hs hanc (hp k) (T k).injective (T k).ordered (T k).left (T k).right
  refine ⟨lo,hi,fun b => (hb' b).2.1,hs,hanc,a,fun k s i => hfix k s (Sum.inl i),?_,fun k i => (hm k i).2⟩
  intro k
  exact ⟨fun s i h => hfix k s (Sum.inr ⟨i,h⟩),fun s i h => (hm k ⟨⟨s,i⟩,h⟩).1⟩

end FamilyPlacement

section NativeFamilyPlacement
open SafeComponentIndependence SafeNativeRowCompiler
variable {J V : S → Type v} {e : Assignment J X} {Q : Type v} [LinearOrder Q]
variable {K : Type v} {W : K → S → Type v}

/-- The actual common placement conclusion, for use with either kind
    of native parent chart. -/
def CommonPlacement (L : LocalOrder A e Q) (base : Assignment V X)
    (w : ∀ k, Assignment (W k) X) {n : Nat} (ab : InChart L base → Fin n)
    (T : ∀ k, BandDisplay L base (w k) n ab) : Prop :=
    ∃ lo hi : Fin n → Q, (∀ b, lo b < hi b) ∧ (∀ b c, b < c → hi b ≤ lo c) ∧
      (∀ f, lo (ab f) < L.value f.val.1 (base f.val.1 f.val.2) ∧
        L.value f.val.1 (base f.val.1 f.val.2) < hi (ab f)) ∧
      ∃ a : K → Relabelling A,
        (∀ k s i, (a k).forward s (base s i) = base s i) ∧
        (∀ k, LocalMove L (w k) (a k)) ∧
        ∀ k (i : InChart L (w k)),
          lo ((T k).band ((T k).group i)) < L.value i.val.1 ((a k).forward i.val.1 (w k i.val.1 i.val.2)) ∧
          L.value i.val.1 ((a k).forward i.val.1 (w k i.val.1 i.val.2)) < hi ((T k).band ((T k).group i))

variable [Finite S] [DecidableEq S] [∀ i j, Finite (A.Colour i j)] [∀ i, Countable (X i)]
variable [Finite K]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (base : Assignment V X) (w : ∀ k, Assignment (W k) X)
variable (hV : FiniteFamily V) (hW : ∀ k, FiniteFamily (W k))
include hV hW

/-- Native finite-family placement at a proper canonical parent. -/
theorem canonical_place_family (p : CutIndex A) {q₀ : p.Point}
    (R : SelectedRank (SafeParentChart.chart p.invariant) q₀) (q : p.Point) (n : Nat) :
    let _ := R.chartOrder hom (parentTrans p hom) normal nonhard q;
    let L := R.localChart hom (parentTrans p hom) normal nonhard q;
    ∀ ab : InChart L base → Fin n,
      (∀ f g, ab f < ab g → L.value f.val.1 (base f.val.1 f.val.2) < L.value g.val.1 (base g.val.1 g.val.2)) →
      ∀ T : ∀ k, BandDisplay L base (w k) n ab, CommonPlacement L base w ab T := by
  let _ := R.chartOrder hom (parentTrans p hom) normal nonhard q
  let _ := completion_dense R hom (parentTrans p hom) normal nonhard q
  let _ := completion_noMin R hom (parentTrans p hom) normal nonhard q
  let _ := completion_noMax R hom (parentTrans p hom) normal nonhard q
  let _ := completion_nonempty R hom (parentTrans p hom) normal nonhard q
  dsimp only
  intro ab hb T
  exact place_family _ base R.ref (canonicalGeometry p R hom normal nonhard q)
    (R.reader hom (parentTrans p hom) normal nonhard q) hom normal hV hW w ab hb T

/-- Native finite-family placement at the singleton root. -/
theorem root_place_family {q₀ : ULift.{v} Unit}
    (R : SelectedRank (rootChart A) q₀) (q : ULift.{v} Unit) (n : Nat) :
    let _ := R.chartOrder hom (root_trans A) normal nonhard q;
    let L := R.localChart hom (root_trans A) normal nonhard q;
    ∀ ab : InChart L base → Fin n,
      (∀ f g, ab f < ab g → L.value f.val.1 (base f.val.1 f.val.2) < L.value g.val.1 (base g.val.1 g.val.2)) →
      ∀ T : ∀ k, BandDisplay L base (w k) n ab, CommonPlacement L base w ab T := by
  let _ := R.chartOrder hom (root_trans A) normal nonhard q
  let _ := completion_dense R hom (root_trans A) normal nonhard q
  let _ := completion_noMin R hom (root_trans A) normal nonhard q
  let _ := completion_noMax R hom (root_trans A) normal nonhard q
  let _ := completion_nonempty R hom (root_trans A) normal nonhard q
  dsimp only
  intro ab hb T
  exact place_family _ base R.ref (rootGeometry R hom normal nonhard q)
    (R.reader hom (root_trans A) normal nonhard q) hom normal hV hW w ab hb T

end NativeFamilyPlacement

end NspFormalization.HierarchicalPlacementMotion
