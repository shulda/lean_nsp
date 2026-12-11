import NspFormalization.StandardNativeRowDisplayAlign
import NspFormalization.SafeNativeOrientation

namespace NspFormalization.StandardNativeDisplayUniformOrientation

open StandardHierarchyPrefix StandardNativeRowReadout StandardNativeRowDisplayAlign
open StandardIndexEncoding StandardRowQueries
open StandardParentQueries (Values)
open HierarchicalProjectionReadout SafeBandCorrespondence SafeBandProjectedAP
open CoordinateForest BinaryExtraction SafeBandGeometry Cslib.Complexity
open OrderPlacement OrderPlacement.LocalOrder SafeComponentIndependence SafeComponentDisplay

attribute [local instance] Atlas.order

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A)) (k : Component H p)

/-- The selected reference sort depends on the rank, not on its actual parent. -/
def refSort : S := match p with
  | none => (H.rootRanks k).ref
  | some p => (H.properRanks p k).ref

theorem geomRef_eq (q : Parent H p) : (chartData H p k q).geomRef = refSort H p k := by
  cases p <;> rfl

noncomputable def geometry (q : Parent H p) :
    Geometry ((orderedAtlas H p).chart k q) (refSort H p k) :=
  geomRef_eq H p k q ▸ (chartData H p k q).geo

/-- The actual native reference with its native naming frame. -/
noncomputable def reference (q : Parent H p) :
    Reference A ((orderedAtlas H p).anchor k q) (refSort H p k) ((orderedAtlas H p).Value k q) :=
  ((orderedAtlas H p).chart k q).reference _ (geometry H p k q).dense

/-- An arbitrary finite reference presentation of this real chart. Extra
    named parameters need not be transported with the selected parent. -/
structure Framed where
  q : Parent H p
  Frame : S → Type v
  named : Assignment Frame X
  finite : FiniteFamily Frame
  ref : Reference A named (refSort H p k) ((orderedAtlas H p).Value k q)
  domain : ∀ x, ref.Domain x ↔ ((orderedAtlas H p).chart k q).Domain (refSort H p k) x
  read : ∀ x y, ref.Domain x → ref.Domain y →
    (ref.value x < ref.value y ↔ ((orderedAtlas H p).chart k q).value (refSort H p k) x <
      ((orderedAtlas H p).chart k q).value (refSort H p k) y)

namespace Framed
variable {H p k}

/-- Exact transport uses the original global automorphism group. -/
theorem transport (B D : Framed H p k) : Nonempty (Transport B.ref D.ref) := by
  obtain ⟨a,ha⟩ := level_transitive H p B.q D.q
  let M := (orderedAtlas H p).motion k B.q D.q a ha
  have hd (x : X (refSort H p k)) : B.ref.Domain x ↔ D.ref.Domain (a.forward _ x) :=
    (B.domain x).trans ((M.domain _ x).symm.trans (D.domain _).symm)
  refine ⟨⟨a,hd,?_⟩⟩
  intro x y hx hy
  exact (B.read x y hx hy).trans ((native_move_lt H p k B.q D.q a ha
    ((B.domain x).mp hx) ((B.domain y).mp hy)).symm.trans
    (D.read _ _ ((hd x).mp hx) ((hd y).mp hy)).symm)

theorem inhabited (B : Framed H p k) : Nonempty B.ref.Point := by
  let D := chartData H p k B.q
  let : Nonempty ((orderedAtlas H p).Value k B.q) := D.nonempty
  let : NoMaxOrder ((orderedAtlas H p).Value k B.q) := D.noMax
  obtain ⟨x⟩ := D.nonempty
  obtain ⟨y,hxy⟩ := exists_gt x
  obtain ⟨a,ha,_,_⟩ := B.ref.dense x y hxy
  exact ⟨⟨a,ha⟩⟩

end Framed

/-- Every actual finite frame extension belongs to the same transport family. -/
noncomputable def extended (q : Parent H p) {J : S → Type v} (z : Assignment J X)
    (hJ : FiniteFamily J) : Framed H p k where
  q := q
  Frame := FrameAnd ((orderedAtlas H p).Frame k q) J
  named := withFrame ((orderedAtlas H p).anchor k q) z
  finite := (chartData H p k q).frameFinite.sum hJ
  ref := extendReference (reference H p k q) z
  domain x := extend_domain_iff (reference H p k q) z x
  read _ _ _ _ := Iff.rfl

/-- One direction works for ALL actual parents and ALL finite frames of
    the selected native component. This applies the transport form of the
    all-frames theorem directly to the coherently oriented atlas. -/
theorem uniform_native_frames :
    (∀ B : Framed H p k, B.ref.PrependRule) ∨ ∀ B : Framed H p k, B.ref.reverse.PrependRule := by
  let K := Framed H p k
  let : ∀ B : K, DenselyOrdered ((orderedAtlas H p).Value k B.q) :=
    fun B => (chartData H p k B.q).dense
  let : ∀ B : K, NoMinOrder ((orderedAtlas H p).Value k B.q) :=
    fun B => (chartData H p k B.q).noMin
  let : ∀ B : K, NoMaxOrder ((orderedAtlas H p).Value k B.q) :=
    fun B => (chartData H p k B.q).noMax
  exact uniform_transport_family (fun B : K => B.ref) (fun B => B.finite) hom nonhard
    (fun B => B.inhabited) (fun B D => B.transport D)

/-- The direction is chosen once per component, not from the input or the
    current parent partition. -/
noncomputable def forward : Bool := by
  classical
  exact decide (∀ B : Framed H p k, B.ref.PrependRule)

theorem forward_rule (h : forward H p k = true) (B : Framed H p k) : B.ref.PrependRule := by
  classical
  exact (of_decide_eq_true h) B

theorem backward_rule (h : forward H p k = false) (B : Framed H p k) : B.ref.reverse.PrependRule := by
  classical
  rcases uniform_native_frames H p k with hf | hb
  · have he : forward H p k = true := by simp [forward,hf]
    rw [h] at he
    contradiction
  · exact hb B


/-- The finite table on original sorts fixes the direction on all copies of
    the same component. No witness is used in this definition. -/
noncomputable def sortDirection (s : S) : Bool := by
  classical
  exact if h : ∃ t, InComponent (levelAtlas H p) s t then
    forward H p (Classical.choose h) else true

/-- The component's direction is exactly the direction attached to any of
    its participating sorts. -/
theorem sortDirection_of_component {s : S} (hs : InComponent (levelAtlas H p) s k) :
    sortDirection H p s = forward H p k := by
  classical
  unfold sortDirection
  rw [dite_eq_left (show ∃ t, InComponent (levelAtlas H p) s t from ⟨k,hs⟩)]
  exact congrArg (forward H p) (component_unique (levelAtlas H p) (full_edge_transitive hom)
    (Classical.choose_spec (show ∃ t, InComponent (levelAtlas H p) s t from ⟨k,hs⟩)) hs)

theorem ordered_domain_native (q : Parent H p) (s : S) (x : X s) :
    ((orderedAtlas H p).chart k q).Domain s x ↔ ((levelAtlas H p).chart k q).Domain s x := by
  cases p with
  | none => exact coherent_domain H.rootAtlas H.rootBase (root_trans A) k q s x
  | some p => exact coherent_domain (H.properAtlas p) (H.properBase p) (parentTrans (H.rep p) hom) k q s x

theorem sortDirection_of_domain (q : Parent H p) (s : S) (x : X s)
    (hx : ((orderedAtlas H p).chart k q).Domain s x) :
    sortDirection H p s = forward H p k :=
  sortDirection_of_component H p k ⟨q,x,(ordered_domain_native H p k q s x).mp hx⟩

/-- Scan only the actual occurrences of the display. This is a fixed sort
    table lookup, not a search for a witness or over a numerical label range. -/
noncomputable def displayDirection (I : Packet A) (d : Nat) : Bool :=
  match (occurrences I).find? (fun a : Tag S => decide (StandardRowQueries.display a.2 = d)) with
  | some a => sortDirection H p a.1
  | none => true

/-- Every realized display uses the selected direction of its actual
    component, independently of the chosen representative and parent. -/
theorem displayDirection_of_read {I : Packet A} {g : Values X} {d : Nat}
    (R : DisplayRead H p I g d) (a : Tag S) (ha : a ∈ occurrences I) (hd : StandardRowQueries.display a.2 = d) :
    displayDirection H p I d = forward H p R.k := by
  unfold displayDirection
  split
  · rename_i b hb
    have hb' := List.mem_of_find?_eq_some hb
    have hd' : StandardRowQueries.display b.2 = d := of_decide_eq_true (List.find?_some (p := fun a : Tag S => decide (StandardRowQueries.display a.2 = d)) hb)
    exact sortDirection_of_domain H p R.k R.q b.1 (g b.1 b.2) (R.domain b hb' hd')
  · rename_i hb
    exact ((List.find?_eq_none.mp hb) a ha (decide_eq_true hd)).elim

/-- Relabelling child blocks never changes the direction of a display;
    it is attached to the original real sorts, not the child identifiers. -/
theorem displayDirection_relabel (I J : Packet A) (d : Nat) (f : Name → Name)
    (ht : occurrences J = (occurrences I).map (fun a => (a.1,f a.2)))
    (hf : ∀ a ∈ occurrences I, StandardRowQueries.display (f a.2) = StandardRowQueries.display a.2) :
    displayDirection H p J d = displayDirection H p I d := by
  unfold displayDirection
  rw [ht,List.find?_map]
  have he : List.find? ((fun a : Tag S => decide (StandardRowQueries.display a.2 = d)) ∘ (fun a : Tag S => (a.1,f a.2)))
      (occurrences I) = List.find? (fun a : Tag S => decide (StandardRowQueries.display a.2 = d)) (occurrences I) := by
    apply List.find?_congr rfl
    intro a ha
    simp only [Function.comp_def,hf a ha]
  rw [he]
  cases List.find? (fun a : Tag S => decide (StandardRowQueries.display a.2 = d)) (occurrences I) <;> rfl

/-- The display direction supplies the actual first-element rule for any
    exact reference presentation of its chart, over arbitrary finite frames. -/
theorem display_prepend {I : Packet A} {g : Values X} {d : Nat}
    (R : DisplayRead H p I g d) (a : Tag S) (ha : a ∈ occurrences I) (hd : StandardRowQueries.display a.2 = d)
    (B : Framed H p R.k) :
    (displayDirection H p I d = true → B.ref.PrependRule) ∧
      (displayDirection H p I d = false → B.ref.reverse.PrependRule) := by
  rw [displayDirection_of_read H p R a ha hd]
  exact ⟨fun h => forward_rule H p R.k h B,fun h => backward_rule H p R.k h B⟩

end NspFormalization.StandardNativeDisplayUniformOrientation
