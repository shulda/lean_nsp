import NspFormalization.StandardDisplayPacket
import NspFormalization.StandardParentLeast
import NspFormalization.StandardHierarchyPrefix
import NspFormalization.HierarchicalLevelPreservation

namespace NspFormalization.StandardNativeDisplayWindows
open BinaryExtraction SafeBandCorrespondence SafeBandProjectedAP
open SafeBandCharts SafeBandGeometry HierarchicalPlacementMotion
open HierarchicalLevelPlacement OrderPlacement OrderPlacement.LocalOrder
open TopSlice Cslib.Complexity SafeBandUniform SafeNativeRowCompiler SafeComponentIndependence

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Chart
variable {J W : S → Type v} {e : Assignment J X} {Q : Type v} [LinearOrder Q]
variable (L : LocalOrder A e Q) {n : Nat} (label : Sigma W → Fin n)

/-- The order on the labels is enforced inside the actual component only. -/
def Windows (w : Assignment W X) : Prop :=
  ∀ (i j : Sigma W), L.Domain i.1 (w i.1 i.2) → L.Domain j.1 (w j.1 j.2) →
    label i < label j → L.value i.1 (w i.1 i.2) < L.value j.1 (w j.1 j.2)

/-- A window move can change fine colours only across distinct displays
    inside the chosen actual chart. -/
structure ChartMove (w z : Assignment W X) : Prop where
  domain : ∀ s i, L.Domain s (w s i) ↔ L.Domain s (z s i)
  exterior : ∀ s i, ¬ L.Domain s (w s i) → z s i = w s i
  colour : ∀ (i j : Sigma W),
    (label i = label j ∨ ¬ L.Domain i.1 (w i.1 i.2) ∨ ¬ L.Domain j.1 (w j.1 j.2)) →
    A.colour i.1 j.1 (z i.1 i.2) (z j.1 j.2) = A.colour i.1 j.1 (w i.1 i.2) (w j.1 j.2)

variable [Finite S] [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q] [Nonempty Q]
variable (ref : S) (G : Geometry L ref) (D : DomainReader L)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)

include G D hom normal in
/-- Move each display over the entire exterior, not merely its own
    exterior points. All within-display diagrams and exterior spokes survive. -/
theorem place_chart (w : Assignment W X) (hW : FiniteFamily W) :
    ∃ z, ChartMove L label w z ∧ Windows L label z := by
  classical
  let V (s : S) := {i : W s // ¬ L.Domain s (w s i)}
  let U (k : ULift.{v} (Fin n)) (s : S) := {i : W s // label ⟨s,i⟩ = k.down}
  let base : Assignment V X := fun s i => w s i.val
  let ws (k : ULift.{v} (Fin n)) : Assignment (U k) X := fun s i => w s i.val
  let : Finite (Sigma W) := hW.to_finite
  let : Finite (Sigma V) := Finite.of_injective
    (fun i : Sigma V => (⟨i.1,i.2.val⟩ : Sigma W)) (by
      intro i j h
      cases i with | mk s i => cases j with | mk t j =>
        obtain ⟨rfl,h⟩ := Sigma.mk.inj_iff.mp h
        exact congrArg (Sigma.mk s) (Subtype.ext (eq_of_heq h)))
  let : ∀ k, Finite (Sigma (U k)) := fun k => Finite.of_injective
    (fun i : Sigma (U k) => (⟨i.1,i.2.val⟩ : Sigma W)) (by
      intro i j h
      cases i with | mk s i => cases j with | mk t j =>
        obtain ⟨rfl,h⟩ := Sigma.mk.inj_iff.mp h
        exact congrArg (Sigma.mk s) (Subtype.ext (eq_of_heq h)))
  have hb (i : InChart L base) : False := i.val.2.property i.property
  let ab : InChart L base → Fin n := fun i => (hb i).elim
  let T (k : ULift.{v} (Fin n)) : BandDisplay L base (ws k) n ab := {
    Block := Block L (ws k)
    finite := finite_blocks L (ws k) FiniteFamily.of_finite
    group := group L (ws k)
    pos := Subtype.val
    band := fun _ => k.down
    reads := fun _ => rfl
    injective := Subtype.val_injective
    ordered := fun _ _ h => (lt_irrefl _ h).elim
    left := fun _ f _ => (hb f).elim
    right := fun _ f _ => (hb f).elim }
  obtain ⟨lo,hi,_,hsep,_,a,hfix,hm,hpoint⟩ :=
    place_family L base ref G D hom normal FiniteFamily.of_finite
      (fun _ => FiniteFamily.of_finite) ws ab (fun f _ _ => (hb f).elim) T
  let z : Assignment W X := fun s i => (a ⟨label ⟨s,i⟩⟩).forward s (w s i)
  have hdom (s : S) (i : W s) : L.Domain s (w s i) ↔ L.Domain s (z s i) :=
    domain_move L (ws ⟨label ⟨s,i⟩⟩) _ (hm _) s ⟨i,rfl⟩
  have hkeep (k : ULift.{v} (Fin n)) (s : S) (i : W s) (h : ¬ L.Domain s (w s i)) :
      (a k).forward s (w s i) = w s i := hfix k s ⟨i,h⟩
  have hwin (i : Sigma W) (h : L.Domain i.1 (z i.1 i.2)) :
      lo (label i) < L.value i.1 (z i.1 i.2) ∧ L.value i.1 (z i.1 i.2) < hi (label i) :=
    hpoint ⟨label i⟩ ⟨⟨i.1,⟨i.2,rfl⟩⟩,(hdom _ _).mpr h⟩
  refine ⟨z,⟨hdom,fun s i h => hkeep _ s i h,?_⟩,?_⟩
  · intro i j h
    change A.colour i.1 j.1 ((a ⟨label i⟩).forward i.1 (w i.1 i.2))
      ((a ⟨label j⟩).forward j.1 (w j.1 j.2)) = _
    rcases h with he | hx | hy
    · rw [he]; exact (a ⟨label j⟩).preserves _ _ _ _
    · rw [hkeep _ _ _ hx]
      simpa only [hkeep ⟨label j⟩ _ _ hx] using (a ⟨label j⟩).preserves i.1 j.1 (w i.1 i.2) (w j.1 j.2)
    · rw [hkeep _ _ _ hy]
      simpa only [hkeep ⟨label i⟩ _ _ hy] using (a ⟨label i⟩).preserves i.1 j.1 (w i.1 i.2) (w j.1 j.2)
  · intro i j hx hy hij
    exact (hwin i hx).2.trans_le (hsep _ _ hij) |>.trans (hwin j hy).1

end Chart

section Atlas
variable {Y T : Type v} {C : Chart A Y} (B : Atlas C T)
variable {W : S → Type v} {n : Nat} (label : Sigma W → Fin n)
attribute [local instance] Atlas.order

/-- The only fine edges allowed to change are between different displays
    in the same actual chart of this level. All actual parent reads survive. -/
structure LevelMove (w z : Assignment W X) : Prop where
  domain : ∀ t q s i, (B.chart t q).Domain s (w s i) ↔ (B.chart t q).Domain s (z s i)
  parent : ∀ s i, C.value s (z s i) = C.value s (w s i)
  absent : ∀ s i, C.value s (w s i) = none → z s i = w s i
  colour : ∀ (i j : Sigma W), (label i = label j ∨ ¬ ∃ t q,
    (B.chart t q).Domain i.1 (w i.1 i.2) ∧ (B.chart t q).Domain j.1 (w j.1 j.2)) →
    A.colour i.1 j.1 (z i.1 i.2) (z j.1 j.2) = A.colour i.1 j.1 (w i.1 i.2) (w j.1 j.2)

theorem level_refl (w : Assignment W X) : LevelMove B label w w :=
  ⟨fun _ _ _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem level_trans {w z u : Assignment W X} (h : LevelMove B label w z) (h' : LevelMove B label z u) :
    LevelMove B label w u := by
  refine ⟨fun t q s i => (h.domain t q s i).trans (h'.domain t q s i),
    fun s i => (h'.parent s i).trans (h.parent s i),fun s i hi => ?_,fun i j he => ?_⟩
  · exact (h'.absent s i ((h.parent s i).trans hi)).trans (h.absent s i hi)
  · apply Eq.trans (h'.colour i j ?_) (h.colour i j he)
    rcases he with he | hn
    · exact Or.inl he
    · right
      rintro ⟨t,q,hi,hj⟩
      exact hn ⟨t,q,(h.domain t q _ _).mpr hi,(h.domain t q _ _).mpr hj⟩

/-- A relative chart move is a level move, even at unrepresented charts. -/
theorem level_of_chart (t : T) (q : Y) {w z : Assignment W X}
    (h : ChartMove (B.chart t q) label w z) : LevelMove B label w z := by
  classical
  have domain (u : T) (r : Y) (s : S) (i : W s) :
      (B.chart u r).Domain s (w s i) ↔ (B.chart u r).Domain s (z s i) := by
    by_cases hm : (B.chart t q).Domain s (w s i)
    · have hz := (h.domain s i).mp hm
      constructor
      · intro hu
        obtain ⟨rfl,rfl⟩ := B.same_chart hm hu
        exact hz
      · intro hu
        obtain ⟨rfl,rfl⟩ := B.same_chart hz hu
        exact hm
    · rw [h.exterior s i hm]
  refine ⟨domain,?_,?_,?_⟩
  · intro s i
    by_cases hx : (B.chart t q).Domain s (w s i)
    · exact (B.parent t q s _ ((h.domain s i).mp hx)).trans (B.parent t q s _ hx).symm
    · rw [h.exterior s i hx]
  · intro s i hi
    apply h.exterior
    intro hx
    rw [B.parent t q s _ hx] at hi
    contradiction
  · intro i j hc
    apply h.colour
    rcases hc with he | hn
    · exact Or.inl he
    · right
      by_cases hi : (B.chart t q).Domain i.1 (w i.1 i.2)
      · right
        intro hj
        exact hn ⟨t,q,hi,hj⟩
      · exact Or.inl hi

/-- A move at one chart leaves any other chart point literally fixed. -/
theorem chart_other_fixed {t u : T} {q r : Y} (hne : (t,q) ≠ (u,r))
    {w z : Assignment W X} (h : ChartMove (B.chart t q) label w z)
    (s : S) (i : W s) (hi : (B.chart u r).Domain s (z s i)) : z s i = w s i := by
  apply h.exterior
  intro hx
  obtain ⟨ht,hq⟩ := B.same_chart ((h.domain s i).mp hx) hi
  exact hne (Prod.ext ht hq)

theorem windows_kept {t u : T} {q r : Y} (hne : (t,q) ≠ (u,r))
    {w z : Assignment W X} (h : ChartMove (B.chart t q) label w z)
    (hw : Windows (B.chart u r) label w) : Windows (B.chart u r) label z := by
  intro i j hi hj hij
  have hi' := chart_other_fixed B label hne h i.1 i.2 hi
  have hj' := chart_other_fixed B label hne h j.1 j.2 hj
  rw [hi',hj']
  exact hw i j (hi' ▸ hi) (hj' ▸ hj) hij

variable [Finite S]
variable [∀ t q, DenselyOrdered (B.Value t q)] [∀ t q, NoMinOrder (B.Value t q)]
variable [∀ t q, NoMaxOrder (B.Value t q)] [∀ t q, Nonempty (B.Value t q)]
variable (ref : T → S) (G : ∀ t q, Geometry (B.chart t q) (ref t))
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)

include G hom normal in
/-- Install windows sequentially, preserving every already installed window. -/
theorem place_keys (hW : FiniteFamily W) (ks : List (T × Y)) (w : Assignment W X) :
    ∃ z, LevelMove B label w z ∧ ∀ k ∈ ks, Windows (B.chart k.1 k.2) label z := by
  induction ks generalizing w with
  | nil => exact ⟨w,level_refl B label w,by simp⟩
  | cons k ks ih =>
    obtain ⟨z,hz,hwin⟩ := ih w
    obtain ⟨u,hu,hw⟩ := place_chart (B.chart k.1 k.2) label (ref k.1) (G k.1 k.2)
      (B.reader k.1 k.2) hom normal z hW
    refine ⟨u,level_trans B label hz (level_of_chart B label k.1 k.2 hu),?_⟩
    intro j hj
    by_cases he : j = k
    · subst j; exact hw
    · exact windows_kept B label (Ne.symm he) hu (hwin j ((List.mem_cons.mp hj).resolve_left he))

variable [Finite T]
include G hom normal in
/-- The finite list contains exactly the types at represented parent values.
    No chart can become represented during the sequence of moves. -/
theorem place_level (hW : FiniteFamily W) (w : Assignment W X) :
    ∃ z, LevelMove B label w z ∧ ∀ t q, Windows (B.chart t q) label z := by
  classical
  let : Finite (Sigma W) := hW.to_finite
  let : Fintype (Sigma W) := Fintype.ofFinite _
  let : Fintype T := Fintype.ofFinite _
  let qs := (Finset.univ : Finset (Sigma W)).image (fun i => C.value i.1 (w i.1 i.2))
  let ks := ((Finset.univ : Finset T).product qs).toList.filterMap (fun k => k.2.map (fun q => (k.1,q)))
  obtain ⟨z,hz,hwin⟩ := place_keys B label ref G hom normal hW ks w
  refine ⟨z,hz,?_⟩
  intro t q i j hi hj hij
  have hp := B.parent t q i.1 _ ((hz.domain t q _ _).mpr hi)
  have hk : (t,q) ∈ ks := by
    apply List.mem_filterMap.mpr
    refine ⟨(t,some q),?_,rfl⟩
    have hq : some q ∈ qs := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hp⟩
    exact Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,hq⟩)
  exact hwin (t,q) hk i j hi hj hij

end Atlas

section Coherent
open HierarchicalProjectionReadout CoordinateForest
variable {Y T : Type v} {C : Chart A Y} (B : Atlas C T)
variable (q₀ : Y) (trans : Hom.Transitive C.action)
variable {W : S → Type v} {n : Nat} (label : Sigma W → Fin n)
attribute [local instance] Atlas.order

/-- Read the coherent placement in the original atlas; membership and
    parent equality are independent of the choice of orientation. -/
theorem read_coherent_move {w z : Assignment W X}
    (h : LevelMove (coherentAtlas B q₀ trans) label w z) : LevelMove B label w z := by
  refine ⟨?_,h.parent,h.absent,?_⟩
  · intro t q s i
    exact (coherent_domain B q₀ trans t q s _).symm.trans
      ((h.domain t q s i).trans (coherent_domain B q₀ trans t q s _))
  · intro i j hc
    apply h.colour
    rcases hc with he | hn
    · exact Or.inl he
    · right
      rintro ⟨t,q,hi,hj⟩
      exact hn ⟨t,q,(coherent_domain B q₀ trans t q _ _).mp hi,
        (coherent_domain B q₀ trans t q _ _).mp hj⟩

variable [Finite S] [Finite T]
variable [∀ t, DenselyOrdered (B.Value t q₀)] [∀ t, NoMinOrder (B.Value t q₀)]
variable [∀ t, NoMaxOrder (B.Value t q₀)] [∀ t, Nonempty (B.Value t q₀)]
variable (ref : T → S) (G : ∀ t, Geometry (B.chart t q₀) (ref t))
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)

include G hom normal in
/-- The order on each component is transported from the fixed base parent. -/
theorem place_coherent (hW : FiniteFamily W) (w : Assignment W X) :
    ∃ z, LevelMove B label w z ∧ ∀ t (i j : Sigma W),
      TogetherAt B t (z i.1 i.2) (z j.1 j.2) → label i < label j →
        LtAt (coherentAtlas B q₀ trans) t (z i.1 i.2) (z j.1 j.2) := by
  let B' := coherentAtlas B q₀ trans
  let : ∀ t q, DenselyOrdered (B'.Value t q) := fun t _ => inferInstanceAs (DenselyOrdered (B.Value t q₀))
  let : ∀ t q, NoMinOrder (B'.Value t q) := fun t _ => inferInstanceAs (NoMinOrder (B.Value t q₀))
  let : ∀ t q, NoMaxOrder (B'.Value t q) := fun t _ => inferInstanceAs (NoMaxOrder (B.Value t q₀))
  let : ∀ t q, Nonempty (B'.Value t q) := fun t _ => inferInstanceAs (Nonempty (B.Value t q₀))
  obtain ⟨z,hz,hw⟩ := place_level B' label ref
    (fun t q => coherentGeometry B q₀ trans t q (ref t) (G t)) hom normal hW w
  refine ⟨z,read_coherent_move B q₀ trans label hz,?_⟩
  intro t i j ht hij
  obtain ⟨q,hi,hj⟩ := (coherent_togetherAt B q₀ trans t _ _).mpr ht
  exact ⟨q,hi,hj,hw t q i j hi hj hij⟩

end Coherent

section Native
attribute [local instance] Atlas.order
open StandardHierarchyPrefix HierarchicalProjectionReadout
open CoordinateForest ActualCutForest RankTransversal SafeComponentOrder
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable {W : S → Type v} {n : Nat} (label : Sigma W → Fin n)

/-- Actual coherent windows at an arbitrary native level, including the
    singleton root and levels without any ordered component. -/
theorem native_place (p : Level (A := A)) (hW : FiniteFamily W) (w : Assignment W X) :
    ∃ z, LevelMove (levelAtlas H p) label w z ∧ ∀ k : Component H p, ∀ i j : Sigma W,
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
    exact place_coherent H.rootAtlas H.rootBase (root_trans A) label (fun k => (H.rootRanks k).ref)
      (fun k => rootGeometry (H.rootRanks k) hom normal nonhard H.rootBase) hom normal hW w
  | some p =>
    let : ∀ k, DenselyOrdered ((H.properAtlas p).Value k (H.properBase p)) :=
      fun k => completion_dense (H.properRanks p k) hom (parentTrans (H.rep p) hom) normal nonhard (H.properBase p)
    let : ∀ k, NoMinOrder ((H.properAtlas p).Value k (H.properBase p)) :=
      fun k => completion_noMin (H.properRanks p k) hom (parentTrans (H.rep p) hom) normal nonhard (H.properBase p)
    let : ∀ k, NoMaxOrder ((H.properAtlas p).Value k (H.properBase p)) :=
      fun k => completion_noMax (H.properRanks p k) hom (parentTrans (H.rep p) hom) normal nonhard (H.properBase p)
    let : ∀ k, Nonempty ((H.properAtlas p).Value k (H.properBase p)) :=
      fun k => completion_nonempty (H.properRanks p k) hom (parentTrans (H.rep p) hom) normal nonhard (H.properBase p)
    exact place_coherent (H.properAtlas p) (H.properBase p) (parentTrans (H.rep p) hom) label
      (fun k => (H.properRanks p k).ref)
      (fun k => canonicalGeometry (H.rep p) (H.properRanks p k) hom normal nonhard (H.properBase p)) hom normal hW w

end Native

section Packet
open StandardIndexEncoding StandardHierarchyPrefix HierarchicalProjectionReadout
open StandardParentQueries (Packet Values block strip occurrences eqMask)
open StandardIndexedCertificate (Var varOf var_finite)
open CoordinateForest ActualCutForest
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (p : Level (A := A)) (I : Packet A)
attribute [local instance] Atlas.order

abbrev PacketVar (s : S) := Var (I.1 ++ I.2) s

def occurrence (i : Sigma (PacketVar I)) : Tag S := (i.1,i.2.down.val)

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem occurrence_mem (i : Sigma (PacketVar I)) : occurrence I i ∈ occurrences I := i.2.down.property

/-- Use exactly the numerical label computed by the native display compiler. -/
noncomputable def packetLabel (i : Sigma (PacketVar I)) : Fin ((occurrences I).length+2) :=
  ⟨StandardDisplayPacket.labelTag (levelComponent H p) (occurrences I) (occurrence I i),
    Nat.lt_succ_of_le (StandardDisplayPacket.labelTag_bound _ _ _)⟩

/-- Read the actual provisional packet using its stripped, protected names. -/
def packetValues (g : Values X) : Assignment (PacketVar I) X := fun s i => g s (strip i.down.val)

/-- These labels agree on a single provisional block of an actual chart. -/
theorem label_eq_in_chart {w : Assignment (PacketVar I) X} (i j : Sigma (PacketVar I))
    (k : Component H p) (q : Parent H p)
    (hi : ((levelAtlas H p).chart k q).Domain i.1 (w i.1 i.2))
    (hj : ((levelAtlas H p).chart k q).Domain j.1 (w j.1 j.2))
    (hb : block (occurrence I i).2 = block (occurrence I j).2) :
    packetLabel H p I i = packetLabel H p I j := by
  have hci := component_of (levelAtlas H p) (full_edge_transitive hom) ⟨q,w i.1 i.2,hi⟩
  have hcj := component_of (levelAtlas H p) (full_edge_transitive hom) ⟨q,w j.1 j.2,hj⟩
  apply Fin.ext
  apply (StandardDisplayPacket.labelTag_eq_iff (levelComponent H p) (occurrences I)
    (occurrence I i) (occurrence I j) (occurrence_mem I i) (occurrence_mem I j)).mpr
  right
  exact ⟨by change component (levelAtlas H p) i.1 ≠ 0; rw [hci]; exact code_pos k,hb,hci.trans hcj.symm⟩

/-- A moved fine pair can differ only across different provisional blocks
    with a genuine common parent. In particular every unrelaxed pair survives. -/
theorem packet_colour_kept {w z : Assignment (PacketVar I) X}
    (h : LevelMove (levelAtlas H p) (packetLabel H p I) w z) (i j : Sigma (PacketVar I))
    (hc : block (occurrence I i).2 = block (occurrence I j).2 ∨
      ¬ SameParent (levelChart H p) (w i.1 i.2) (w j.1 j.2)) :
    A.colour i.1 j.1 (z i.1 i.2) (z j.1 j.2) = A.colour i.1 j.1 (w i.1 i.2) (w j.1 j.2) := by
  classical
  apply h.colour
  by_cases ht : ∃ k q, ((levelAtlas H p).chart k q).Domain i.1 (w i.1 i.2) ∧
      ((levelAtlas H p).chart k q).Domain j.1 (w j.1 j.2)
  · obtain ⟨k,q,hi,hj⟩ := ht
    have hp : SameParent (levelChart H p) (w i.1 i.2) (w j.1 j.2) :=
      ⟨q,(levelAtlas H p).parent k q _ _ hi,(levelAtlas H p).parent k q _ _ hj⟩
    exact Or.inl (label_eq_in_chart H p I i j k q hi hj (hc.resolve_right (not_not_intro hp)))
  · exact Or.inr ht

/-- Parent relaxation permits precisely the possible changed pairs. This
    formulation retains arbitrary Boolean source lists, not just singletons. -/
def RelaxedList {s t : S} (L : A.Colour s t → Bool) (different : Prop)
    (x : X s) (y : X t) : Prop := L (A.colour s t x y) = true ∨
      (different ∧ SameParent (levelChart H p) x y)

theorem packet_relaxed_list {w z : Assignment (PacketVar I) X}
    (h : LevelMove (levelAtlas H p) (packetLabel H p I) w z) (i j : Sigma (PacketVar I))
    (L : A.Colour i.1 j.1 → Bool) :
    RelaxedList H p L (block (occurrence I i).2 ≠ block (occurrence I j).2) (w i.1 i.2) (w j.1 j.2) ↔
    RelaxedList H p L (block (occurrence I i).2 ≠ block (occurrence I j).2) (z i.1 i.2) (z j.1 j.2) := by
  classical
  have hp : SameParent (levelChart H p) (z i.1 i.2) (z j.1 j.2) ↔
      SameParent (levelChart H p) (w i.1 i.2) (w j.1 j.2) := by
    unfold SameParent
    rw [h.parent,h.parent]
  unfold RelaxedList
  rw [hp]
  by_cases he : block (occurrence I i).2 = block (occurrence I j).2
  · rw [packet_colour_kept H p I h i j (Or.inl he)]
  · by_cases hf : SameParent (levelChart H p) (w i.1 i.2) (w j.1 j.2)
    · simp [he,hf]
    · rw [packet_colour_kept H p I h i j (Or.inr hf)]

omit [Finite H.RootType] [∀ k, Finite (H.ProperType k)] in
/-- Actual parent equality is the Boolean mask used by the native compiler,
    also when one of the sorts has no map to this parent. -/
theorem eqMask_level {s t : S} (x : X s) (y : X t) :
    eqMask (levelScope H p) s t (A.colour s t x y) = true ↔ SameParent (levelChart H p) x y := by
  classical
  constructor
  · intro hm
    by_cases hs : (levelScope H p).active s = true
    · by_cases ht : (levelScope H p).active t = true
      · exact (StandardParentLeast.scope_same (levelChart H p) (full_edge_transitive hom) hs ht x y).mp
          ((StandardParentQueries.eqMask_iff (levelScope H p) s t hs ht x y).mp hm)
      · simp [eqMask,hs,ht] at hm
    · simp [eqMask,hs] at hm
  · rintro ⟨q,hx,hy⟩
    have hs : (levelScope H p).active s = true := (active_iff _ _ _).mpr ⟨x,q,hx⟩
    have ht : (levelScope H p).active t = true := (active_iff _ _ _).mpr ⟨y,q,hy⟩
    exact (StandardParentQueries.eqMask_iff (levelScope H p) s t hs ht x y).mpr (hx.trans hy.symm)

omit [Finite H.RootType] [∀ k, Finite (H.ProperType k)] in
/-- The semantic relaxed list is exactly the original native relation
    after parent relaxation and stripping the provisional header. -/
theorem relaxed_pair_iff (g : Values X) {s t : S} (L : A.Colour s t → Bool) (a b : Name) :
    StandardParentQueries.Holds g (StandardParentQueries.relaxC (levelScope H p)
      (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A)) ↔
    RelaxedList H p L (block a ≠ block b) (g s (strip a)) (g t (strip b)) := by
  by_cases he : block a = block b <;>
    simp [StandardParentQueries.relaxC,StandardParentQueries.chooseRel,StandardParentQueries.relaxRel,
      StandardParentQueries.Holds,RelaxedList,he,Bool.or_eq_true,eqMask_level H p]

/-- The window statement on the actual finite packet, with the compiler's
    precise order of display labels and preservation of every relaxed list. -/
theorem packet_windows (g : Values X) :
    ∃ z, LevelMove (levelAtlas H p) (packetLabel H p I) (packetValues I g) z ∧
      ∀ k : Component H p, ∀ i j : Sigma (PacketVar I),
      H.Together (atRank H p k) (z i.1 i.2) (z j.1 j.2) →
        packetLabel H p I i < packetLabel H p I j →
          H.Oriented (atRank H p k) (z i.1 i.2) (z j.1 j.2) :=
  native_place H (packetLabel H p I) p (var_finite (I.1 ++ I.2)) (packetValues I g)

end Packet
end NspFormalization.StandardNativeDisplayWindows
