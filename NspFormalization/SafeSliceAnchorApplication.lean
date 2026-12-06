import NspFormalization.SafeTopAnchor
import NspFormalization.SafeSliceEndTransfer
import NspFormalization.SafeParentChart
import NspFormalization.SafeCommonEnds

namespace NspFormalization.SafeSliceAnchorApplication
open CutGeometry RankTransversal RankOrdered ReferenceRankPlacement ExteriorSpokeExtrema
open TopSlice TopCuts CutMapFactorization BinaryExtraction CoordinateForest OrbitAvoidance
open SafeSpokeGeometry OrderedRankActions Cslib.Complexity
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y : Type y} (C : Chart A Y) (q : Y)
variable {s : S} {E F : Setoid (X s)} (h : Adjacent (A := A) E F) (o : X s)
variable (hf : ∀ x : X s, C.value s x = some q ↔ F.r o x)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)

abbrev SliceData := Data (topAdjacent (SafeSliceRank.top C q h o hf hh)) (SafeSliceRank.base C q o hf)

/-- The two reference points are on the same strict side of the actual
    anchor reading, or the anchor has no such equivariant reading. -/
def Condition (U : SliceData C q h o hf hh) {t : S}
    (a b : C.Point q s) (z : C.Point q t) : Prop := by
  let _ := U.ownerOrder
  let _ := U.dense
  let _ := U.noMin
  let H := topAdjacent (SafeSliceRank.top C q h o hf hh)
  let r := SafeSliceRank.base C q o hf
  exact ((¬ ∃ f : C.Point q t → OpenCut (Owner H r),
    RealEquivariant (globalAction U (fun _ _ => trivial)) f) ∨
    ∃ f : C.Point q t → OpenCut (Owner H r),
      RealEquivariant (globalAction U (fun _ _ => trivial)) f ∧
      ((f z < OpenCut.principal (value H r a) ∧ f z < OpenCut.principal (value H r b)) ∨
       (OpenCut.principal (value H r a) < f z ∧ OpenCut.principal (value H r b) < f z)))

variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (D : Data h o) (floorE : AboveFloor A s E) (ht : Hom.Transitive C.action)

/-- The certificate is chosen from the checked native ordered-slice theorem. -/
noncomputable def sliceData : SliceData C q h o hf hh :=
  Classical.choice (SafeSliceRank.ordered C q h o hf hh hn hno floorE ht D)

omit [∀ t, Countable (X t)] in
include hn hno ht hh o hf in
private theorem slice_inputs :
    (∀ I : S → Type v, TriangleNormal (C.palette q) I) ∧
    (∀ I : S → Type v, ExtendsFiniteIsomorphisms (C.palette q) I) ∧
    ¬ NPHard (StandardNetwork.encoding (C.palette q)) (StandardNetwork.problem (C.palette q)) :=
  ⟨fun I => C.triangleNormal ht hn (full_edge_transitive hh) q I,
    C.homogeneous hh q,
    StandardTopSlice.nonhard C q (SafeSliceRank.base C q o hf) (full_edge_transitive hh) hno⟩

include hn hno ht hh o hf in
/-- A common end in the mixed real slice gives one common ambient direction. -/
theorem inside (U : SliceData C q h o hf hh) {t : S}
    (a b : C.Point q s) (z : C.Point q t) (hs : Condition C q h o hf hh U a b z) :
    ∃ up : Bool, HasEnd D (A.colour s t a.val z.val) z.val up ∧
      HasEnd D (A.colour s t b.val z.val) z.val up := by
  let : ∀ t, Countable (C.Point q t) := fun _ => Function.Injective.countable Subtype.val_injective
  let : ∀ t u, Finite ((C.palette q).Colour t u) := fun t u => inferInstanceAs (Finite (A.Colour t u))
  obtain ⟨hnC,hhC,hnoC⟩ := slice_inputs C q o hf hh hn hno ht
  obtain ⟨up,ha,hb⟩ := SafeTopAnchor.common_end U (fun _ _ => trivial) hnC hhC hnoC a b z hs
  exact SafeSliceEndTransfer.transfer_common C q h o hf hh D U z (up := up) ha hb

include hn hno floorE ht in
/-- In any actual chart, use the native ordered slice certificate. -/
theorem inside_native {t : S} (a b : C.Point q s) (z : C.Point q t)
    (hs : Condition C q h o hf hh (sliceData C q h o hf hh hn hno D floorE ht) a b z) :
    ∃ up : Bool, HasEnd D (A.colour s t a.val z.val) z.val up ∧
      HasEnd D (A.colour s t b.val z.val) z.val up :=
  inside C q h o hf hh hn hno D ht _ a b z hs

end NspFormalization.SafeSliceAnchorApplication

namespace NspFormalization.SafeSliceAnchorApplication
open CutGeometry RankTransversal RankOrdered ReferenceRankPlacement ExteriorSpokeExtrema
open TopSlice TopCuts CutMapFactorization BinaryExtraction CoordinateForest OrbitAvoidance
open SafeSpokeGeometry OrderedRankActions Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {E F : Setoid (X s)} (h : Adjacent (A := A) E F) (o : X s)
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (D : Data h o) (floorE : AboveFloor A s E) (floorF : AboveFloor A s F)

abbrev parentFibre := SafeParentChart.reference_fibre h.upper (full_edge_transitive hh)
  (StandardNonhard.obstructionFree hno hh) floorF o

/-- The premise is vacuous outside the actual parent chart; inside it is
    the strict same-side (or no reading) condition of the native slice. -/
def ParentCondition {t : S} (a b : X s) (ha : F.r o a) (hb : F.r o b) (z : X t) : Prop :=
  let C := SafeParentChart.chart h.upper
  let q := Quotient.mk F o
  let hf := parentFibre h o hh hno floorF
  let ht := SafeParentChart.chart_transitive h.upper (full_edge_transitive hh)
  ∀ hz : C.value t z = some q,
    Condition C q h o hf hh (sliceData C q h o hf hh hn hno D floorE ht)
      ⟨a,(hf a).mpr ha⟩ ⟨b,(hf b).mpr hb⟩ ⟨z,hz⟩

include hn hh hno floorE floorF in
/-- Both branches use the actual parent coordinate. The ambient sort is
    infinite by the native strict above-floor rank, not an extra premise. -/
theorem parent_common_end {t : S} (a b : X s) (ha : F.r o a) (hb : F.r o b) (z : X t)
    (hs : ParentCondition h o hn hh hno D floorE floorF a b ha hb z) :
    ∃ up : Bool, HasEnd D (A.colour s t a z) z up ∧ HasEnd D (A.colour s t b z) z up := by
  classical
  let C := SafeParentChart.chart h.upper
  let q := Quotient.mk F o
  let hf := parentFibre h o hh hno floorF
  let ht := SafeParentChart.chart_transitive h.upper (full_edge_transitive hh)
  by_cases hz : C.value t z = some q
  · exact inside_native C q h o hf hh hn hno D floorE ht
      ⟨a,(hf a).mpr ha⟩ ⟨b,(hf b).mpr hb⟩ ⟨z,hz⟩ (hs hz)
  · let : Infinite (Point h.upper o) := class_infinite hh hno h o floorE
    let : Infinite (X s) := Infinite.of_injective (fun x : Point h.upper o => x.val) Subtype.val_injective
    exact ⟨true,(SafeParentChart.outside_ends h.upper hn hh hno floorF D floorE ha hz).1,
      (SafeParentChart.outside_ends h.upper hn hh hno floorF D floorE hb hz).1⟩

include hn hh hno floorE floorF in
/-- A single forward colour and its converse suffice at every eligible
    actual anchor in the selected parent. -/
theorem parent_safe : ∃ d : A.Colour s s, D.Forward d ∧
    ∀ t (a b : X s) (ha : F.r o a) (hb : F.r o b) (z : X t),
      ParentCondition h o hn hh hno D floorE floorF a b ha hb z →
      Triangle A t s s (A.colour t s z a) d (A.colour t s z b) ∧
      Triangle A t s s (A.colour t s z a) (A.converse s s d) (A.colour t s z b) := by
  obtain ⟨d,hd,hm⟩ := SafeCommonEnds.common_anchor D hn hh hno floorE
  refine ⟨d,hd,?_⟩
  intro t a b ha hb z hs
  obtain ⟨up,hp,hq⟩ := parent_common_end h o hn hh hno D floorE floorF a b ha hb z hs
  exact hm t z a b up hp hq

variable (hall : ∀ a b, F.r a b)

abbrev rootFibre (x : X s) : (SafeParentChart.rootChart A).value s x = some () ↔ F.r o x :=
  ⟨fun _ => hall o x,fun _ => rfl⟩

/-- At the root all real points belong to the same chart. -/
def RootCondition {t : S} (a b : X s) (z : X t) : Prop :=
  let C := SafeParentChart.rootChart A
  let hf := rootFibre (A := A) o hall
  Condition C () h o hf hh (sliceData C () h o hf hh hn hno D floorE SafeParentChart.rootChart_transitive)
    ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨z,rfl⟩

include hn hh hno floorE hall in
theorem root_common_end {t : S} (a b : X s) (z : X t)
    (hs : RootCondition h o hn hh hno D floorE hall a b z) :
    ∃ up : Bool, HasEnd D (A.colour s t a z) z up ∧ HasEnd D (A.colour s t b z) z up :=
  inside_native (SafeParentChart.rootChart A) () h o (rootFibre (A := A) o hall) hh hn hno D floorE
    SafeParentChart.rootChart_transitive ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨z,rfl⟩ hs

include hn hh hno floorE hall in
theorem root_safe : ∃ d : A.Colour s s, D.Forward d ∧
    ∀ t (a b : X s) (z : X t), RootCondition h o hn hh hno D floorE hall a b z →
      Triangle A t s s (A.colour t s z a) d (A.colour t s z b) ∧
      Triangle A t s s (A.colour t s z a) (A.converse s s d) (A.colour t s z b) := by
  obtain ⟨d,hd,hm⟩ := SafeCommonEnds.common_anchor D hn hh hno floorE
  refine ⟨d,hd,?_⟩
  intro t a b z hs
  obtain ⟨up,hp,hq⟩ := root_common_end h o hn hh hno D floorE hall a b z hs
  exact hm t z a b up hp hq

end NspFormalization.SafeSliceAnchorApplication
