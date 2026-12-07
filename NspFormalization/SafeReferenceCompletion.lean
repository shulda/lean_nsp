import NspFormalization.SafeSliceAnchorApplication
import NspFormalization.CutSynchronization

namespace NspFormalization.SafeReferenceCompletion
open CutRigidity CutSynchronization
universe u v w k

/-- The two displayed values lie strictly on the same side of an anchor. -/
def SameSide {Q : Type u} [LT Q] (a b z : Q) : Prop :=
  (z < a ∧ z < b) ∨ (a < z ∧ b < z)

/-- Same-side comparisons are independent of the orientation of a
    synchronization of complete orders. -/
theorem sameSide_transport {Q : Type u} {R : Type v} [LinearOrder Q] [LinearOrder R]
    (f : Q → R) (hf : StrictMono f ∨ StrictAnti f) (a b z : Q) :
    SameSide (f a) (f b) (f z) ↔ SameSide a b z := by
  rcases hf with hm | ha
  · simp only [SameSide, hm.lt_iff_lt]
  · simp only [SameSide, ha.lt_iff_gt, or_comm]

section Transport
variable {Q : Type u} {R : Type v} {G : Type w} {Z : Type k}
variable [LinearOrder Q] [LinearOrder R]
variable {act : Action G Q} {tar : Action G R}
variable (T : Transport act tar) (move : G → Z → Z)

/-- Postcomposition with a completed transport takes an actual reading
    to an actual reading. -/
theorem map_reading (f : Z → OpenCut Q)
    (hf : ∀ g z, f (move g z) = OpenCut.map (act g) (f z)) :
    ∀ g z, T.equiv (f (move g z)) = OpenCut.map (tar g) (T.equiv (f z)) := by
  intro g z
  rw [hf g z,T.commutes]

include T in
/-- A sort has a reading in one reference completion iff it has a reading
    in the other. In particular exterior status is independent of the reference. -/
theorem reading_exists_iff :
    (∃ f : Z → OpenCut Q, ∀ g z, f (move g z) = OpenCut.map (act g) (f z)) ↔
    (∃ f : Z → OpenCut R, ∀ g z, f (move g z) = OpenCut.map (tar g) (f z)) := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨T.equiv ∘ f,map_reading T move f hf⟩
  · rintro ⟨f,hf⟩
    exact ⟨T.symm.equiv ∘ f,map_reading T.symm move f hf⟩

/-- The anchor is either outside the synchronization component or on
    the same strict side of both displayed values. -/
def AnchorCondition (act : Action G Q) (move : G → Z → Z)
    (a b : OpenCut Q) (z : Z) : Prop :=
  (¬ ∃ f : Z → OpenCut Q, ∀ g z, f (move g z) = OpenCut.map (act g) (f z)) ∨
    ∃ f : Z → OpenCut Q, (∀ g z, f (move g z) = OpenCut.map (act g) (f z)) ∧
      SameSide a b (f z)

/-- The complete same-side test is independent of the chosen reference,
    including the case in which the anchor has no reading. -/
theorem condition_transport (a b : OpenCut Q) (z : Z) :
    AnchorCondition tar move (T.equiv a) (T.equiv b) z ↔ AnchorCondition act move a b z := by
  constructor
  · rintro (hout | ⟨f,hf,hs⟩)
    · exact Or.inl (fun h => hout ((reading_exists_iff T move).mp h))
    · refine Or.inr ⟨T.symm.equiv ∘ f,map_reading T.symm move f hf,?_⟩
      have hc := (sameSide_transport T.symm.equiv T.symm.signed (T.equiv a) (T.equiv b) (f z)).mpr hs
      simpa only [Transport.symm,Equiv.symm_apply_apply,Function.comp_apply] using hc
  · rintro (hout | ⟨f,hf,hs⟩)
    · exact Or.inl (fun h => hout ((reading_exists_iff T move).mpr h))
    · exact Or.inr ⟨T.equiv ∘ f,map_reading T move f hf,
        (sameSide_transport T.equiv T.signed a b (f z)).mpr hs⟩

end Transport

section Native
open CutGeometry RankTransversal RankOrdered ReferenceRankPlacement
open CutMapFactorization BinaryExtraction TopCuts OrderedRankActions TopSpokeCutMaps
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s r : S} {E : Setoid (X s)} {F : Setoid (X r)}
variable (hE : IsTop A s E) (hF : IsTop A r F) (o : X s) (p : X r)
variable (D : Data (topAdjacent hE) o) (U : Data (topAdjacent hF) p)
variable [Finite (A.Colour s s)] [Finite (A.Colour r r)]
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)

include hh in
/-- An actual reading of the source sort in the target completion extends
    to the completed transport of the two *given* ordered top coordinates.
    No new source orientation or ordered quotient is chosen. -/
theorem transport_of_reading :
    let _ := D.ownerOrder
    let _ := D.dense
    let _ := D.noMin
    let _ := U.ownerOrder
    ∀ f : X s → OpenCut (Owner (topAdjacent hF) p),
      RealEquivariant (globalAction U (fun _ _ => trivial)) f →
      ∃ T : Transport (globalAction D (fun _ _ => trivial)) (globalAction U (fun _ _ => trivial)),
        ∀ x, T.equiv (OpenCut.principal (topValue hE o x)) = f x := by
  let _ := D.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  let _ := D.noMax
  let _ := U.ownerOrder
  let _ := U.dense
  let _ := U.noMin
  let _ := U.noMax
  dsimp only
  intro f ef
  let : Nonempty (Owner (topAdjacent hE) o) := ⟨topValue hE o o⟩
  let act := globalAction D (fun _ _ => trivial)
  let tar := globalAction U (fun _ _ => trivial)
  have i := CutSynchronization.top_inputs D hh (fun _ _ => trivial)
  have j := CutSynchronization.top_inputs U hh (fun _ _ => trivial)
  have hk := top_kernel tar f hh j.transitive j.primitive ef hE o D
  let k : Owner (topAdjacent hE) o → OpenCut (Owner (topAdjacent hF) p) :=
    Quotient.lift (fun x : Point (topAdjacent hE).upper o => f x.val)
      (fun x y e => (hk x.val y.val).mpr e)
  have ek : Equivariant act (cutAction tar) k := by
    intro g x
    refine Quotient.inductionOn x ?_
    intro a
    exact ef g a.val
  have hi := injective_cut_of_primitive act tar i.primitive j.transitive k ek
  have hd := dense_cut_of_primitive act tar j.primitive k ek
  obtain ⟨T,hT⟩ := CutSynchronization.extend act tar k ek hd
    (monotone_or_antitone act (cutAction tar) i.uniqueOrder k hi ek)
  exact ⟨T,fun x => congrFun hT (topValue hE o x)⟩

omit [Finite (A.Colour s s)] in
/-- The actual top readout itself is an equivariant principal reading. -/
theorem principal_reading :
    let _ := D.ownerOrder
    let _ := D.dense
    let _ := D.noMin
    RealEquivariant (globalAction D (fun _ _ => trivial))
      (fun x => OpenCut.principal (topValue hE o x)) := by
  let _ := D.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  dsimp only
  intro g x
  change OpenCut.principal (topValue hE o (g.forward s x)) =
    OpenCut.map (globalAction D (fun _ _ => trivial) g) (OpenCut.principal (topValue hE o x))
  rw [OpenCut.map_principal]
  rfl

include hh in
/-- An actual source reading in a common completion gives exactly the
    native anchor condition in its own coordinate, with either orientation. -/
theorem native_condition_iff {t : S} (a b : X s) (z : X t) :
    let _ := D.ownerOrder
    let _ := D.dense
    let _ := D.noMin
    let _ := U.ownerOrder
    ∀ f : X s → OpenCut (Owner (topAdjacent hF) p),
      RealEquivariant (globalAction U (fun _ _ => trivial)) f →
      (AnchorCondition (globalAction U (fun _ _ => trivial)) (fun g z => g.forward t z) (f a) (f b) z ↔
        AnchorCondition (globalAction D (fun _ _ => trivial)) (fun g z => g.forward t z)
          (OpenCut.principal (topValue hE o a)) (OpenCut.principal (topValue hE o b)) z) := by
  let _ := D.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  let _ := U.ownerOrder
  dsimp only
  intro f ef
  obtain ⟨T,hT⟩ := transport_of_reading hE hF o p D U hh f ef
  rw [← hT a,← hT b]
  exact condition_transport T (fun g z => g.forward t z) _ _ z

include hh in
/-- Existence of an actual real reading is equivalent to synchronization
    of the two given ordered top coordinates. -/
theorem real_reading_iff_transport :
    let _ := D.ownerOrder
    let _ := U.ownerOrder
    (∃ f : X s → OpenCut (Owner (topAdjacent hF) p),
      RealEquivariant (globalAction U (fun _ _ => trivial)) f) ↔
      Nonempty (Transport (globalAction D (fun _ _ => trivial)) (globalAction U (fun _ _ => trivial))) := by
  let _ := D.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  let _ := U.ownerOrder
  dsimp only
  constructor
  · rintro ⟨f,ef⟩
    obtain ⟨T,_⟩ := transport_of_reading hE hF o p D U hh f ef
    exact ⟨T⟩
  · rintro ⟨T⟩
    exact ⟨T.equiv ∘ (fun x => OpenCut.principal (topValue hE o x)),
      map_reading T (fun g z => g.forward s z) (fun x => OpenCut.principal (topValue hE o x))
        (fun g x => principal_reading hE o D g x)⟩


section Anchor
open Cslib.Complexity
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

omit [Finite (A.Colour r r)] in
include hn hh hno in
/-- A nonempty anchor sort belongs to the component exactly when one of
    its actual ordered top coordinates admits a completed transport.
    Infinitude and an ordered top on the anchor are conclusions, not inputs. -/
theorem anchor_reading_iff_transport {t : S} (z : X t) :
    let _ := U.ownerOrder
    (∃ f : X t → OpenCut (Owner (topAdjacent hF) p),
      RealEquivariant (globalAction U (fun _ _ => trivial)) f) ↔
    ∃ K : Setoid (X t), ∃ hK : IsTop A t K, ∃ W : Data (topAdjacent hK) z,
      let _ := W.ownerOrder
      Nonempty (Transport (globalAction W (fun _ _ => trivial)) (globalAction U (fun _ _ => trivial))) := by
  let _ := U.ownerOrder
  dsimp only
  constructor
  · rintro ⟨f,ef⟩
    obtain ⟨K,hK,⟨W⟩⟩ := SafeTopAnchor.anchor_top U (fun _ _ => trivial) hn hh hno z f ef
    exact ⟨K,hK,W,(real_reading_iff_transport hK hF z p W U hh).mp ⟨f,ef⟩⟩
  · rintro ⟨K,hK,W,hT⟩
    exact (real_reading_iff_transport hK hF z p W U hh).mpr hT

omit [Finite (A.Colour r r)] in
include hn hh hno in
/-- For an interior anchor the common-reference test uses its unique
    actual reading; it cannot switch between competing cut readouts. -/
theorem condition_of_reading {t : S} (z : X t) :
    let _ := U.ownerOrder
    ∀ (a b : OpenCut (Owner (topAdjacent hF) p))
      (f : X t → OpenCut (Owner (topAdjacent hF) p)),
      RealEquivariant (globalAction U (fun _ _ => trivial)) f →
      (AnchorCondition (globalAction U (fun _ _ => trivial)) (fun g z => g.forward t z) a b z ↔
        SameSide a b (f z)) := by
  let _ := U.ownerOrder
  dsimp only
  intro a b f ef
  constructor
  · rintro (hout | ⟨g,eg,hs⟩)
    · exact (hout ⟨f,ef⟩).elim
    · have h := SafeTopAnchor.reading_unique U (fun _ _ => trivial) hn hh hno z g f eg ef
      rwa [h] at hs
  · exact fun hs => Or.inr ⟨f,ef,hs⟩

end Anchor

end Native

section Slice
open CutGeometry RankTransversal RankOrdered ReferenceRankPlacement ExteriorSpokeExtrema
open TopSlice TopCuts CutMapFactorization BinaryExtraction CoordinateForest OrbitAvoidance
open SafeSpokeGeometry OrderedRankActions Cslib.Complexity
universe y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y : Type y} (C : Chart A Y) (q : Y)
variable {s : S} {E F : Setoid (X s)} (h : Adjacent (A := A) E F) (o : X s)
variable (hf : ∀ x : X s, C.value s x = some q ↔ F.r o x)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (D : Data h o)
variable (W : SafeSliceAnchorApplication.SliceData C q h o hf hh)
variable {r : S} {K : Setoid (C.Point q r)} (hK : IsTop (C.palette q) r K) (p : C.Point q r)
variable (V : Data (topAdjacent hK) p)
variable [∀ t u, Finite (A.Colour t u)]

/-- In the actual mixed chart, the native same-side condition agrees
    with the test in any synchronized actual reference top completion. -/
theorem slice_condition_iff {t : S} (a b : C.Point q s) (z : C.Point q t) :
    let _ := V.ownerOrder
    ∀ f : C.Point q s → OpenCut (Owner (topAdjacent hK) p),
      RealEquivariant (globalAction V (fun _ _ => trivial)) f →
      (AnchorCondition (globalAction V (fun _ _ => trivial))
        (fun g z => g.forward t z) (f a) (f b) z ↔
        SafeSliceAnchorApplication.Condition C q h o hf hh W a b z) := by
  let _ := V.ownerOrder
  let : ∀ t u, Finite ((C.palette q).Colour t u) := fun t u => inferInstanceAs (Finite (A.Colour t u))
  dsimp only
  intro f ef
  unfold SafeSliceAnchorApplication.Condition
  dsimp only
  rw [value_of_class (show (FullCut (X := C.Point q) s).r (SafeSliceRank.base C q o hf) a from trivial),
      value_of_class (show (FullCut (X := C.Point q) s).r (SafeSliceRank.base C q o hf) b from trivial)]
  exact native_condition_iff (SafeSliceRank.top C q h o hf hh) hK
    (SafeSliceRank.base C q o hf) p W V (C.homogeneous hh q) a b z f ef

variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (floorE : AboveFloor A s E) (ht : Hom.Transitive C.action)

include hf hh W hn hno ht in
/-- A common-reference test supplies a common open direction for the
    exact two ambient spokes. No independent orientation is chosen for
    either spoke or anchor. -/
theorem common_reference_end {t : S} (a b : C.Point q s) (z : C.Point q t) :
    let _ := V.ownerOrder
    ∀ f : C.Point q s → OpenCut (Owner (topAdjacent hK) p),
      RealEquivariant (globalAction V (fun _ _ => trivial)) f →
      AnchorCondition (globalAction V (fun _ _ => trivial))
        (fun g z => g.forward t z) (f a) (f b) z →
      ∃ up : Bool, HasEnd D (A.colour s t a.val z.val) z.val up ∧
        HasEnd D (A.colour s t b.val z.val) z.val up := by
  let _ := V.ownerOrder
  dsimp only
  intro f ef hs
  exact SafeSliceAnchorApplication.inside C q h o hf hh hn hno D ht W a b z
    ((slice_condition_iff C q h o hf hh W hK p V a b z f ef).mp hs)

include hf hh W hn hno ht floorE in
/-- One safe forward colour works over all actual chart anchors passing
    the common-reference test, including all anchors without readings. -/
theorem common_reference_safe :
    ∃ d : A.Colour s s, D.Forward d ∧
      ∀ t (a b : C.Point q s) (z : C.Point q t),
        let _ := V.ownerOrder
        ∀ f : C.Point q s → OpenCut (Owner (topAdjacent hK) p),
          RealEquivariant (globalAction V (fun _ _ => trivial)) f →
          AnchorCondition (globalAction V (fun _ _ => trivial))
            (fun g z => g.forward t z) (f a) (f b) z →
          Triangle A t s s (A.colour t s z.val a.val) d (A.colour t s z.val b.val) ∧
          Triangle A t s s (A.colour t s z.val a.val) (A.converse s s d) (A.colour t s z.val b.val) := by
  obtain ⟨d,hd,hm⟩ := SafeCommonEnds.common_anchor D hn hh hno floorE
  refine ⟨d,hd,?_⟩
  intro t a b z
  dsimp only
  intro f ef hs
  obtain ⟨up,hp,hq⟩ := common_reference_end C q h o hf hh D W hK p V hn hno ht a b z f ef hs
  exact hm t z.val a.val b.val up hp hq

end Slice

end NspFormalization.SafeReferenceCompletion
