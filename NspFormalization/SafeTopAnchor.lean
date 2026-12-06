import NspFormalization.SafeSpokeGeometry
import Mathlib.Data.Finset.Max

namespace NspFormalization.SafeTopAnchor
universe u v w
variable {Y : Type u} {Q : Type v} {G : Type w} [LinearOrder Q]

/-- A nonempty domain with a cut reading equivariant for a transitive
    reference order action is infinite. -/
theorem reading_domain_infinite (act : CutRigidity.Action G Q) (move : G → Y → Y)
    (ht : CutRigidity.Transitive act) (y : Y) (f : Y → OpenCut Q)
    (ef : ∀ g z, f (move g z) = CutRigidity.cutAction act g (f z)) : Infinite Y := by
  apply not_finite_iff_infinite.mp
  intro hf
  let : Finite Y := hf
  let : Nonempty Y := ⟨y⟩
  let : Fintype Y := Fintype.ofFinite _
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  obtain ⟨a,ha⟩ := (f z).nonempty
  obtain ⟨b,hb⟩ := (f z).proper
  obtain ⟨g,hg⟩ := ht a b
  have hm : b ∈ f (move g z) := by
    rw [ef g z,← hg]
    change act g a ∈ OpenCut.map (act g) (f z)
    rw [OpenCut.mem_map,(act g).symm_apply_apply]
    exact ha
  exact hb ((hz (move g z) (Finset.mem_univ _)) b hm)

end NspFormalization.SafeTopAnchor

namespace NspFormalization.SafeTopAnchor
open CutGeometry RankTransversal RankOrdered ReferenceRankPlacement ExteriorSpokeExtrema
open OrderedRankActions CutMapFactorization BinaryExtraction TopCuts SafeSpokeGeometry
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s t : S} {E F : Setoid (X s)} {h : Adjacent (A := A) E F} {o : X s}
variable (D : Data h o) (hall : ∀ a b, F.r a b)

/-- A nonempty real sort with an equivariant reading in the completion
    of a transitive ordered owner action cannot be finite. -/
theorem map_infinite (ht : let _ := D.ownerOrder; CutRigidity.Transitive (globalAction D hall))
    (y : X t) :
    let _ := D.ownerOrder
    ∀ f : X t → OpenCut (Owner h o), RealEquivariant (globalAction D hall) f → Infinite (X t) := by
  let _ := D.ownerOrder
  dsimp only
  intro f ef
  exact reading_domain_infinite (globalAction D hall) (fun g z => g.forward t z) ht y f ef

section Native
variable [Finite S] [DecidableEq S] [∀ r u, Finite (A.Colour r u)] [∀ r, Countable (X r)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
include hn hh hno

/-- The anchor reading itself produces its ordered top.
    No infinitude or ordered-rank assumption on the anchor sort is needed. -/
theorem anchor_top (y : X t) :
    let _ := D.ownerOrder
    ∀ f : X t → OpenCut (Owner h o), RealEquivariant (globalAction D hall) f →
      ∃ T : Setoid (X t), ∃ hT : IsTop A t T,
        Nonempty (Data (topAdjacent hT) y) := by
  let _ := D.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  let _ := D.noMax
  dsimp only
  intro f ef
  obtain ⟨ht,_,_,_⟩ := global_inputs D hh hall
  let : Infinite (X t) := map_infinite D hall ht y f ef
  obtain ⟨T,hT⟩ := exists_top (A := A) (s := t)
    (StandardNonhard.obstructionFree hno hh) (BinarySections.pointAlign_of_homogeneous hh t)
    (by obtain ⟨z,hz⟩ := exists_ne y; exact ⟨y,z,Ne.symm hz⟩)
  exact ⟨T,hT,ordered_top (globalAction D hall) f hn hh hno ht ef hT y⟩

/-- Uniqueness of the actual anchor reading, with the ordered top
    certificate obtained from the first reading. -/
theorem reading_unique (y : X t) :
    let _ := D.ownerOrder
    ∀ f g : X t → OpenCut (Owner h o),
      RealEquivariant (globalAction D hall) f → RealEquivariant (globalAction D hall) g → f = g := by
  let _ := D.ownerOrder
  dsimp only
  intro f g ef eg
  obtain ⟨T,hT,⟨U⟩⟩ := anchor_top D hall hn hh hno y f ef
  exact InteriorSpokeEnds.unique_real_map D hall hT y U hh f g ef eg

/-- The strict upper and lower states at an anchor reading are open on
    their respective rays. The top certificate on the anchor is derived. -/
theorem mapped_ends (y : X t) :
    let _ := D.ownerOrder
    let _ := D.dense
    let _ := D.noMin
    ∀ (f : X t → OpenCut (Owner h o)), RealEquivariant (globalAction D hall) f →
      ∀ a : X s,
        (f y < OpenCut.principal (value h o a) → HasEnd D (A.colour s t a y) y true) ∧
        (OpenCut.principal (value h o a) < f y → HasEnd D (A.colour s t a y) y false) := by
  let _ := D.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  dsimp only
  intro f ef a
  obtain ⟨T,hT,⟨U⟩⟩ := anchor_top D hall hn hh hno y f ef
  exact ⟨interior_upper D hall hT y U hh f ef a y,
    interior_lower D hall hT y U hh f ef a y⟩

/-- In a full top, two states at an anchor without a reading, or two
    strict states on the same side of a reading, share an open direction. -/
theorem common_end (a b : X s) (y : X t) :
    let _ := D.ownerOrder
    let _ := D.dense
    let _ := D.noMin
    ((¬ ∃ f : X t → OpenCut (Owner h o), RealEquivariant (globalAction D hall) f) ∨
      ∃ f : X t → OpenCut (Owner h o), RealEquivariant (globalAction D hall) f ∧
        ((f y < OpenCut.principal (value h o a) ∧ f y < OpenCut.principal (value h o b)) ∨
        (OpenCut.principal (value h o a) < f y ∧ OpenCut.principal (value h o b) < f y))) →
      ∃ up : Bool, HasEnd D (A.colour s t a y) y up ∧ HasEnd D (A.colour s t b y) y up := by
  let _ := D.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  dsimp only
  rintro (hout | ⟨f,ef,hs⟩)
  · exact ⟨true,(exterior_ends D hall (full_edge_transitive hh) (a := a) rfl hout).1,
      (exterior_ends D hall (full_edge_transitive hh) (a := b) rfl hout).1⟩
  · rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact ⟨true,(mapped_ends D hall hn hh hno y f ef a).1 ha,
        (mapped_ends D hall hn hh hno y f ef b).1 hb⟩
    · exact ⟨false,(mapped_ends D hall hn hh hno y f ef a).2 ha,
        (mapped_ends D hall hn hh hno y f ef b).2 hb⟩

end Native
end NspFormalization.SafeTopAnchor
