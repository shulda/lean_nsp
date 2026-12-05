import NspFormalization.StandardHardTime
import NspFormalization.StandardPPTime
import NspFormalization.CutChain
import NspFormalization.FiniteSortDetachment

namespace NspFormalization.StandardNonhard

open Cslib.Complexity
open CoordinateCharts.Coordinate (HasNAEObstruction)
open CutGeometry

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [∀ s t, Finite (A.Colour s t)] [DecidableEq S]

/-- On a triangle-normal template, NP membership turns exclusion of
    NP-completeness into exclusion of NP-hardness, without a separation
    assumption about complexity classes. -/
theorem not_hard_of_not_complete
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (h : ¬ NPComplete (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A) :=
  fun hard => h ⟨StandardCertificateTime.mem_NP A hn, hard⟩

/-- A nonhard template cannot carry an actual pp NAE obstruction. -/
theorem no_nae
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hr : ∀ J : S → Type v, Relocates A J) : ¬ HasNAEObstruction A :=
  fun obs => h (StandardPPTime.nae_hard obs hr)

/-- The anchor and the finite colouring domain may belong to different sorts. -/
theorem no_mixed_colouring
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (he : (BinaryExtraction.full A).EdgeTransitive) :
    ¬ MixedFiniteFibres.HasColouringObstruction A :=
  fun obs => h (StandardHardTime.colouring_hard obs he)

/-- The actual structural cut hypotheses follow from native nonhardness. -/
theorem obstructionFree
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J) :
    CutChain.ObstructionFree A :=
  ⟨no_nae h (fun _ => relocates_of_homogeneous hh),
    fun obs => no_mixed_colouring h (BinaryExtraction.full_edge_transitive hh)
      (MixedFiniteFibres.of_same_sort_obstruction obs)⟩

/-- The same argument supplies the hypothesis of finite-sort detachment. -/
theorem detachmentFree
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J) :
    FiniteSortDetachment.ObstructionFree A :=
  let cut := obstructionFree h hh
  ⟨cut.noNAE, cut.noColouring⟩

/-- All invariant real cuts are comparable in a homogeneous nonhard
    template. The finite section theorem can use obstructionFree directly. -/
theorem comparable
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    {s : S} (E F : Setoid (X s))
    (hE : ColourInvariant (A.colour s s) E) (hF : ColourInvariant (A.colour s s) F) :
    Refines E F ∨ Refines F E :=
  CutChain.comparable (obstructionFree h hh) E F hE hF
    (BinarySections.pointAlign_of_homogeneous hh s)

/-- A finite real sort has at most two points. -/
theorem finite_no_three
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (s : S) [Finite (X s)] (x y z : X s) : x = y ∨ x = z ∨ y = z :=
  FiniteSortDetachment.finite_no_three (detachmentFree h hh) s x y z

/-- A nonempty finite sort has a constant mixed palette to every infinite
    sort, on actual pairs. -/
theorem mixed_constant
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (s t : S) [Infinite (X s)] [Finite (X t)] [Nonempty (X t)] :
    ∀ (x x' : X s) (y y' : X t), A.colour s t x y = A.colour s t x' y' :=
  FiniteSortDetachment.mixed_constant (detachmentFree h hh)
    (BinaryExtraction.full_edge_transitive hh) s t

/-- Over one real anchor, at most two points of any target sort are
    algebraic. This does not yet identify a pair with a bottom packet. -/
theorem algebraic_no_three
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (he : (BinaryExtraction.full A).EdgeTransitive)
    {s : S} (o : X s) (t : S) (x y z : MixedFiniteFibres.AlgebraicPoints A o t) :
    x = y ∨ x = z ∨ y = z :=
  MixedFiniteFibres.algebraic_no_three (no_mixed_colouring h he) o t x y z

/-- A homogeneous triangle-normal template that is not NP-complete
    satisfies both previously isolated obstruction exclusions. -/
theorem exclusions_of_not_complete
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (h : ¬ NPComplete (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    CutChain.ObstructionFree A ∧ ¬ MixedFiniteFibres.HasColouringObstruction A :=
  ⟨obstructionFree (not_hard_of_not_complete hn h) hh,
    no_mixed_colouring (not_hard_of_not_complete hn h) (BinaryExtraction.full_edge_transitive hh)⟩

end NspFormalization.StandardNonhard
