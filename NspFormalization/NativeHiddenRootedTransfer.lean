import NspFormalization.HiddenRootedTransfer
import NspFormalization.StandardRootedCuts

namespace NspFormalization.HiddenRootedTransfer
open Cslib.Complexity OrbitAvoidance CoordinateForest CutGeometry RootedSquares RootedMaps RootedCuts BinaryExtraction
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {H : SubgroupData (Relabelling A)} {o : X s}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [Countable (X s)]

/-- The nonhard normal palette supplies the real rooted-cut theorem and
    comparability of actual cuts. Only hidden-frame realization and the
    bottom-owner orbit input remain. -/
theorem native (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    {F : Setoid (X s)} (hF : ColourInvariant (A.colour s s) F)
    {K : Setoid (Sites A H o)} (hK : Invariant K) (frame : FourFrame F A H o)
    (small : ∀ x y z : X s, F.r x y → F.r x z → y ≠ x → z ≠ x → y = z)
    (inf : (∃ a b : Sites A H o, ¬ F.r a.val b.val) → ∀ a : Sites A H o,
      Infinite ((cutAction F hF).Orbit H (Quotient.mk F a.val))) :
    ∃ E : Setoid (X s), ColourInvariant (A.colour s s) E ∧
      ∀ x y : Sites A H o, K.r x y ↔ E.r x.val y.val := by
  have real : RealCuts A s := by
    intro I g hI a K hK
    exact StandardRootedCuts.rooted_cut g hI hn hh hno K hK
  have point : PointAlign (A.colour s s) := PointAlign.of_pair (pair_align hh)
    (fun x y => ((A.identity_iff s _ _).mpr rfl).trans (((A.identity_iff s _ _).mpr rfl).symm))
  exact classify hF hh hK frame real small inf (fun E D hE hD =>
    CutChain.comparable (StandardNonhard.obstructionFree hno hh) E D hE hD point)

end NspFormalization.HiddenRootedTransfer
