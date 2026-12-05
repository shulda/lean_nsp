import NspFormalization.StandardRootedBridge
import NspFormalization.RootedPacketCuts

namespace NspFormalization.StandardRootedCuts
open Cslib.Complexity BinaryExtraction CutGeometry RootedSquares
open RootedCuts
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)]
variable {J : S → Type v} (g : Assignment J X) {s : S}

/-- Rooted equivalences on any countable real sort of a native nonhard
    homogeneous triangle-normal palette are restrictions of invariant cuts.
    No local injection or packet geometry hypothesis remains. -/
theorem rooted_cut [Countable (X s)]
    (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    {o : X s} (K : Setoid (Root (A := A) g o)) (hK : RootInvariant g K) :
    ∃ E : Setoid (X s), ColourInvariant (A.colour s s) E ∧
      ∀ x y : Root (A := A) g o, K.r x y ↔ E.r x.val y.val := by
  classical
  by_cases hfin : Finite (X s)
  · let : Finite (X s) := hfin
    exact StandardRootedBridge.small_rooted_cut g (StandardNonhard.finite_no_three h hh s) K
  · let : Infinite (X s) := not_finite_iff_infinite.mp hfin
    rcases StandardRootedBridge.injection_cases (s := s) hn hh h with ⟨f,hf,hc,hi⟩ | ⟨P,f,hf,hc,hi⟩
    · exact RootedCuts.rooted_cut g hJ hn hh hf hc hi K hK
    · exact RootedPacketCuts.rooted_cut g P hJ hn hh (StandardNonhard.obstructionFree h hh) hf hc hi K hK

end NspFormalization.StandardRootedCuts
