import NspFormalization.PacketUniformMinority
import NspFormalization.PacketActivePairs

namespace NspFormalization.PacketNativeActive
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open TernaryObstructionTransport PacketSwaps BooleanTerms
open NativeBottomFamily NativeInactiveSites NativeSiteRecurrence Cslib.Complexity
open PacketActivePairs
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)]
variable [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : RecurrentRanks A)
include hn hh hno hre

/-- The native global pin theorem supplies the phase rule for every actual
    packet in every infinite sort. -/
theorem exists_uniform : ExistsUniform A := by
  intro s hs P
  let : Infinite (X s) := hs
  let o : X s := Classical.choice (inferInstance : Nonempty (X s))
  obtain ⟨f,hf,hbits⟩ := PacketUniformMinority.native_uniform_minority P o hn hh hno hre
  exact ⟨f,hf,uniform_of_hits P o hbits⟩

/-- Left activity only needs infinitude of the left endpoint sort. -/
theorem native_left (p : Word A) (hs : Infinite (X p.s))
    (ha : ¬ LeftInactive (fun t => chooseData t hh hno) p.first ∨
      ¬ LeftInactive (fun t => chooseData t hh hno) p.second) :
    RelativeNativeTransport.CyclicTable (unrestrictedClone A) p :=
  selected_left (fun t => chooseData t hh hno) p hs (full_edge_transitive hh)
    (StandardNonhard.obstructionFree hno hh).noNAE (exists_uniform hn hh hno hre) ha

/-- Right activity only needs infinitude of the right endpoint sort;
    both fine colours are realized for reversal. -/
theorem native_right (p : Word A) (hp : Nonempty (Test p)) (ht : Infinite (X p.t))
    (ha : ¬ RightInactive (fun t => chooseData t hh hno) p.first ∨
      ¬ RightInactive (fun t => chooseData t hh hno) p.second) :
    RelativeNativeTransport.CyclicTable (unrestrictedClone A) p :=
  selected_right (fun t => chooseData t hh hno) p hp ht (full_edge_transitive hh)
    (StandardNonhard.obstructionFree hno hh).noNAE (exists_uniform hn hh hno hre) ha

/-- Every realized active pair with infinite endpoint sorts has a cyclic
    ternary table in the actual list clone, with no global minority premise. -/
theorem native_active (p : Word A) (hp : Nonempty (Test p))
    (hs : Infinite (X p.s)) (ht : Infinite (X p.t))
    (ha : ¬ Inactive (fun t => chooseData t hh hno) p.first ∨
      ¬ Inactive (fun t => chooseData t hh hno) p.second) :
    RelativeNativeTransport.CyclicTable (unrestrictedClone A) p :=
  PacketActivePairs.native_active hh hno p hp hs ht (exists_uniform hn hh hno hre) ha

end
end NspFormalization.PacketNativeActive
