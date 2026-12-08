import NspFormalization.FinePacketCrossEdit
import NspFormalization.FineOrbitFinitePartitions

namespace NspFormalization.FineOrbitPairedPackets
noncomputable section
open BinaryExtraction FineTableRowAggregation FineTableMinorityGlobal FineTableAffineFibres
open NativeBottomFamily FineOrbitFinitePartitions FinePacketCrossEdit Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hn in
/-- The full matching two-point case of the finite-partition theorem.
    Both fibre-surjectivity statements are native unary nonhardness. -/
theorem paired_packet_finite : PairedPacketFinite A (fun t => chooseData t hh hno) := by
  intro s t hi hj c _ hs ht root E hE hfin
  let _ := hi
  let _ := hj
  apply paired_trivial_of_fibres (fun t => chooseData t hh hno) hs ht root hn hh
    (StandardNonhard.obstructionFree hno hh).noNAE hi E hE
  · intro x q
    obtain ⟨d,hd⟩ := quotient_fibre_surjective (act := (moveEdge (A := A) (c := c)))
      (base := fun a : Relabelling A => a.forward s) (inv := fun a => a⁻¹)
      (fun a z => Subtype.ext (Prod.ext (a.forward_backward s z.val.1) (a.forward_backward t z.val.2)))
      (fun a z => a.backward_forward s z) (fun z => z.val.1) (fun _ _ => rfl)
      (unary_no_finite hh hno s) E hE hfin x q
    exact ⟨d.val,d.property,hd⟩
  · intro y q
    obtain ⟨d,hd⟩ := quotient_fibre_surjective (act := (moveEdge (A := A) (c := c)))
      (base := fun a : Relabelling A => a.forward t) (inv := fun a => a⁻¹)
      (fun a z => Subtype.ext (Prod.ext (a.forward_backward s z.val.1) (a.forward_backward t z.val.2)))
      (fun a z => a.backward_forward t z) (fun z => z.val.2) (fun _ _ => rfl)
      (unary_no_finite hh hno t) E hE hfin y q
    exact ⟨d.val,d.property,hd⟩

variable [∀ s, Countable (X s)]

include hn hh hno in
/-- The word-space finite-partition hypothesis is completely discharged
    by original triangle normality, fine homogeneity and nonhardness. -/
theorem native_noFiniteWords : NoFiniteWords A :=
  noFiniteWords_of_paired hn hh hno (paired_packet_finite hn hh hno)

end
end NspFormalization.FineOrbitPairedPackets
