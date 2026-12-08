import NspFormalization.PacketRealClass
import NspFormalization.PacketRelativeEnhancement
import NspFormalization.RelativeResetDriver

namespace NspFormalization.PacketUniformMinority
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open TernaryObstructionTransport CanonicalCutOperations ActualCutForest
open CoordinateCharts CutGeometry PacketSwaps PacketStateTransport
open FinitaryOwnerTransport NativeSiteRecurrence Cslib.Complexity
open BooleanTerms PacketRelativeEnhancement
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (P : Packet A s) (o : X s)
variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)]
variable [∀ t, Countable (X t)] [Infinite (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : RecurrentRanks A)

omit [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)] [Infinite (X s)] in
/-- The state word obtained from the restricted packet is exactly the
    word used by the finite pin compiler. -/
theorem word_eq (E : Setoid (X s)) (hfloor : Refines (packetCut P) E) :
    word (PacketRealClass.packet P E o hfloor) (PacketRealClass.root E o) =
      localWord P E o := rfl

include hn hh hno hre in
/-- The induction step uses only actual smaller original invariant cuts. -/
theorem class_step (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (hfloor : Refines (packetCut P) E)
    (lower : ∀ D : Setoid (X s), ColourInvariant (A.colour s s) D →
      Refines (packetCut P) D → Refines D E → ¬ Refines E D →
      ClassRule P o D minority) : ClassRule P o E minority := by
  classical
  have hbase := packet_rule P o hh hno
  by_cases hbottom : Refines E (packetCut P)
  · obtain ⟨f,hf,hpin,hbits⟩ := hbase
    exact ⟨f,hf,hpin,fun z hz => hbits z (fun i => hbottom _ _ (hz i))⟩
  let ht := full_edge_transitive hh
  let hfree := StandardNonhard.obstructionFree hno hh
  obtain ⟨U,V,htr,hcommon,hread⟩ :=
    PacketRealClass.native_relative_transport P E o hfloor hE hn hh hno hre
  by_cases hp : TopCuts.Proper (PacketRealClass.localCut P E o hfloor false)
  · let D := PacketRealClass.effective P E o hfloor ht hE
    have hD := PacketRealClass.effective_invariant P E o hfloor ht hE
    have hDE := PacketRealClass.effective_refines P E o hfloor ht hE
    have hPD := PacketRealClass.packet_refines_effective P E o hfloor ht hE hfree
    have hstrict := PacketRealClass.effective_strict P E o hfloor ht hE hbottom hp
    have hiD := PacketRealClass.effective_infinite P E o hfloor ht hE hfree hbottom hp
    have habove := PacketRealClass.effective_floor P E o hfloor ht hE hfree
    have hproper : TopCuts.Proper D := by
      by_contra hall
      apply hstrict
      intro x y _
      by_contra hxy
      exact hall ⟨x,y,hxy⟩
    have hsmall := lower D hD hPD hDE hstrict
    have htrans := RelativeNativeTransport.class_trans
      (NativeBottomFamily.identityCoordinate (A := A) s) E hE o hh
    have hactual := actual (PacketRealClass.packet P E o hfloor) (PacketRealClass.root E o)
    have hrec := relative_recurrent (NativeBottomFamily.identityCoordinate (A := A) s)
      E hE o hn hh hno hre (localWord P E o)
    obtain ⟨j,hj,hc,hi,_⟩ := NativeBottomFamily.common_of_recurrentRanks hh hno hre
    obtain ⟨f,hf,hproj,hfi⟩ := PacketPinAlignment.projecting_common P o hj hc hi
    apply class_rule_of_alignment P o E hE hh hfloor D hD minority minority_idempotent hsmall
    intro _ M hM t htM
    exact family_alignment P E o hE D hD habove hproper hiD ht hfree hread htrans
      hactual hrec U V hf hproj hfi minority M hM t htM
  · apply class_rule_of_universal P o E hE hfloor _ minority hbase
    intro x y hxy
    exact (PacketRealClass.universal_kernel P E o hfloor ht hE hcommon hp x y).mpr hxy

include hn hh hno hre in
/-- Finite cut-height induction produces one actual ambient minority
    operation on every real class above the packet floor. -/
theorem class_minority : ∀ E : Setoid (X s),
    ColourInvariant (A.colour s s) E → Refines (packetCut P) E →
    ClassRule P o E minority := by
  classical
  have main : ∀ n : Nat, ∀ E : Setoid (X s),
      (RelativeResetDriver.cutColours (A := A) s E).card = n →
      ColourInvariant (A.colour s s) E → Refines (packetCut P) E →
      ClassRule P o E minority := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro E hcard hE hfloor
      apply class_step P o hn hh hno hre E hE hfloor
      intro D hD hPD hDE hstrict
      have hlt := RelativeResetDriver.strict_rank (A := A) s hD hDE hstrict
      rw [hcard] at hlt
      exact ih _ hlt D rfl hD hPD
  intro E hE hfloor
  exact main _ E rfl hE hfloor

include hn hh hno hre in
/-- The whole sort is the class of its universal cut. The resulting
    operation is a real sorted polymorphism with the global e/m table. -/
theorem native_uniform_minority : ∃ f : Operation X 3, ListPreserving A f ∧
    ∀ z : Triple (word P o), Hits (word P o) minority f z := by
  let E : Setoid (X s) := ⟨fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩⟩
  have hE : ColourInvariant (A.colour s s) E := fun _ _ _ _ _ => Iff.rfl
  obtain ⟨f,hf,_,hbits⟩ := class_minority P o hn hh hno hre E hE (fun _ _ _ => trivial)
  exact ⟨f,hf,fun z => hbits z (fun _ => trivial)⟩

end
end NspFormalization.PacketUniformMinority
