import NspFormalization.ResetCommonMenu
import NspFormalization.ResetFrameFold
import NspFormalization.HiddenSpokeRepresentatives

namespace NspFormalization.NativeResetAlignment
open BinaryExtraction CutGeometry CoordinateCharts RelativeOperations RootedSquares
universe u v w y
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {s : S} {E F : Setoid (X s)}
variable [∀ t r, Finite (A.Colour t r)]
variable (hE : ColourInvariant (A.colour s s) E)
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)
variable (C : ∀ t, A.Colour t t → Prop) (copies : ∀ t, MixedSpokeSquares.Copies f (C t))

include hE hn hh hf hc copies in
/-- The actual dominant representatives and their preservation supply the
    finite-frame alignment interface, given a common internal menu colour. -/
theorem align_of_common {d : A.Colour s s} (hd : OneSidedSpokes.Internal (A := A) E F d)
    (common : ∀ t (p q : A.Colour s t),
      DominantSpokeLifts.Dominant E (C s) (C t) p →
      DominantSpokeLifts.Dominant E (C s) (C t) q → OneSidedSpokes.Lift E p q →
      OneSidedSpokes.Menu E F p q d) : HiddenSpokeRepresentatives.Aligns A E := by
  intro J g hJ x y hrecord
  have ht := full_edge_transitive (A := A) hh
  apply ResetFrameFold.alignment g hE hf hJ hn hh
    (fun t p => DominantSpokeLifts.Dominant E (C s) (C t) p) _ _ x y hrecord hd common
  · intro o t j
    exact DominantSpokeLifts.exists_representative hE ht hf hc (copies s) (copies t) o (g t j)
  · intro t a b z hab h
    have hl : OneSidedSpokes.Lift E (A.colour s t a z) (A.colour s t b z) := ⟨a,b,z,hab,rfl,rfl⟩
    rcases h with hp | hq
    · exact DominantSpokeLifts.output_dominant hE ht hf hc (copies s) (copies t) hp hl
    · exact DominantSpokeLifts.output_dominant_right hE ht hf hc (copies s) (copies t) hq (OneSidedSpokes.symm hl)

section Coordinate
variable {Y : S → Type y} {B : ∀ t, Palette Unit (fun _ => Y t)}
variable (Q : ∀ t, Coordinate A t (B t))

/-- The precise relative height-induction input on a single actual owner class. -/
def RotationTables (F E : Setoid (X s)) (K : Setoid (Y s)) (o : X s) (cl : AmbientClone A) : Prop :=
  ∀ a b, OneSidedSpokes.Internal (A := A) E F a → OneSidedSpokes.Internal (A := A) E F b → a ≠ b →
    ∃ d, (d = a ∨ d = b) ∧ ∃ h : Operation (fun _ : Unit => CutClass K ((Q s).value o)) 3,
      ((Q s).classChart K ((Q s).value o)).Local cl h ∧
      ∀ x y : Fin 3 → CutClass K ((Q s).value o),
        ResetThreeTests.Rotations ((Q s).read a) ((Q s).read b)
          (fun i => (B s).colour () () (x i).val (y i).val) →
        (B s).colour () () (h () x).val (h () y).val = (Q s).read d

include hE hn hh hf hc in
/-- Native RESET on actual owner coordinates. No mixed-menu coverage,
    simultaneous representative selection, or quotient homogeneity is
    assumed. The local relative rotation tables are the inductive input. -/
theorem reset (hi : ∀ t, Function.Injective ((Q t).induced f ()))
    (hF : ∀ x y : X s, F.r x y ↔ (Q s).value x = (Q s).value y)
    (K : Setoid (Y s)) (hK : ∀ x y : X s, E.r x y ↔ K.r ((Q s).value x) ((Q s).value y))
    (o : X s) (hne : ∃ r, OneSidedSpokes.Internal (A := A) E F r)
    (hinj : ∀ a b, OneSidedSpokes.Internal (A := A) E F a → OneSidedSpokes.Internal (A := A) E F b →
      (Q s).read a = (Q s).read b → a = b)
    (cl : AmbientClone A) (rot : RotationTables Q F E K o cl) :
    HiddenSpokeRepresentatives.Aligns A E := by
  have ht := full_edge_transitive (A := A) hh
  obtain ⟨d,hd,hcommon⟩ := ResetCommonMenu.coordinate_common hE ht Q o hf hc hi hF K hK hne hinj cl rot
  exact align_of_common hE hn hh hf hc (fun t c => (Q t).read c ≠ (B t).identity ())
    (fun t => MixedSpokeSquares.coordinate_copies (Q t) hf (hi t)) hd hcommon

end Coordinate

omit [∀ t r, Finite (A.Colour t r)] in
/-- The actual two-point packet readout distinguishes all external fine
    colours, including the internal external colours of any higher cut. -/
theorem packet_read_injective (P : PacketSwaps.Packet A s) {a b : A.Colour s s}
    (ha : OneSidedSpokes.Internal (A := A) E P.setoid a)
    (hb : OneSidedSpokes.Internal (A := A) E P.setoid b)
    (h : P.read a = P.read b) : a = b := by
  obtain ⟨x,y,_,hnx,hxa⟩ := ha
  obtain ⟨z,w,_,hnz,hzb⟩ := hb
  have ha' : a ≠ P.m := by
    intro h'
    exact hnx (Or.inr ((P.reads x y).mp (hxa.trans h')))
  have hb' : b ≠ P.m := by
    intro h'
    exact hnz (Or.inr ((P.reads z w).mp (hzb.trans h')))
  exact (P.fine_read a ha').symm.trans ((congrArg P.fine h).trans (P.fine_read b hb'))

end NspFormalization.NativeResetAlignment
