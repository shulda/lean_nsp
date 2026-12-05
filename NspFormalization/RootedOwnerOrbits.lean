import NspFormalization.TopCuts
import NspFormalization.PacketSquares
import NspFormalization.StandardSortFactors

namespace NspFormalization.RootedOwnerOrbits
open Cslib.Complexity BinaryExtraction CutGeometry RootedSquares PacketSwaps
open RootedCopy
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)]
variable {J : S → Type v} (g : Assignment J X) {s : S}

/-- Every realized colour outside a cut above the bottom matching has
    arbitrarily long fine monochromatic lines. This uses the local
    injection on the real sort or its single owner sort, rather than a
    mixed quotient representation. -/
theorem lines_outside [Countable (X s)] [Infinite (X s)]
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (E : Setoid (X s)) (floor : TopCuts.AboveFloor A s E) (o x : X s) (hox : ¬ E.r o x)
    (n : Nat) : ∃ f : Fin n → X s, RootedGrid.MonoLine (A := A) (A.colour s s o x) f := by
  classical
  have hid : A.colour s s o x ≠ A.identity s := by
    intro he
    exact hox (((A.identity_iff s o x).mp he) ▸ E.iseqv.refl o)
  by_cases hm : ∃ F : Setoid (X s), ColourInvariant (A.colour s s) F ∧ TwoPointClasses F
  · obtain ⟨F,hF,hTwo⟩ := hm
    let he := full_edge_transitive hh
    let hno := StandardNonhard.no_nae h (fun _ => relocates_of_homogeneous hh)
    let P := Packet.ofCut hTwo hF he o
    have href : Refines P.setoid E := fun a b h => floor F hF hTwo a b
      ((Packet.ofCut_domain_iff hTwo hF he o a b).mp h)
    have hmate : A.colour s s o x ≠ P.m := by
      intro hm
      exact hox (href o x (Or.inr ((P.reads o x).mp hm)))
    let p : P.External := ⟨A.colour s s o x,hid,hmate⟩
    obtain ⟨f,hf,_,hi⟩ := StandardSortFactors.owner_injection P he hno hh hn h
    exact PacketSquares.external_monoLine P he hno hf hi hn (p := p) ⟨o,x,rfl⟩ n
  · obtain ⟨f,hf,_,hi⟩ := StandardSortFactors.self_injection hh hn (fun F hF hTwo => hm ⟨F,hF,hTwo⟩) h
    obtain ⟨l,hl⟩ := SelfSquares.monoLine_three (A := StandardSortFactors.selfPalette A s) hf hi ⟨o,x,rfl⟩
    exact RootedGrid.monoLine_of_triangle hn hid hl n

/-- A finite actual owner orbit over a finite real frame is a singleton
    for every invariant cut above the matching floor. All line premises
    are discharged by native nonhardness. -/
theorem finite_owner_orbit_singleton [Countable (X s)] [Infinite (X s)]
    (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (floor : TopCuts.AboveFloor A s E) (o : X s)
    [Finite (OwnerOrbit (A := A) g E o)] :
    ∀ x, SameRoot (A := A) g x o → E.r o x := by
  apply RootedCopy.finite_owner_orbit_singleton g E hE o hJ hn hh
  intro x _ hox n
  exact lines_outside hn hh h E floor o x hox n

/-- In particular every actual automorphism fixing the frame fixes the
    owner value of the target, whenever its owner orbit is finite. -/
theorem owner_fixed [Countable (X s)] [Infinite (X s)]
    (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (floor : TopCuts.AboveFloor A s E) (o : X s)
    [Finite (OwnerOrbit (A := A) g E o)] (a : Relabelling A)
    (ha : ∀ r j, a.forward r (g r j) = g r j) :
    Quotient.mk E (a.forward s o) = Quotient.mk E o := by
  apply Quotient.sound
  apply E.iseqv.symm
  apply finite_owner_orbit_singleton g hJ hn hh h E hE floor o
  intro r j
  calc
    A.colour r s (g r j) (a.forward s o) = A.colour r s (a.forward r (g r j)) (a.forward s o) := by rw [ha]
    _ = A.colour r s (g r j) o := a.preserves r s _ _

end NspFormalization.RootedOwnerOrbits
