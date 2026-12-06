import NspFormalization.RankRecurrent

namespace NspFormalization.RecurrentRankSquares
open CutGeometry SelfSquares TopCuts RankOrdered BinaryExtraction PacketSwaps RootedGrid
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] [Infinite (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
include hn hh hno

/-- Actual fine repeated squares of any realized colour crossing a cut
    above the matching floor coincide. Only a single sort or its actual
    packet owners is used in the injection argument. -/
theorem squares_equal {E : Setoid (X s)} (floor : AboveFloor A s E)
    {r : A.Colour s s} {x y : X s} (hr : A.colour s s x y = r) (hout : ¬ E.r x y) :
    OutSquare r = InSquare r := by
  classical
  by_cases hm : ∃ F : Setoid (X s), ColourInvariant (A.colour s s) F ∧ TwoPointClasses F
  · obtain ⟨F,hF,hTwo⟩ := hm
    let o : X s := Infinite.natEmbedding (X s) 0
    let he := full_edge_transitive hh
    let hna := StandardNonhard.no_nae hno (fun _ => relocates_of_homogeneous hh)
    let P := Packet.ofCut hTwo hF he o
    have href : Refines P.setoid E := fun a b h => floor F hF hTwo a b
      ((Packet.ofCut_domain_iff hTwo hF he o a b).mp h)
    have hid : r ≠ A.identity s := fun h => hout (((A.identity_iff s x y).mp (hr.trans h)) ▸ E.iseqv.refl x)
    have hmate : r ≠ P.m := fun h => hout (href x y (Or.inr ((P.reads x y).mp (hr.trans h))))
    let p : P.External := ⟨r,hid,hmate⟩
    obtain ⟨f,hf,hc,hi⟩ := StandardSortFactors.owner_injection P he hna hh hn hno
    have ha := ModuleFreeInjection.pair_align (OwnerQuotient.homogeneous P he hna hh)
    exact PacketSquares.external_squares_equal P he hna hf hc hi ha (p := p) ⟨x,y,hr⟩
  · obtain ⟨f,hf,hc,hi⟩ := StandardSortFactors.self_injection hh hn (fun F hF hTwo => hm ⟨F,hF,hTwo⟩) hno
    have ha := ModuleFreeInjection.pair_align (StandardSortFactors.self_homogeneous hh (s := s))
    exact SelfSquares.squares_equal hf hc hi ha ⟨x,y,hr⟩

/-- The recurrent rank supplies all three structural inputs used by the
    balanced reversal argument, with no global owner-quotient premise. -/
theorem inputs {E H : Setoid (X s)} (h : RankTransversal.Adjacent (A := A) E H)
    (o : X s) (floor : AboveFloor A s E) (hre : RankRecurrent.Recurrent (A := A) E H)
    {r : A.Colour s s} (hr : RankColour E H r) :
    Triangle A s s s r r r ∧ Triangle A s s s r r (A.converse s s r) ∧
      OutSquare r = InSquare r := by
  obtain ⟨hm,hc⟩ := RankRecurrent.mono_and_cyclic hn hh hno h o floor hre hr
  obtain ⟨x,y,hxy,_,hne⟩ := hr
  exact ⟨hm,hc,squares_equal hn hh hno floor hxy hne⟩

end NspFormalization.RecurrentRankSquares
