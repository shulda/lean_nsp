import NspFormalization.RecurrentRankSquares
import NspFormalization.BalancedReversal

namespace NspFormalization.RankBalancedReversal
open CutGeometry TopCuts RankTransversal RankOrdered ReversalMoves Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s t : S}
variable [Finite S] [DecidableEq S] [∀ u w, Finite (A.Colour u w)] [∀ u, Countable (X u)]
variable [Infinite (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {E H : Setoid (X s)} (h : Adjacent (A := A) E H)
variable (o : X s) (floor : AboveFloor A s E) (hre : RankRecurrent.Recurrent (A := A) E H)
include hn hh hno h o floor hre

/-- Actual recurrent-rank balanced reversal, for arbitrary parallel fine
    spokes, including mixed sorts and matching packets. -/
theorem reverse {r : A.Colour s s} (hr : RankColour E H r)
    {p q : A.Colour s t} (hpp : Menu p p r) (hqq : Menu q q r) (hpq : Menu p q r) :
    Menu p q (A.converse s s r) := by
  obtain ⟨hm,hc,hs⟩ := RecurrentRankSquares.inputs hn hh hno h o floor hre hr
  exact BalancedReversal.reverse hn hh hno hm hc hs hpp hqq hpq

/-- Swapping the two states retains membership of the given recurrent
    rank colour whenever both repeated menus admit it. -/
theorem menu_swap_iff {r : A.Colour s s} (hr : RankColour E H r)
    {p q : A.Colour s t} (hpp : Menu p p r) (hqq : Menu q q r) :
    Menu p q r ↔ Menu q p r := by
  constructor
  · intro hm
    obtain ⟨a,b,c,hab,hb,ha⟩ := reverse hn hh hno h o floor hre hr hpp hqq hm
    obtain ⟨x,y,hxy,_,_⟩ := hr
    have hinv : A.converse s s (A.converse s s r) = r := by
      rw [← hxy,← A.colour_converse s s x y,← A.colour_converse s s y x]
    exact ⟨b,a,c,(A.colour_converse s s a b).trans ((congrArg (A.converse s s) hab).trans hinv),ha,hb⟩
  · intro hm
    obtain ⟨a,b,c,hab,hb,ha⟩ := reverse hn hh hno h o floor hre hr hqq hpp hm
    obtain ⟨x,y,hxy,_,_⟩ := hr
    have hinv : A.converse s s (A.converse s s r) = r := by
      rw [← hxy,← A.colour_converse s s x y,← A.colour_converse s s y x]
    exact ⟨b,a,c,(A.colour_converse s s a b).trans ((congrArg (A.converse s s) hab).trans hinv),ha,hb⟩

end NspFormalization.RankBalancedReversal
