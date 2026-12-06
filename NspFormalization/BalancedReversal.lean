import NspFormalization.ReversalCode
import NspFormalization.ReversalCones
import NspFormalization.ReversalUniformity
import NspFormalization.ReversalClauseLayout

namespace NspFormalization.BalancedReversal
open ReversalMoves CutGeometry SelfSquares BipartiteComponents Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s t : S}

/-- The actual repeated-square component relation contains every edge of a
    colour admitting a transitive monochromatic triangle. -/
theorem edge_component (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    {r : A.Colour s s} (hm : Triangle A s s s r r r) {x y : X s}
    (hr : Edge r x y) : Connected (Edge r) x y := by
  obtain ⟨a,b,c,hab,hbc,hac⟩ := hm
  obtain ⟨g,_,hg⟩ := BinaryExtraction.full_edge_transitive hh s s (a,b) (x,y) (hab.trans hr.symm)
  have hx : g.forward s a = x := congrArg Prod.fst hg
  have hy : g.forward s b = y := congrArg Prod.snd hg
  apply Connected.step (z := g.forward s c)
  · rw [← hx]; exact (g.preserves _ _ _ _).trans hac
  · rw [← hy]; exact (g.preserves _ _ _ _).trans hbc

/-- All previously established movement premises imply uniformity of the
    actual signed readout on each component, without a rank identification. -/
theorem uniform (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    {r : A.Colour s s} {p q : A.Colour s t}
    (hm : Triangle A s s s r r r) (hc : Triangle A s s s r r (A.converse s s r))
    (hs : OutSquare r = InSquare r)
    (hpp : Menu p p r) (hqq : Menu q q r) (hpq : Menu p q r)
    (hbad : ¬ Menu p q (A.converse s s r)) (o : X s) :
    ReversalCode.Uniform (components (Edge r)) o r := by
  intro n f hf e d he hd hb
  have paths : ReversalUniformity.ConePaths (Edge r) :=
    ⟨fun _ _ _ hy hz => ReversalCones.outgoing hn hh hm hc hs hy hz,
      fun _ _ _ hy hz => ReversalCones.incoming hn hh hm hc hy hz⟩
  have moves : ReversalUniformity.MonotoneMoves (Edge r) (f s) :=
    ⟨head_monotone hn hh hpp hqq hpq hbad hf,fun x y z hm hs =>
      tail_monotone hn hh hpp hqq hpq hbad hf x y z hm (fun i => (hs i).symm)⟩
  have related (i : Fin n) : ReversalUniformity.Related (Edge r) (e i) (d i) := by
    by_cases h : Edge r (e i).1 (e i).2
    · have h' := (ReversalCode.bit_true (d i)).mp ((hb i).symm.trans ((ReversalCode.bit_true (e i)).mpr h))
      exact Or.inl ⟨h,h',(Connected.symm (he i).1).trans (hd i).1⟩
    · have h' := (ReversalCode.bit_false (d i)).mp ((hb i).symm.trans ((ReversalCode.bit_false (e i)).mpr h))
      exact Or.inr ⟨(he i).2.2.resolve_left h,(hd i).2.2.resolve_left h',
        (Connected.symm (he i).2.1).trans (hd i).2.1⟩
  exact ReversalCode.bit_congr (ReversalUniformity.uniform paths moves e d related)

/-- Balanced reversal in a native nonhard homogeneous normal template.
    Only the actual monochromatic triangles and equality of repeated
    squares are required from the self-colour geometry. -/
theorem reverse [Finite S] [DecidableEq S] [∀ u, Countable (X u)]
    [∀ u v', Finite (A.Colour u v')]
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    {r : A.Colour s s} {p q : A.Colour s t}
    (hm : Triangle A s s s r r r) (hc : Triangle A s s s r r (A.converse s s r))
    (hs : OutSquare r = InSquare r)
    (hpp : Menu p p r) (hqq : Menu q q r) (hpq : Menu p q r) :
    Menu p q (A.converse s s r) := by
  classical
  by_contra hbad
  have hne : r ≠ A.converse s s r := fun he => hbad (he ▸ hpq)
  obtain ⟨o,b,c,hab,hbc,hac⟩ := hm
  have hm' : Triangle A s s s r r r := ⟨o,b,c,hab,hbc,hac⟩
  have hid : r ≠ A.identity s := by
    intro h
    have he : o = b := (A.identity_iff _ _ _).mp (hab.trans h)
    subst b
    exact hne (hab.symm.trans ((A.colour_converse s s o o).trans (congrArg (A.converse s s) hab)))
  let E := components (Edge r)
  have hE : ColourInvariant (A.colour s s) E := left_colourInvariant r (BinaryExtraction.full_edge_transitive hh)
  have hrE (x y : X s) (h : Edge r x y) : E.r x y := edge_component hh hm' h
  have hu : ReversalCode.Uniform E o r := uniform hn hh hm' hc hs hpp hqq hpq hbad o
  have hcl : ReversalCode.Clause E o r p q :=
    ReversalClauseLayout.realize_clause_in_class hn hh hm' hc hid hpp hqq hpq E hrE o
  have hsound : ReversalCode.ClauseSound r p q := ReversalClauseLayout.no_all_forward hpq hbad
  exact ReversalCode.obstruction hE hrE hab hne hh hno hu hcl hsound

end NspFormalization.BalancedReversal
