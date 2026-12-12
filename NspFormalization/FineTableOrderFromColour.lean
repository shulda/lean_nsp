import NspFormalization.NativeSiteRecurrence
import NspFormalization.FineCycleTriangle

namespace NspFormalization.FineTableOrderFromColour

open CutGeometry RankTransversal RankOrdered RankSigns FineCycleTriangle
open Cslib.Complexity

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable {s : S} {r : A.Colour s s}

/-- The composition of a fine colour with itself, in path order. -/
def twoStep (r : A.Colour s s) (x y : X s) : Prop :=
  ∃ z, A.colour s s x z = r ∧ A.colour s s z y = r

theorem twoStep_iff_sameSign (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (x y : X s) : twoStep r x y ↔ SameSign r (A.colour s s x y) := by
  constructor
  · rintro ⟨z,hxz,hzy⟩
    exact ⟨x,z,y,hxz,hzy,rfl⟩
  · rintro ⟨a,b,c,hab,hbc,hac⟩
    have hp : PairAlign (A.colour s s) :=
      ModuleFreeInjection.pair_align (StandardSortFactors.self_homogeneous (s := s) hom)
    obtain ⟨e,he₁,he₂,he⟩ := hp a c x y hac
    refine ⟨e b,?_,?_⟩
    · rw [← he₁,he,hab]
    · rw [← he₂,he,hbc]

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hom normal nonhard in
/-- The two-colour triangle witness identifies an ordered adjacent rank
    on the actual sort, with an ordered certificate in every parent class. -/
theorem ordered_rank_of_obstruction
    (hmono : Triangle A s s s r r r) (hcycle : NoDirectedTriangle (A := A) (s := s) (r := r)) :
    ∃ E H : Setoid (X s), ∃ h : Adjacent (A := A) E H,
      TopCuts.AboveFloor A s E ∧ RankColour E H r ∧ ∀ o, Nonempty (Data h o) := by
  have hne : r ≠ A.identity s := by
    intro hi
    obtain ⟨a,b,c,hab,hbc,hac⟩ := hmono
    have hd : A.colour s s a a = r := ((A.identity_iff s a a).mpr rfl).trans hi.symm
    have hc : A.converse s s r = r := (congrArg (A.converse s s) hd).symm.trans
      ((A.colour_converse s s a a).symm.trans hd)
    exact hcycle ⟨a,b,c,hab,hbc,hac.trans hc.symm⟩
  obtain ⟨E,H,h,hf,hr⟩ := NativeSiteRecurrence.rank_of_triangle hom nonhard hne hmono
  refine ⟨E,H,h,hf,hr,fun o => ?_⟩
  rcases RankRecurrent.rank_cases normal hom nonhard h o hf with hre | horder
  · exact (hcycle (RankRecurrent.mono_and_cyclic normal hom nonhard h o hf hre hr).2).elim
  · exact horder

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
include hom in
/-- Orient the true owner order along the witness colour. Its strict relation
    on real representatives is exactly the two-step colour relation. -/
theorem oriented_class {E H : Setoid (X s)} {h : Adjacent (A := A) E H} {o : X s}
    (D : Data h o) (hr : RankColour E H r) (hm : Triangle A s s s r r r) :
    ∃ O : LinearOrder (Quotient (lowerCut h.upper o E)),
      @NoMaxOrder _ O.toLT ∧ ∀ a b : Point h.upper o,
        @LT.lt _ O.toLT (Quotient.mk _ a) (Quotient.mk _ b) ↔ twoStep r a.val b.val := by
  obtain ⟨O,hread,_,_,hmax⟩ := common_order D hom hr
  let := O
  refine ⟨O,hmax,fun a b => ⟨fun hlt => ?_,fun hab => ?_⟩⟩
  · exact (twoStep_iff_sameSign hom a.val b.val).mpr ((hread a b).mp hlt).2
  · obtain ⟨c,hac,hcb⟩ := hab
    have h₁ := rank_edge h hr hac
    have h₂ := rank_edge h hr hcb
    let c' := ofClass h.upper o ⟨c,H.iseqv.trans (in_class a) h₁.1⟩
    have hac' : Quotient.mk (lowerCut h.upper o E) a < Quotient.mk _ c' :=
      (hread a c').mpr ⟨h₁.2,by change SameSign r (A.colour s s a.val c); rw [hac]; exact hm⟩
    have hcb' : Quotient.mk (lowerCut h.upper o E) c' < Quotient.mk _ b :=
      (hread c' b).mpr ⟨h₂.2,by change SameSign r (A.colour s s c b.val); rw [hcb]; exact hm⟩
    exact hac'.trans hcb'

include hom normal nonhard in
/-- The ordered comparison, parent cut and child cut of the witness rank
    are recovered by the three relation identities in the fine table. -/
theorem order_from_colour
    (hmono : Triangle A s s s r r r) (hcycle : NoDirectedTriangle (A := A) (s := s) (r := r)) :
    ∃ E H : Setoid (X s), ∃ h : Adjacent (A := A) E H,
      RankColour E H r ∧
      (∀ o, ∃ O : LinearOrder (Quotient (lowerCut h.upper o E)), ∀ a b : Point h.upper o,
        @LT.lt _ O.toLT (Quotient.mk _ a) (Quotient.mk _ b) ↔ twoStep r a.val b.val) ∧
      (∀ x y, H.r x y ↔ ∃ z, twoStep r x z ∧ twoStep r y z) ∧
      (∀ x y, E.r x y ↔ H.r x y ∧ ¬ (twoStep r x y ∨ twoStep r y x)) := by
  obtain ⟨E,H,h,_,hr,hD⟩ := ordered_rank_of_obstruction hom normal nonhard hmono hcycle
  have localOrder (o : X s) := oriented_class hom (Classical.choice (hD o)) hr hmono
  have parent {x y : X s} (hxy : twoStep r x y) : H.r x y := by
    obtain ⟨z,hxz,hzy⟩ := hxy
    exact H.iseqv.trans (rank_edge h hr hxz).1 (rank_edge h hr hzy).1
  refine ⟨E,H,h,hr,fun o => ?_,fun x y => ⟨fun hxy => ?_,fun hxy => ?_⟩,
    fun x y => ⟨fun hxy => ?_,fun hxy => ?_⟩⟩
  · obtain ⟨O,_,hread⟩ := localOrder o
    exact ⟨O,hread⟩
  · obtain ⟨O,hmax,hread⟩ := localOrder x
    let := O
    let := hmax
    let a := basePoint h.upper x
    let b := ofClass h.upper x ⟨y,hxy⟩
    let L := lowerCut h.upper x E
    obtain ⟨k,hk⟩ := exists_gt (max (Quotient.mk L a) (Quotient.mk L b))
    obtain ⟨c,rfl⟩ := Quotient.mk_surjective k
    exact ⟨c.val,(hread a c).mp ((le_max_left _ _).trans_lt hk),
      (hread b c).mp ((le_max_right _ _).trans_lt hk)⟩
  · obtain ⟨z,hxz,hyz⟩ := hxy
    exact H.iseqv.trans (parent hxz) (H.iseqv.symm (parent hyz))
  · have hxy' := h.refines x y hxy
    obtain ⟨O,_,hread⟩ := localOrder x
    let := O
    let a := basePoint h.upper x
    let b := ofClass h.upper x ⟨y,hxy'⟩
    have he : Quotient.mk (lowerCut h.upper x E) a = Quotient.mk _ b := Quotient.sound hxy
    refine ⟨hxy',fun ht => ?_⟩
    rcases ht with ht | ht
    · exact (ne_of_lt ((hread a b).mpr ht)) he
    · exact (ne_of_lt ((hread b a).mpr ht)) he.symm
  · obtain ⟨hxy,hn⟩ := hxy
    obtain ⟨O,_,hread⟩ := localOrder x
    let := O
    let a := basePoint h.upper x
    let b := ofClass h.upper x ⟨y,hxy⟩
    have he : Quotient.mk (lowerCut h.upper x E) a = Quotient.mk _ b :=
      le_antisymm (le_of_not_gt (fun h => hn (.inr ((hread b a).mp h))))
        (le_of_not_gt (fun h => hn (.inl ((hread a b).mp h))))
    have hab : (lowerCut h.upper x E).r a b := Quotient.exact he
    exact hab

end NspFormalization.FineTableOrderFromColour
