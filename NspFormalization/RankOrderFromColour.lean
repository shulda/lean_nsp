import NspFormalization.RankSigns

namespace NspFormalization.RankOrderFromColour

open CutGeometry RankTransversal RankOrdered RankSigns

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable {s : S} {E H : Setoid (X s)} {h : Adjacent (A := A) E H}

/-- The square by directed composition, oriented by the prescribed colour. -/
def Before (p : A.Colour s s) (x y : X s) : Prop :=
  ∃ z, A.colour s s x z = p ∧ A.colour s s z y = p

theorem before_iff_same_sign
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (p : A.Colour s s) (x y : X s) :
    Before p x y ↔ SameSign p (A.colour s s x y) := by
  constructor
  · rintro ⟨z,hxz,hzy⟩
    exact ⟨x,z,y,hxz,hzy,rfl⟩
  · rintro ⟨a,z,b,haz,hzb,hab⟩
    obtain ⟨g,_,hg⟩ := BinaryExtraction.full_edge_transitive hh s s (a,b) (x,y) hab
    have ha : g.forward s a = x := congrArg Prod.fst hg
    have hb : g.forward s b = y := congrArg Prod.snd hg
    exact ⟨g.forward s z,by rw [← ha,g.preserves]; exact haz,
      by rw [← hb,g.preserves]; exact hzb⟩

include h in
theorem before_parent {p : A.Colour s s} (hp : RankColour E H p)
    {x y : X s} (hxy : Before p x y) : H.r x y := by
  obtain ⟨z,hxz,hzy⟩ := hxy
  exact H.iseqv.trans (rank_edge h hp hxz).1 (rank_edge h hp hzy).1

/-- The order on the selected actual quotient is read using only two
    consecutive edges of the chosen colour. -/
theorem order_from_colour {o : X s} (D : Data h o)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {p : A.Colour s s} (hp : RankColour E H p) :
    ∃ O : LinearOrder (Quotient (lowerCut h.upper o E)),
      (∀ a b : Point h.upper o,
        @LT.lt _ O.toLT (Quotient.mk (lowerCut h.upper o E) a)
          (Quotient.mk (lowerCut h.upper o E) b) ↔ Before p a.val b.val) ∧
      @DenselyOrdered _ O.toLT ∧ @NoMinOrder _ O.toLT ∧ @NoMaxOrder _ O.toLT := by
  obtain ⟨O,hread,hd,hmin,hmax⟩ := common_order D hh hp
  let : LinearOrder (Quotient (lowerCut h.upper o E)) := O
  let read (a : Point h.upper o) := Quotient.mk (lowerCut h.upper o E) a
  have hp' : SameSign p p := uniform_triangle D hh hp hp hp Iff.rfl Iff.rfl
  refine ⟨O,?_,hd,hmin,hmax⟩
  intro a b
  constructor
  · intro hab
    exact (before_iff_same_sign hh p a.val b.val).mpr ((hread a b).mp hab).2
  · rintro ⟨z,haz,hzb⟩
    let c : Point h.upper o :=
      ofClass h.upper o ⟨z,H.iseqv.trans (in_class a) (rank_edge h hp haz).1⟩
    have hc : c.val = z := rfl
    have hp₁ : read a < read c := by
      apply (hread a c).mpr
      rw [hc,haz]
      exact ⟨(rank_edge h hp haz).2,hp'⟩
    have hp₂ : read c < read b := by
      apply (hread c b).mpr
      rw [hc,hzb]
      exact ⟨(rank_edge h hp hzb).2,hp'⟩
    exact hp₁.trans hp₂

/-- The parent cut is the common-upper-bound relation of the colour square. -/
theorem parent_from_colour (make : ∀ o : X s, Nonempty (Data h o))
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {p : A.Colour s s} (hp : RankColour E H p) (x y : X s) :
    H.r x y ↔ ∃ z, Before p x z ∧ Before p y z := by
  constructor
  · intro hxy
    obtain ⟨D⟩ := make x
    obtain ⟨O,hread,_,_,hm⟩ := order_from_colour D hh hp
    let : LinearOrder (Quotient (lowerCut h.upper x E)) := O
    let : NoMaxOrder (Quotient (lowerCut h.upper x E)) := hm
    let a : Point h.upper x := basePoint h.upper x
    let b : Point h.upper x := ofClass h.upper x ⟨y,hxy⟩
    let read (a : Point h.upper x) := Quotient.mk (lowerCut h.upper x E) a
    obtain ⟨w,hw⟩ := exists_gt (max (read a) (read b))
    obtain ⟨c,rfl⟩ := Quotient.exists_rep w
    exact ⟨c.val,(hread a c).mp ((le_max_left _ _).trans_lt hw),
      (hread b c).mp ((le_max_right _ _).trans_lt hw)⟩
  · rintro ⟨z,hxz,hyz⟩
    exact H.iseqv.trans (before_parent (h := h) hp hxz) (H.iseqv.symm (before_parent (h := h) hp hyz))

/-- The child cut removes the two strict comparisons from the parent cut. -/
theorem child_from_colour (make : ∀ o : X s, Nonempty (Data h o))
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {p : A.Colour s s} (hp : RankColour E H p) (x y : X s) :
    E.r x y ↔ H.r x y ∧ ¬ Before p x y ∧ ¬ Before p y x := by
  have in_parent (hxy : H.r x y) :
      E.r x y ↔ ¬ Before p x y ∧ ¬ Before p y x := by
    obtain ⟨D⟩ := make x
    obtain ⟨O,hread,_,_,_⟩ := order_from_colour D hh hp
    let : LinearOrder (Quotient (lowerCut h.upper x E)) := O
    let a : Point h.upper x := basePoint h.upper x
    let b : Point h.upper x := ofClass h.upper x ⟨y,hxy⟩
    let read (a : Point h.upper x) := Quotient.mk (lowerCut h.upper x E) a
    constructor
    · intro he
      have hq : read a = read b := Quotient.sound he
      refine ⟨fun ha => ?_, fun hb => ?_⟩
      · have ht : read a < read b := (hread a b).mpr ha
        rw [← hq] at ht
        exact lt_irrefl _ ht
      · have ht : read b < read a := (hread b a).mpr hb
        rw [hq] at ht
        exact lt_irrefl _ ht
    · rintro ⟨hf,hb⟩
      rcases lt_trichotomy (read a) (read b) with hlt | he | hgt
      · exact (hf ((hread a b).mp hlt)).elim
      · change (lowerCut h.upper x E).r a b
        exact Quotient.exact he
      · exact (hb ((hread b a).mp hgt)).elim
  exact ⟨fun he => ⟨h.refines _ _ he,(in_parent (h.refines _ _ he)).mp he⟩,
    fun ⟨hh',hs⟩ => (in_parent hh').mpr hs⟩

end NspFormalization.RankOrderFromColour
