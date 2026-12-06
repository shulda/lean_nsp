import NspFormalization.RankOrdered

namespace NspFormalization.RankSigns
open CutGeometry RankTransversal RankOrdered PrimitiveAcyclicOrder
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}
variable {E H : Setoid (X s)} {h : Adjacent (A := A) E H} {o : X s}

/-- The cut membership of a realized rank colour is independent of its edge. -/
theorem rank_edge (h : Adjacent (A := A) E H) {p : A.Colour s s}
    (hp : RankColour E H p) {x y : X s} (hc : A.colour s s x y = p) :
    H.r x y ∧ ¬ E.r x y := by
  obtain ⟨a,b,hab,hh,he⟩ := hp
  exact ⟨(h.upper _ _ _ _ (hc.trans hab.symm)).mpr hh,
    fun e => he ((h.lower _ _ _ _ (hc.trans hab.symm)).mp e)⟩

theorem converse_rank {p : A.Colour s s} (hp : RankColour E H p) :
    RankColour E H (A.converse s s p) := by
  obtain ⟨a,b,hab,hh,he⟩ := hp
  exact ⟨b,a,(A.colour_converse s s a b).trans (congrArg (A.converse s s) hab),
    H.iseqv.symm hh,fun e => he (E.iseqv.symm e)⟩

/-- All rank triangles occur in every chosen exact fine transversal, and
    every such transversal triangle is an ambient triangle. -/
theorem triangle_iff (D : Data h o) (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {p q r : A.Colour s s} (hp : RankColour E H p) (hq : RankColour E H q)
    (hr : RankColour E H r) :
    Triangle A s s s p q r ↔ Triangle (RankOrderReadout.self D.M) () () () p q r := by
  constructor
  · rintro ⟨a,b,c,hab,hbc,hac⟩
    obtain ⟨g,hgo,hcol⟩ := BinarySections.pointAlign_of_homogeneous hh s a o
    have hb : H.r o (g b) := by
      rw [← hgo]
      exact (h.upper _ _ _ _ (hcol a b)).mpr (rank_edge h hp hab).1
    have hc : H.r o (g c) := by
      rw [← hgo]
      exact (h.upper _ _ _ _ (hcol a c)).mpr (rank_edge h hr hac).1
    let a' := basePoint h.upper o
    let b' := ofClass h.upper o ⟨g b,hb⟩
    let c' := ofClass h.upper o ⟨g c,hc⟩
    have hp' : (palette h.upper o).colour () () a' b' = p := by
      change A.colour s s o (g b) = p
      rw [← hgo,hcol,hab]
    have hq' : (palette h.upper o).colour () () b' c' = q := by
      change A.colour s s (g b) (g c) = q
      rw [hcol,hbc]
    have hr' : (palette h.upper o).colour () () a' c' = r := by
      change A.colour s s o (g c) = r
      rw [← hgo,hcol,hac]
    have sep₁ : ¬ (lowerCut h.upper o E).r a' b' := (rank_edge h hp hp').2
    have sep₂ : ¬ (lowerCut h.upper o E).r b' c' := (rank_edge h hq hq').2
    have sep₃ : ¬ (lowerCut h.upper o E).r a' c' := (rank_edge h hr hr').2
    obtain ⟨x,y,z,hx,hy,hz⟩ := TransversalCuts.real_triangle D.age sep₁ sep₂ sep₃
    exact ⟨x,y,z,hx.symm.trans hp',hy.symm.trans hq',hz.symm.trans hr'⟩
  · rintro ⟨x,y,z,hx,hy,hz⟩
    obtain ⟨a,b,c,ha,hb,hc,_⟩ := TransversalAge.lift_triple D.age x y z
    exact ⟨a.val,b.val,c.val,ha.trans hx,hb.trans hy,hc.trans hz⟩

/-- Forward membership of a realised colour in an ordered certificate is
    exactly the order comparison of any pair realising that colour. -/
theorem forward_iff (D : Data h o) {p : A.Colour s s} {x y : D.M.Point ()}
    (hp : D.M.colour () () x y = p) :
    D.Forward p ↔ @LT.lt _ D.order.toLT x y := by
  let : LinearOrder (D.M.Point ()) := D.order
  exact ⟨fun hf => PrimitiveAcyclicOrder.forward_reads (A := RankOrderReadout.self D.M)
    D.orderReads hf hp,fun hxy => ⟨x,y,hxy,hp⟩⟩

/-- Reversing a diversity colour reverses its actual order sign. -/
theorem converse_forward (D : Data h o) {p : A.Colour s s} (hp : RankColour E H p) :
    D.Forward (A.converse s s p) ↔ ¬ D.Forward p := by
  let : LinearOrder (D.M.Point ()) := D.order
  have hr : SelfSquares.Occurs (A := RankOrderReadout.self D.M) (s := ()) p :=
    (D.realized p (rank_ne_id hp)).mp hp
  have h := PrimitiveAcyclicOrder.forward_or_converse (A := RankOrderReadout.self D.M)
    D.orderReads hr (rank_ne_id hp)
  exact ⟨fun hc hf => h.2 ⟨hf,hc⟩,fun hn => h.1.resolve_left hn⟩

private theorem twice {p : A.Colour s s} (hp : RankColour E H p) :
    A.converse s s (A.converse s s p) = p := by
  obtain ⟨x,y,hxy,_,_⟩ := hp
  exact DiagramGlue.converse_twice ⟨x,y,hxy⟩

/-- Three colours of the same orientation form a legal transitive
    triangle, in either of the two orientations of the certificate. -/
theorem uniform_triangle (D : Data h o) (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {p q r : A.Colour s s} (hp : RankColour E H p) (hq : RankColour E H q)
    (hr : RankColour E H r) (hs : D.Forward p ↔ D.Forward q)
    (ht : D.Forward p ↔ D.Forward r) : Triangle A s s s p q r := by
  by_cases hf : D.Forward p
  · exact (triangle_iff D hh hp hq hr).mpr (D.free p q r hf (hs.mp hf) (ht.mp hf))
  · have hg := (converse_forward D hp).mpr hf
    have hq' := (converse_forward D hq).mpr (fun h => hf (hs.mpr h))
    have hr' := (converse_forward D hr).mpr (fun h => hf (ht.mpr h))
    have htri := (triangle_iff D hh (converse_rank hq) (converse_rank hp) (converse_rank hr)).mpr
      (D.free _ _ _ hq' hg hr')
    have hrev := htri.swap12.swap23.swap12
    simpa only [twice hp,twice hq,twice hr] using hrev

/-- A fixed rank colour determines the forward half by the actual ambient
    triangle table, independently of any selected upper class. -/
def SameSign (p q : A.Colour s s) : Prop := Triangle A s s s p p q

theorem same_sign_iff (D : Data h o) (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {p q : A.Colour s s} (hp : RankColour E H p) (hq : RankColour E H q) :
    SameSign p q ↔ (D.Forward p ↔ D.Forward q) := by
  constructor
  · intro ht
    obtain ⟨x,y,z,hx,hy,hz⟩ := (triangle_iff D hh hp hp hq).mp ht
    let : LinearOrder (D.M.Point ()) := D.order
    have hxy := forward_iff D hx
    have hyz := forward_iff D hy
    have hxz := forward_iff D hz
    constructor
    · intro h
      exact hxz.mpr ((hxy.mp h).trans (hyz.mp h))
    · intro h
      by_contra hn
      have hxy' : y < x := by
        have hn' : x ≠ y := fun he => rank_ne_id hp (hx.symm.trans ((D.M.identity_iff () x y).mpr he))
        exact (lt_or_gt_of_ne hn').resolve_left (fun ht => hn (hxy.mpr ht))
      have hyz' : z < y := by
        have hn' : y ≠ z := fun he => rank_ne_id hp (hy.symm.trans ((D.M.identity_iff () y z).mpr he))
        exact (lt_or_gt_of_ne hn').resolve_left (fun ht => hn (hyz.mpr ht))
      exact lt_asymm (hxz.mp h) (hyz'.trans hxy')
  · intro hs
    exact uniform_triangle D hh hp hp hq Iff.rfl hs

/-- The same sign test is identical in any two chosen class certificates,
    up to a global reversal of all signs. -/
theorem signs_agree (D : Data h o) {o' : X s} (D' : Data h o')
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {p q : A.Colour s s} (hp : RankColour E H p) (hq : RankColour E H q) :
    (D.Forward p ↔ D.Forward q) ↔ (D'.Forward p ↔ D'.Forward q) :=
  (same_sign_iff D hh hp hq).symm.trans (same_sign_iff D' hh hp hq)

/-- Each upper class has a dense endpoint-free order of its actual owners,
    oriented by the same prescribed realized fine colour. -/
theorem common_order (D : Data h o) (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {p : A.Colour s s} (hp : RankColour E H p) :
    ∃ O : LinearOrder (Quotient (lowerCut h.upper o E)),
      (∀ a b : Point h.upper o,
        @LT.lt _ O.toLT (Quotient.mk (lowerCut h.upper o E) a)
          (Quotient.mk (lowerCut h.upper o E) b) ↔
        ¬ E.r a.val b.val ∧ SameSign p (A.colour s s a.val b.val)) ∧
      @DenselyOrdered _ O.toLT ∧ @NoMinOrder _ O.toLT ∧ @NoMaxOrder _ O.toLT := by
  let : LinearOrder (Quotient (lowerCut h.upper o E)) := D.ownerOrder
  let : DenselyOrdered (Quotient (lowerCut h.upper o E)) := D.dense
  let : NoMinOrder (Quotient (lowerCut h.upper o E)) := D.noMin
  let : NoMaxOrder (Quotient (lowerCut h.upper o E)) := D.noMax
  have hread (a b : Point h.upper o) : Quotient.mk (lowerCut h.upper o E) a <
      Quotient.mk (lowerCut h.upper o E) b ↔ ¬ E.r a.val b.val ∧ D.Forward (A.colour s s a.val b.val) :=
    D.owner_lt a b
  have rk (a b : Point h.upper o) (he : ¬ E.r a.val b.val) : RankColour E H (A.colour s s a.val b.val) :=
    ⟨a.val,b.val,rfl,H.iseqv.trans (H.iseqv.symm (in_class a)) (in_class b),he⟩
  by_cases hf : D.Forward p
  · refine ⟨D.ownerOrder,?_,D.dense,D.noMin,D.noMax⟩
    intro a b
    rw [hread]
    constructor
    · rintro ⟨he,hq⟩
      exact ⟨he,(same_sign_iff D hh hp (rk a b he)).mpr ⟨fun _ => hq,fun _ => hf⟩⟩
    · rintro ⟨he,hs⟩
      exact ⟨he,((same_sign_iff D hh hp (rk a b he)).mp hs).mp hf⟩
  · let Q := Quotient (lowerCut h.upper o E)
    let O : LinearOrder Q := strictOrder (fun a b : Q => b < a)
      ⟨lt_irrefl,fun {_ _ _} h₁ h₂ => h₂.trans h₁⟩ (fun a b => by
        rcases lt_trichotomy a b with ht|ht|ht
        · exact Or.inr (Or.inr ht)
        · exact Or.inl ht
        · exact Or.inr (Or.inl ht))
    refine ⟨O,?_,⟨?_⟩,⟨?_⟩,⟨?_⟩⟩
    · intro a b
      change @LT.lt Q D.ownerOrder.toLT (Quotient.mk (lowerCut h.upper o E) b) (Quotient.mk (lowerCut h.upper o E) a) ↔ _
      rw [hread]
      constructor
      · rintro ⟨he,hq⟩
        have he' : ¬ E.r a.val b.val := fun h => he (E.iseqv.symm h)
        have hc : D.Forward (A.converse s s (A.colour s s a.val b.val)) := by
          rw [← A.colour_converse]; exact hq
        have hn := (converse_forward D (rk a b he')).mp hc
        exact ⟨he',(same_sign_iff D hh hp (rk a b he')).mpr ⟨fun h => (hf h).elim,fun h => (hn h).elim⟩⟩
      · rintro ⟨he,hs⟩
        have hn := fun hq => hf (((same_sign_iff D hh hp (rk a b he)).mp hs).mpr hq)
        refine ⟨fun h => he (E.iseqv.symm h),?_⟩
        rw [A.colour_converse]
        exact (converse_forward D (rk a b he)).mpr hn
    · intro a b hab
      obtain ⟨c,hbc,hca⟩ := @exists_between Q D.ownerOrder.toLT D.dense b a hab
      exact ⟨c,hca,hbc⟩
    · intro a
      obtain ⟨b,hb⟩ := @exists_gt Q D.ownerOrder.toLT D.noMax a
      exact ⟨b,hb⟩
    · intro a
      obtain ⟨b,hb⟩ := @exists_lt Q D.ownerOrder.toLT D.noMin a
      exact ⟨b,hb⟩

end NspFormalization.RankSigns
