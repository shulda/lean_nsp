import NspFormalization.ReversalMoves
import NspFormalization.SelfSquares

namespace NspFormalization.ReversalClauseLayout
open ReversalMoves SelfSquares OwnerQuotient
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s t : S}

abbrev SignedColour (r c : A.Colour s s) : Prop := c = r ∨ c = A.converse s s r

/-- The two actual monochromatic triangles give every sign pattern. -/
theorem signed_triangle {r a b c : A.Colour s s}
    (hm : Triangle A s s s r r r) (hc : Triangle A s s s r r (A.converse s s r))
    (ha : SignedColour r a) (hb : SignedColour r b) (hd : SignedColour r c) : Triangle A s s s a b c := by
  obtain ⟨u,v,w,huv,hvw,huw⟩ := hm
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := hc
  have inv := DiagramGlue.converse_twice (A := A) (s := s) ⟨u,v,huv⟩
  have rev {a b : X s} (h : Edge r a b) : Edge (A.converse s s r) b a :=
    (A.colour_converse s s a b).trans (congrArg (A.converse s s) h)
  have hzx : Edge r z x := (A.colour_converse s s x z).trans ((congrArg (A.converse s s) hxz).trans inv)
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hd with rfl|rfl
  · exact ⟨u,v,w,huv,hvw,huw⟩
  · exact ⟨x,y,z,hxy,hyz,hxz⟩
  · exact ⟨u,w,v,huw,rev hvw,huv⟩
  · exact ⟨v,w,u,hvw,rev huw,rev huv⟩
  · exact ⟨v,u,w,rev huv,huw,hvw⟩
  · exact ⟨w,u,v,rev huw,huv,rev hvw⟩
  · exact ⟨z,y,x,rev hyz,rev hxy,hzx⟩
  · exact ⟨w,v,u,rev hvw,rev huv,rev huw⟩

/-- Arbitrary finite signed diagrams follow from the ordinary triangle
    criterion, independently of primitivity or recurrence of other colours. -/
theorem realize_signed (hn : ∀ J : S → Type v, TriangleNormal A J)
    {r : A.Colour s s} (hm : Triangle A s s s r r r) (hc : Triangle A s s s r r (A.converse s s r))
    (hne : r ≠ A.identity s) {I : Type v} [Finite I] (d : I → I → A.Colour s s)
    (hdiag : ∀ i, d i i = A.identity s) (hconv : ∀ i j, d j i = A.converse s s (d i j))
    (hs : ∀ i j, i ≠ j → SignedColour r (d i j)) :
    ∃ f : I → X s, Function.Injective f ∧ ∀ i j, A.colour s s (f i) (f j) = d i j := by
  classical
  obtain ⟨a,b,c,hab,hbc,hac⟩ := hm
  have hm : Triangle A s s s r r r := ⟨a,b,c,hab,hbc,hac⟩
  have hr : Occurs r := ⟨a,b,hab⟩
  have rev := (A.colour_converse s s a b).trans (congrArg (A.converse s s) hab)
  have pairs (i j : I) : ∃ x y : X s, A.colour s s x y = d i j := by
    by_cases h : i = j
    · subst j; exact ⟨a,a,((A.identity_iff _ _ _).mpr rfl).trans (hdiag i).symm⟩
    · rcases hs i j h with h | h
      · exact ⟨a,b,hab.trans h.symm⟩
      · exact ⟨b,a,rev.trans h.symm⟩
  have tr (i j k : I) : Triangle A s s s (d i j) (d j k) (d i k) := by
    by_cases hij : i = j
    · subst j
      obtain ⟨x,y,hxy⟩ := pairs i k
      exact ⟨x,x,y,((A.identity_iff _ _ _).mpr rfl).trans (hdiag _).symm,hxy,hxy⟩
    by_cases hjk : j = k
    · subst k
      obtain ⟨x,y,hxy⟩ := pairs i j
      exact ⟨x,y,y,hxy,((A.identity_iff _ _ _).mpr rfl).trans (hdiag _).symm,hxy⟩
    by_cases hik : i = k
    · subst k
      obtain ⟨x,y,hxy⟩ := pairs i j
      exact ⟨x,y,x,hxy,(A.colour_converse s s x y).trans ((congrArg (A.converse s s) hxy).trans (hconv i j).symm),
        ((A.identity_iff _ _ _).mpr rfl).trans (hdiag _).symm⟩
    exact signed_triangle hm hc (hs i j hij) (hs j k hjk) (hs i k hik)
  have hne' : A.converse s s r ≠ A.identity s := by
    intro h
    have he := (A.identity_iff s b a).mp (rev.trans h)
    exact hne (hab.symm.trans ((A.identity_iff _ _ _).mpr he.symm))
  let J := Only s I
  let lab : Labels A J := onlyLabels d
  have hadm : Admissible A lab := by
    refine ⟨?_,?_,?_⟩
    · rintro u ⟨i,⟨⟨hu⟩⟩⟩; subst u; exact hdiag i
    · rintro u v ⟨i,⟨⟨hu⟩⟩⟩ ⟨j,⟨⟨hv⟩⟩⟩; subst u; subst v; exact hconv i j
    · rintro u v w ⟨i,⟨⟨hu⟩⟩⟩ ⟨j,⟨⟨hv⟩⟩⟩ ⟨k,⟨⟨hw⟩⟩⟩
      subst u; subst v; subst w; exact tr i j k
  have hsep : Separates A lab := by
    rintro u ⟨i,⟨⟨hu⟩⟩⟩ ⟨j,⟨⟨hv⟩⟩⟩
    subst u
    change d i j = A.identity s ↔ ((i,⟨⟨rfl⟩⟩) : Only s I s) = (j,⟨⟨hv⟩⟩)
    refine ⟨fun h => ?_,fun h => ?_⟩
    · have he : i = j := by
        by_contra hn'
        rcases hs i j hn' with h'|h'
        · exact hne (h'.symm.trans h)
        · exact hne' (h'.symm.trans h)
      subst j; rfl
    · have he : i = j := congrArg Prod.fst h
      subst j; exact hdiag i
  let : Fintype I := Fintype.ofFinite I
  have hJ : FiniteFamily J := by
    apply only_finite (I := fun _ : Unit => I)
    exact ⟨Finset.univ.toList.map (fun i : I => ⟨(),i⟩),by rintro ⟨⟨⟩,i⟩; simp⟩
  obtain ⟨f,hf⟩ := hn J lab hJ hadm hsep
  refine ⟨fun i => f s (slot I i),?_,fun i j => hf s s (slot I i) (slot I j)⟩
  intro i j he
  have h := (hsep s (slot I i) (slot I j)).mp ((hf s s (slot I i) (slot I j)).symm.trans ((A.identity_iff _ _ _).mpr he))
  exact congrArg Prod.fst h

/-- State false means q, state true means p. The change occurs at k. -/
def state (k : Fin 3) (i : Fin 4) : Bool := decide (k.val < i.val)

def positive (k : Fin 3) (w : Fin 3 → Bool) (i j : Fin 4) : Bool :=
  if state k i = state k j then
    if h : i.val < 3 then if j.val = i.val + 1 then w ⟨i.val,h⟩ else true else true
  else false

theorem adjacent (k : Fin 3) (w : Fin 3 → Bool) (hk : w k = false) (i : Fin 3) :
    positive k w i.castSucc i.succ = w i := by
  by_cases he : i = k
  · subst i; simp [positive,state,hk]
  · have hs : state k i.castSucc = state k i.succ := by
      simp only [state,Fin.val_castSucc,Fin.val_succ,decide_eq_decide]
      have hn : i.val ≠ k.val := fun h => he (Fin.ext h)
      omega
    simp [positive,hs,i.isLt]

noncomputable def label (r : A.Colour s s) (k : Fin 3) (w : Fin 3 → Bool) (i j : Fin 4) : A.Colour s s :=
  if i = j then A.identity s else if i < j then
    if positive k w i j then r else A.converse s s r
  else if positive k w j i then A.converse s s r else r

/-- A non-all-forward word has an actual anchored signed path. All four
    path points have signed pairs, the first is in q and the last in p. -/
theorem realize_clause (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    {r : A.Colour s s} {p q : A.Colour s t}
    (hm : Triangle A s s s r r r) (hc : Triangle A s s s r r (A.converse s s r))
    (hne : r ≠ A.identity s) (hpp : Menu p p r) (hqq : Menu q q r) (hpq : Menu p q r)
    (w : Fin 3 → Bool) (hw : ∃ k, w k = false) :
    ∃ x : Fin 4 → X s, ∃ a : X t,
      (∀ i j, i ≠ j → Edge r (x i) (x j) ∨ Edge r (x j) (x i)) ∧
      (∀ i, State p (x i) a ∨ State q (x i) a) ∧ State q (x 0) a ∧ State p (x 3) a ∧
      ∀ i : Fin 3, if w i then Edge r (x i.castSucc) (x i.succ) else Edge r (x i.succ) (x i.castSucc) := by
  classical
  obtain ⟨k,hk⟩ := hw
  obtain ⟨u,v,z,huv,hvz,huz⟩ := hm
  have hm : Triangle A s s s r r r := ⟨u,v,z,huv,hvz,huz⟩
  have inv := DiagramGlue.converse_twice (A := A) (s := s) ⟨u,v,huv⟩
  let d (i j : ULift.{v} (Fin 4)) := label r k w i.down j.down
  have hd : ∀ i, d i i = A.identity s := by intro i; simp [d,label]
  have hid : A.converse s s (A.identity s) = A.identity s := by
    have he := (A.identity_iff s u u).mpr rfl
    rw [← he,← A.colour_converse]
  have hconv : ∀ i j, d j i = A.converse s s (d i j) := by
    rintro ⟨i⟩ ⟨j⟩
    rcases lt_trichotomy i j with hij|he|hji
    · simp [d,label,ne_of_lt hij,ne_of_gt hij,hij,not_lt_of_ge hij.le]; split <;> simp [inv]
    · subst j; simp [d,label,hid]
    · simp [d,label,ne_of_lt hji,ne_of_gt hji,hji,not_lt_of_ge hji.le]; split <;> simp [inv]
  have hs : ∀ i j, i ≠ j → SignedColour r (d i j) := by
    rintro ⟨i⟩ ⟨j⟩ h
    have hn' : i ≠ j := fun he => h (congrArg ULift.up he)
    simp only [d,label,hn',ite_false,SignedColour]
    split <;> split <;> simp
  obtain ⟨f,_,hf⟩ := realize_signed hn hm hc hne d hd hconv hs
  let x (i : Fin 4) := f ⟨i⟩
  let c (i : Fin 4) : A.Colour s t := if state k i then p else q
  have menu_diag (i : Fin 4) : Menu (c i) (c i) (A.identity s) := by
    cases h : state k i
    · obtain ⟨b,e,a,_,_,hb⟩ := hqq
      simpa [c,h] using (show Menu q q (A.identity s) from ⟨b,b,a,(A.identity_iff _ _ _).mpr rfl,hb,hb⟩)
    · obtain ⟨b,e,a,_,_,hb⟩ := hpp
      simpa [c,h] using (show Menu p p (A.identity s) from ⟨b,b,a,(A.identity_iff _ _ _).mpr rfl,hb,hb⟩)
  have menu_lt (i j : Fin 4) (hij : i < j) : Menu (c i) (c j) (label r k w i j) := by
    simp only [label,ne_of_lt hij,ite_false,hij,ite_true]
    cases hi : state k i <;> cases hj : state k j
    · simp only [c,hi,hj,Bool.false_eq_true,ite_false]
      split
      · exact hqq
      · exact hqq.swap12
    · have hpos : positive k w i j = false := by simp [positive,hi,hj]
      simpa [c,hi,hj,hpos] using hpq.swap12
    · have h1 : k.val < i.val := of_decide_eq_true hi
      have h2 : ¬ k.val < j.val := of_decide_eq_false hj
      omega
    · simp only [c,hi,hj,ite_true]
      split
      · exact hpp
      · exact hpp.swap12
  have menus (i j : Fin 4) : Menu (c i) (c j) (A.colour s s (x i) (x j)) := by
    change Menu (c i) (c j) (A.colour s s (f ⟨i⟩) (f ⟨j⟩))
    rw [hf]
    change Menu (c i) (c j) (label r k w i j)
    rcases lt_trichotomy i j with h|he|h
    · exact menu_lt i j h
    · subst j; simpa [label] using menu_diag i
    · have hv := hconv ⟨j⟩ ⟨i⟩
      change label r k w i j = A.converse s s (label r k w j i) at hv
      rw [hv]; exact (menu_lt j i h).swap12
  obtain ⟨a,ha⟩ := attach hn hh (fun i : ULift.{v} (Fin 4) => x i.down)
    (fun i => c i.down) (fun i j => menus i.down j.down)
  have read (i : Fin 4) : State (c i) (x i) a := ha ⟨i⟩
  refine ⟨x,a,?_,?_,?_,?_,?_⟩
  · intro i j h
    have h' : (⟨i⟩ : ULift.{v} (Fin 4)) ≠ ⟨j⟩ := fun he => h (congrArg ULift.down he)
    rcases hs ⟨i⟩ ⟨j⟩ h' with he|he
    · exact Or.inl ((hf _ _).trans he)
    · have hcol : A.colour s s (x i) (x j) = A.converse s s r := (hf _ _).trans he
      exact Or.inr ((A.colour_converse _ _ _ _).trans ((congrArg (A.converse s s) hcol).trans inv))
  · intro i; cases h : state k i
    · exact Or.inr (by simpa [c,h] using read i)
    · exact Or.inl (by simpa [c,h] using read i)
  · simpa [c,state] using read 0
  · have h : state k 3 = true := by simp [state]
    simpa [c,h] using read 3
  · intro i
    have hlt : i.castSucc < i.succ := by
      change i.val < i.val + 1; omega
    have he : A.colour s s (x i.castSucc) (x i.succ) =
        if w i then r else A.converse s s r := by
      have he := hf ⟨i.castSucc⟩ ⟨i.succ⟩
      change A.colour s s (x i.castSucc) (x i.succ) = label r k w i.castSucc i.succ at he
      simpa [label,ne_of_lt hlt,hlt,adjacent k w hk i] using he
    cases hb : w i
    · simp only [hb,Bool.false_eq_true,ite_false] at he ⊢
      exact (A.colour_converse _ _ _ _).trans ((congrArg (A.converse s s) he).trans inv)
    · simpa only [hb,ite_true] using he

/-- An actual path from state q to state p cannot have all three signs
    forward. This is the sound direction of the clause. -/
theorem no_all_forward {r : A.Colour s s} {p q : A.Colour s t}
    (hpq : Menu p q r) (hbad : ¬ Menu p q (A.converse s s r))
    (x : Fin 4 → X s) (a : X t)
    (hst : ∀ i, State p (x i) a ∨ State q (x i) a)
    (hq : State q (x 0) a) (hp : State p (x 3) a)
    (he : ∀ i : Fin 3, Edge r (x i.castSucc) (x i.succ)) : False := by
  have hne : p ≠ q := by
    intro h; apply hbad; simpa only [h] using hpq.swap12
  have step (i : Fin 3) (h : State q (x i.castSucc) a) : State q (x i.succ) a := by
    rcases hst i.succ with h'|h'
    · exact (hbad ⟨x i.succ,x i.castSucc,a,
        (A.colour_converse _ _ _ _).trans (congrArg (A.converse s s) (he i)),h,h'⟩).elim
    · exact h'
  have h1 : State q (x 1) a := step 0 hq
  have h2 : State q (x 2) a := step 1 h1
  have h3 : State q (x 3) a := step 2 h2
  exact hne (hp.symm.trans h3)

/-- The witnesses for any word can be placed in any specified actual class
    of a setoid containing the sign colour. Only one point alignment is
    needed; the exterior anchor is moved by the same real automorphism. -/
theorem realize_clause_in_class (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    {r : A.Colour s s} {p q : A.Colour s t}
    (hm : Triangle A s s s r r r) (hc : Triangle A s s s r r (A.converse s s r))
    (hne : r ≠ A.identity s) (hpp : Menu p p r) (hqq : Menu q q r) (hpq : Menu p q r)
    (E : Setoid (X s)) (hrE : ∀ x y, Edge r x y → E.r x y) (o : X s)
    (w : Fin 3 → Bool) (hw : ∃ k, w k = false) :
    ∃ x : Fin 4 → X s, ∃ a : X t, (∀ i, E.r o (x i)) ∧
      (∀ i, State p (x i) a ∨ State q (x i) a) ∧ State q (x 0) a ∧ State p (x 3) a ∧
      ∀ i : Fin 3, if w i then Edge r (x i.castSucc) (x i.succ) else Edge r (x i.succ) (x i.castSucc) := by
  obtain ⟨x,a,hs,hstate,hq,hp,hpath⟩ := realize_clause hn hh hm hc hne hpp hqq hpq w hw
  obtain ⟨g,_,hg⟩ := BinaryExtraction.full_edge_transitive hh s s (x 0,x 0) (o,o)
    (((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm)
  have hzero : g.forward s (x 0) = o := congrArg Prod.fst hg
  let y (i : Fin 4) := g.forward s (x i)
  have hy (i j : Fin 4) : A.colour s s (y i) (y j) = A.colour s s (x i) (x j) := g.preserves _ _ _ _
  have ha (i : Fin 4) : A.colour s t (y i) (g.forward t a) = A.colour s t (x i) a := g.preserves _ _ _ _
  refine ⟨y,g.forward t a,?_,fun i => (hstate i).imp ((ha i).trans) ((ha i).trans),
    (ha 0).trans hq,(ha 3).trans hp,?_⟩
  · intro i
    rw [← hzero]
    change E.r (y 0) (y i)
    by_cases h : i = 0
    · subst i; exact E.iseqv.refl _
    · rcases hs 0 i (Ne.symm h) with h'|h'
      · exact hrE _ _ ((hy 0 i).trans h')
      · exact E.iseqv.symm (hrE _ _ ((hy i 0).trans h'))
  · intro i
    have h := hpath i
    cases hb : w i
    · simp only [hb,Bool.false_eq_true,ite_false] at h ⊢
      exact (hy i.succ i.castSucc).trans h
    · simp only [hb,ite_true] at h ⊢
      exact (hy i.castSucc i.succ).trans h

end NspFormalization.ReversalClauseLayout
