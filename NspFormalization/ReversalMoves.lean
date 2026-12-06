import NspFormalization.RootedCopy

namespace NspFormalization.ReversalMoves
open RootedSquares OwnerQuotient OrderPlacement
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X} {s t : S}

abbrev Edge (r : A.Colour s s) (x y : X s) : Prop := A.colour s s x y = r
abbrev State (p : A.Colour s t) (x : X s) (a : X t) : Prop := A.colour s t x a = p
abbrev Menu (p q : A.Colour s t) (r : A.Colour s s) := Triangle A s s t r q p

/-- The anchor may belong to a different sort from the finite tuple.
    Actual triangles suffice, even when tuple positions coincide. -/
theorem attach {I : Type v} [Finite I] [Nonempty I]
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (b : I → X s) (p : I → A.Colour s t)
    (ht : ∀ i j, Menu (p i) (p j) (A.colour s s (b i) (b j))) :
    ∃ a : X t, ∀ i, State (p i) (b i) a := by
  classical
  let i₀ : I := Classical.choice inferInstance
  obtain ⟨_,_,a,_,_,_⟩ := ht i₀ i₀
  let g := unaryAssignment a
  have pairs (i j : I) : ∃ x y : X s, A.colour s s x y = A.colour s s (b i) (b j) ∧
      State (p i) x a ∧ State (p j) y a := by
    obtain ⟨x,y,c,hxy,hy,hx⟩ := ht i j
    obtain ⟨e,_,he⟩ := BinaryExtraction.full_edge_transitive hh t t (c,c) (a,a)
      (((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm)
    have he' : e.forward t c = a := congrArg Prod.fst he
    refine ⟨e.forward s x,e.forward s y,(e.preserves _ _ _ _).trans hxy,?_,?_⟩
    · change A.colour s t (e.forward s x) a = p i
      rw [← he',e.preserves,hx]
    · change A.colour s t (e.forward s y) a = p j
      rw [← he',e.preserves,hy]
  choose roots z _ hroot _ using fun i => pairs i i
  have same {x y : X s} (h : A.colour s t x a = A.colour s t y a) : SameRoot (A := A) g x y := by
    rintro r ⟨⟨hr⟩⟩
    subst r
    change A.colour t s a x = A.colour t s a y
    rw [A.colour_converse s t x a,A.colour_converse s t y a,h]
  have read {x y : X s} (h : SameRoot (A := A) g x y) : A.colour s t x a = A.colour s t y a := by
    have he : A.colour t s a x = A.colour t s a y := h t ⟨⟨rfl⟩⟩
    rw [A.colour_converse t s a x,A.colour_converse t s a y,he]
  let F := onlyAssignment b
  let R := onlyAssignment roots
  have hav : RootedCopy.Available (A := A) g F R := by
    rintro u v ⟨i,⟨⟨hu⟩⟩⟩ ⟨j,⟨⟨hv⟩⟩⟩
    subst u; subst v
    obtain ⟨x,y,hxy,hx,hy⟩ := pairs i j
    exact ⟨x,y,same (hx.trans (hroot i).symm),same (hy.trans (hroot j).symm),hxy⟩
  let : Fintype I := Fintype.ofFinite I
  have hI : FiniteFamily (Only s I) := by
    apply only_finite (I := fun _ : Unit => I)
    exact ⟨Finset.univ.toList.map (fun i : I => ⟨(),i⟩),by rintro ⟨⟨⟩,i⟩; simp⟩
  obtain ⟨f,hf,hr⟩ := RootedCopy.copy g (refSlot_finite t) hI hn hh hav
  obtain ⟨e,he⟩ := relocates_of_homogeneous hh hI f F hf
  refine ⟨e.forward t a,fun i => ?_⟩
  have hi : e.forward s (f s (slot I i)) = b i := he s (slot I i)
  change A.colour s t (b i) (e.forward t a) = p i
  rw [← hi,e.preserves]
  exact (read (hr s (slot I i))).trans (hroot i)

/-- Three pair checks suffice to attach one anchor to three old points. -/
theorem attach_three
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (x y z : X s) (p q d : A.Colour s t)
    (hxy : Menu p q (A.colour s s x y))
    (hxz : Menu p d (A.colour s s x z))
    (hyz : Menu q d (A.colour s s y z)) :
    ∃ a : X t, State p x a ∧ State q y a ∧ State d z a := by
  let b (i : ULift.{v} (Fin 3)) : X s := if i.down = 0 then x else if i.down = 1 then y else z
  let c (i : ULift.{v} (Fin 3)) : A.Colour s t := if i.down = 0 then p else if i.down = 1 then q else d
  have diag (x : X s) (c : A.Colour s t) (ho : ∃ u a, State c u a) : Menu c c (A.colour s s x x) := by
    obtain ⟨u,a,hu⟩ := ho
    exact ⟨u,u,a,((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm,hu,hu⟩
  have hp : ∃ u a, State p u a := by obtain ⟨u,_,a,_,_,h⟩ := hxy; exact ⟨u,a,h⟩
  have hq : ∃ u a, State q u a := by obtain ⟨_,u,a,_,h,_⟩ := hxy; exact ⟨u,a,h⟩
  have hd : ∃ u a, State d u a := by obtain ⟨_,u,a,_,h,_⟩ := hxz; exact ⟨u,a,h⟩
  have tri (i j : ULift.{v} (Fin 3)) : Menu (c i) (c j) (A.colour s s (b i) (b j)) := by
    have cover (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    obtain ⟨i⟩ := i; obtain ⟨j⟩ := j
    rcases cover i with rfl|rfl|rfl <;> rcases cover j with rfl|rfl|rfl
    · simpa [b,c] using diag x p hp
    · simpa [b,c] using hxy
    · simpa [b,c] using hxz
    · simpa [b,c,← A.colour_converse] using hxy.swap12
    · simpa [b,c] using diag y q hq
    · simpa [b,c] using hyz
    · simpa [b,c,← A.colour_converse] using hxz.swap12
    · simpa [b,c,← A.colour_converse] using hyz.swap12
    · simpa [b,c] using diag z d hd
  obtain ⟨a,ha⟩ := attach hn hh b c tri
  exact ⟨a,by simpa [b,c] using ha ⟨0⟩,by simpa [b,c] using ha ⟨1⟩,by simpa [b,c] using ha ⟨2⟩⟩

variable {p q : A.Colour s t} {r : A.Colour s s}

/-- A head move with unchanged input orientation has an actual mixed
    anchor with the old and new heads in the two prescribed states. -/
theorem move_anchor
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (hpp : Menu p p r) (hqq : Menu q q r) (hpq : Menu p q r)
    {x y z : X s} (hm : Edge r y z)
    (hs : (Edge r x y ∧ Edge r x z) ∨ (Edge r y x ∧ Edge r z x)) :
    ∃ a : X t, (State p x a ∨ State q x a) ∧ State p y a ∧ State q z a := by
  rcases hs with ⟨hxy,hxz⟩ | ⟨hyx,hzx⟩
  · obtain ⟨a,hx,hy,hz⟩ := attach_three hn hh x y z p p q
      (by rw [hxy]; exact hpp) (by rw [hxz]; exact hpq) (by rw [hm]; exact hpq)
    exact ⟨a,Or.inl hx,hy,hz⟩
  · have hxy := (A.colour_converse s s y x).trans (congrArg (A.converse s s) hyx)
    have hxz := (A.colour_converse s s z x).trans (congrArg (A.converse s s) hzx)
    obtain ⟨a,hx,hy,hz⟩ := attach_three hn hh x y z q p q
      (by rw [hxy]; exact hpq.swap12) (by rw [hxz]; exact hqq.swap12) (by rw [hm]; exact hpq)
    exact ⟨a,Or.inr hx,hy,hz⟩

/-- Every list-preserving operation maps a word of signed edges to a
    signed edge. This requires no canonicality assumption. -/
theorem output_domain {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (x y : Fin n → X s) (h : ∀ i, Edge r (x i) (y i) ∨ Edge r (y i) (x i)) :
    Edge r (f s x) (f s y) ∨ Edge r (f s y) (f s x) := by
  obtain ⟨i,he⟩ := hf (⟨s,x⟩,⟨s,y⟩)
  change A.colour s s (f s x) (f s y) = A.colour s s (x i) (y i) at he
  rcases h i with hr | hr
  · exact Or.inl (he.trans hr)
  · exact Or.inr ((A.colour_converse s s (f s x) (f s y)).trans
      ((congrArg (A.converse s s) he).trans ((A.colour_converse s s (x i) (y i)).symm.trans hr)))

/-- A simultaneous head move cannot decrease the output sign. The
    obstruction uses actual output spokes to the same output anchor. -/
theorem head_monotone
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (hpp : Menu p p r) (hqq : Menu q q r) (hpq : Menu p q r)
    (hbad : ¬ Menu p q (A.converse s s r))
    {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (x y z : Fin n → X s) (hm : ∀ i, Edge r (y i) (z i))
    (hs : ∀ i, (Edge r (x i) (y i) ∧ Edge r (x i) (z i)) ∨
      (Edge r (y i) (x i) ∧ Edge r (z i) (x i))) :
    Edge r (f s x) (f s y) → Edge r (f s x) (f s z) := by
  classical
  choose a ha hy hz using fun i => move_anchor hn hh hpp hqq hpq (hm i) (hs i)
  have hyp : State p (f s y) (f t a) := by
    obtain ⟨i,hi⟩ := hf (⟨s,y⟩,⟨t,a⟩)
    exact hi.trans (hy i)
  have hzq : State q (f s z) (f t a) := by
    obtain ⟨i,hi⟩ := hf (⟨s,z⟩,⟨t,a⟩)
    exact hi.trans (hz i)
  have hx : State p (f s x) (f t a) ∨ State q (f s x) (f t a) := by
    obtain ⟨i,hi⟩ := hf (⟨s,x⟩,⟨t,a⟩)
    exact (ha i).imp (hi.trans) (hi.trans)
  intro hxy
  rcases output_domain hf x z (fun i => (hs i).imp And.right And.right) with h | h
  · exact h
  · exfalso
    rcases hx with hxp | hxq
    · exact hbad ⟨f s x,f s z,f t a,(A.colour_converse s s (f s z) (f s x)).trans
        (congrArg (A.converse s s) h),hzq,hxp⟩
    · exact hbad ⟨f s y,f s x,f t a,(A.colour_converse s s (f s x) (f s y)).trans
        (congrArg (A.converse s s) hxy),hxq,hyp⟩

/-- The dual tail move cannot increase the output sign. -/
theorem tail_monotone
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (hpp : Menu p p r) (hqq : Menu q q r) (hpq : Menu p q r)
    (hbad : ¬ Menu p q (A.converse s s r))
    {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (x y z : Fin n → X s) (hm : ∀ i, Edge r (x i) (y i))
    (hs : ∀ i, (Edge r (x i) (z i) ∧ Edge r (y i) (z i)) ∨
      (Edge r (z i) (x i) ∧ Edge r (z i) (y i))) :
    Edge r (f s y) (f s z) → Edge r (f s x) (f s z) := by
  have hne : r ≠ A.converse s s r := fun he => hbad (he ▸ hpq)
  intro hnew
  rcases output_domain hf x z (fun i => (hs i).imp And.left And.left) with h | h
  · exact h
  · have hrev := head_monotone hn hh hpp hqq hpq hbad hf z x y hm (fun i => (hs i).symm) h
    have he := (A.colour_converse s s (f s y) (f s z)).trans (congrArg (A.converse s s) hnew)
    exact (hne (hrev.symm.trans he)).elim

end NspFormalization.ReversalMoves
