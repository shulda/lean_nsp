import NspFormalization.AlternatingGuardCopy
import NspFormalization.SafeComponentProduct

namespace NspFormalization.ProjectedGuardObstruction

open AlternatingGuardCopy AlternatingWalks OrderPlacement
open SafeComponentProduct (PairSlots pairEntry)

universe v a b

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- The two colour lists needed for real comparison pairs in a copied sort. -/
structure ParentOrder (A : Palette.{0,v,0} S X) (s : S) (P : Type a) where
  parent : X s → P
  sameList : A.Colour s s → Prop
  same_iff : ∀ x y, sameList (A.colour s s x y) ↔ parent x = parent y
  lessList : A.Colour s s → Prop
  less_parent : ∀ x y, lessList (A.colour s s x y) → parent x = parent y
  irrefl : ∀ x, ¬ lessList (A.colour s s x x)
  trans : ∀ x y z, lessList (A.colour s s x y) → lessList (A.colour s s y z) →
    lessList (A.colour s s x z)

namespace ParentOrder

variable {s : S} {P : Type a} (D : ParentOrder A s P)

abbrev Less (x y : X s) : Prop := D.lessList (A.colour s s x y)

abbrev Pair := {p : X s × X s // D.Less p.1 p.2 ∨ D.Less p.2 p.1}

private theorem asymm {x y : X s} (h : D.Less x y) : ¬ D.Less y x :=
  fun h' => D.irrefl x (D.trans x y x h h')

private theorem pair_parent (p : D.Pair) : D.parent p.1.1 = D.parent p.1.2 :=
  p.2.elim (D.less_parent _ _) (fun h => (D.less_parent _ _ h).symm)

noncomputable def terminals : Terminals P where
  Pair := D.Pair
  parent p := D.parent p.1.1
  bit p := by classical exact decide (D.Less p.1.1 p.1.2)
  swap p := ⟨p.1.swap,p.2.symm⟩
  swap_parent p := (D.pair_parent p).symm
  swap_bit p := by
    classical
    change decide (D.Less p.1.2 p.1.1) = !(decide (D.Less p.1.1 p.1.2))
    rcases p.2 with h | h
    · simp [h,D.asymm h]
    · simp [h,D.asymm h]

theorem bit_true (p : D.Pair) : D.terminals.bit p = true ↔ D.Less p.1.1 p.1.2 := by
  classical
  change decide (D.Less p.1.1 p.1.2) = true ↔ D.Less p.1.1 p.1.2
  simp

theorem bit_false (p : D.Pair) : D.terminals.bit p = false ↔ D.Less p.1.2 p.1.1 := by
  classical
  change decide (D.Less p.1.1 p.1.2) = false ↔ D.Less p.1.2 p.1.1
  rcases p.2 with h | h
  · simp [h,D.asymm h]
  · simp [h,D.asymm h]

def eval {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (ps : Fin n → D.Pair) : D.Pair := by
  refine ⟨(f s (fun i => (ps i).1.1),f s (fun i => (ps i).1.2)),?_⟩
  let ls (c : A.Colour s s) := D.lessList c ∨ D.lessList (A.converse s s c)
  have read (x y : X s) : ls (A.colour s s x y) ↔ D.Less x y ∨ D.Less y x := by
    change D.lessList (A.colour s s x y) ∨ D.lessList (A.converse s s (A.colour s s x y)) ↔
      D.lessList (A.colour s s x y) ∨ D.lessList (A.colour s s y x)
    rw [A.colour_converse s s x y]
  apply (read _ _).mp
  exact (listPreserving_iff f).mp hf s s ls _ _ (fun i => (read _ _).mpr (ps i).2)

theorem eval_swap {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (ps : Fin n → D.Pair) :
    D.terminals.swap (D.eval hf ps) = D.eval hf (fun i => D.terminals.swap (ps i)) := rfl

private theorem eval_parent {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (o : X s) (ho : f s (fun _ => o) = o) (ps : Fin n → D.Pair)
    (hp : ∀ i, D.terminals.parent (ps i) = D.parent o) :
    D.terminals.parent (D.eval hf ps) = D.parent o := by
  have h := (listPreserving_iff f).mp hf s s D.sameList _ (fun _ => o)
    (fun i => (D.same_iff _ _).mpr (hp i))
  rw [ho] at h
  exact (D.same_iff _ _).mp h

private def encode (x y : X s) : Assignment (PairSlots s) X := fun t i =>
  unaryAssignment (if i.1 = 0 then x else y) t i.2

private theorem entry_encode_zero (x y : X s) : pairEntry (encode x y) 0 = x := by
  simp [pairEntry,encode,BooleanCode.component,entry,unaryAssignment]

private theorem entry_encode_one (x y : X s) : pairEntry (encode x y) 1 = y := by
  simp [pairEntry,encode,BooleanCode.component,entry,unaryAssignment]

variable (o : X s)

/-- Two actual points of the chosen parent code the comparison bit. -/
noncomputable def code
    (onto : ∀ b : Bool, ∃ p : D.Pair, D.terminals.parent p = D.parent o ∧ D.terminals.bit p = b) :
    BooleanCode X (PairSlots s) where
  domain t := D.parent (pairEntry t 0) = D.parent o ∧
    (D.Less (pairEntry t 0) (pairEntry t 1) ∨ D.Less (pairEntry t 1) (pairEntry t 0))
  bit t := by classical exact decide (D.Less (pairEntry t 0) (pairEntry t 1))
  onto b := by
    obtain ⟨p,hp,hb⟩ := onto b
    refine ⟨encode p.1.1 p.1.2,?_,?_⟩ <;> rw [entry_encode_zero,entry_encode_one]
    · exact ⟨hp,p.2⟩
    · exact hb

variable {o}
variable {onto : ∀ b : Bool, ∃ p : D.Pair, D.terminals.parent p = D.parent o ∧ D.terminals.bit p = b}

private theorem code_invariant : (D.code o onto).Invariant A (unaryAssignment o) := by
  intro m hm t ht
  have ho : m.forward s o = o := hm s ⟨⟨rfl⟩⟩
  let x := pairEntry t 0
  let y := pairEntry t 1
  have hsame : D.parent (m.forward s x) = D.parent o := by
    apply (D.same_iff _ _).mp
    rw [← ho,m.preserves]
    exact (D.same_iff _ _).mpr ht.1
  have hlt : D.Less (m.forward s x) (m.forward s y) ↔ D.Less x y := by
    simp only [Less,m.preserves]
  have hgt : D.Less (m.forward s y) (m.forward s x) ↔ D.Less y x := by
    simp only [Less,m.preserves]
  refine ⟨⟨hsame,ht.2.elim (fun h => Or.inl (hlt.mpr h)) (fun h => Or.inr (hgt.mpr h))⟩,?_⟩
  classical
  change decide (D.Less (m.forward s x) (m.forward s y)) = decide (D.Less x y)
  exact congrArg (fun q : Prop => decide q) (propext hlt)

/-- All nonconstant bit patterns occur on a cycle through three points. -/
private theorem cycle_pattern (b : Fin 3 → Bool) (hb : BooleanCode.NotAllEqual b) :
    ∃ z : Fin 3 → Fin 3, ∀ i, z i ≠ z (i + 1) ∧ decide (z i < z (i + 1)) = b i := by
  have h : ∀ c : Fin 3 → Bool, (∃ i j, c i ≠ c j) →
      ∃ z : Fin 3 → Fin 3, ∀ i, z i ≠ z (i + 1) ∧ decide (z i < z (i + 1)) = c i := by decide
  exact h b hb

private theorem cycle_realize (tri : ∃ x y z : X s, D.parent x = D.parent o ∧ D.Less x y ∧ D.Less y z)
    (b : Fin 3 → Bool) (hb : BooleanCode.NotAllEqual b) :
    ∃ ps : Fin 3 → D.Pair,
      (∀ i, (ps i).1.2 = (ps (i + 1)).1.1) ∧
      ∀ i, D.terminals.parent (ps i) = D.parent o ∧ D.terminals.bit (ps i) = b i := by
  obtain ⟨x,y,z,hx,hxy,hyz⟩ := tri
  let pts (i : Fin 3) := if i = 0 then x else if i = 1 then y else z
  have hcase (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hparent (i : Fin 3) : D.parent (pts i) = D.parent o := by
    have hy := (D.less_parent _ _ hxy).symm.trans hx
    have hz := (D.less_parent _ _ hyz).symm.trans hy
    rcases hcase i with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have hlt : ∀ i j, i < j → D.Less (pts i) (pts j) := by
    intro i j h
    rcases hcase i with rfl | rfl | rfl <;> rcases hcase j with rfl | rfl | rfl
    all_goals first | exact hxy | exact hyz | exact D.trans x y z hxy hyz | omega
  obtain ⟨idx,hidx⟩ := cycle_pattern b hb
  let ps (i : Fin 3) : D.Pair := ⟨(pts (idx i),pts (idx (i + 1))),
    (lt_or_gt_of_ne (hidx i).1).imp (hlt _ _) (hlt _ _)⟩
  refine ⟨ps,fun _ => rfl,fun i => ⟨hparent (idx i),?_⟩⟩
  obtain hi | hi := lt_or_gt_of_ne (hidx i).1
  · exact ((D.bit_true (ps i)).mpr (hlt _ _ hi)).trans (by simpa [hi] using (hidx i).2)
  · exact ((D.bit_false (ps i)).mpr (hlt _ _ hi)).trans (by simpa [not_lt_of_gt hi] using (hidx i).2)

private theorem cycle_nae (ps : Fin 3 → D.Pair) (h : ∀ i, (ps i).1.2 = (ps (i + 1)).1.1) :
    BooleanCode.NotAllEqual (fun i => D.terminals.bit (ps i)) := by
  by_contra hn
  have he (i : Fin 3) : D.terminals.bit (ps i) = D.terminals.bit (ps 0) :=
    by_contra fun hne => hn ⟨i,0,hne⟩
  cases hbit : D.terminals.bit (ps 0)
  · have hs (i : Fin 3) : D.Less (ps (i + 1)).1.1 (ps i).1.1 := by
      rw [← h i]
      exact (D.bit_false _).mp ((he i).trans hbit)
    exact D.irrefl _ (D.trans _ _ _ (hs 2) (D.trans _ _ _ (hs 1) (hs 0)))
  · have hs (i : Fin 3) : D.Less (ps i).1.1 (ps (i + 1)).1.1 := by
      rw [← h i]
      exact (D.bit_true _).mp ((he i).trans hbit)
    exact D.irrefl _ (D.trans _ _ _ (hs 0) (D.trans _ _ _ (hs 1) (hs 2)))

end ParentOrder

variable {s t : S} {P : Type a} {Q : Type b}
variable (D : ParentOrder A s P) (E : ParentOrder A t Q)
variable (guard apart : D.Pair → E.Pair → Prop) {rho sigma : P → Q → Prop}

/-- Two actual guard corners and the matching return walks yield a finite
    pp-NAE obstruction in the palette of the terminal points. -/
theorem obstruction [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hom : ∀ V : S → Type v, ExtendsFiniteIsomorphisms A V)
    (corners : Corners D.terminals E.terminals guard apart rho sigma)
    (forbid : ∀ a b, guard a b → D.terminals.bit a = true → E.terminals.bit b = true → False)
    (closed : ∀ {n} {f : Operation X n} (hf : ListPreserving A f) (ps : Fin n → D.Pair) (qs : Fin n → E.Pair),
      (∀ i, guard (ps i) (qs i)) → guard (D.eval hf ps) (E.eval hf qs))
    (o : X s) (tri : ∃ x y z : X s, D.parent x = D.parent o ∧ D.Less x y ∧ D.Less y z)
    {n : Nat} (hn : 0 < n) (h : Walk rho sigma (D.parent o) n (D.parent o))
    (h' : Walk sigma rho (D.parent o) n (D.parent o)) :
    CoordinateCharts.Coordinate.HasNAEObstruction A := by
  classical
  let C := D.code o (corners.leftPair (D.parent o))
  let g := unaryAssignment o
  have hJ : FiniteFamily (RefSlot.{0,v} s) := refSlot_finite s
  have hV : FiniteFamily (PairSlots s) := BooleanCode.copies_finite hJ 2
  refine ⟨_,_,g,hJ,hV,C,?_⟩
  apply finite_power_definition g hJ (BooleanCode.copies_finite hV 3) hom
    (relocates_of_homogeneous hom) C.NAERelation (C.nae_invariant g (D.code_invariant)) C.nae_nonempty
  intro k _ f hp hf ts hts
  let ps (r : Fin k) (i : Fin 3) : D.Pair :=
    ⟨(pairEntry (BooleanCode.component (ts r) i) 0,pairEntry (BooleanCode.component (ts r) i) 1),
      ((hts r).1 i).2⟩
  have hp' (r : Fin k) (i : Fin 3) : D.terminals.parent (ps r i) = D.parent o := ((hts r).1 i).1
  have hq (r : Fin k) := D.cycle_realize tri (fun i => D.terminals.bit (ps r i)) (hts r).2
  let qs (r : Fin k) := Classical.choose (hq r)
  have hqs (r : Fin k) := Classical.choose_spec (hq r)
  have hc (i : Fin 3) : D.terminals.bit (D.eval hf (fun r => ps r i)) =
      D.terminals.bit (D.eval hf (fun r => qs r i)) := by
    apply copies_sound D.terminals E.terminals guard forbid
    apply copies_preserved D.terminals E.terminals guard (D.eval hf) (E.eval hf)
      (D.eval_swap hf) (E.eval_swap hf) (closed hf)
    intro r
    exact (copies_iff D.terminals E.terminals guard apart corners forbid hn h h' _ _ (hp' r i) ((hqs r).2 i).1).mpr
      ((hqs r).2 i).2.symm
  have cyc (i : Fin 3) : (D.eval hf (fun r => qs r i)).1.2 = (D.eval hf (fun r => qs r (i + 1))).1.1 :=
    congrArg (f s) (funext fun r => (hqs r).1 i)
  refine ⟨fun i => ⟨D.eval_parent hf o (hp s ⟨⟨rfl⟩⟩) _ (fun r => hp' r i),(D.eval hf (fun r => ps r i)).2⟩,?_⟩
  obtain ⟨i,j,hij⟩ := D.cycle_nae _ cyc
  refine ⟨i,j,?_⟩
  change D.terminals.bit (D.eval hf (fun r => ps r i)) ≠ D.terminals.bit (D.eval hf (fun r => ps r j))
  rw [hc i,hc j]
  exact hij

end NspFormalization.ProjectedGuardObstruction
