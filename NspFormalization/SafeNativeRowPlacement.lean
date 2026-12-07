import NspFormalization.SafeNativeOrientation

namespace NspFormalization.SafeNativeRowPlacement
open OrderPlacement OrderPlacement.LocalOrder SafeComponentIndependence
universe v a
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section OneBlock
variable {J : S → Type v} {g : Assignment J X} {Q : Type a} [LinearOrder Q]
variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q]
variable (L : LocalOrder A g Q) (ref : S) (P : Geometry L ref)
variable (hn : ∀ F : S → Type v, TriangleNormal A F)
variable (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable {H : S → Type v} (e : Assignment H X) (hH : FiniteFamily H)
variable {I : Type v} (typ : I → S) (w : ∀ i, X (typ i))

include P hn hh hH in
/-- Move a single tied block over a real frame whose internal points, if
    present, lie at a single fixed value. The old and target positions
    must belong to the same open ray from that value. -/
theorem move_block (p lo hi : Q) (hlh : lo < hi)
    (hw : ∀ i, L.Domain (typ i) (w i))
    (hp : ∀ i, L.value (typ i) (w i) = p)
    (hc : (∀ t (j : H t), ¬ L.Domain t (e t j)) ∨
      ∃ c : Q, (∀ t (j : H t), L.Domain t (e t j) → L.value t (e t j) = c) ∧
        ((c < p ∧ c ≤ lo) ∨ (p < c ∧ hi ≤ c))) :
    ∃ b : Relabelling A, (∀ t j, b.forward t (e t j) = e t j) ∧
      ∀ i, L.Domain (typ i) (b.forward (typ i) (w i)) ∧
        lo < L.value (typ i) (b.forward (typ i) (w i)) ∧
        L.value (typ i) (b.forward (typ i) (w i)) < hi := by
  have gaps : ∃ l r : Q, l < p ∧ p < r ∧ l ≤ lo ∧ hi ≤ r ∧
      ∀ t (j : H t), L.Domain t (e t j) → L.value t (e t j) ≤ l ∨ r ≤ L.value t (e t j) := by
    rcases hc with h | ⟨c,hc,hs⟩
    · obtain ⟨l,hl⟩ := exists_lt (min p lo)
      obtain ⟨r,hr⟩ := exists_gt (max p hi)
      exact ⟨l,r,lt_of_lt_of_le hl (min_le_left _ _),lt_of_le_of_lt (le_max_left _ _) hr,
        le_trans (le_of_lt hl) (min_le_right _ _),le_trans (le_max_right _ _) (le_of_lt hr),
        fun t j hj => (h t j hj).elim⟩
    · rcases hs with ⟨hpc,hlo⟩ | ⟨hpc,hhi⟩
      · obtain ⟨r,hr⟩ := exists_gt (max p hi)
        exact ⟨c,r,hpc,lt_of_le_of_lt (le_max_left _ _) hr,hlo,
          le_trans (le_max_right _ _) (le_of_lt hr),fun t j hj => Or.inl (le_of_eq (hc t j hj))⟩
      · obtain ⟨l,hl⟩ := exists_lt (min p lo)
        exact ⟨l,c,lt_of_lt_of_le hl (min_le_left _ _),hpc,
          le_trans (le_of_lt hl) (min_le_right _ _),hhi,fun t j hj => Or.inr (le_of_eq (hc t j hj).symm)⟩
  obtain ⟨l,r,hl,hr,hlo,hhi,hgap⟩ := gaps
  let group : I → PUnit.{v+1} := fun _ => PUnit.unit
  let pos : PUnit.{v+1} → Q := fun _ => p
  exact L.place_in_gap e hH P.link hn hh P.triangles P.colour P.forward (P.menu.over L e) P.dense
    typ w group pos hw hp (fun _ _ _ => Subsingleton.elim _ _) l r (fun _ => lo) (fun _ => hi)
    (fun _ => ⟨hl,hr⟩) (fun _ => ⟨hlo,hlh,hhi⟩) (fun _ _ h => (lt_irrefl p h).elim) hgap

end OneBlock

section Rearrangement
variable {J : S → Type v} {g : Assignment J X} {Q : Type a} [LinearOrder Q]
variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q]
variable (L : LocalOrder A g Q) (ref : S) (P : Geometry L ref)
variable (hn : ∀ F : S → Type v, TriangleNormal A F)
variable (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable {I B : Type v} [Finite I] (typ : I → S) (tag : I → Option B)
variable (w : ∀ i, X (typ i)) (pos : B → Q)

/-- The selected indices are exactly the moving fibre. The named block
    value is read on every representative, not just the chosen display. -/
def Classified : Prop :=
  (∀ i, tag i = none → ¬ L.Domain (typ i) (w i)) ∧
  ∀ i b, tag i = some b → L.Domain (typ i) (w i) ∧ L.value (typ i) (w i) = pos b

variable {tag}
/-- The protected pairs consist of every exterior pair, every tied pair,
    and the tested spokes to a fixed centre block. -/
def Protected (centre : Option B) (tested : B → Prop) (i j : I) : Prop :=
  tag i = none ∨ tag j = none ∨ tag i = tag j ∨
  (tag i = centre ∧ ∃ b, tag j = some b ∧ tested b) ∨
  (tag j = centre ∧ ∃ b, tag i = some b ∧ tested b)

variable (tag)
include P hn hh in
/-- Reassign each block separately over the exterior, and over the centre
    for its tested spokes. There need not be a global automorphism taking
    the old block order to the new one. -/
theorem rearrange (hc : Classified L typ tag w pos)
    (centre : Option B) (tested : B → Prop) (lo hi : B → Q)
    (hints : ∀ b, lo b < hi b)
    (hcentre : ∀ b, centre = some b → lo b < pos b ∧ pos b < hi b)
    (hside : ∀ b c, centre = some c → b ≠ c → tested b →
      (pos c < pos b ∧ pos c ≤ lo b) ∨ (pos b < pos c ∧ hi b ≤ pos c)) :
    ∃ z : ∀ i, X (typ i),
      (∀ i, tag i = none ∨ tag i = centre → z i = w i) ∧
      (∀ i b, tag i = some b → L.Domain (typ i) (z i) ∧ lo b < L.value (typ i) (z i) ∧ L.value (typ i) (z i) < hi b) ∧
      (∀ i j, tag i = tag j → tag i ≠ none → L.value (typ i) (z i) = L.value (typ j) (z j)) ∧
      ∀ i j, Protected (tag := tag) centre tested i j → A.colour (typ i) (typ j) (z i) (z j) =
        A.colour (typ i) (typ j) (w i) (w j) := by
  classical
  let Frame (b : B) := {i : I // tag i = none ∨ (tested b ∧ tag i = centre)}
  have move (b : B) (hb : centre ≠ some b) : ∃ a : Relabelling A,
      (∀ i, tag i = none ∨ (tested b ∧ tag i = centre) → a.forward (typ i) (w i) = w i) ∧
      ∀ i, tag i = some b → L.Domain (typ i) (a.forward (typ i) (w i)) ∧
        lo b < L.value (typ i) (a.forward (typ i) (w i)) ∧ L.value (typ i) (a.forward (typ i) (w i)) < hi b := by
    let ftyp (i : Frame b) := typ i.val
    let e := pack ftyp (fun i => w i.val)
    have he : (∀ t (j : Slot ftyp t), ¬ L.Domain t (e t j)) ∨
        ∃ c : Q, (∀ t (j : Slot ftyp t), L.Domain t (e t j) → L.value t (e t j) = c) ∧
          ((c < pos b ∧ c ≤ lo b) ∨ (pos b < c ∧ hi b ≤ c)) := by
      by_cases ht : tested b
      · cases hcen : centre with
        | none =>
          left; rintro t ⟨⟨i,hi⟩,htyp⟩; subst t
          exact hc.1 i (hi.elim id (fun h => h.2.trans hcen))
        | some c =>
          right
          have hbc : b ≠ c := fun he => hb (he ▸ hcen)
          refine ⟨pos c,?_,hside b c hcen hbc ht⟩
          rintro t ⟨⟨i,hi⟩,htyp⟩ hd; subst t
          rcases hi with h | ⟨_,h⟩
          · exact (hc.1 i h hd).elim
          · exact (hc.2 i c (h.trans hcen)).2
      · left; rintro t ⟨⟨i,hi⟩,htyp⟩; subst t
        exact hc.1 i (hi.elim id (fun h => (ht h.1).elim))
    let T := {i : I // tag i = some b}
    obtain ⟨a,ha,hm⟩ := move_block L ref P hn hh e (slot_finite ftyp) (fun i : T => typ i.val) (fun i => w i.val)
      (pos b) (lo b) (hi b) (hints b) (fun i => (hc.2 _ _ i.property).1) (fun i => (hc.2 _ _ i.property).2) he
    exact ⟨a,fun i hi => ha (typ i) (slot ftyp ⟨i,hi⟩),fun i hi => hm ⟨i,hi⟩⟩
  let a (b : B) : Relabelling A := if hb : centre = some b then Relabelling.id A else Classical.choose (move b hb)
  have afix (b : B) (i : I) (hi : tag i = none ∨ (tested b ∧ tag i = centre)) : (a b).forward (typ i) (w i) = w i := by
    by_cases hb : centre = some b
    · simp [a,hb,Relabelling.id]
    · simpa only [a,dite_eq_right hb] using (Classical.choose_spec (move b hb)).1 i hi
  have amove (b : B) (i : I) (htag : tag i = some b) :
      L.Domain (typ i) ((a b).forward (typ i) (w i)) ∧
      lo b < L.value (typ i) ((a b).forward (typ i) (w i)) ∧ L.value (typ i) ((a b).forward (typ i) (w i)) < hi b := by
    by_cases hb : centre = some b
    · simpa [a,hb,Relabelling.id,(hc.2 i b htag).2] using And.intro (hc.2 i b htag).1 (hcentre b hb)
    · simpa only [a,dite_eq_right hb] using (Classical.choose_spec (move b hb)).2 i htag
  let z (i : I) : X (typ i) := match tag i with
    | none => w i
    | some b => (a b).forward (typ i) (w i)
  have znone (i : I) (hi : tag i = none) : z i = w i := by simp [z,hi]
  have zsome (i : I) (b : B) (hi : tag i = some b) : z i = (a b).forward (typ i) (w i) := by simp [z,hi]
  have zfix (i : I) (hi : tag i = centre) : z i = w i := by
    cases h : centre with
    | none => exact znone i (hi.trans h)
    | some b => rw [zsome i b (hi.trans h)]; simp [a,h,Relabelling.id]
  refine ⟨z,fun i h => h.elim (znone i) (zfix i),fun i b hi => zsome i b hi ▸ amove b i hi,?_,?_⟩
  · intro i j hij hi
    cases h : tag i with
    | none => exact (hi h).elim
    | some b =>
      have hj := hij.symm.trans h
      rw [zsome i b h,zsome j b hj]
      have hd := (hc.2 i b h).1
      have hd' := (hc.2 j b hj).1
      have hz := (amove b i h).1
      have hz' := (amove b j hj).1
      apply le_antisymm
      · apply le_of_not_gt; intro H
        have H' := (L.reads _ _ _ _ hz' hz).mp H
        rw [(a b).preserves] at H'
        have H'' := (L.reads _ _ _ _ hd' hd).mpr H'
        rw [(hc.2 i b h).2,(hc.2 j b hj).2] at H''
        exact lt_irrefl _ H''
      · apply le_of_not_gt; intro H
        have H' := (L.reads _ _ _ _ hz hz').mp H
        rw [(a b).preserves] at H'
        have H'' := (L.reads _ _ _ _ hd hd').mpr H'
        rw [(hc.2 i b h).2,(hc.2 j b hj).2] at H''
        exact lt_irrefl _ H''
  · intro i j hij
    rcases hij with hi | hj | he | ⟨hi,b,hj,ht⟩ | ⟨hj,b,hi,ht⟩
    · cases h : tag j with
      | none => rw [znone i hi,znone j h]
      | some b =>
        rw [znone i hi,zsome j b h]
        simpa only [afix b i (Or.inl hi)] using (a b).preserves (typ i) (typ j) (w i) (w j)
    · cases h : tag i with
      | none => rw [znone i h,znone j hj]
      | some b =>
        rw [znone j hj,zsome i b h]
        simpa only [afix b j (Or.inl hj)] using (a b).preserves (typ i) (typ j) (w i) (w j)
    · cases h : tag i with
      | none => rw [znone i h,znone j (he.symm.trans h)]
      | some b => rw [zsome i b h,zsome j b (he.symm.trans h),(a b).preserves]
    · rw [zfix i hi,zsome j b hj]
      simpa only [afix b i (Or.inr ⟨ht,hi⟩)] using (a b).preserves (typ i) (typ j) (w i) (w j)
    · rw [zfix j hj,zsome i b hi]
      simpa only [afix b j (Or.inr ⟨ht,hj⟩)] using (a b).preserves (typ i) (typ j) (w i) (w j)

end Rearrangement
end NspFormalization.SafeNativeRowPlacement
