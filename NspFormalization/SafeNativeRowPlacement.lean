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
section Family
variable {K I : Type v} [Finite K] [Finite I] {B : K → Type v}
variable {J : K → S → Type v} {g : ∀ k, Assignment (J k) X}
variable {Q : K → Type a} [∀ k, LinearOrder (Q k)] [∀ k, DenselyOrdered (Q k)]
variable [∀ k, NoMinOrder (Q k)] [∀ k, NoMaxOrder (Q k)]
variable (L : ∀ k, LocalOrder A (g k) (Q k)) (ref : K → S) (P : ∀ k, Geometry (L k) (ref k))
variable (hn : ∀ F : S → Type v, TriangleNormal A F)
variable (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (typ : I → S) (tag : ∀ k, I → Option (B k)) (node : ∀ k, B k → I)

/-- Read the position of each block on its chosen actual representative. -/
def positions (w : ∀ i, X (typ i)) (k : K) (b : B k) : Q k :=
  (L k).value (typ (node k b)) (w (node k b))

variable (centre : ∀ k, Option (B k)) (tested : ∀ k, B k → Prop)

/-- Each component sees all vertices of the other components as exterior.
    We preserve exactly the intersection of the protected pair conditions. -/
def FamilyProtected (i j : I) : Prop := ∀ k, Protected (tag := tag k) (centre k) (tested k) i j

include P hn hh in
/-- Independent block rearrangements in all components, with all fine
    labels on protected pairs preserved throughout the successive moves. -/
theorem rearrange_family (w : ∀ i, X (typ i))
    (hnode : ∀ k b, tag k (node k b) = some b)
    (hc : ∀ k, Classified (L k) typ (tag k) w (positions L typ node w k))
    (hsep : ∀ k l, k ≠ l → ∀ t x, (L l).Domain t x → ¬ (L k).Domain t x)
    (lo hi : ∀ k, B k → Q k) (hints : ∀ k b, lo k b < hi k b)
    (hcentre : ∀ k b, centre k = some b → lo k b < positions L typ node w k b ∧ positions L typ node w k b < hi k b)
    (hside : ∀ k b c, centre k = some c → b ≠ c → tested k b →
      (positions L typ node w k c < positions L typ node w k b ∧ positions L typ node w k c ≤ lo k b) ∨
        (positions L typ node w k b < positions L typ node w k c ∧ hi k b ≤ positions L typ node w k c)) :
    ∃ z : ∀ i, X (typ i),
      (∀ k, Classified (L k) typ (tag k) z (positions L typ node z k)) ∧
      (∀ k i b, tag k i = some b → lo k b < (L k).value (typ i) (z i) ∧ (L k).value (typ i) (z i) < hi k b) ∧
      (∀ i, (∀ k, tag k i = none) → z i = w i) ∧
      (∀ k i, tag k i = centre k → tag k i ≠ none → z i = w i) ∧
      ∀ i j, FamilyProtected tag centre tested i j → A.colour (typ i) (typ j) (z i) (z j) = A.colour (typ i) (typ j) (w i) (w j) := by
  classical
  let Partial (ks : List K) (z : ∀ i, X (typ i)) : Prop :=
    (∀ k, Classified (L k) typ (tag k) z (positions L typ node z k)) ∧
    (∀ k ∈ ks, ∀ i b, tag k i = some b → lo k b < (L k).value (typ i) (z i) ∧ (L k).value (typ i) (z i) < hi k b) ∧
    (∀ i, (∀ k ∈ ks, tag k i = none ∨ tag k i = centre k) → z i = w i) ∧
    ∀ i j, FamilyProtected tag centre tested i j → A.colour (typ i) (typ j) (z i) (z j) = A.colour (typ i) (typ j) (w i) (w j)
  have disjointTags (z : ∀ i, X (typ i)) (hz : ∀ k, Classified (L k) typ (tag k) z (positions L typ node z k))
      (k l : K) (hkl : k ≠ l) (i : I) (b : B l) (hi : tag l i = some b) : tag k i = none := by
    cases htag : tag k i with
    | none => rfl
    | some c => exact (hsep k l hkl _ _ ((hz l).2 i b hi).1 ((hz k).2 i c htag).1).elim
  have go (ks : List K) (hnd : ks.Nodup) : ∃ z, Partial ks z := by
    induction ks with
    | nil => exact ⟨w,hc,by simp,fun _ _ => rfl,fun _ _ _ => rfl⟩
    | cons k ks ih =>
      obtain ⟨hk,hks⟩ := List.nodup_cons.mp hnd
      obtain ⟨u,hu,huPlaced,huFixed,huLabel⟩ := ih hks
      have old (b : B k) : positions L typ node u k b = positions L typ node w k b := by
        unfold positions
        rw [huFixed (node k b) (fun l hl => Or.inl (disjointTags u hu l k (fun h => hk (h ▸ hl)) _ b (hnode k b)))]
      obtain ⟨z,hfix,hplaced,htied,hlabel⟩ := rearrange (L k) (ref k) (P k) hn hh typ (tag k) u (positions L typ node u k) (hu k)
        (centre k) (tested k) (lo k) (hi k) (hints k)
        (fun b h => by rw [old]; exact hcentre k b h)
        (fun b c h hne ht => by rw [old,old]; exact hside k b c h hne ht)
      have hz : ∀ l, Classified (L l) typ (tag l) z (positions L typ node z l) := by
        intro l
        constructor
        · intro i hi hd
          by_cases h : tag k i = none
          · rw [hfix i (Or.inl h)] at hd; exact (hu l).1 i hi hd
          · cases ht : tag k i with
            | none => exact (h ht).elim
            | some b =>
              by_cases he : l = k
              · subst l; rw [hi] at ht; contradiction
              · exact hsep l k he _ _ (hplaced i b ht).1 hd
        · intro i b hi
          by_cases h : l = k
          · subst l
            exact ⟨(hplaced i b hi).1,htied i (node k b) (hi.trans (hnode k b).symm) (by simp [hi])⟩
          · have h₁ := disjointTags u hu k l (Ne.symm h) i b hi
            have h₂ := disjointTags u hu k l (Ne.symm h) (node l b) b (hnode l b)
            unfold positions
            rw [hfix i (Or.inl h₁),hfix (node l b) (Or.inl h₂)]
            exact (hu l).2 i b hi
      refine ⟨z,hz,?_,?_,?_⟩
      · intro l hl i b hi'
        rcases List.mem_cons.mp hl with rfl | hl
        · exact (hplaced i b hi').2
        · rw [hfix i (Or.inl (disjointTags u hu k l (fun h => hk (h ▸ hl)) _ b hi'))]
          exact huPlaced l hl i b hi'
      · intro i hi'
        rw [hfix i (hi' k List.mem_cons_self)]
        exact huFixed i (fun l hl => hi' l (List.mem_cons_of_mem _ hl))
      · intro i j h
        exact (hlabel i j (h k)).trans (huLabel i j h)
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨z,hz,hp,hf,hl⟩ := go (Finset.univ : Finset K).toList (Finset.nodup_toList _)
  refine ⟨z,hz,fun k => hp k (by simp),fun i hi => hf i (fun k _ => Or.inl (hi k)),?_,hl⟩
  intro k i hi hne
  have hex : ∃ b, tag k i = some b := by cases h : tag k i with
    | none => exact (hne h).elim
    | some b => exact ⟨b,rfl⟩
  obtain ⟨b,hb⟩ := hex
  apply hf i
  intro l _
  by_cases he : l = k
  · subst l; exact Or.inr hi
  · exact Or.inl (disjointTags w hc l k he i b hb)

end Family

section Intervals
open RowSearch
variable {B : Type v} {Q : Type a} [LinearOrder Q] [NoMinOrder Q] [NoMaxOrder Q]

omit [NoMinOrder Q] in
/-- Prescribe disjoint increasing open intervals for a finite list above
    any fixed bound. Unlisted elements are irrelevant. -/
theorem intervals_above (xs : List B) (hnd : xs.Nodup) (c : Q) :
    ∃ lo hi : B → Q, (∀ b ∈ xs, c < lo b ∧ lo b < hi b) ∧
      ∀ i j, Before xs i j → hi i < lo j := by
  classical
  induction xs generalizing c with
  | nil => exact ⟨fun _ => c,fun _ => c,by simp,fun _ _ h => (Before.not_nil h).elim⟩
  | cons b xs ih =>
    obtain ⟨hb,hxs⟩ := List.nodup_cons.mp hnd
    obtain ⟨l,hl⟩ := exists_gt c
    obtain ⟨r,hr⟩ := exists_gt l
    obtain ⟨lo,hi,hinterval,horder⟩ := ih hxs r
    let lo' (x : B) := if x = b then l else lo x
    let hi' (x : B) := if x = b then r else hi x
    refine ⟨lo',hi',?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · simpa [lo',hi'] using And.intro hl hr
      · have hne : x ≠ b := fun he => hb (he ▸ h)
        simpa [lo',hi',hne] using And.intro (lt_trans (lt_trans hl hr) (hinterval x h).1) (hinterval x h).2
    · intro i j h
      rcases Before.cons_iff.mp h with ⟨rfl,hj⟩ | ht
      · have hj' : j ≠ i := fun he => hb (he ▸ hj)
        simpa [lo',hi',hj'] using (hinterval j hj).1
      · have hi'ne : i ≠ b := fun he => hb (he ▸ ht.members.1)
        have hj'ne : j ≠ b := fun he => hb (he ▸ ht.members.2)
        simpa [lo',hi',hi'ne,hj'ne] using horder i j ht

omit [NoMaxOrder Q] in
/-- The dual interval construction below a fixed bound. -/
theorem intervals_below (xs : List B) (hnd : xs.Nodup) (c : Q) :
    ∃ lo hi : B → Q, (∀ b ∈ xs, hi b < c ∧ lo b < hi b) ∧
      ∀ i j, Before xs i j → hi i < lo j := by
  obtain ⟨hi,lo,hinterval,horder⟩ := intervals_above (Q := Qᵒᵈ) xs.reverse (List.nodup_reverse.mpr hnd) c
  exact ⟨lo,hi,fun b hb => hinterval b (List.mem_reverse.mpr hb),fun i j h => horder j i (Before.reverse_iff.mpr h)⟩

variable [Nonempty Q]
/-- The chosen centre, when present, stays at its original value; the
    other blocks obtain disjoint intervals in the requested order. -/
theorem ordered_intervals (xs : List B) (hnd : xs.Nodup) (hall : ∀ b : B, b ∈ xs)
    (centre : Option B) (pos : B → Q) :
    ∃ lo hi : B → Q, (∀ b, lo b < hi b) ∧
      (∀ b, centre = some b → lo b < pos b ∧ pos b < hi b) ∧
      ∀ i j, Before xs i j → hi i < lo j := by
  classical
  cases centre with
  | none =>
    obtain ⟨lo,hi,hs,ho⟩ := intervals_above xs hnd (Classical.choice (inferInstance : Nonempty Q))
    exact ⟨lo,hi,fun b => (hs b (hall b)).2,by simp,ho⟩
  | some c =>
    obtain ⟨as,bs,he⟩ := List.append_of_mem (hall c)
    subst xs
    obtain ⟨haND,hcbND,hdj⟩ := List.nodup_append.mp hnd
    have hsplit : as.Nodup ∧ (c :: bs).Nodup ∧ ∀ x ∈ as, x ∉ c :: bs :=
      ⟨haND,hcbND,fun x hx hy => hdj x hx x hy rfl⟩
    obtain ⟨hc,hbs⟩ := List.nodup_cons.mp hsplit.2.1
    obtain ⟨l,hl⟩ := exists_lt (pos c)
    obtain ⟨r,hr⟩ := exists_gt (pos c)
    obtain ⟨al,ah,ha,hord₁⟩ := intervals_below as hsplit.1 l
    obtain ⟨bl,bh,hb,hord₂⟩ := intervals_above bs hbs r
    let lo (b : B) := if b ∈ as then al b else if b = c then l else bl b
    let hi (b : B) := if b ∈ as then ah b else if b = c then r else bh b
    have no_c : c ∉ as := fun h => hsplit.2.2 c h List.mem_cons_self
    have no_as (b : B) (h : b ∈ bs) : b ∉ as := fun hb => hsplit.2.2 b hb (List.mem_cons_of_mem _ h)
    have no_eq (b : B) (h : b ∈ bs) : b ≠ c := fun he => hc (he ▸ h)
    have lc : lo c = l := by simp [lo,no_c]
    have rc : hi c = r := by simp [hi,no_c]
    have onA (b : B) (h : b ∈ as) : lo b = al b ∧ hi b = ah b := by simp [lo,hi,h]
    have onB (b : B) (h : b ∈ bs) : lo b = bl b ∧ hi b = bh b := by simp [lo,hi,no_as b h,no_eq b h]
    refine ⟨lo,hi,?_,?_,?_⟩
    · intro b
      rcases List.mem_append.mp (hall b) with h | h
      · rw [(onA b h).1,(onA b h).2]; exact (ha b h).2
      · rcases List.mem_cons.mp h with rfl | h
        · rw [lc,rc]; exact lt_trans hl hr
        · rw [(onB b h).1,(onB b h).2]; exact (hb b h).2
    · intro b he; have h : c = b := Option.some.inj he; subst b; rw [lc,rc]; exact ⟨hl,hr⟩
    · intro i j h
      rcases Before.append_iff.mp h with h | h | ⟨hi',hj'⟩
      · rw [(onA i h.members.1).2,(onA j h.members.2).1]; exact hord₁ i j h
      · rcases Before.cons_iff.mp h with ⟨rfl,hj'⟩ | hh
        · rw [rc,(onB j hj').1]; exact (hb j hj').1
        · rw [(onB i hh.members.1).2,(onB j hh.members.2).1]; exact hord₂ i j hh
      · rw [(onA i hi').2]
        rcases List.mem_cons.mp hj' with rfl | hj'
        · rw [lc]; exact (ha i hi').1
        · rw [(onB j hj').1]; exact lt_trans (lt_trans (ha i hi').1 (lt_trans hl hr)) (hb j hj').1

end Intervals

section Orders
open RowSearch
variable {K I : Type v} [Finite K] [Finite I] {B : K → Type v}
variable {J : K → S → Type v} {g : ∀ k, Assignment (J k) X}
variable {Q : K → Type a} [∀ k, LinearOrder (Q k)] [∀ k, DenselyOrdered (Q k)]
variable [∀ k, NoMinOrder (Q k)] [∀ k, NoMaxOrder (Q k)] [∀ k, Nonempty (Q k)]
variable (L : ∀ k, LocalOrder A (g k) (Q k)) (ref : K → S) (P : ∀ k, Geometry (L k) (ref k))
variable (hn : ∀ F : S → Type v, TriangleNormal A F)
variable (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (typ : I → S) (tag : ∀ k, I → Option (B k)) (node : ∀ k, B k → I)
variable (centre : ∀ k, Option (B k)) (tested : ∀ k, B k → Prop)

/-- The order on the whole finite display; a block need not have only one
    representative in the actual network. -/
def Realizes (xs : ∀ k, List (B k)) (w : ∀ i, X (typ i)) : Prop :=
  ∀ k i j, Before (xs k) i j → positions L typ node w k i < positions L typ node w k j

include P hn hh in
/-- Exact order placement, without interval data as a hypothesis. Tested
    centre spokes are the only required comparisons in the old witness. -/
theorem rearrange_orders (w : ∀ i, X (typ i)) (xs : ∀ k, List (B k))
    (hnode : ∀ k b, tag k (node k b) = some b)
    (hc : ∀ k, Classified (L k) typ (tag k) w (positions L typ node w k))
    (hsep : ∀ k l, k ≠ l → ∀ t x, (L l).Domain t x → ¬ (L k).Domain t x)
    (hnd : ∀ k, (xs k).Nodup) (hall : ∀ k b, b ∈ xs k)
    (hside : ∀ k b c, centre k = some c → b ≠ c → tested k b →
      (Before (xs k) c b ∧ positions L typ node w k c < positions L typ node w k b) ∨
        (Before (xs k) b c ∧ positions L typ node w k b < positions L typ node w k c)) :
    ∃ z : ∀ i, X (typ i),
      (∀ k, Classified (L k) typ (tag k) z (positions L typ node z k)) ∧
      (∀ k, Function.Injective (positions L typ node z k)) ∧
      Realizes L typ node xs z ∧
      (∀ i, (∀ k, tag k i = none) → z i = w i) ∧
      (∀ k i, tag k i = centre k → tag k i ≠ none → z i = w i) ∧
      ∀ i j, FamilyProtected tag centre tested i j → A.colour (typ i) (typ j) (z i) (z j) = A.colour (typ i) (typ j) (w i) (w j) := by
  choose lo hi hint hcent hord using fun k => ordered_intervals (xs k) (hnd k) (hall k) (centre k) (positions L typ node w k)
  have hs (k : K) (b c : B k) (he : centre k = some c) (hne : b ≠ c) (ht : tested k b) :
      (positions L typ node w k c < positions L typ node w k b ∧ positions L typ node w k c ≤ lo k b) ∨
        (positions L typ node w k b < positions L typ node w k c ∧ hi k b ≤ positions L typ node w k c) := by
    rcases hside k b c he hne ht with ⟨hb,ho⟩ | ⟨hb,ho⟩
    · exact Or.inl ⟨ho,le_of_lt (lt_trans (hcent k c he).2 (hord k c b hb))⟩
    · exact Or.inr ⟨ho,le_of_lt (lt_trans (hord k b c hb) (hcent k c he).1)⟩
  obtain ⟨z,hz,hp,hf,hcf,hl⟩ := rearrange_family L ref P hn hh typ tag node centre tested w hnode hc hsep lo hi hint hcent hs
  have hr : Realizes L typ node xs z := by
    intro k b c h
    exact lt_trans ((hp k (node k b) b (hnode k b)).2) (lt_trans (hord k b c h) (hp k (node k c) c (hnode k c)).1)
  refine ⟨z,hz,?_,hr,hf,hcf,hl⟩
  intro k b c he
  by_contra hn
  rcases Before.total (hall k b) (hall k c) hn with h | h
  · exact lt_irrefl _ (he ▸ hr k b c h)
  · exact lt_irrefl _ (he ▸ hr k c b h)

end Orders

section Network
open RowSearch SafeComponentProduct
variable {K : Type v} [Finite K] {B : K → Type v} {V : S → Type v}
variable {J : K → S → Type v} {g : ∀ k, Assignment (J k) X}
variable {Q : K → Type a} [∀ k, LinearOrder (Q k)] [∀ k, DenselyOrdered (Q k)]
variable [∀ k, NoMinOrder (Q k)] [∀ k, NoMaxOrder (Q k)] [∀ k, Nonempty (Q k)]
variable (L : ∀ k, LocalOrder A (g k) (Q k)) (ref : K → S) (P : ∀ k, Geometry (L k) (ref k))
variable (hn : ∀ F : S → Type v, TriangleNormal A F)
variable (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (tag : ∀ k, Sigma V → Option (B k)) (node : ∀ k, B k → Sigma V)

/-- Read the specified block partition on all variables of a list network. -/
def Partitioned (w : Assignment V X) : Prop := ∀ k,
  Classified (L k) Sigma.fst (tag k) (fun i : Sigma V => w i.1 i.2) (networkPos (L k) (node k) w)

include P hn hh in
/-- A concrete list instance with a base and tested centre spokes admits
    every compatible strict order. This includes arbitrary hidden variables
    in the actual partition and preserves all lists, not just comparisons. -/
theorem network_rearrange (hV : FiniteFamily V)
    (cs : List (BinaryConstraint A V)) (w : Assignment V X)
    (centre : ∀ k, Option (B k)) (tested : ∀ k, B k → Prop)
    (xs : ∀ k, List (B k)) (hnode : ∀ k b, tag k (node k b) = some b)
    (hc : Partitioned L tag node w) (hw : Valid L node cs w)
    (hsep : ∀ k l, k ≠ l → ∀ t x, (L l).Domain t x → ¬ (L k).Domain t x)
    (hnd : ∀ k, (xs k).Nodup) (hall : ∀ k b, b ∈ xs k)
    (hcs : ∀ c ∈ cs, FamilyProtected tag centre tested ⟨c.s,c.left⟩ ⟨c.t,c.right⟩)
    (hside : ∀ k b c, centre k = some c → b ≠ c → tested k b →
      (Before (xs k) c b ∧ networkPos (L k) (node k) w c < networkPos (L k) (node k) w b) ∨
      (Before (xs k) b c ∧ networkPos (L k) (node k) w b < networkPos (L k) (node k) w c)) :
    ∃ z : Assignment V X, Partitioned L tag node z ∧ Valid L node cs z ∧
      ∀ k i j, Before (xs k) i j → networkPos (L k) (node k) z i < networkPos (L k) (node k) z j := by
  classical
  obtain ⟨vs,hvs⟩ := hV
  let : Fintype (Sigma V) := Fintype.ofList vs hvs
  obtain ⟨z,hz,hi,hr,_,_,hl⟩ := rearrange_orders L ref P hn hh Sigma.fst tag node centre tested
    (fun i : Sigma V => w i.1 i.2) xs hnode hc hsep hnd hall hside
  let f : Assignment V X := fun s x => z ⟨s,x⟩
  refine ⟨f,hz,⟨fun k i => (hz k).2 (node k i) i (hnode k i) |>.1,hi,?_⟩,hr⟩
  intro c hm
  change c.allowed (A.colour c.s c.t (z ⟨c.s,c.left⟩) (z ⟨c.t,c.right⟩))
  rw [hl _ _ (hcs c hm)]
  exact hw.2.2 c hm

end Network

end NspFormalization.SafeNativeRowPlacement
