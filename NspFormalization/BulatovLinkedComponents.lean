import NspFormalization.BulatovComponents

namespace NspFormalization.BulatovComponents

open DirectedWalks
open TransportReturns (Reach)

universe u v i
variable {A : Type u} {B : Type v}

private theorem reach_refl {R : A → A → Prop} (a : A) : Reach R a a := ⟨0,.nil _⟩

private theorem reach_trans {R : A → A → Prop} {a b c : A} (h : Reach R a b) (h' : Reach R b c) :
    Reach R a c := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := h'
  exact ⟨n+m,hn.append hm⟩

private theorem reach_symm {R : A → A → Prop} (hs : ∀ ⦃a b⦄, R a b → R b a) {a b : A} (h : Reach R a b) :
    Reach R b a := by
  obtain ⟨n,h⟩ := h
  induction h with
  | nil => exact reach_refl _
  | cons he _ ih => exact reach_trans ih ⟨1,Directed.edge (hs he)⟩

private theorem closed_reach {R : A → A → Prop} {C : Set A}
    (hC : ∀ ⦃a b⦄, a ∈ C → R a b → b ∈ C) {a b : A} (ha : a ∈ C) (h : Reach R a b) : b ∈ C := by
  obtain ⟨n,hw⟩ := h
  induction hw with
  | nil => exact ha
  | cons he _ ih => exact ih (hC ha he)

/-- Choose inside a nonempty forward-closed finite set a vertex with a
    smallest reachable set. Its reachable set is a terminal component. -/
theorem terminal_in [Finite A] {w : A → A → A → A} {C : Set A} (hne : C.Nonempty)
    (hC : ∀ ⦃a b⦄, a ∈ C → Step w a b → b ∈ C) : ∃ D ⊆ C, IsTerminalComponent w D := by
  obtain ⟨x,hx⟩ := hne
  let : Nonempty C := ⟨⟨x,hx⟩⟩
  let reachable (x : A) : Set A := {y | Reach (Step w) x y}
  obtain ⟨a,hmin⟩ := Finite.exists_min (fun x : C => (reachable x.val).ncard)
  have stay (b : A) (hb : b ∈ reachable a.val) : b ∈ C := closed_reach hC a.property hb
  refine ⟨reachable a.val,stay,⟨⟨a.val,reach_refl _⟩,?_,?_⟩⟩
  · intro b c hb hc
    have hsub : reachable b ⊆ reachable a.val := fun _ h => reach_trans hb h
    have hcard : (reachable a.val).ncard ≤ (reachable b).ncard := hmin ⟨b,stay b hb⟩
    have he := Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)
    have hback : a.val ∈ reachable b := he.symm ▸ (reach_refl a.val : a.val ∈ reachable a.val)
    exact reach_trans hback hc
  · intro b c hb hc
    exact reach_trans hb ⟨1,Directed.edge hc⟩

def CommonRight (R : A → B → Prop) (a a' : A) : Prop := ∃ b, R a b ∧ R a' b

/-- For a subdirect relation, linking the rows by common witnesses is
    equivalent to connectivity of its bipartite graph. -/
def Linked (R : A → B → Prop) : Prop := ∀ a a', Reach (CommonRight R) a a'

private theorem linked_of_seed {R : A → B → Prop} {a : A} (h : ∀ b, Reach (CommonRight R) a b) : Linked R :=
  fun b c => reach_trans (reach_symm (by rintro _ _ ⟨x,hx,hy⟩; exact ⟨x,hy,hx⟩) (h b)) (h c)

section Stages

variable (R : A → B → Prop) (seed : A)

private def rowsImage (C : Set A) : Set B := {b | ∃ a ∈ C, R a b}

private def columnsImage (D : Set B) : Set A := {a | ∃ b ∈ D, R a b}

private def rows : Nat → Set A
  | 0 => {seed}
  | n+1 => columnsImage R (rowsImage R (rows n))

private abbrev columns (n : Nat) : Set B := rowsImage R (rows R seed n)

private theorem rows_step {n : Nat} {a b : A} (ha : a ∈ rows R seed n) (he : CommonRight R a b) :
    b ∈ rows R seed (n+1) := by
  obtain ⟨c,hac,hbc⟩ := he
  exact ⟨c,⟨a,ha,hac⟩,hbc⟩

private theorem rows_mono (hleft : ∀ a, ∃ b, R a b) : Monotone (rows R seed) := by
  apply monotone_nat_of_le_succ
  intro n a ha
  obtain ⟨b,hab⟩ := hleft a
  exact rows_step R seed ha ⟨b,hab,hab⟩

private theorem columns_mono (hleft : ∀ a, ∃ b, R a b) : Monotone (columns R seed) := by
  intro n m hnm b hb
  obtain ⟨a,ha,hab⟩ := hb
  exact ⟨a,rows_mono R seed hleft hnm ha,hab⟩

private theorem mem_rows_of_walk {k n : Nat} {a b : A} (ha : a ∈ rows R seed k)
    (p : Directed (CommonRight R) a n b) : b ∈ rows R seed (k+n) := by
  induction p generalizing k with
  | nil => exact ha
  | @cons _ _ _ n he _ ih =>
    have h := ih (rows_step R seed ha he)
    rwa [show (k+1)+n = k+(n+1) by omega] at h

private theorem rows_full [Finite A] (hleft : ∀ a, ∃ b, R a b) (hlink : Linked R) :
    ∃ n, rows R seed n = Set.univ := by
  classical
  let : Nonempty A := ⟨seed⟩
  let length (a : A) := Classical.choose (hlink seed a)
  obtain ⟨a,hmax⟩ := Finite.exists_max length
  refine ⟨length a,Set.eq_univ_of_forall (fun b => rows_mono R seed hleft (hmax b) ?_)⟩
  simpa using mem_rows_of_walk R seed (show seed ∈ rows R seed 0 by simp [rows])
    (Classical.choose_spec (hlink seed b))

private theorem reach_of_rows {Z : Type i} {E : Z → Z → Prop} (act : A → Z) {n : Nat}
    (hstep : ∀ m < n, ∀ {a b : A} {c : B}, a ∈ rows R seed m → b ∈ rows R seed (m+1) →
      R a c → R b c → E (act a) (act b)) : ∀ a ∈ rows R seed n, Reach E (act seed) (act a) := by
  induction n with
  | zero =>
    intro a ha
    have he : a = seed := ha
    subst a
    exact reach_refl _
  | succ n ih =>
    intro a ha
    have hmem := ha
    obtain ⟨b,⟨a',ha',hab⟩,ha'b⟩ := hmem
    have p := ih (fun m hm => hstep m (Nat.lt_succ_of_lt hm)) a' ha'
    exact reach_trans p ⟨1,Directed.edge (hstep n (Nat.lt_succ_self n) ha' ha hab ha'b)⟩

variable {f : A → A → A → A} {g : B → B → B → B}

private theorem rows_closed (hf : Laws f) (hR : Compatible f g R) (n : Nat) : Closed f (rows R seed n) := by
  induction n with
  | zero =>
    intro a b c ha hb hc
    change a = seed at ha
    change b = seed at hb
    change c = seed at hc
    subst a b c
    exact hf.idem seed
  | succ n ih =>
    rintro a b c ⟨x,⟨a',ha',hax⟩,hax'⟩ ⟨y,⟨b',hb',hby⟩,hby'⟩ ⟨z,⟨c',hc',hcz⟩,hcz'⟩
    exact ⟨g x y z,⟨f a' b' c',ih ha' hb' hc',hR hax hby hcz⟩,hR hax' hby' hcz'⟩

private theorem columns_closed (hf : Laws f) (hR : Compatible f g R) (n : Nat) : Closed g (columns R seed n) := by
  rintro a b c ⟨x,hx,hxa⟩ ⟨y,hy,hyb⟩ ⟨z,hz,hzc⟩
  exact ⟨f x y z,rows_closed R seed hf hR n hx hy hz,hR hxa hyb hzc⟩

private theorem linked_on_rows (hleft : ∀ a, ∃ b, R a b) (n : Nat) :
    Linked (fun (a : rows R seed n) b => R a.val b) := by
  classical
  have hs : seed ∈ rows R seed n := rows_mono R seed hleft (Nat.zero_le n) rfl
  let lift (a : A) : rows R seed n := if h : a ∈ rows R seed n then ⟨a,h⟩ else ⟨seed,hs⟩
  apply linked_of_seed (a := lift seed)
  intro a
  have p := reach_of_rows R seed lift (E := CommonRight (fun (a : rows R seed n) b => R a.val b))
    (n := n) (fun m hm a' b' c ha' hb' hac hbc => by
      have ha'' := rows_mono R seed hleft (Nat.le_of_lt hm) ha'
      have hb'' := rows_mono R seed hleft (Nat.succ_le_of_lt hm) hb'
      exact ⟨c,by simpa [lift,ha'',hb''] using And.intro hac hbc⟩) a.val a.property
  have he : lift a.val = a := by simp [lift,a.property]
  exact he ▸ p

private theorem linked_on_columns (hleft : ∀ a, ∃ b, R a b) {n : Nat}
    (hfull : rows R seed (n+1) = Set.univ) : Linked (fun a (b : columns R seed n) => R a b.val) := by
  apply linked_of_seed (a := seed)
  intro a
  apply reach_of_rows R seed id (n := n+1) ?_ a (hfull ▸ Set.mem_univ _)
  intro m hm x y c hx _ hxc hyc
  exact ⟨⟨c,columns_mono R seed hleft (Nat.le_of_lt_succ hm) ⟨x,hx,hxc⟩⟩,hxc,hyc⟩

/-- Just before the first full row stage, either the rows or the columns
    form a proper closed restriction that is still subdirect and linked. -/
private theorem smaller_linked_restriction [Finite A] (hf : Laws f) (hR : Compatible f g R)
    (hleft : ∀ a, ∃ b, R a b) (hlink : Linked R) (hne : ∃ a : A, a ≠ seed) :
    (∃ C : Set A, C ≠ Set.univ ∧ Closed f C ∧
      (∀ a : C, ∃ b, R a.val b) ∧ (∀ b, ∃ a : C, R a.val b) ∧ Linked (fun (a : C) b => R a.val b)) ∨
    (∃ D : Set B, D ≠ Set.univ ∧ Closed g D ∧
      (∀ a, ∃ b : D, R a b.val) ∧ (∀ b : D, ∃ a, R a b.val) ∧ Linked (fun a (b : D) => R a b.val)) := by
  classical
  have hfull := rows_full R seed hleft hlink
  have hs : Nat.find hfull ≠ 0 := by
    intro he
    obtain ⟨a,ha⟩ := hne
    have hh := Nat.find_spec hfull
    rw [he] at hh
    exact ha (show a ∈ rows R seed 0 from hh ▸ Set.mem_univ _)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hs
  have hmfull : rows R seed (m+1) = Set.univ := by
    rw [← show Nat.find hfull = m+1 from hm]
    exact Nat.find_spec hfull
  by_cases hcols : columns R seed m = Set.univ
  · left
    have hproper : rows R seed m ≠ Set.univ := Nat.find_min hfull (by rw [hm]; exact Nat.lt_succ_self _)
    refine ⟨rows R seed m,hproper,rows_closed R seed hf hR m,fun a => hleft a.val,?_,linked_on_rows R seed hleft m⟩
    intro b
    obtain ⟨a,ha,hab⟩ := (show b ∈ columns R seed m from hcols ▸ Set.mem_univ _)
    exact ⟨⟨a,ha⟩,hab⟩
  · right
    refine ⟨columns R seed m,hcols,columns_closed R seed hf hR m,?_,?_,linked_on_columns R seed hleft hmfull⟩
    · intro a
      obtain ⟨b,hb,hab⟩ := (show a ∈ rows R seed (m+1) from hmfull ▸ Set.mem_univ _)
      exact ⟨⟨b,hb⟩,hab⟩
    · rintro ⟨b,a,_,hab⟩
      exact ⟨a,hab⟩

end Stages

private theorem card_lt_of_proper [Finite A] {C : Set A} (h : C ≠ Set.univ) : Nat.card C < Nat.card A := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let : Fintype C := Fintype.ofFinite C
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
  intro hs
  apply h
  apply Set.eq_univ_of_forall
  intro a
  obtain ⟨x,hx⟩ := hs a
  exact hx ▸ x.property

private theorem Compatible.restrictLeft {f : A → A → A → A} {g : B → B → B → B} {R : A → B → Prop}
    (hR : Compatible f g R) {C : Set A} (hC : Closed f C) :
    Compatible (restrictOp hC) g (fun (a : C) b => R a.val b) := by
  intro _ _ _ _ _ _ ha hb hc
  exact hR ha hb hc

section LiftRectangle

variable {f : A → A → A → A} {g : B → B → B → B} {R : A → B → Prop} {C : Set A} {D : Set B}

/-- A full row can start outside the target component. Selecting it over
    one row that meets the component brings a full row inside. -/
private theorem rectangle_of_any_row (hf : Laws f) (hg : Laws g) (hR : Compatible f g R)
    (hleft : ∀ a, ∃ b, R a b) (hC : IsTerminalComponent f C) (hD : IsTerminalComponent g D)
    (hmeet : ∃ a ∈ C, ∃ b ∈ D, R a b) (a₀ : A) (hrow : ∀ b ∈ D, R a₀ b) : ∀ a ∈ C, ∀ b ∈ D, R a b := by
  obtain ⟨a,ha,b,hb,hab⟩ := hmeet
  let new := select f a₀ a
  have hnew := hC.forward_closed ha (hf.select_step a a₀)
  have hseed : R new b := (show select g b b = b from hg.idem b) ▸ hR.select (hrow b hb) hab
  clear hab
  apply rectangle_of_row hf hg hR hleft hC hD hnew
  intro d hd
  obtain ⟨n,hw⟩ := hD.connected hb hd
  clear hd
  induction hw with
  | nil => exact hseed
  | cons he _ ih =>
    have hc := hD.forward_closed hb he
    have hout := hR.select (hrow _ hc) hseed
    rw [show select f a₀ new = new from hf.select_absorb a₀ a,he] at hout
    exact ih hc hout

end LiftRectangle

private theorem linked_rectangle_aux (size : Nat) {A : Type u} {B : Type v} [Finite A] [Finite B]
    (hsize : Nat.card A + Nat.card B = size)
    {f : A → A → A → A} {g : B → B → B → B} {R : A → B → Prop} {C : Set A} {D : Set B}
    (hf : Laws f) (hg : Laws g) (hR : Compatible f g R) (hleft : ∀ a, ∃ b, R a b)
    (hright : ∀ b, ∃ a, R a b) (hlink : Linked R) (hC : IsTerminalComponent f C)
    (hD : IsTerminalComponent g D) (hmeet : ∃ a ∈ C, ∃ b ∈ D, R a b) :
    ∀ a ∈ C, ∀ b ∈ D, R a b := by
  induction size using Nat.strong_induction_on generalizing A B with
  | ind size ih =>
    obtain ⟨seed,hs⟩ := hC.nonempty
    by_cases hne : ∃ a : A, a ≠ seed
    · rcases smaller_linked_restriction R seed hf hR hleft hlink hne with
        ⟨C',hproper,hC',hleft',hright',hlink'⟩ | ⟨D',hproper,hD',hleft',hright',hlink'⟩
      · let R' (a : C') b := R a.val b
        have hf' := hf.restrict hC'
        have hR' := hR.restrictLeft hC'
        let U : Set C' := {a | ∃ b ∈ D, R' a b}
        have hUne : U.Nonempty := by
          obtain ⟨b,hb⟩ := hD.nonempty
          obtain ⟨a,hab⟩ := hright' b
          exact ⟨a,b,hb,hab⟩
        obtain ⟨K,hK,hcomp⟩ := terminal_in hUne (fun _ _ ha he => preimage_step hg hR' hD hleft' ha he)
        obtain ⟨a,ha⟩ := hcomp.nonempty
        have hlt : Nat.card C' + Nat.card B < size := hsize ▸ Nat.add_lt_add_right (card_lt_of_proper hproper) _
        have hfull := ih _ hlt rfl hf' hg hR' hleft' hright' hlink' hcomp hD ⟨a,ha,hK ha⟩
        exact rectangle_of_any_row hf hg hR hleft hC hD hmeet a.val (hfull a ha)
      · let R' a (b : D') := R a b.val
        have hg' := hg.restrict hD'
        have hR' := (hR.swap.restrictLeft hD').swap
        let U : Set D' := {b | ∃ a ∈ C, R' a b}
        have hUne : U.Nonempty := by
          obtain ⟨b,hab⟩ := hleft' seed
          exact ⟨b,seed,hs,hab⟩
        obtain ⟨K,hK,hcomp⟩ := terminal_in hUne (fun _ _ hb he => preimage_step hf hR'.swap hC hright' hb he)
        obtain ⟨b,hb⟩ := hcomp.nonempty
        have hlt : Nat.card A + Nat.card D' < size := hsize ▸ Nat.add_lt_add_left (card_lt_of_proper hproper) _
        obtain ⟨a,ha,hab⟩ := hK hb
        have hfull := ih _ hlt rfl hf hg' hR' hleft' hright' hlink' hC hcomp ⟨a,ha,b,hb,hab⟩
        have hmeet' : ∃ b ∈ D, ∃ a ∈ C, R a b := by
          obtain ⟨a,ha,b,hb,hab⟩ := hmeet
          exact ⟨b,hb,a,ha,hab⟩
        have hrow := rectangle_of_any_row hg hf hR.swap hright hD hC hmeet' b.val (fun a ha => hfull a ha b hb)
        exact fun a ha b hb => hrow b hb a ha
    · intro a _ b _
      obtain ⟨a',ha'⟩ := hright b
      have he (x : A) : x = seed := by
        by_contra hx
        exact hne ⟨x,hx⟩
      exact ((he a').trans (he a).symm) ▸ ha'

/-- Bulatov's linked rectangle lemma for finite normalized algebras,
    including products and subuniverses of conservative WNU algebras. -/
theorem linked_rectangle [Finite A] [Finite B]
    {f : A → A → A → A} {g : B → B → B → B} {R : A → B → Prop} {C : Set A} {D : Set B}
    (hf : Laws f) (hg : Laws g) (hR : Compatible f g R) (hleft : ∀ a, ∃ b, R a b)
    (hright : ∀ b, ∃ a, R a b) (hlink : Linked R) (hC : IsTerminalComponent f C)
    (hD : IsTerminalComponent g D) (hmeet : ∃ a ∈ C, ∃ b ∈ D, R a b) :
    ∀ a ∈ C, ∀ b ∈ D, R a b :=
  linked_rectangle_aux _ rfl hf hg hR hleft hright hlink hC hD hmeet

end NspFormalization.BulatovComponents
