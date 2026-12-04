import NspFormalization.Operations

namespace NspFormalization.BinaryExtraction

universe u v w j
variable {S : Type u} {X : S → Type v} {A : Palette S X}

abbrev Edge (X : S → Type v) (s t : S) := X s × X t

def colour (A : Palette S X) {s t : S} (e : Edge X s t) : A.Colour s t :=
  A.colour s t e.1 e.2

def two {α : Type*} (a b : α) : Fin 2 → α := fun i => if i = 0 then a else b
@[simp] theorem two_zero {α : Type*} (a b : α) : two a b 0 = a := rfl
@[simp] theorem two_one {α : Type*} (a b : α) : two a b 1 = b := by simp [two]

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

theorem two_eta {α : Type*} (f : Fin 2 → α) : two (f 0) (f 1) = f := by
  funext i; rcases fin2_cases i with rfl | rfl <;> simp

def applyEdge (f : Operation X 2) {s t : S} (e d : Edge X s t) : Edge X s t :=
  (f s (two e.1 d.1), f t (two e.2 d.2))

def mapEdge (a : Relabelling A) {s t : S} (e : Edge X s t) : Edge X s t :=
  (a.forward s e.1, a.forward t e.2)

@[simp] theorem colour_mapEdge (a : Relabelling A) {s t : S} (e : Edge X s t) :
    colour A (mapEdge a e) = colour A e := a.preserves _ _ _ _

@[simp] theorem applyEdge_projection_zero {s t : S} (e d : Edge X s t) :
    applyEdge (projection 0) e d = e := by simp [applyEdge, projection]
@[simp] theorem applyEdge_projection_one {s t : S} (e d : Edge X s t) :
    applyEdge (projection 1) e d = d := by simp [applyEdge, projection]

@[simp] theorem applyEdge_postcompose (a : Relabelling A) (f : Operation X 2)
    {s t : S} (e d : Edge X s t) : applyEdge (postcompose a f) e d = mapEdge a (applyEdge f e d) := rfl

theorem applyEdge_compose (f g h : Operation X 2) {s t : S} (e d : Edge X s t) :
    applyEdge (compose f (two g h)) e d = applyEdge f (applyEdge g e d) (applyEdge h e d) := by
  have eq (s : S) (x y : X s) : (fun r => two g h r s (two x y)) = two (g s (two x y)) (h s (two x y)) := by
    funext r; rcases fin2_cases r with rfl | rfl <;> simp
  exact Prod.ext (congrArg (f s) (eq s e.1 d.1)) (congrArg (f t) (eq t e.2 d.2))

theorem output_choice {f : Operation X 2} (hf : ListPreserving A f) {s t : S} (e d : Edge X s t) :
    colour A (applyEdge f e d) = colour A e ∨ colour A (applyEdge f e d) = colour A d := by
  obtain ⟨r, hr⟩ := hf (⟨s,two e.1 d.1⟩,⟨t,two e.2 d.2⟩)
  change colour A (applyEdge f e d) = A.colour s t (two e.1 d.1 r) (two e.2 d.2 r) at hr
  rcases fin2_cases r with rfl | rfl
  · exact Or.inl (by simpa [colour] using hr)
  · exact Or.inr (by simpa [colour] using hr)

structure Word (A : Palette S X) where
  s : S
  t : S
  first : A.Colour s t
  second : A.Colour s t
  distinct : first ≠ second

namespace Word

def pick (p : Word A) (r : Fin 2) : A.Colour p.s p.t := two p.first p.second r
@[simp] theorem at_zero (p : Word A) : p.pick 0 = p.first := rfl
@[simp] theorem at_one (p : Word A) : p.pick 1 = p.second := by simp [pick]

theorem pick_injective (p : Word A) : Function.Injective p.pick := by
  intro a b h
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
  · rfl
  · exact (p.distinct (by simpa using h)).elim
  · exact (p.distinct (by simpa using h.symm)).elim
  · rfl

end Word

structure Test (p : Word A) where
  first : Edge X p.s p.t
  second : Edge X p.s p.t
  first_colour : colour A first = p.first
  second_colour : colour A second = p.second

abbrev AnyTest (A : Palette S X) := Sigma (Test (A := A))

namespace Test

variable {p : Word A}

def output (t : Test p) (f : Operation X 2) : Edge X p.s p.t := applyEdge f t.first t.second

def chooses (t : Test p) (f : Operation X 2) (r : Fin 2) : Prop := colour A (t.output f) = p.pick r

theorem projection_chooses (t : Test p) (r : Fin 2) : t.chooses (projection r) r := by
  rcases fin2_cases r with rfl | rfl
  · simpa [chooses,output] using t.first_colour
  · simpa [chooses,output] using t.second_colour

theorem chooses_unique (t : Test p) {f : Operation X 2} {r k : Fin 2}
    (hr : t.chooses f r) (hk : t.chooses f k) : r = k := p.pick_injective (hr.symm.trans hk)

theorem chooses_some (t : Test p) {f : Operation X 2} (hf : ListPreserving A f) :
    t.chooses f 0 ∨ t.chooses f 1 := by
  rcases output_choice hf t.first t.second with h | h
  · exact Or.inl (h.trans t.first_colour)
  · exact Or.inr (by simpa [chooses,output] using h.trans t.second_colour)

theorem post_chooses (t : Test p) (a : Relabelling A) {f : Operation X 2} {r : Fin 2}
    (h : t.chooses f r) : t.chooses (postcompose a f) r := by
  simpa [chooses,output] using h

theorem compose_chooses (t : Test p) {f g h : Operation X 2} {r : Fin 2}
    (hf : ListPreserving A f) (hg : t.chooses g r) (hh : t.chooses h r) :
    t.chooses (compose f (two g h)) r := by
  unfold chooses output at *
  rw [applyEdge_compose]
  rcases output_choice hf (applyEdge g t.first t.second) (applyEdge h t.first t.second) with H | H
  · exact H.trans hg
  · exact H.trans hh

def asPair (t : Test p) : EvalPair X 2 :=
  (⟨p.s, two t.first.1 t.second.1⟩, ⟨p.t, two t.first.2 t.second.2⟩)

def condition (t : Test p) (r : Fin 2) : FiniteCondition A (Power X 2) where
  support := [t.asPair.1,t.asPair.2]
  test f := t.chooses f r
  invariant := by
    intro f g h hf
    exact (h p.s p.t (two t.first.1 t.second.1) (two t.first.2 t.second.2) (by simp [asPair]) (by simp [asPair])).symm.trans hf

end Test

/-- The selected binary operations and the action used for their witnesses.
    Closure and compactness are explicit, not inferred for a restriction. -/
structure Context (A : Palette S X) where
  allowed : Operation X 2 → Prop
  action : Relabelling A → Prop
  preserves : ∀ f, allowed f → ListPreserving A f
  projections : ∀ r, allowed (projection r)
  mix : ∀ f g h, allowed f → allowed g → allowed h → allowed (compose f (two g h))
  post : ∀ a f, action a → allowed f → allowed (postcompose a f)

namespace Context

variable (C : Context A)

def Feasible (choice : Word A → Fin 2) (tests : Finset (AnyTest A)) : Prop :=
  ∃ f, C.allowed f ∧ ∀ t ∈ tests, t.2.chooses f (choice t.1)

def ChoiceCompact : Prop := ∀ choice : Word A → Fin 2,
  (∀ tests : Finset (AnyTest A), C.Feasible choice tests) →
  ∃ f, C.allowed f ∧ ∀ (p : Word A) (t : Test p), t.chooses f (choice p)

/-- The action must be transitive on actual edges of a common colour. -/
def EdgeTransitive : Prop := ∀ s t (e d : Edge X s t), colour A e = colour A d →
  ∃ a, C.action a ∧ mapEdge a e = d

structure Witness (p q : Word A) where
  rel : Edge X p.s p.t → Edge X q.s q.t → Prop
  invariant : ∀ a, C.action a → ∀ e d, rel e d → rel (mapEdge a e) (mapEdge a d)
  preserved : ∀ f, C.allowed f → ∀ e e' d d', rel e d → rel e' d' →
    rel (applyEdge f e e') (applyEdge f d d')
  first_corner : ∃ e d, rel e d ∧ colour A e = p.first ∧ colour A d = q.first
  second_corner : ∃ e d, rel e d ∧ colour A e = p.second ∧ colour A d = q.second
  forbidden : ∀ e d, rel e d → colour A e = p.first → colour A d ≠ q.second

def Implies (p q : Word A) : Prop := Nonempty (C.Witness p q)

def Closed (choice : Word A → Fin 2) : Prop := ∀ p q, C.Implies p q → choice p = 0 → choice q = 0

theorem feasible_mono {choice : Word A → Fin 2} {s t : Finset (AnyTest A)} (hst : s ⊆ t) :
    C.Feasible choice t → C.Feasible choice s := by
  rintro ⟨f,hf,ht⟩
  exact ⟨f,hf,fun x hx => ht x (hst hx)⟩

theorem minimal_bad [DecidableEq (AnyTest A)] {choice : Word A → Fin 2} (tests : Finset (AnyTest A))
    (hbad : ¬ C.Feasible choice tests) :
    ∃ bad, bad ⊆ tests ∧ ¬ C.Feasible choice bad ∧ ∀ t ∈ bad, C.Feasible choice (bad.erase t) := by
  classical
  induction tests using Finset.strongInductionOn with
  | _ tests ih =>
    by_cases h : ∀ t ∈ tests, C.Feasible choice (tests.erase t)
    · exact ⟨tests,Finset.Subset.rfl,hbad,h⟩
    · push Not at h
      obtain ⟨t,ht,htbad⟩ := h
      obtain ⟨bad,hsub,hb,hm⟩ := ih (tests.erase t) (Finset.erase_ssubset ht) htbad
      exact ⟨bad,hsub.trans (Finset.erase_subset _ _),hb,hm⟩

/-- A minimal failed choice family yields an implication between one first
    choice and one second choice. The witness is a relation on actual edges. -/
theorem closed_finite (choice : Word A → Fin 2) (hc : C.Closed choice)
    (tests : Finset (AnyTest A)) : C.Feasible choice tests := by
  classical
  by_contra hbad
  obtain ⟨bad,_,hb,hm⟩ := C.minimal_bad tests hbad
  have hasFirst : ∃ p ∈ bad, choice p.1 = 0 := by
    by_contra hn
    apply hb
    refine ⟨projection 1,C.projections 1,?_⟩
    intro t ht
    have he : choice t.1 = 1 := (fin2_cases _).resolve_left (fun h => hn ⟨t,ht,h⟩)
    rw [he]
    exact t.2.projection_chooses 1
  have hasSecond : ∃ q ∈ bad, choice q.1 = 1 := by
    by_contra hn
    apply hb
    refine ⟨projection 0,C.projections 0,?_⟩
    intro t ht
    have he : choice t.1 = 0 := (fin2_cases _).resolve_right (fun h => hn ⟨t,ht,h⟩)
    rw [he]
    exact t.2.projection_chooses 0
  obtain ⟨p,hp,hpc⟩ := hasFirst
  obtain ⟨q,hq,hqc⟩ := hasSecond
  have hpq : p ≠ q := by intro h; subst q; rw [hpc] at hqc; omega
  let rest := (bad.erase p).erase q
  have fail_removed (t : AnyTest A) (f : Operation X 2) (hf : C.allowed f)
      (hother : ∀ x ∈ bad.erase t, x.2.chooses f (choice x.1)) : ¬ t.2.chooses f (choice t.1) := by
    intro ht
    apply hb
    refine ⟨f,hf,?_⟩
    intro x hx
    by_cases h : x = t
    · subst x; exact ht
    · exact hother x (Finset.mem_erase.mpr ⟨h,hx⟩)
  obtain ⟨f0,hf0,ht0⟩ := hm q hq
  obtain ⟨f1,hf1,ht1⟩ := hm p hp
  have p0 : p.2.chooses f0 0 := by simpa only [hpc] using ht0 p (Finset.mem_erase.mpr ⟨hpq,hp⟩)
  have q1 : q.2.chooses f1 1 := by simpa only [hqc] using ht1 q (Finset.mem_erase.mpr ⟨Ne.symm hpq,hq⟩)
  have q0 : q.2.chooses f0 0 := (q.2.chooses_some (C.preserves f0 hf0)).resolve_right (by
    intro h; apply fail_removed q f0 hf0 ht0; simpa only [hqc] using h)
  have p1 : p.2.chooses f1 1 := (p.2.chooses_some (C.preserves f1 hf1)).resolve_left (by
    intro h; apply fail_removed p f1 hf1 ht1; simpa only [hpc] using h)
  let rel (e : Edge X p.1.s p.1.t) (d : Edge X q.1.s q.1.t) : Prop :=
    ∃ f, C.allowed f ∧ (∀ t ∈ rest, t.2.chooses f (choice t.1)) ∧ p.2.output f = e ∧ q.2.output f = d
  have hw : C.Implies p.1 q.1 := by
    refine ⟨{
      rel := rel
      invariant := ?_
      preserved := ?_
      first_corner := ?_
      second_corner := ?_
      forbidden := ?_ }⟩
    · intro a ha e d h
      obtain ⟨f,hf,ht,rfl,rfl⟩ := h
      exact ⟨postcompose a f,C.post a f ha hf,fun t hm => t.2.post_chooses a (ht t hm),rfl,rfl⟩
    · intro f hf e e' d d' h h'
      obtain ⟨g,hg,hgt,rfl,rfl⟩ := h
      obtain ⟨k,hk,hkt,rfl,rfl⟩ := h'
      refine ⟨compose f (two g k),C.mix f g k hf hg hk,fun t ht =>
        t.2.compose_chooses (C.preserves f hf) (hgt t ht) (hkt t ht),?_,?_⟩
      · exact applyEdge_compose f g k p.2.first p.2.second
      · exact applyEdge_compose f g k q.2.first q.2.second
    · refine ⟨p.2.output f0,q.2.output f0,⟨f0,hf0,?_,rfl,rfl⟩,p0,q0⟩
      intro t ht
      obtain ⟨htq,ht⟩ := Finset.mem_erase.mp ht
      exact ht0 t (Finset.mem_erase.mpr ⟨htq,Finset.mem_of_mem_erase ht⟩)
    · refine ⟨p.2.output f1,q.2.output f1,⟨f1,hf1,?_,rfl,rfl⟩,?_⟩
      · intro t ht
        exact ht1 t (Finset.mem_of_mem_erase ht)
      · exact ⟨by simpa only [Test.chooses,Word.at_one] using p1,by simpa only [Test.chooses,Word.at_one] using q1⟩
    · intro e d hr he hd
      obtain ⟨f,hf,ht,rfl,rfl⟩ := hr
      apply hb
      refine ⟨f,hf,?_⟩
      intro t htbad
      by_cases htp : t = p
      · subst t; rw [hpc]; exact he
      by_cases htq : t = q
      · subst t; rw [hqc]; simpa only [Test.chooses,Word.at_one] using hd
      exact ht t (Finset.mem_erase.mpr ⟨htq,Finset.mem_erase.mpr ⟨htp,htbad⟩⟩)
  have h := hc p.1 q.1 hw hpc
  rw [h] at hqc
  omega

/-- Canonical choices necessarily respect the witnessed implications. -/
theorem choices_closed {choice : Word A → Fin 2} {f : Operation X 2}
    (hf : C.allowed f) (ht : ∀ (p : Word A) (t : Test p), t.chooses f (choice p)) : C.Closed choice := by
  intro p q ⟨W⟩ hp
  obtain ⟨e0,d0,h0,he0,hd0⟩ := W.first_corner
  obtain ⟨e1,d1,h1,he1,hd1⟩ := W.second_corner
  let pTest : Test p := ⟨e0,e1,he0,he1⟩
  let qTest : Test q := ⟨d0,d1,hd0,hd1⟩
  have hfirst := ht p pTest
  rw [hp] at hfirst
  have hr := W.preserved f hf e0 e1 d0 d1 h0 h1
  rcases fin2_cases (choice q) with hq | hq
  · exact hq
  · have hsecond := ht q qTest
    rw [hq] at hsecond
    change colour A (applyEdge f d0 d1) = q.pick 1 at hsecond
    exact (W.forbidden _ _ hr hfirst (hsecond.trans (Word.at_one q))).elim

/-- Exact characterization of simultaneous canonical choices by implications. -/
theorem extraction (hcompact : C.ChoiceCompact) (choice : Word A → Fin 2) :
    C.Closed choice ↔ ∃ f, C.allowed f ∧ ∀ (p : Word A) (t : Test p), t.chooses f (choice p) := by
  constructor
  · intro hc
    exact hcompact choice (C.closed_finite choice hc)
  · rintro ⟨f,hf,ht⟩
    exact C.choices_closed hf ht

/-- Nonvacuous uniformity; unrealized palette entries do not create
    artificial conflicting forced choices. -/
def Uniform (f : Operation X 2) (p : Word A) (r : Fin 2) : Prop :=
  Nonempty (Test p) ∧ ∀ t : Test p, t.chooses f r

theorem uniform_ne {f : Operation X 2} {p : Word A} (h : Uniform f p 0) : ¬ Uniform f p 1 := by
  intro h'
  obtain ⟨t⟩ := h.1
  have he := t.chooses_unique (h.2 t) (h'.2 t)
  omega

theorem propagate_first (ha : C.EdgeTransitive) {p q : Word A} (hi : C.Implies p q)
    {f : Operation X 2} (hf : C.allowed f) (hu : Uniform f p 0) : Uniform f q 0 := by
  obtain ⟨W⟩ := hi
  obtain ⟨e0,d0,h0,he0,hd0⟩ := W.first_corner
  obtain ⟨e1,d1,h1,he1,hd1⟩ := W.second_corner
  refine ⟨⟨⟨d0,d1,hd0,hd1⟩⟩,?_⟩
  intro t
  obtain ⟨a0,ha0,hm0⟩ := ha _ _ d0 t.first (hd0.trans t.first_colour.symm)
  obtain ⟨a1,ha1,hm1⟩ := ha _ _ d1 t.second (hd1.trans t.second_colour.symm)
  let aligned : Test p := ⟨mapEdge a0 e0,mapEdge a1 e1,by simpa using he0,by simpa using he1⟩
  have hfirst := hu.2 aligned
  have hr := W.preserved f hf _ _ _ _ (W.invariant a0 ha0 _ _ h0) (W.invariant a1 ha1 _ _ h1)
  rw [hm0,hm1] at hr
  rcases t.chooses_some (C.preserves f hf) with h | h
  · exact h
  · change colour A (applyEdge f t.first t.second) = q.pick 1 at h
    exact (W.forbidden _ _ hr hfirst (h.trans (Word.at_one q))).elim

theorem propagate_second (ha : C.EdgeTransitive) {p q : Word A} (hi : C.Implies p q)
    {f : Operation X 2} (hf : C.allowed f) (hu : Uniform f q 1) : Uniform f p 1 := by
  obtain ⟨W⟩ := hi
  obtain ⟨e0,d0,h0,he0,hd0⟩ := W.first_corner
  obtain ⟨e1,d1,h1,he1,hd1⟩ := W.second_corner
  refine ⟨⟨⟨e0,e1,he0,he1⟩⟩,?_⟩
  intro t
  obtain ⟨a0,ha0,hm0⟩ := ha _ _ e0 t.first (he0.trans t.first_colour.symm)
  obtain ⟨a1,ha1,hm1⟩ := ha _ _ e1 t.second (he1.trans t.second_colour.symm)
  let aligned : Test q := ⟨mapEdge a0 d0,mapEdge a1 d1,by simpa using hd0,by simpa using hd1⟩
  have hsecond := hu.2 aligned
  have hr := W.preserved f hf _ _ _ _ (W.invariant a0 ha0 _ _ h0) (W.invariant a1 ha1 _ _ h1)
  rw [hm0,hm1] at hr
  rcases t.chooses_some (C.preserves f hf) with h | h
  · change colour A (applyEdge f (mapEdge a0 d0) (mapEdge a1 d1)) = q.pick 1 at hsecond
    exact (W.forbidden _ _ hr h (hsecond.trans (Word.at_one q))).elim
  · exact h

/-- Reflexive transitive closure of the implication relation. -/
inductive Reach : Word A → Word A → Prop where
  | refl (p : Word A) : Reach p p
  | step {p q r : Word A} : Reach p q → C.Implies q r → Reach p r

theorem reach_first (ha : C.EdgeTransitive) {p q : Word A} (h : C.Reach p q)
    {f : Operation X 2} (hf : C.allowed f) (hu : Uniform f p 0) : Uniform f q 0 := by
  induction h with
  | refl => exact hu
  | step _ hi ih => exact C.propagate_first ha hi hf ih

theorem reach_second (ha : C.EdgeTransitive) {p q : Word A} (h : C.Reach p q)
    {f : Operation X 2} (hf : C.allowed f) (hu : Uniform f q 1) : Uniform f p 1 := by
  induction h with
  | refl => exact hu
  | step _ hi ih => exact ih (C.propagate_second ha hi hf hu)

/-- Arbitrary prescribed first and second choices extend iff there is no
    directed implication path from a first prescription to a second one. -/
theorem extend_choices (hcompact : C.ChoiceCompact) (first second : Word A → Prop)
    (hsep : ∀ p q, first p → second q → ¬ C.Reach p q) :
    ∃ choice : Word A → Fin 2, ∃ f, C.allowed f ∧
      (∀ p (t : Test p), t.chooses f (choice p)) ∧
      (∀ p, first p → choice p = 0) ∧ (∀ p, second p → choice p = 1) := by
  classical
  let P (q : Word A) := ∃ p, first p ∧ C.Reach p q
  let choice (q : Word A) : Fin 2 := if P q then 0 else 1
  have hc : C.Closed choice := by
    intro p q hi hp
    have hP : P p := by by_contra hn; simp [choice,hn] at hp
    obtain ⟨r,hr,hreach⟩ := hP
    exact ite_eq_left (show P q from ⟨r,hr,.step hreach hi⟩)
  obtain ⟨f,hf,ht⟩ := (C.extraction hcompact choice).mp hc
  refine ⟨choice,f,hf,ht,?_,?_⟩
  · intro p hp
    exact ite_eq_left (show P p from ⟨p,hp,.refl p⟩)
  · intro q hq
    apply ite_eq_right
    rintro ⟨p,hp,hr⟩
    exact hsep p q hp hq hr

/-- Canonical replacement preserves every nonvacuously uniform choice of
    the old operation and one additional witnessed choice, in either direction. -/
theorem canonical_replacement (hcompact : C.ChoiceCompact) (ha : C.EdgeTransitive)
    {f : Operation X 2} (hf : C.allowed f) {p : Word A} (t : Test p) (r : Fin 2)
    (ht : t.chooses f r) :
    ∃ choice : Word A → Fin 2, ∃ g, C.allowed g ∧
      (∀ q (x : Test q), x.chooses g (choice q)) ∧ choice p = r ∧
      ∀ q k, Uniform f q k → choice q = k := by
  let first (q : Word A) := Uniform f q 0 ∨ (q = p ∧ r = 0)
  let second (q : Word A) := Uniform f q 1 ∨ (q = p ∧ r = 1)
  have hsep : ∀ q z, first q → second z → ¬ C.Reach q z := by
    intro q z hq hz hr
    rcases hq with hq | ⟨rfl,h0⟩ <;> rcases hz with hz | ⟨rfl,h1⟩
    · exact uniform_ne (C.reach_first ha hr hf hq) hz
    · have h := t.chooses_unique ((C.reach_first ha hr hf hq).2 t) ht
      rw [h1] at h
      omega
    · have h := t.chooses_unique ((C.reach_second ha hr hf hz).2 t) ht
      rw [h0] at h
      omega
    · rw [h0] at h1; omega
  obtain ⟨choice,g,hg,hgtest,hfirst,hsecond⟩ := C.extend_choices hcompact first second hsep
  refine ⟨choice,g,hg,hgtest,?_,?_⟩
  · rcases fin2_cases r with rfl | rfl
    · exact hfirst p (Or.inr ⟨rfl,rfl⟩)
    · exact hsecond p (Or.inr ⟨rfl,rfl⟩)
  · intro q k hu
    rcases fin2_cases k with rfl | rfl
    · exact hfirst q (Or.inl hu)
    · exact hsecond q (Or.inl hu)

end Context

instance [Countable S] [∀ s t, Finite (A.Colour s t)] : Countable (Word A) := by
  let enc (p : Word A) : Σ s : S, Σ t : S, A.Colour s t × A.Colour s t := ⟨p.s,p.t,p.first,p.second⟩
  apply Function.Injective.countable (f := enc)
  intro ⟨s,t,a,b,hab⟩ ⟨s',t',a',b',hab'⟩ h
  have hs : s = s' := congrArg Sigma.fst h
  subst s'
  have hh : (⟨t,a,b⟩ : Σ t : S, A.Colour s t × A.Colour s t) = ⟨t',a',b'⟩ :=
    eq_of_heq (Sigma.mk.inj h).2
  have ht : t = t' := congrArg Sigma.fst hh
  subst t'
  have he : (a,b) = (a',b') := eq_of_heq (Sigma.mk.inj hh).2
  cases he
  rfl

instance [∀ s, Countable (X s)] (p : Word A) : Countable (Test p) := by
  apply Function.Injective.countable (f := fun t : Test p => (t.first,t.second))
  intro ⟨e,d,he,hd⟩ ⟨e',d',he',hd'⟩ h
  have h1 : e = e' := congrArg Prod.fst h
  have h2 : d = d' := congrArg Prod.snd h
  subst e'; subst d'; rfl

/-- Actual list polymorphisms pinned on a real frame. The permitted action
    is exactly the pointwise frame stabilizer. -/
def pinned (A : Palette S X) {J : S → Type j} (g : Assignment J X) : Context A where
  allowed f := Pins g f ∧ ListPreserving A f
  action a := ∀ s x, a.forward s (g s x) = g s x
  preserves _ h := h.2
  projections r := ⟨projection_pins g r,projection_preserves r⟩
  mix f g' h hf hg hh := ⟨compose_pins hf.1 (fun r => by rcases fin2_cases r with rfl | rfl <;> simp only [two_zero,two_one]; exact hg.1; exact hh.1),
    compose_preserves hf.2 (fun r => by rcases fin2_cases r with rfl | rfl <;> simp only [two_zero,two_one]; exact hg.2; exact hh.2)⟩
  post a f ha hf := ⟨fun s x => by change a.forward s (f s (frameIndex g 2 s x)) = g s x; rw [hf.1 s x]; exact ha s x,
    postcompose_preserves a hf.2⟩

/-- No compactness postulate is needed for the real pinned list clone. -/
theorem pinned_compact [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    {J : S → Type j} (g : Assignment J X) (hJ : FiniteFamily J)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) : (pinned A g).ChoiceCompact := by
  classical
  intro choice hsat
  let cond (t : AnyTest A) := t.2.condition (choice t.1)
  have sat (qs : List (Sum (EvalPair X 2) (AnyTest A))) : ∃ f : Operation X 2,
      Pins g f ∧ ∀ q ∈ qs, (operationCondition cond q).test f := by
    let pick : Sum (EvalPair X 2) (AnyTest A) → Option (AnyTest A) := fun q => match q with
      | .inl _ => none
      | .inr t => some t
    let tests := (qs.filterMap pick).toFinset
    obtain ⟨f,hf,ht⟩ := hsat tests
    refine ⟨f,hf.1,?_⟩
    intro q hq
    cases q with
    | inl p => exact hf.2 p
    | inr t => exact ht t (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.inr t,hq,rfl⟩))
  obtain ⟨f,hp,hpres,ht⟩ := operation_compactness g hJ hh cond sat
  exact ⟨f,⟨hp,hpres⟩,fun p t => ht ⟨p,t⟩⟩

/-- The unrestricted list clone is the pinned clone with an empty frame. -/
def emptyFrame (X : S → Type v) : Assignment (fun _ => PEmpty.{v+1}) X := fun _ x => PEmpty.elim x

def full (A : Palette S X) : Context A := pinned A (emptyFrame X)

theorem full_allowed (f : Operation X 2) : (full A).allowed f ↔ ListPreserving A f := by
  constructor
  · exact And.right
  · intro h; exact ⟨fun _ x => PEmpty.elim x,h⟩

theorem full_compact [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) : (full A).ChoiceCompact :=
  pinned_compact (emptyFrame X) ⟨[],fun x => PEmpty.elim x.2⟩ hh

/-- Two distinct formal positions, possibly in the same sort. -/
abbrev PairSlots (s t r : S) := ULift.{v} (Sum (PLift (s = r)) (PLift (t = r)))

def pairAssignment {s t : S} (e : Edge X s t) : Assignment (PairSlots s t) X := fun _ x =>
  match x.down with
  | .inl h => h.down ▸ e.1
  | .inr h => h.down ▸ e.2

theorem pairSlots_finite (s t : S) : FiniteFamily (PairSlots.{u,v} s t) := by
  refine ⟨[⟨s,⟨.inl ⟨rfl⟩⟩⟩,⟨t,⟨.inr ⟨rfl⟩⟩⟩],?_⟩
  rintro ⟨r,⟨⟨h⟩ | ⟨h⟩⟩⟩ <;> rcases h with ⟨h⟩ <;> subst r <;> simp

theorem full_edge_transitive (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) : (full A).EdgeTransitive := by
  intro s t e d he
  have same : ∀ r k x y, A.colour r k (pairAssignment e r x) (pairAssignment e k y) =
      A.colour r k (pairAssignment d r x) (pairAssignment d k y) := by
    rintro r k ⟨⟨hr⟩ | ⟨hr⟩⟩ ⟨⟨hk⟩ | ⟨hk⟩⟩ <;> rcases hr with ⟨hr⟩ <;> rcases hk with ⟨hk⟩ <;> subst r <;> subst k
    · exact ((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm
    · exact he
    · change A.colour t s e.2 e.1 = A.colour t s d.2 d.1
      exact (A.colour_converse s t e.1 e.2).trans ((congrArg (A.converse s t) he).trans (A.colour_converse s t d.1 d.2).symm)
    · exact ((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm
  obtain ⟨a,ha⟩ := relocates_of_homogeneous hh (pairSlots_finite s t) (pairAssignment e) (pairAssignment d) same
  refine ⟨a,fun _ x => PEmpty.elim x,Prod.ext ?_ ?_⟩
  · exact ha s ⟨.inl ⟨rfl⟩⟩
  · exact ha t ⟨.inr ⟨rfl⟩⟩

/-- Read a total colour table, including the forced equal-colour words. -/
noncomputable def readTable (choice : Word A → Fin 2) (s t : S) (a b : A.Colour s t) : A.Colour s t := by
  classical
  exact if h : a = b then a else (⟨s,t,a,b,h⟩ : Word A).pick (choice ⟨s,t,a,b,h⟩)

theorem reads_table {f : Operation X 2} (hf : ListPreserving A f) (choice : Word A → Fin 2)
    (ht : ∀ p (t : Test p), t.chooses f (choice p)) (s t : S) (e d : Edge X s t) :
    colour A (applyEdge f e d) = readTable choice s t (colour A e) (colour A d) := by
  classical
  by_cases h : colour A e = colour A d
  · simp only [readTable, dite_eq_left h]
    exact (output_choice hf e d).elim id (fun h' => h'.trans h.symm)
  · simp only [readTable, dite_eq_right h]
    exact ht ⟨s,t,colour A e,colour A d,h⟩ ⟨e,d,rfl,rfl⟩

/-- The full-clone canonical replacement theorem with all hypotheses
    discharged from countability, finite palettes and homogeneity. -/
theorem full_canonical_replacement [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    {f : Operation X 2} (hf : ListPreserving A f) {p : Word A} (test : Test p) (r : Fin 2)
    (ht : test.chooses f r) :
    ∃ choice : Word A → Fin 2, ∃ g, ListPreserving A g ∧
      (∀ s t (e d : Edge X s t), colour A (applyEdge g e d) = readTable choice s t (colour A e) (colour A d)) ∧
      choice p = r ∧ ∀ q k, Context.Uniform f q k → choice q = k := by
  obtain ⟨choice,g,hg,hchoices,hp,hu⟩ := (full A).canonical_replacement (full_compact hh)
    (full_edge_transitive hh) ((full_allowed f).mpr hf) test r ht
  exact ⟨choice,g,(full_allowed g).mp hg,reads_table ((full_allowed g).mp hg) choice hchoices,hp,hu⟩

end NspFormalization.BinaryExtraction
