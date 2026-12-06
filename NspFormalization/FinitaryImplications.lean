import NspFormalization.RelativeOperations
import NspFormalization.OppositeTests

namespace NspFormalization.FinitaryImplications
open BinaryExtraction RelativeOperations
universe u v w t y
variable {S : Type u} {X : S → Type v} {A : Palette S X}

/-- The componentwise action of an arbitrary finitary sorted operation on edges. -/
def edgeOp {n : Nat} (f : Operation X n) {s t : S} (e : Fin n → Edge X s t) : Edge X s t :=
  (f s (fun i => (e i).1), f t (fun i => (e i).2))

theorem edgeOp_colour {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    {s t : S} (e : Fin n → Edge X s t) : ∃ i, colour A (edgeOp f e) = colour A (e i) :=
  hf (⟨s,fun i => (e i).1⟩,⟨t,fun i => (e i).2⟩)

theorem test_compose {p : Word A} (test : Test p) {n : Nat}
    (f : Operation X n) (gs : Fin n → Operation X 2) :
    test.output (compose f gs) = edgeOp f (fun i => test.output (gs i)) := rfl

theorem compose_choice {p : Word A} (test : Test p) {n : Nat}
    {f : Operation X n} (hf : ListPreserving A f) (gs : Fin n → Operation X 2)
    (r : Fin 2) (h : ∀ i, test.chooses (gs i) r) : test.chooses (compose f gs) r := by
  obtain ⟨i,hi⟩ := edgeOp_colour hf (fun i => test.output (gs i))
  change colour A (test.output (compose f gs)) = p.pick r
  rw [test_compose]
  exact hi.trans (h i)

/-- Restrict the same clone to its binary operations, not a smaller subclone. -/
def binary (K : AmbientClone A) : BinaryExtraction.Context A where
  allowed := K.allowed 2
  action := K.action
  preserves := K.preserves 2
  projections := K.projections 2
  mix f g h hf hg hh := K.compose 2 2 f (two g h) hf (fun i => by
    rcases fin2_cases i with rfl | rfl <;> simp only [two_zero,two_one]
    · exact hg
    · exact hh)
  post := K.post 2

theorem pinned_binary {J : S → Type t} (g : Assignment J X) :
    binary (pinnedClone A g) = pinned A g := rfl

theorem full_binary : binary (pinnedClone A (emptyFrame X)) = full A := rfl

/-- The full locally realized coordinate clone. -/
def localClone {T : Type t} {Y : T → Type y} (Q : Chart X T Y) (K : AmbientClone A)
    (B : Palette T Y) (read : ∀ t u, A.Colour (Q.sort t) (Q.sort u) → B.Colour t u)
    (hr : Q.Reads B read) : AmbientClone B where
  allowed _ f := Q.Local K f
  action b := ∃ a : Relabelling A, K.action a ∧ Q.Lifts a b
  preserves _ _ h := Q.local_preserves K B read hr h
  projections _ r := Q.local_projection K r
  compose _ _ _ _ hf hg := Q.local_compose K hf hg
  post _ _ _ ha hf := by
    obtain ⟨a,ha,hl⟩ := ha
    exact Q.local_post K ha hl hf

theorem local_binary {T : Type t} {Y : T → Type y} (Q : Chart X T Y) (K : AmbientClone A)
    (B : Palette T Y) (read : ∀ t u, A.Colour (Q.sort t) (Q.sort u) → B.Colour t u)
    (hr : Q.Reads B read) : binary (localClone Q K B read hr) = Q.binaryContext K B read hr := rfl

variable (K : AmbientClone A)

structure Witness (p q : Word A) where
  rel : Edge X p.s p.t → Edge X q.s q.t → Prop
  invariant : ∀ a, K.action a → ∀ e d, rel e d → rel (mapEdge a e) (mapEdge a d)
  preserved : ∀ n f, K.allowed n f → ∀ es : Fin n → Edge X p.s p.t,
    ∀ ds : Fin n → Edge X q.s q.t, (∀ i, rel (es i) (ds i)) → rel (edgeOp f es) (edgeOp f ds)
  first_corner : ∃ e d, rel e d ∧ colour A e = p.first ∧ colour A d = q.first
  second_corner : ∃ e d, rel e d ∧ colour A e = p.second ∧ colour A d = q.second
  forbidden : ∀ e d, rel e d → colour A e = p.first → colour A d ≠ q.second

theorem edgeOp_two (f : Operation X 2) {s t : S} (e d : Edge X s t) :
    edgeOp f (two e d) = applyEdge f e d := by
  have h₁ : (fun i => (two e d i).1) = two e.1 d.1 := by
    funext i; rcases fin2_cases i with rfl | rfl <;> simp
  have h₂ : (fun i => (two e d i).2) = two e.2 d.2 := by
    funext i; rcases fin2_cases i with rfl | rfl <;> simp
  exact Prod.ext (congrArg (f s) h₁) (congrArg (f t) h₂)

/-- Forgetting preservation in other arities is sound, but the reverse
    direction is not used. -/
def Witness.toBinary {p q : Word A} (W : Witness K p q) : (binary K).Witness p q where
  rel := W.rel
  invariant := W.invariant
  preserved f hf e e' d d' h h' := by
    rw [← edgeOp_two,← edgeOp_two]
    exact W.preserved 2 f hf (two e e') (two d d') (fun i => by
      rcases fin2_cases i with rfl | rfl <;> simpa only [two_zero,two_one])
  first_corner := W.first_corner
  second_corner := W.second_corner
  forbidden := W.forbidden

def Implies (p q : Word A) : Prop := Nonempty (Witness K p q)

def Closed (choice : Word A → Fin 2) : Prop := ∀ p q, Implies K p q → choice p = 0 → choice q = 0

theorem implies_refl {p : Word A} (h : Nonempty (Test p)) : Implies K p p := by
  obtain ⟨test⟩ := h
  exact ⟨{
    rel := Eq
    invariant := fun a _ _ _ h => congrArg (mapEdge a) h
    preserved := fun _ f _ _ _ h => congrArg (edgeOp f) (funext h)
    first_corner := ⟨test.first,test.first,rfl,test.first_colour,test.first_colour⟩
    second_corner := ⟨test.second,test.second,rfl,test.second_colour,test.second_colour⟩
    forbidden := fun _ _ he hfirst hsecond => p.distinct (hfirst.symm.trans (he ▸ hsecond)) }⟩

/-- Composition keeps the intermediate site in its actual two-colour domain. -/
theorem implies_trans (ha : (binary K).EdgeTransitive) {p q r : Word A}
    (hpq : Implies K p q) (hqr : Implies K q r) : Implies K p r := by
  obtain ⟨P⟩ := hpq
  obtain ⟨Q⟩ := hqr
  let rel (e : Edge X p.s p.t) (d : Edge X r.s r.t) : Prop :=
    ∃ b : Edge X q.s q.t, P.rel e b ∧ Q.rel b d ∧ (colour A b = q.first ∨ colour A b = q.second)
  refine ⟨{ rel := rel, invariant := ?_, preserved := ?_, first_corner := ?_, second_corner := ?_, forbidden := ?_ }⟩
  · intro a ha e d ⟨b,hP,hQ,hb⟩
    exact ⟨mapEdge a b,P.invariant a ha _ _ hP,Q.invariant a ha _ _ hQ,by simpa using hb⟩
  · intro n f hf es ds hrs
    classical
    choose bs hP hQ hb using hrs
    obtain ⟨i,hi⟩ := edgeOp_colour (K.preserves n f hf) bs
    exact ⟨edgeOp f bs,P.preserved n f hf es bs hP,Q.preserved n f hf bs ds hQ,by rw [hi]; exact hb i⟩
  · obtain ⟨e,b,hP,he,hb⟩ := P.first_corner
    obtain ⟨b',d,hQ,hb',hd⟩ := Q.first_corner
    obtain ⟨a,ha,hm⟩ := ha _ _ b' b (hb'.trans hb.symm)
    have h := Q.invariant a ha _ _ hQ
    rw [hm] at h
    exact ⟨e,mapEdge a d,⟨b,hP,h,Or.inl hb⟩,he,by simpa using hd⟩
  · obtain ⟨e,b,hP,he,hb⟩ := P.second_corner
    obtain ⟨b',d,hQ,hb',hd⟩ := Q.second_corner
    obtain ⟨a,ha,hm⟩ := ha _ _ b' b (hb'.trans hb.symm)
    have h := Q.invariant a ha _ _ hQ
    rw [hm] at h
    exact ⟨e,mapEdge a d,⟨b,hP,h,Or.inr hb⟩,he,by simpa using hd⟩
  · intro e d ⟨b,hP,hQ,hb⟩ he
    exact Q.forbidden _ _ hQ (hb.resolve_right (P.forbidden _ _ hP he))

theorem closed_finite (choice : Word A → Fin 2) (hc : Closed K choice)
    (tests : Finset (AnyTest A)) : (binary K).Feasible choice tests := by
  classical
  by_contra hbad
  obtain ⟨bad,_,hb,hm⟩ := (binary K).minimal_bad tests hbad
  have hasFirst : ∃ p ∈ bad, choice p.1 = 0 := by
    by_contra hn
    apply hb
    refine ⟨projection 1,(binary K).projections 1,?_⟩
    intro t ht
    have he : choice t.1 = 1 := (fin2_cases _).resolve_left (fun h => hn ⟨t,ht,h⟩)
    rw [he]
    exact t.2.projection_chooses 1
  have hasSecond : ∃ q ∈ bad, choice q.1 = 1 := by
    by_contra hn
    apply hb
    refine ⟨projection 0,(binary K).projections 0,?_⟩
    intro t ht
    have he : choice t.1 = 0 := (fin2_cases _).resolve_right (fun h => hn ⟨t,ht,h⟩)
    rw [he]
    exact t.2.projection_chooses 0
  obtain ⟨p,hp,hpc⟩ := hasFirst
  obtain ⟨q,hq,hqc⟩ := hasSecond
  have hpq : p ≠ q := by intro h; subst q; rw [hpc] at hqc; omega
  let rest := (bad.erase p).erase q
  have fail_removed (t : AnyTest A) (f : Operation X 2) (hf : (binary K).allowed f)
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
  have q0 : q.2.chooses f0 0 := (q.2.chooses_some ((binary K).preserves f0 hf0)).resolve_right (by
    intro h; apply fail_removed q f0 hf0 ht0; simpa only [hqc] using h)
  have p1 : p.2.chooses f1 1 := (p.2.chooses_some ((binary K).preserves f1 hf1)).resolve_left (by
    intro h; apply fail_removed p f1 hf1 ht1; simpa only [hpc] using h)
  let rel (e : Edge X p.1.s p.1.t) (d : Edge X q.1.s q.1.t) : Prop :=
    ∃ f, (binary K).allowed f ∧ (∀ t ∈ rest, t.2.chooses f (choice t.1)) ∧ p.2.output f = e ∧ q.2.output f = d
  have hw : Implies K p.1 q.1 := by
    refine ⟨{
      rel := rel
      invariant := ?_
      preserved := ?_
      first_corner := ?_
      second_corner := ?_
      forbidden := ?_ }⟩
    · intro a ha e d h
      obtain ⟨f,hf,ht,rfl,rfl⟩ := h
      exact ⟨postcompose a f,(binary K).post a f ha hf,fun t hm => t.2.post_chooses a (ht t hm),rfl,rfl⟩
    · intro n f hf es ds hrs
      choose gs hg hgt hge hgd using hrs
      refine ⟨compose f gs,K.compose n 2 f gs hf hg,fun t ht =>
        compose_choice t.2 (K.preserves n f hf) gs (choice t.1) (fun i => hgt i t ht),?_,?_⟩
      · rw [test_compose]
        exact congrArg (edgeOp f) (funext hge)
      · rw [test_compose]
        exact congrArg (edgeOp f) (funext hgd)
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


theorem extraction (hcompact : (binary K).ChoiceCompact) (choice : Word A → Fin 2) :
    Closed K choice ↔ ∃ f, K.allowed 2 f ∧ ∀ (p : Word A) (t : Test p), t.chooses f (choice p) := by
  constructor
  · intro hc
    exact hcompact choice (closed_finite K choice hc)
  · rintro ⟨f,hf,ht⟩ p q ⟨W⟩ hp
    exact (binary K).choices_closed hf ht p q ⟨W.toBinary K⟩ hp

inductive Reach : Word A → Word A → Prop where
  | refl (p : Word A) : Reach p p
  | step {p q r : Word A} : Reach p q → Implies K q r → Reach p r

theorem implies_of_reach (ha : (binary K).EdgeTransitive) {p q : Word A}
    (hp : Nonempty (Test p)) (h : Reach K p q) : Implies K p q := by
  induction h with
  | refl => exact implies_refl K hp
  | step _ hi ih => exact implies_trans K ha ih hi

/-- Forward closure in the finitary implication graph is sufficient for
    simultaneous canonical binary choices. -/
theorem extend_choices (hcompact : (binary K).ChoiceCompact) (first second : Word A → Prop)
    (hsep : ∀ p q, first p → second q → ¬ Reach K p q) :
    ∃ choice : Word A → Fin 2, ∃ f, K.allowed 2 f ∧
      (∀ p (t : Test p), t.chooses f (choice p)) ∧
      (∀ p, first p → choice p = 0) ∧ (∀ p, second p → choice p = 1) := by
  classical
  let P (q : Word A) := ∃ p, first p ∧ Reach K p q
  let choice (q : Word A) : Fin 2 := if P q then 0 else 1
  have hc : Closed K choice := by
    intro p q hi hp
    have hP : P p := by by_contra hn; simp [choice,hn] at hp
    obtain ⟨r,hr,hreach⟩ := hP
    exact ite_eq_left (show P q from ⟨r,hr,.step hreach hi⟩)
  obtain ⟨f,hf,ht⟩ := hcompact choice (closed_finite K choice hc)
  refine ⟨choice,f,hf,ht,?_,?_⟩
  · intro p hp
    exact ite_eq_left (show P p from ⟨p,hp,.refl p⟩)
  · intro q hq
    apply ite_eq_right
    rintro ⟨p,hp,hr⟩
    exact hsep p q hp hq hr

/-- The second presentation reverses input positions, not edge direction. -/
def opposite (p : Word A) : Word A := ⟨p.s,p.t,p.second,p.first,Ne.symm p.distinct⟩

theorem opposite_actual {p : Word A} (hp : Nonempty (Test p)) : Nonempty (Test (opposite p)) := by
  obtain ⟨t⟩ := hp
  exact ⟨⟨t.second,t.first,t.second_colour,t.first_colour⟩⟩

/-- No canonical binary operation can identify the mixed choices on a rigid
    pair. Both directed paths therefore have actual finitary witnesses. -/
theorem rigid_opposite (hcompact : (binary K).ChoiceCompact) (ha : (binary K).EdgeTransitive)
    (p : Word A) (hp : Nonempty (Test p))
    (hrigid : ∀ f, K.allowed 2 f →
      (∀ q : Word A, ∃ r : Fin 2, ∀ t : Test q, t.chooses f r) →
      ¬ ((∀ t : Test p, t.chooses f 0) ∧ (∀ t : Test (opposite p), t.chooses f 1)) ∧
      ¬ ((∀ t : Test p, t.chooses f 1) ∧ (∀ t : Test (opposite p), t.chooses f 0))) :
    Implies K p (opposite p) ∧ Implies K (opposite p) p := by
  classical
  have path (q r : Word A) (h : ∀ f, K.allowed 2 f →
      (∀ w : Word A, ∃ i : Fin 2, ∀ t : Test w, t.chooses f i) →
      ¬ ((∀ t : Test q, t.chooses f 0) ∧ (∀ t : Test r, t.chooses f 1))) : Reach K q r := by
    by_contra hn
    obtain ⟨choice,f,hf,ht,h0,h1⟩ := extend_choices K hcompact (fun w => w = q) (fun w => w = r) (by
      intro w z hw hz; subst w; subst z; exact hn)
    exact h f hf (fun w => ⟨choice w,ht w⟩) ⟨by simpa only [h0 q rfl] using ht q,by simpa only [h1 r rfl] using ht r⟩
  exact ⟨implies_of_reach K ha hp (path p (opposite p) (fun f hf hc => (hrigid f hf hc).1)),
    implies_of_reach K ha (opposite_actual hp) (path (opposite p) p (fun f hf hc h => (hrigid f hf hc).2 ⟨h.2,h.1⟩))⟩

end NspFormalization.FinitaryImplications
