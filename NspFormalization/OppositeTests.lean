import NspFormalization.RelativeCompactness

namespace NspFormalization.BinaryExtraction

universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette S X}

namespace Context

variable (C : Context A)

/-- The diagonal relation on actual edges is a reflexive implication. -/
theorem implies_refl {p : Word A} (h : Nonempty (Test p)) : C.Implies p p := by
  obtain ⟨test⟩ := h
  exact ⟨{
    rel := Eq
    invariant := fun a _ _ _ h => congrArg (mapEdge a) h
    preserved := fun f _ _ _ _ _ he hd => congrArg₂ (applyEdge f) he hd
    first_corner := ⟨test.first,test.first,rfl,test.first_colour,test.first_colour⟩
    second_corner := ⟨test.second,test.second,rfl,test.second_colour,test.second_colour⟩
    forbidden := fun _ _ he hfirst hsecond => p.distinct (hfirst.symm.trans (he ▸ hsecond)) }⟩

/-- Compose two implications by aligning their intermediate actual edge.
    Restrict the intermediate edge to its two allowed colours; otherwise
    an unrestricted relational composition need not exclude the corner. -/
theorem implies_trans (ha : C.EdgeTransitive) {p q r : Word A}
    (hpq : C.Implies p q) (hqr : C.Implies q r) : C.Implies p r := by
  obtain ⟨P⟩ := hpq
  obtain ⟨Q⟩ := hqr
  let rel (e : Edge X p.s p.t) (d : Edge X r.s r.t) : Prop :=
    ∃ b : Edge X q.s q.t, P.rel e b ∧ Q.rel b d ∧ (colour A b = q.first ∨ colour A b = q.second)
  refine ⟨{ rel := rel, invariant := ?_, preserved := ?_, first_corner := ?_, second_corner := ?_, forbidden := ?_ }⟩
  · intro a ha e d ⟨b,hP,hQ,hb⟩
    exact ⟨mapEdge a b,P.invariant a ha _ _ hP,Q.invariant a ha _ _ hQ,by simpa using hb⟩
  · intro f hf e e' d d' ⟨b,hP,hQ,hb⟩ ⟨b',hP',hQ',hb'⟩
    refine ⟨applyEdge f b b',P.preserved f hf _ _ _ _ hP hP',Q.preserved f hf _ _ _ _ hQ hQ',?_⟩
    rcases output_choice (C.preserves f hf) b b' with h | h
    · rwa [h]
    · rwa [h]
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

theorem implies_of_reach (ha : C.EdgeTransitive) {p q : Word A}
    (hp : Nonempty (Test p)) (h : C.Reach p q) : C.Implies p q := by
  induction h with
  | refl => exact C.implies_refl hp
  | step _ hi ih => exact C.implies_trans ha ih hi

/-- Under edge transitivity, compatibility of every opposite pair of actual
    tests suffices for one simultaneous canonical operation. -/
theorem opposite_choices (hcompact : C.ChoiceCompact) (ha : C.EdgeTransitive)
    (first second : Word A → Prop) (hactual : ∀ p, first p → Nonempty (Test p))
    (hpair : ∀ p q, first p → second q → ∀ (x : Test p) (y : Test q),
      ∃ f, C.allowed f ∧ x.chooses f 0 ∧ y.chooses f 1) :
    ∃ choice : Word A → Fin 2, ∃ f, C.allowed f ∧
      (∀ s t (e d : Edge X s t), colour A (applyEdge f e d) = readTable choice s t (colour A e) (colour A d)) ∧
      (∀ p, first p → choice p = 0) ∧ (∀ p, second p → choice p = 1) := by
  have hsep (p q : Word A) (hp : first p) (hq : second q) : ¬ C.Reach p q := by
    intro h
    obtain ⟨W⟩ := C.implies_of_reach ha (hactual p hp) h
    obtain ⟨e0,d0,h0,he0,hd0⟩ := W.first_corner
    obtain ⟨e1,d1,h1,he1,hd1⟩ := W.second_corner
    obtain ⟨f,hf,hp0,hq1⟩ := hpair p q hp hq ⟨e0,e1,he0,he1⟩ ⟨d0,d1,hd0,hd1⟩
    change colour A (applyEdge f e0 e1) = p.first at hp0
    change colour A (applyEdge f d0 d1) = q.pick 1 at hq1
    exact W.forbidden _ _ (W.preserved f hf _ _ _ _ h0 h1) hp0 (hq1.trans (Word.at_one q))
  obtain ⟨choice,f,hf,ht,hfirst,hsecond⟩ := C.extend_choices hcompact first second hsep
  exact ⟨choice,f,hf,reads_table (C.preserves f hf) choice ht,hfirst,hsecond⟩

end Context

/-- A horizontal separation test has a diversity first colour and identity second. -/
def horizontal (s : S) (a : A.Colour s s) (h : a ≠ A.identity s) : Word A := ⟨s,s,a,A.identity s,h⟩
/-- A vertical separation test has identity first colour and diversity second. -/
def vertical (s : S) (a : A.Colour s s) (h : a ≠ A.identity s) : Word A := ⟨s,s,A.identity s,a,Ne.symm h⟩

def HorizontalWanted (L : ∀ s, A.Colour s s → Prop) (p : Word A) : Prop :=
  Nonempty (Test p) ∧ ∃ (s : S) (a : A.Colour s s) (h : a ≠ A.identity s), L s a ∧ p = horizontal s a h

def VerticalWanted (L : ∀ s, A.Colour s s → Prop) (p : Word A) : Prop :=
  Nonempty (Test p) ∧ ∃ (s : S) (a : A.Colour s s) (h : a ≠ A.identity s), L s a ∧ p = vertical s a h

theorem readTable_horizontal (choice : Word A → Fin 2) (s : S) (a : A.Colour s s) (h : a ≠ A.identity s)
    (hc : choice (horizontal s a h) = 0) : readTable choice s s a (A.identity s) = a := by
  classical
  simp only [readTable,dite_eq_right h]
  change (horizontal s a h).pick (choice (horizontal s a h)) = a
  rw [hc]
  rfl

theorem readTable_vertical (choice : Word A → Fin 2) (s : S) (a : A.Colour s s) (h : a ≠ A.identity s)
    (hc : choice (vertical s a h) = 1) : readTable choice s s (A.identity s) a = a := by
  classical
  simp only [readTable,dite_eq_right (Ne.symm h)]
  change (vertical s a h).pick (choice (vertical s a h)) = a
  rw [hc,Word.at_one]
  rfl

/-- The actual separation conditions on horizontal and vertical lines.
    The list L selects the diversity colours (and sorts) of interest. -/
def SeparatesLines (L : ∀ s, A.Colour s s → Prop) (f : Operation X 2) : Prop :=
  (∀ s (a b c : X s), a ≠ b → L s (A.colour s s a b) → f s (two a c) ≠ f s (two b c)) ∧
  (∀ s (a b c : X s), a ≠ b → L s (A.colour s s a b) → f s (two c a) ≠ f s (two c b))

/-- Canonical separation of all selected line tests, including a collection
    of different sorts or bottom-colour lists. -/
theorem opposite_separation (C : Context A) (hcompact : C.ChoiceCompact) (ha : C.EdgeTransitive)
    (L : ∀ s, A.Colour s s → Prop)
    (hpair : ∀ p q, HorizontalWanted L p → VerticalWanted L q → ∀ (x : Test p) (y : Test q),
      ∃ f, C.allowed f ∧ x.chooses f 0 ∧ y.chooses f 1) :
    ∃ choice : Word A → Fin 2, ∃ f, C.allowed f ∧
      (∀ s t (e d : Edge X s t), colour A (applyEdge f e d) = readTable choice s t (colour A e) (colour A d)) ∧ SeparatesLines L f := by
  obtain ⟨choice,f,hf,hread,hfirst,hsecond⟩ := C.opposite_choices hcompact ha (HorizontalWanted L) (VerticalWanted L) (fun _ h => h.1) hpair
  refine ⟨choice,f,hf,hread,?_⟩
  have diversity (s : S) (a b : X s) (h : a ≠ b) : A.colour s s a b ≠ A.identity s := fun he => h ((A.identity_iff _ _ _).mp he)
  have diag (s : S) (c : X s) : colour A (c,c) = A.identity s := (A.identity_iff _ _ _).mpr rfl
  constructor
  · intro s a b c hab hl he
    let p := horizontal s (A.colour s s a b) (diversity s a b hab)
    have ht : Test p := ⟨(a,b),(c,c),rfl,diag s c⟩
    have hc := hfirst p ⟨⟨ht⟩,s,_,_,hl,rfl⟩
    have hh := hread s s (a,b) (c,c)
    rw [diag s c] at hh
    have hcol : colour A (applyEdge f (a,b) (c,c)) = A.identity s := (A.identity_iff _ _ _).mpr he
    exact diversity s a b hab ((readTable_horizontal choice s _ _ hc).symm.trans (hh.symm.trans hcol))
  · intro s a b c hab hl he
    let p := vertical s (A.colour s s a b) (diversity s a b hab)
    have ht : Test p := ⟨(c,c),(a,b),diag s c,rfl⟩
    have hc := hsecond p ⟨⟨ht⟩,s,_,_,hl,rfl⟩
    have hh := hread s s (c,c) (a,b)
    rw [diag s c] at hh
    have hcol : colour A (applyEdge f (c,c) (a,b)) = A.identity s := (A.identity_iff _ _ _).mpr he
    exact diversity s a b hab ((readTable_vertical choice s _ _ hc).symm.trans (hh.symm.trans hcol))

/-- List preservation implies preservation of disequality in both inputs. -/
theorem separates_of_both {f : Operation X 2} (hf : ListPreserving A f) (s : S) (x y : Power X 2 s)
    (h0 : x 0 ≠ y 0) (h1 : x 1 ≠ y 1) : f s x ≠ f s y := by
  intro he
  obtain ⟨r,hr⟩ := hf (⟨s,x⟩,⟨s,y⟩)
  change A.colour s s (f s x) (f s y) = A.colour s s (x r) (y r) at hr
  have eq := (A.identity_iff _ _ _).mp (hr.symm.trans ((A.identity_iff _ _ _).mpr he))
  rcases fin2_cases r with rfl | rfl
  · exact h0 eq
  · exact h1 eq

/-- Full line separation implies injectivity on every selected sort. -/
theorem injective_of_lines {f : Operation X 2} (hf : ListPreserving A f) (selected : S → Prop)
    (hl : SeparatesLines (A := A) (fun s _ => selected s) f) (s : S) (hs : selected s) : Function.Injective (f s) := by
  intro x y he
  by_contra hn
  have diff : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
    by_contra h
    push Not at h
    apply hn
    funext r; rcases fin2_cases r with rfl | rfl <;> tauto
  rw [← two_eta x,← two_eta y] at he
  rcases diff with h0 | h1
  · by_cases h1 : x 1 = y 1
    · rw [← h1] at he
      exact hl.1 s _ _ _ h0 hs he
    · exact separates_of_both hf s x y h0 h1 (by rwa [two_eta,two_eta] at he)
  · by_cases h0 : x 0 = y 0
    · rw [← h0] at he
      exact hl.2 s _ _ _ h1 hs he
    · exact separates_of_both hf s x y h0 h1 (by rwa [two_eta,two_eta] at he)

end NspFormalization.BinaryExtraction
