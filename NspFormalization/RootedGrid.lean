import NspFormalization.BinaryExtraction
import NspFormalization.CutGeometry
import NspFormalization.CoordinateCharts
import NspFormalization.OwnerQuotient
import Mathlib.Data.Fintype.BigOperators

namespace NspFormalization.RootedGrid

open BinaryExtraction CutGeometry
universe u v w i c

/-- Two grid positions differ in the specified increasing direction only. -/
def Direction {k N : Nat} (j : Fin k) (a b : Fin k → Fin N) : Prop :=
  a j < b j ∧ ∀ l, l ≠ j → a l = b l

/-- A colouring of a product grid with fewer colours than points on a
    line has a single colour exhibiting every direction. -/
theorem all_directions {C : Type c} [Fintype C] {N k : Nat}
    (hN : Fintype.card C < N) (χ : (Fin k → Fin N) → C) :
    ∃ d : C, (∃ a, χ a = d) ∧
      ∀ j : Fin k, ∃ a b, Direction j a b ∧ χ a = d ∧ χ b = d := by
  classical
  cases k with
  | zero =>
    let a : Fin 0 → Fin N := fun j => Fin.elim0 j
    exact ⟨χ a,⟨a,rfl⟩,fun j => Fin.elim0 j⟩
  | succ k =>
    have hex : ∃ d : C, ∀ j : Fin (k+1), ∃ a b, Direction j a b ∧ χ a = d ∧ χ b = d := by
      by_contra hn
      have hm (d : C) : ∃ j : Fin (k+1), ¬ ∃ a b, Direction j a b ∧ χ a = d ∧ χ b = d := by
        by_contra h
        apply hn
        refine ⟨d,fun j => ?_⟩
        by_contra hj
        exact h ⟨j,hj⟩
      let bad : C → Fin (k+1) := fun d => Classical.choose (hm d)
      have hb (d : C) := Classical.choose_spec (hm d)
      let code (a : Fin (k+1) → Fin N) : C × (Fin k → Fin N) :=
        (χ a,fun j => a ((bad (χ a)).succAbove j))
      have hi : Function.Injective code := by
        intro a b he
        have hc : χ a = χ b := congrArg Prod.fst he
        have ht : (fun j => a ((bad (χ a)).succAbove j)) =
            (fun j => b ((bad (χ b)).succAbove j)) := congrArg Prod.snd he
        have hs (j : Fin (k+1)) (hj : j ≠ bad (χ a)) : a j = b j := by
          obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hj
          rw [← hl, hc] at *
          exact congrFun ht l
        funext j
        by_cases hj : j = bad (χ a)
        · subst j
          by_contra hne
          rcases Fin.lt_or_lt_of_ne hne with hlt | hlt
          · exact hb (χ a) ⟨a,b,⟨hlt,hs⟩,rfl,hc.symm⟩
          · exact hb (χ a) ⟨b,a,⟨hlt,fun l hl => (hs l hl).symm⟩,hc.symm,rfl⟩
        · exact hs j hj
      have hcard := Fintype.card_le_of_injective code hi
      simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at hcard
      rw [Nat.pow_succ,Nat.mul_comm (N^k) N] at hcard
      exact (Nat.not_le_of_lt hN) (Nat.le_of_mul_le_mul_right hcard (Nat.pow_pos (by omega)))
    obtain ⟨d,hd⟩ := hex
    obtain ⟨a,b,_,ha,_⟩ := hd 0
    exact ⟨d,⟨a,ha⟩,hd⟩

variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X} {s : S}

/-- Evaluate a binary operation on two explicit inputs. -/
def combine (f : Operation X 2) (s : S) (x y : X s) : X s := f s (two x y)

theorem combine_inj {f : Operation X 2} (hi : Function.Injective (f s))
    {x y x' y' : X s} (h : combine f s x y = combine f s x' y') : x = x' ∧ y = y' := by
  have he := hi h
  exact ⟨by simpa using congrFun he 0,by simpa using congrFun he 1⟩

theorem combine_left_colour {f : Operation X 2} (hf : ListPreserving A f)
    (hi : Function.Injective (f s)) {x y : X s} (hne : x ≠ y) (z : X s) :
    A.colour s s (combine f s x z) (combine f s y z) = A.colour s s x y := by
  rcases output_choice hf (x,y) (z,z) with h | h
  · exact h
  · change A.colour s s (combine f s x z) (combine f s y z) = A.colour s s z z at h
    have he := (A.identity_iff s _ _).mp (h.trans ((A.identity_iff s z z).mpr rfl))
    exact (hne (combine_inj hi he).1).elim

theorem combine_right_colour {f : Operation X 2} (hf : ListPreserving A f)
    (hi : Function.Injective (f s)) (z : X s) {x y : X s} (hne : x ≠ y) :
    A.colour s s (combine f s z x) (combine f s z y) = A.colour s s x y := by
  rcases output_choice hf (z,z) (x,y) with h | h
  · change A.colour s s (combine f s z x) (combine f s z y) = A.colour s s z z at h
    have he := (A.identity_iff s _ _).mp (h.trans ((A.identity_iff s z z).mpr rfl))
    exact (hne (combine_inj hi he).2).elim
  · exact h

theorem combine_cut {f : Operation X 2} (hf : ListPreserving A f)
    {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E)
    {a b x y : X s} (h₁ : E.r a b) (h₂ : E.r x y) :
    E.r (combine f s a x) (combine f s b y) := by
  rcases output_choice hf (a,b) (x,y) with h | h
  · exact (hE _ _ a b h).mpr h₁
  · exact (hE _ _ x y h).mpr h₂

/-- The product is an actual set of points, built by iterating the
    given binary operation. The empty product is the chosen point. -/
def grid (f : Operation X 2) (s : S) (o : X s) {N : Nat} :
    (k : Nat) → (Fin k → Fin N → X s) → (Fin k → Fin N) → X s
  | 0, _, _ => o
  | k+1, lines, a => combine f s (lines 0 (a 0))
      (grid f s o k (fun j => lines j.succ) (fun j => a j.succ))

theorem grid_injective {f : Operation X 2} (hi : Function.Injective (f s))
    (o : X s) {N : Nat} : ∀ (k : Nat) (lines : Fin k → Fin N → X s),
    (∀ j, Function.Injective (lines j)) → Function.Injective (grid f s o k lines) := by
  intro k
  induction k with
  | zero =>
    intro lines hl a b he
    funext j; exact Fin.elim0 j
  | succ k ih =>
    intro lines hl a b he
    have h := combine_inj hi he
    have ht := ih (fun j => lines j.succ) (fun j => hl j.succ) h.2
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · exact hl 0 h.1
    · exact congrFun ht l

/-- Every pair in a product of lines belonging to one cut is still in
    a common class of that cut (which the operation may move). -/
theorem grid_cut {f : Operation X 2} (hf : ListPreserving A f)
    {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E)
    (o : X s) {N : Nat} : ∀ (k : Nat) (lines : Fin k → Fin N → X s),
    (∀ j a b, E.r (lines j a) (lines j b)) →
    ∀ a b, E.r (grid f s o k lines a) (grid f s o k lines b) := by
  intro k
  induction k with
  | zero => intro lines hl a b; exact E.iseqv.refl _
  | succ k ih =>
    intro lines hl a b
    exact combine_cut hf hE (hl 0 (a 0) (b 0))
      (ih (fun j => lines j.succ) (fun j => hl j.succ) (fun j => a j.succ) (fun j => b j.succ))

/-- A line of one prescribed diversity colour. -/
def MonoLine (r : A.Colour s s) {N : Nat} (l : Fin N → X s) : Prop :=
  ∀ a b, a < b → A.colour s s (l a) (l b) = r

theorem mono_injective {r : A.Colour s s} (hr : r ≠ A.identity s)
    {N : Nat} {l : Fin N → X s} (hl : MonoLine r l) : Function.Injective l := by
  intro a b he
  by_contra hn
  rcases Fin.lt_or_lt_of_ne hn with h | h
  · exact hr ((hl a b h).symm.trans ((A.identity_iff s _ _).mpr he))
  · exact hr ((hl b a h).symm.trans ((A.identity_iff s _ _).mpr he.symm))

/-- Iteration does not change the colour of an increasing coordinate
    line: the other input contributes identity, which injection excludes. -/
theorem grid_colour {f : Operation X 2} (hf : ListPreserving A f) (hi : Function.Injective (f s))
    (o : X s) {N : Nat} : ∀ (k : Nat) (r : Fin k → A.Colour s s)
    (lines : Fin k → Fin N → X s), (∀ j, r j ≠ A.identity s) →
    (∀ j, MonoLine (r j) (lines j)) →
    ∀ j a b, Direction j a b → A.colour s s (grid f s o k lines a) (grid f s o k lines b) = r j := by
  intro k
  induction k with
  | zero => intro r lines hr hl j; exact Fin.elim0 j
  | succ k ih =>
    intro r lines hr hl j
    refine Fin.cases ?_ (fun l => ?_) j
    · intro a b h
      have ht : (fun l : Fin k => a l.succ) = fun l => b l.succ := by
        funext l; exact h.2 _ (Fin.succ_ne_zero l)
      have hne : lines 0 (a 0) ≠ lines 0 (b 0) := fun he => (ne_of_lt h.1) (mono_injective (hr 0) (hl 0) he)
      simp only [grid]
      rw [ht,combine_left_colour hf hi hne,hl 0 _ _ h.1]
    · intro a b h
      have hzero : a 0 = b 0 := h.2 0 (Ne.symm (Fin.succ_ne_zero l))
      have htail : Direction l (fun j => a j.succ) (fun j => b j.succ) :=
        ⟨h.1,fun j hj => h.2 _ (fun he => hj (Fin.succ_inj.mp he))⟩
      have hc := ih (fun j => r j.succ) (fun j => lines j.succ) (fun j => hr j.succ) (fun j => hl j.succ) l _ _ htail
      have hne : grid f s o k (fun j => lines j.succ) (fun j => a j.succ) ≠
          grid f s o k (fun j => lines j.succ) (fun j => b j.succ) := by
        intro he
        exact hr l.succ (hc.symm.trans ((A.identity_iff s _ _).mpr he))
      simp only [grid]
      rw [hzero,combine_right_colour hf hi _ hne,hc]

/-- Move a grid to the selected cut class and find one actual colour of
    any finite vertex colouring that exhibits all required edge colours. -/
theorem class_grid {f : Operation X 2} (hf : ListPreserving A f) (hi : Function.Injective (f s))
    {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E) (ha : PointAlign (A.colour s s))
    (o : X s) {C : Type c} [Fintype C] (χ : X s → C) {k N : Nat} (hN : Fintype.card C < N)
    (r : Fin k → A.Colour s s) (lines : Fin k → Fin N → X s)
    (hr : ∀ j, r j ≠ A.identity s) (hl : ∀ j, MonoLine (r j) (lines j))
    (hQ : ∀ j a, E.r o (lines j a)) :
    ∃ z : X s, E.r o z ∧ ∀ j : Fin k, ∃ x y : X s, E.r o x ∧ E.r o y ∧
      χ x = χ z ∧ χ y = χ z ∧ A.colour s s x y = r j := by
  let g := grid f s o k lines
  let a₀ : Fin k → Fin N := fun _ => ⟨0,by omega⟩
  obtain ⟨e,he,hcol⟩ := ha (g a₀) o
  have hclass (a : Fin k → Fin N) : E.r o (e (g a)) := by
    rw [← he]
    exact (hE _ _ _ _ (hcol _ _)).mpr (grid_cut hf hE o k lines
      (fun j a b => E.iseqv.trans (E.iseqv.symm (hQ j a)) (hQ j b)) a₀ a)
  obtain ⟨d,⟨z,hz⟩,hd⟩ := all_directions hN (fun a => χ (e (g a)))
  refine ⟨e (g z),hclass z,fun j => ?_⟩
  obtain ⟨a,b,hdir,ha',hb'⟩ := hd j
  refine ⟨e (g a),e (g b),hclass a,hclass b,ha'.trans hz.symm,hb'.trans hz.symm,?_⟩
  rw [hcol]
  exact grid_colour hf hi o k r lines hr hl j a b hdir

/-- Choose the line length using only the number of possible vertex
    colours, with no bound on the size of the real carrier. -/
theorem class_grid_of_lines {f : Operation X 2} (hf : ListPreserving A f) (hi : Function.Injective (f s))
    {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E) (ha : PointAlign (A.colour s s))
    (o : X s) {C : Type c} [Finite C] (χ : X s → C) {k : Nat}
    (r : Fin k → A.Colour s s) (hr : ∀ j, r j ≠ A.identity s)
    (hline : ∀ j N, ∃ l : Fin N → X s, MonoLine (r j) l ∧ ∀ a, E.r o (l a)) :
    ∃ z : X s, E.r o z ∧ ∀ j : Fin k, ∃ x y : X s, E.r o x ∧ E.r o y ∧
      χ x = χ z ∧ χ y = χ z ∧ A.colour s s x y = r j := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let N := Fintype.card C + 1
  let lines (j : Fin k) := Classical.choose (hline j N)
  exact class_grid hf hi hE ha o χ (Nat.lt_succ_self _) r lines hr
    (fun j => (Classical.choose_spec (hline j N)).1)
    (fun j => (Classical.choose_spec (hline j N)).2)

/-- Exact forward spokes to every real entry of a finite sorted frame. -/
abbrev RootProfile (A : Palette S X) (J : S → Type i) (s : S) :=
  (p : Sigma J) → A.Colour p.1 s

def rootProfile {J : S → Type i} (g : Assignment J X) (x : X s) : RootProfile A J s :=
  fun p => A.colour p.1 s (g p.1 p.2) x

theorem rootProfile_finite [∀ s t, Finite (A.Colour s t)] {J : S → Type i}
    (hJ : FiniteFamily J) (s : S) : Finite (RootProfile A J s) := by
  classical
  let : Finite (Sigma J) := hJ.to_finite
  let : Fintype (Sigma J) := Fintype.ofFinite _
  let (p : Sigma J) : Fintype (A.Colour p.1 s) := Fintype.ofFinite _
  exact Finite.of_fintype _

theorem rootProfile_eq_iff {J : S → Type i} (g : Assignment J X) (x y : X s) :
    rootProfile (A := A) g x = rootProfile (A := A) g y ↔
    ∀ t (a : J t), A.colour t s (g t a) x = A.colour t s (g t a) y := by
  constructor
  · intro h t a; exact congrFun h ⟨t,a⟩
  · intro h; funext p; exact h p.1 p.2

/-- The vertex colouring can be the genuine fine spokes of real points.
    No normality of a mixed quotient is used. -/
theorem rooted_real_grid [∀ s t, Finite (A.Colour s t)] {J : S → Type i}
    (g : Assignment J X) (hJ : FiniteFamily J)
    {f : Operation X 2} (hf : ListPreserving A f) (hi : Function.Injective (f s))
    {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E) (ha : PointAlign (A.colour s s))
    (o : X s) {k : Nat} (r : Fin k → A.Colour s s) (hr : ∀ j, r j ≠ A.identity s)
    (hline : ∀ j N, ∃ l : Fin N → X s, MonoLine (r j) l ∧ ∀ a, E.r o (l a)) :
    ∃ z : X s, E.r o z ∧ ∀ j : Fin k, ∃ x y : X s, E.r o x ∧ E.r o y ∧
      rootProfile (A := A) g x = rootProfile (A := A) g z ∧ rootProfile (A := A) g y = rootProfile (A := A) g z ∧
      A.colour s s x y = r j := by
  let : Finite (RootProfile A J s) := rootProfile_finite hJ s
  exact class_grid_of_lines hf hi hE ha o (rootProfile (A := A) g) r hr hline

universe y
variable {α : Type y} {B : Palette Unit (fun _ => α)}

/-- For an actual coordinate choose one real representative per grid
    vertex and colour it by its actual fine spokes. The conclusions
    retain those very representatives. -/
theorem rooted_coordinate_grid [∀ s t, Finite (A.Colour s t)] {J : S → Type i}
    (Q : CoordinateCharts.Coordinate A s B) (g : Assignment J X) (hJ : FiniteFamily J)
    {f : Operation (fun _ : Unit => α) 2} (hf : ListPreserving B f) (hi : Function.Injective (f ()))
    {E : Setoid α} (hE : ColourInvariant (B.colour () ()) E) (ha : PointAlign (B.colour () ()))
    (o : α) {k : Nat} (r : Fin k → B.Colour () ()) (hr : ∀ j, r j ≠ B.identity ())
    (hline : ∀ j N, ∃ l : Fin N → α, MonoLine (A := B) (s := ()) (r j) l ∧ ∀ a, E.r o (l a)) :
    ∃ z : X s, E.r o (Q.value z) ∧ ∀ j : Fin k, ∃ x y : X s,
      E.r o (Q.value x) ∧ E.r o (Q.value y) ∧
      rootProfile (A := A) g x = rootProfile (A := A) g z ∧ rootProfile (A := A) g y = rootProfile (A := A) g z ∧
      B.colour () () (Q.value x) (Q.value y) = r j := by
  let : Finite (RootProfile A J s) := rootProfile_finite hJ s
  obtain ⟨z,hz,h⟩ := class_grid_of_lines (s := ()) hf hi hE ha o (fun a => rootProfile (A := A) g (Q.rep a)) r hr hline
  refine ⟨Q.rep z,by simpa only [Q.value_rep] using hz,fun j => ?_⟩
  obtain ⟨x,y,hx,hy,hx',hy',hxy⟩ := h j
  refine ⟨Q.rep x,Q.rep y,?_,?_,hx',hy',?_⟩
  · simpa only [Q.value_rep] using hx
  · simpa only [Q.value_rep] using hy
  · simpa only [Q.value_rep] using hxy


section Lines

/-- The complete labels of an ordered monochromatic diagram. -/
def lineLabel (r : A.Colour s s) {N : Nat} (a b : Fin N) : A.Colour s s :=
  if a = b then A.identity s else if a < b then r else A.converse s s r

theorem mono_label {r : A.Colour s s} {N : Nat} {l : Fin N → X s}
    (hl : MonoLine r l) (a b : Fin N) : A.colour s s (l a) (l b) = lineLabel r a b := by
  by_cases he : a = b
  · subst b; exact ((A.identity_iff _ _ _).mpr rfl).trans (by simp [lineLabel])
  by_cases hlt : a < b
  · rw [lineLabel,ite_eq_right he,ite_eq_left hlt]; exact hl _ _ hlt
  · have hgt : b < a := (Fin.lt_or_lt_of_ne he).resolve_left hlt
    rw [lineLabel,ite_eq_right he,ite_eq_right hlt,A.colour_converse s s (l b) (l a),hl _ _ hgt]

/-- The order type of any triple fits inside three positions, including
    repetitions. These ranks only need to be correct on the triple. -/
private def rank3 {N : Nat} (a b c x : Fin N) : Fin 3 :=
  if x ≤ a ∧ x ≤ b ∧ x ≤ c then 0
  else if a ≤ x ∧ b ≤ x ∧ c ≤ x then 2 else 1

private theorem rank3_lt {N : Nat} {a b c x y : Fin N}
    (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) :
    rank3 a b c x < rank3 a b c y ↔ x < y := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    unfold rank3 <;> split_ifs <;> omega

private theorem rank3_eq {N : Nat} {a b c x y : Fin N}
    (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) :
    rank3 a b c x = rank3 a b c y ↔ x = y := by
  constructor
  · intro h
    by_contra hn
    rcases Fin.lt_or_lt_of_ne hn with hlt | hlt
    · exact (ne_of_lt ((rank3_lt hx hy).mpr hlt)) h
    · exact (ne_of_lt ((rank3_lt hy hx).mpr hlt)) h.symm
  · rintro rfl; rfl

private theorem rank3_colour {r : A.Colour s s} {l : Fin 3 → X s} (hl : MonoLine r l)
    {N : Nat} {a b c x y : Fin N} (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) :
    A.colour s s (l (rank3 a b c x)) (l (rank3 a b c y)) = lineLabel r x y := by
  rw [mono_label hl]
  simp only [lineLabel,rank3_eq hx hy,rank3_lt hx hy]

/-- An actual transitive monochromatic triangle produces arbitrarily long
    ordered lines by ordinary identity-aware triangle normality. -/
theorem monoLine_of_triangle (hn : ∀ I : S → Type v, TriangleNormal A I)
    {r : A.Colour s s} (hr : r ≠ A.identity s) {l : Fin 3 → X s} (hl : MonoLine r l)
    (N : Nat) : ∃ g : Fin N → X s, MonoLine r g := by
  classical
  let I := OwnerQuotient.Only s (ULift.{v} (Fin N))
  let d : Labels A I := OwnerQuotient.onlyLabels (fun (x y : ULift.{v} (Fin N)) => lineLabel r x.down y.down)
  have hI : FiniteFamily I := OwnerQuotient.only_finite (s := s)
    (I := fun _ : Unit => ULift.{v} (Fin N)) FiniteFamily.of_finite
  have hd : Admissible A d := by
    constructor
    · rintro t ⟨x,⟨⟨e⟩⟩⟩
      subst t; change lineLabel r x.down x.down = A.identity s
      simp [lineLabel]
    · rintro t u ⟨x,⟨⟨e⟩⟩⟩ ⟨y,⟨⟨e'⟩⟩⟩
      subst t; subst u
      change lineLabel r y.down x.down = A.converse s s (lineLabel r x.down y.down)
      rw [← rank3_colour hl (a := x.down) (b := y.down) (c := y.down) (Or.inr (Or.inl rfl)) (Or.inl rfl),
        ← rank3_colour hl (a := x.down) (b := y.down) (c := y.down) (Or.inl rfl) (Or.inr (Or.inl rfl))]
      exact A.colour_converse s s _ _
    · rintro t u w ⟨x,⟨⟨e⟩⟩⟩ ⟨y,⟨⟨e'⟩⟩⟩ ⟨z,⟨⟨e''⟩⟩⟩
      subst t; subst u; subst w
      let a := x.down; let b := y.down; let c := z.down
      refine ⟨l (rank3 a b c a),l (rank3 a b c b),l (rank3 a b c c),?_⟩
      exact ⟨rank3_colour hl (Or.inl rfl) (Or.inr (Or.inl rfl)),
        rank3_colour hl (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)),
        rank3_colour hl (Or.inl rfl) (Or.inr (Or.inr rfl))⟩
  have hs : Separates A d := by
    rintro t ⟨x,⟨⟨e⟩⟩⟩ ⟨y,⟨⟨e'⟩⟩⟩
    subst t
    change lineLabel r x.down y.down = A.identity s ↔ OwnerQuotient.slot _ x = OwnerQuotient.slot _ y
    rw [← rank3_colour hl (a := x.down) (b := y.down) (c := y.down) (Or.inl rfl) (Or.inr (Or.inl rfl)),A.identity_iff]
    constructor
    · intro he
      have he' := (rank3_eq (a := x.down) (b := y.down) (c := y.down) (Or.inl rfl) (Or.inr (Or.inl rfl))).mp (mono_injective hr hl he)
      exact congrArg (OwnerQuotient.slot _) (ULift.ext he')
    · intro he
      have he' : x = y := congrArg Prod.fst he
      subst y; rfl
  obtain ⟨g,hg⟩ := hn I d hI hd hs
  refine ⟨fun a => g s (OwnerQuotient.slot _ ⟨a⟩),fun a b hab => ?_⟩
  have h := hg s s (OwnerQuotient.slot _ (⟨a⟩ : ULift.{v} (Fin N))) (OwnerQuotient.slot _ (⟨b⟩ : ULift.{v} (Fin N)))
  change _ = lineLabel r a b at h
  rw [lineLabel,ite_eq_right (ne_of_lt hab),ite_eq_left hab] at h
  exact h

/-- If the colour occurs inside the cut, the whole ordered line can be
    transported into any selected class, even for an empty requested line. -/
theorem class_monoLine_of_triangle (hn : ∀ I : S → Type v, TriangleNormal A I)
    {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E) (ha : PointAlign (A.colour s s))
    (o : X s) {r : A.Colour s s} (hr : r ≠ A.identity s) {l : Fin 3 → X s} (hl : MonoLine r l)
    (hcut : ∃ a b, E.r a b ∧ A.colour s s a b = r) (N : Nat) :
    ∃ g : Fin N → X s, MonoLine r g ∧ ∀ j, E.r o (g j) := by
  obtain ⟨g,hg⟩ := monoLine_of_triangle hn hr hl (N+1)
  obtain ⟨e,he,hcol⟩ := ha (g 0) o
  obtain ⟨a,b,hab,hc⟩ := hcut
  refine ⟨fun j => e (g j.succ),?_,?_⟩
  · intro i j hij
    rw [hcol]
    exact hg _ _ (Fin.succ_lt_succ_iff.mpr hij)
  · intro j
    have h := hg 0 j.succ (by change 0 < j.val + 1; omega)
    rw [← he]
    exact (hE _ _ a b ((hcol _ _).trans (h.trans hc.symm))).mpr hab

end Lines

/-- The actual grid conclusion using only transitive monochromatic
    triangles and the given injective list-preserving operation. -/
theorem rooted_coordinate_grid_of_triangles [∀ s t, Finite (A.Colour s t)] {J : S → Type i}
    (Q : CoordinateCharts.Coordinate A s B) (g : Assignment J X) (hJ : FiniteFamily J)
    {f : Operation (fun _ : Unit => α) 2} (hf : ListPreserving B f) (hi : Function.Injective (f ()))
    (hn : ∀ I : Unit → Type y, TriangleNormal B I)
    {E : Setoid α} (hE : ColourInvariant (B.colour () ()) E) (ha : PointAlign (B.colour () ()))
    (o : α) {k : Nat} (r : Fin k → B.Colour () ()) (hr : ∀ j, r j ≠ B.identity ())
    (htri : ∀ j, ∃ l : Fin 3 → α, MonoLine (A := B) (s := ()) (r j) l)
    (hcut : ∀ j, ∃ a b, E.r a b ∧ B.colour () () a b = r j) :
    ∃ z : X s, E.r o (Q.value z) ∧ ∀ j : Fin k, ∃ x y : X s,
      E.r o (Q.value x) ∧ E.r o (Q.value y) ∧
      rootProfile (A := A) g x = rootProfile (A := A) g z ∧
      rootProfile (A := A) g y = rootProfile (A := A) g z ∧
      B.colour () () (Q.value x) (Q.value y) = r j := by
  apply rooted_coordinate_grid Q g hJ hf hi hE ha o r hr
  intro j N
  obtain ⟨l,hl⟩ := htri j
  exact class_monoLine_of_triangle (A := B) (s := ()) hn hE ha o (hr j) hl (hcut j) N

/-- On the bottom-packet quotient the owner colour has a unique external
    lift. Hence a single actual real frame type exhibits the corresponding
    fine colours. Only the local injection and monochromatic triangles
    remain as geometric inputs. -/
theorem rooted_packet_grid [∀ s t, Finite (A.Colour s t)] {J : S → Type i}
    (P : PacketSwaps.Packet A s) (hh : (full A).EdgeTransitive)
    (hno : ¬ CoordinateCharts.Coordinate.HasNAEObstruction A)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (g : Assignment J X) (hJ : FiniteFamily J)
    {f : Operation X 2} (hf : ListPreserving A f)
    (hi : Function.Injective ((P.coordinate hh hno).induced f ()))
    {E : Setoid P.Owner} (hE : ColourInvariant (P.qcolour hh hno) E)
    (o : P.Owner) {k : Nat} (r : Fin k → P.Colour) (hr : ∀ j, r j ≠ none)
    (htri : ∀ j, ∃ l : Fin 3 → P.Owner, MonoLine (A := P.ownerPalette hh hno) (s := ()) (r j) l)
    (hcut : ∀ j, ∃ a b, E.r a b ∧ P.qcolour hh hno a b = r j) :
    ∃ z : X s, E.r o (P.owner z) ∧ ∀ j : Fin k, ∃ x y : X s,
      E.r o (P.owner x) ∧ E.r o (P.owner y) ∧
      rootProfile (A := A) g x = rootProfile (A := A) g z ∧
      rootProfile (A := A) g y = rootProfile (A := A) g z ∧
      A.colour s s x y = P.fine (r j) := by
  let Q := P.coordinate hh hno
  obtain ⟨z,hz,h⟩ := rooted_coordinate_grid_of_triangles Q g hJ (Q.induced_preserves hf) hi
    (OwnerQuotient.triangleNormal P hh hno hn) hE (Q.point_align hh) o r hr htri hcut
  refine ⟨z,hz,fun j => ?_⟩
  obtain ⟨x,y,hx,hy,hx',hy',hxy⟩ := h j
  change P.qcolour hh hno (P.owner x) (P.owner y) = r j at hxy
  have hne : P.owner x ≠ P.owner y := by
    intro he
    exact hr j (hxy.symm.trans ((P.qcolour_identity hh hno _ _).mpr he))
  exact ⟨x,y,hx,hy,hx',hy',(P.external_readback hh hno hne).symm.trans (congrArg P.fine hxy)⟩

end NspFormalization.RootedGrid
