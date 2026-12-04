import NspFormalization.SignedWalks
import NspFormalization.RelativeOperations

namespace NspFormalization.ArityReduction
open SignedWalks

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

/-- A property constant on directed edges is constant on weak components. -/
theorem walk_invariant {R : Digraph α} {P : α → Prop}
    (he : ∀ a b, R a b → (P a ↔ P b)) {x y : α} {bs : List Bool}
    (hw : Walk R x bs y) (hx : P x) : P y := by
  induction hw with
  | nil => exact hx
  | @cons a b c s ss h _ ih =>
    apply ih
    cases s
    · exact (he b a h).mpr hx
    · exact (he a b h).mp hx

theorem connected_invariant {R : Digraph α} (hc : Connected R) {P : α → Prop}
    (he : ∀ a b, R a b → (P a ↔ P b)) (x : α) (hx : P x) : ∀ y, P y := by
  intro y
  obtain ⟨_,bs,hw,_⟩ := hc x y
  exact walk_invariant he hw hx

/-- On each rectangle with an edge on both axes, the values ignore one axis. -/
def Rectangle (R : Digraph α) (Q : Digraph β) (f : α → β → γ) : Prop :=
  ∀ a a' b b', R a a' → Q b b' →
    (f a b = f a' b ∧ f a b' = f a' b') ∨ (f a b = f a b' ∧ f a' b = f a' b')

/-- The rectangle lemma for arbitrary weakly connected directed graphs. -/
theorem rectangle_dichotomy {R : Digraph α} {Q : Digraph β} {f : α → β → γ}
    (hR : Connected R) (hQ : Connected Q) (hr : Rectangle R Q f) :
    (∀ a a' b, f a b = f a' b) ∨ (∀ a b b', f a b = f a b') := by
  classical
  by_cases hb : ∃ a a' b, R a a' ∧ f a b ≠ f a' b
  · obtain ⟨a,a',b,ha,hd⟩ := hb
    have fixed : ∀ y, f a y = f a b ∧ f a' y = f a' b := by
      apply connected_invariant hQ (P := fun y => f a y = f a b ∧ f a' y = f a' b) _ b ⟨rfl,rfl⟩
      intro y z hyz
      constructor
      · intro hy
        rcases hr a a' y z ha hyz with h | h
        · exact (hd (hy.1.symm.trans (h.1.trans hy.2))).elim
        · exact ⟨h.1.symm.trans hy.1,h.2.symm.trans hy.2⟩
      · intro hz
        rcases hr a a' y z ha hyz with h | h
        · exact (hd (hz.1.symm.trans (h.2.trans hz.2))).elim
        · exact ⟨h.1.trans hz.1,h.2.trans hz.2⟩
    have row_const : ∀ x, ∀ y, f x y = f x b := by
      apply connected_invariant hR (P := fun x => ∀ y, f x y = f x b) _ a (fun y => (fixed y).1)
      intro x z hxz
      constructor
      · intro hx
        apply connected_invariant hQ (P := fun y => f z y = f z b) _ b rfl
        intro y y' hyy
        have he : f z y = f z y' := by
          rcases hr x z y y' hxz hyy with h | h
          · exact h.1.symm.trans ((hx y).trans ((hx y').symm.trans h.2))
          · exact h.2
        exact ⟨fun h => he.symm.trans h,fun h => he.trans h⟩
      · intro hz
        apply connected_invariant hQ (P := fun y => f x y = f x b) _ b rfl
        intro y y' hyy
        have he : f x y = f x y' := by
          rcases hr x z y y' hxz hyy with h | h
          · exact h.1.trans ((hz y).trans ((hz y').symm.trans h.2.symm))
          · exact h.1
        exact ⟨fun h => he.symm.trans h,fun h => he.trans h⟩
    exact Or.inr (fun x y z => (row_const x y).trans (row_const x z).symm)
  · apply Or.inl
    intro a a' b
    apply connected_invariant hR (P := fun x => f a b = f x b) _ a rfl a'
    intro x y hxy
    have he : f x b = f y b := by
      by_contra hn
      exact hb ⟨x,y,b,hxy,hn⟩
    rw [he]

abbrev Op (α : Type u) (n : Nat) := (Fin n → α) → α

def EssentiallyUnary {n : Nat} (f : Op α n) : Prop :=
  ∃ i : Fin n, ∀ x y, x i = y i → f x = f y

/-- Closure under identification of variables and independent unary maps
    suffices for the rectangle argument; no closure topology is needed. -/
def BinaryMinorClosed (C : ∀ n, Op α n → Prop) : Prop :=
  ∀ n f, C n f → ∀ (which : Fin n → Fin 2) (gs : Fin n → α → α),
    (∀ i, C 1 (fun x => gs i (x 0))) → C 2 (fun x => f (fun i => gs i (x (which i))))

def EdgeAlign (C : ∀ n, Op α n → Prop) (R : Digraph α) : Prop :=
  ∀ a b c d, R a b → R c d → ∃ g : α → α, C 1 (fun x => g (x 0)) ∧ g a = c ∧ g b = d

abbrev Rest {n : Nat} (i : Fin n) := {j : Fin n // j ≠ i}

def fill {n : Nat} (i : Fin n) (a : α) (b : Rest i → α) : Fin n → α :=
  fun j => if h : j = i then a else b ⟨j,h⟩

@[simp] theorem fill_self {n : Nat} (i : Fin n) (a : α) (b : Rest i → α) : fill i a b i = a := by simp [fill]
@[simp] theorem fill_other {n : Nat} (i : Fin n) (a : α) (b : Rest i → α) (j : Rest i) : fill i a b j.val = b j := by simp [fill,j.property]

theorem fill_eta {n : Nat} (i : Fin n) (x : Fin n → α) : fill i (x i) (fun j => x j.val) = x := by
  funext j
  by_cases h : j = i
  · simp [fill,h]
  · simp [fill,h]

/-- If all allowed binary operations are essentially unary, every rectangle
    cut out by a distinguished argument and its complement ignores an axis. -/
theorem rectangles_of_binary {C : ∀ n, Op α n → Prop} {R : Digraph α}
    (hminor : BinaryMinorClosed C) (halign : EdgeAlign C R)
    (hbinary : ∀ f, C 2 f → EssentiallyUnary f) {n : Nat} {f : Op α n} (hf : C n f) (i : Fin n) :
    Rectangle R (fun x y : Rest i → α => ∀ j, R (x j) (y j)) (fun a b => f (fill i a b)) := by
  classical
  intro a a' b b' ha hb
  have edge (j : Fin n) : R (fill i a b j) (fill i a' b' j) := by
    by_cases h : j = i
    · subst j; simpa using ha
    · simpa [fill,h] using hb ⟨j,h⟩
  have ex (j : Fin n) := halign a a' _ _ ha (edge j)
  let gs (j : Fin n) : α → α := Classical.choose (ex j)
  have hg (j : Fin n) : C 1 (fun x => gs j (x 0)) ∧ gs j a = fill i a b j ∧ gs j a' = fill i a' b' j := Classical.choose_spec (ex j)
  let which (j : Fin n) : Fin 2 := if j = i then 0 else 1
  let G : Op α 2 := fun x => f (fun j => gs j (x (which j)))
  have hG := hminor n f hf which gs (fun j => (hg j).1)
  have corners (p q : Bool) : G (BinaryExtraction.two (if p then a' else a) (if q then a' else a)) =
      f (fill i (if p then a' else a) (if q then b' else b)) := by
    apply congrArg f
    funext j
    by_cases h : j = i
    · subst j
      cases p <;> cases q <;> simp [which, (hg i).2.1, (hg i).2.2]
    · cases p <;> cases q <;> simp [which,h,(hg j).2.1,(hg j).2.2,fill]
  obtain ⟨r,hr⟩ := hbinary G hG
  rcases BinaryExtraction.fin2_cases r with rfl | rfl
  · apply Or.inr
    have h₀ := hr (BinaryExtraction.two a a) (BinaryExtraction.two a a') (by simp)
    have h₁ := hr (BinaryExtraction.two a' a) (BinaryExtraction.two a' a') (by simp)
    exact ⟨(corners false false).symm.trans (h₀.trans (corners false true)),
      (corners true false).symm.trans (h₁.trans (corners true true))⟩
  · apply Or.inl
    have h₀ := hr (BinaryExtraction.two a a) (BinaryExtraction.two a' a) (by simp)
    have h₁ := hr (BinaryExtraction.two a a') (BinaryExtraction.two a' a') (by simp)
    exact ⟨(corners false false).symm.trans (h₀.trans (corners true false)),
      (corners false true).symm.trans (h₁.trans (corners true true))⟩

/-- If a map ignores every individual argument, it is constant. -/
theorem constant_of_ignores {n : Nat} (f : Op α n)
    (h : ∀ i x y, (∀ j, j ≠ i → x j = y j) → f x = f y) : ∀ x y, f x = f y := by
  intro x y
  let update (g : Fin n → α) (i : Fin n) : Fin n → α := fun j => if j = i then y j else g j
  have same (is : List (Fin n)) (g : Fin n → α) : f g = f (is.foldl update g) := by
    induction is generalizing g with
    | nil => rfl
    | cons i is ih => exact (h i g (update g i) (fun j hj => by simp [update,hj])).trans (ih (update g i))
  have done (is : List (Fin n)) (g : Fin n → α) (i : Fin n) (hi : i ∈ is ∨ g i = y i) : is.foldl update g i = y i := by
    induction is generalizing g with
    | nil => simpa using hi
    | cons j is ih =>
      apply ih
      by_cases he : i = j
      · exact Or.inr (by simp [update,he])
      · simpa [update,he] using hi
  have he : (List.finRange n).foldl update x = y := funext (fun i => done _ x i (Or.inl (List.mem_finRange i)))
  exact (same _ x).trans (congrArg f he)

/-- Reduction to binary operations once the direct powers of the selected
    orbital are weakly connected. -/
theorem all_unary_of_binary {C : ∀ n, Op α n → Prop} {R : Digraph α}
    (hminor : BinaryMinorClosed C) (halign : EdgeAlign C R) (hbinary : ∀ f, C 2 f → EssentiallyUnary f)
    (hb : Balanced R) (hn : ∀ x, ∃ y, R x y) (hp : ∀ x, ∃ y, R y x)
    {n : Nat} (hpos : 0 < n) {f : Op α n} (hf : C n f) : EssentiallyUnary f := by
  classical
  by_contra hnot
  have ignores (i : Fin n) (x y : Fin n → α) (he : ∀ j, j ≠ i → x j = y j) : f x = f y := by
    have hR : Connected R := fun a b => ⟨0,hb a b⟩
    have hQ : Connected (fun x y : Rest i → α => ∀ j, R (x j) (y j)) := power_connected hb hn hp
    rcases rectangle_dichotomy hR hQ (rectangles_of_binary hminor halign hbinary hf i) with h | h
    · have eq : (fun j : Rest i => x j.val) = fun j => y j.val := funext (fun j => he j.val j.property)
      rw [← fill_eta i x, ← fill_eta i y, eq]
      exact h _ _ _
    · exfalso
      apply hnot
      refine ⟨i,?_⟩
      intro a b hab
      rw [← fill_eta i a, ← fill_eta i b, hab]
      exact h _ _ _
  exact hnot ⟨⟨0,hpos⟩,fun x y _ => constant_of_ignores f ignores x y⟩

/-- The essential-binary conclusion, with all geometric assumptions explicit. -/
theorem essential_binary {C : ∀ n, Op α n → Prop} {R : Digraph α} {K : Type w} [Finite K]
    (colour : α → α → K)
    (hpair : ∀ a b c d, colour a b = colour c d →
      ∃ e : α ≃ α, e a = c ∧ e b = d ∧ ∀ x y, R x y ↔ R (e x) (e y))
    (hno : ∀ E : Setoid α, (∀ a b c d, colour a b = colour c d → (E.r a b ↔ E.r c d)) →
      Finite (Quotient E) → ∀ a b, E.r a b)
    (hc : Connected R) (hn : ∀ x, ∃ y, R x y) (hp : ∀ x, ∃ y, R y x)
    (hminor : BinaryMinorClosed C) (halign : EdgeAlign C R)
    (hex : ∃ n, 0 < n ∧ ∃ f, C n f ∧ ¬ EssentiallyUnary f) :
    ∃ f, C 2 f ∧ ¬ EssentiallyUnary f := by
  classical
  obtain ⟨n,hpos,f,hf,he⟩ := hex
  by_contra h
  have hbinary (g : Op α 2) (hg : C 2 g) : EssentiallyUnary g := by
    by_contra hn
    exact h ⟨g,hg,hn⟩
  exact he (all_unary_of_binary hminor halign hbinary (balanced_of_finite_colours colour hpair hno hc hn hp) hn hp hpos hf)

section Relative

open RelativeOperations
universe s x a t y
variable {S : Type s} {X : S → Type x} {A : Palette S X}
variable {T : Type t} {Y : T → Type y}

/-- The restriction of an actual many-sorted locally realized clone to one
    chosen coordinate. Witnesses for all sorts are retained. -/
def restriction (Q : Chart X T Y) (C : AmbientClone A) (c : T) (n : Nat) (f : Op (Y c) n) : Prop :=
  ∃ h : Operation Y n, Q.Local C h ∧ h c = f

theorem restriction_minor (Q : Chart X T Y) (C : AmbientClone A) (c : T) :
    BinaryMinorClosed (restriction Q C c) := by
  classical
  intro n f hf which gs hgs
  obtain ⟨h,hh,he⟩ := hf
  let unary (i : Fin n) : Operation Y 1 := Classical.choose (hgs i)
  have hu (i : Fin n) : Q.Local C (unary i) ∧ unary i c = (fun x => gs i (x 0)) := Classical.choose_spec (hgs i)
  let inner (i : Fin n) : Operation Y 2 := NspFormalization.compose (unary i) (fun _ => projection (which i))
  have hi (i : Fin n) : Q.Local C (inner i) := Q.local_compose C (hu i).1 (fun _ => Q.local_projection C (which i))
  refine ⟨NspFormalization.compose h inner,Q.local_compose C hh hi,?_⟩
  funext z
  change h c (fun i => unary i c (fun _ => z (which i))) = _
  rw [he]
  congr 1
  funext i
  rw [(hu i).2]

def orbital (B : Palette T Y) (c : T) (d : B.Colour c c) : Digraph (Y c) := fun x y => B.colour c c x y = d

theorem restriction_align (Q : Chart X T Y) (C : AmbientClone A) (B : Palette T Y)
    (read : ∀ t u, A.Colour (Q.sort t) (Q.sort u) → B.Colour t u) (hr : Q.Reads B read)
    (ha : (Q.binaryContext C B read hr).EdgeTransitive) (c : T) (d : B.Colour c c) :
    EdgeAlign (restriction Q C c) (orbital B c d) := by
  intro x y z w hx hz
  obtain ⟨b,⟨a,ha,hl⟩,hm⟩ := ha c c (x,y) (z,w) (hx.trans hz.symm)
  exact ⟨b.forward c,⟨postcompose b (projection 0),Q.local_post C ha hl (Q.local_projection C 0),rfl⟩,
    congrArg Prod.fst hm,congrArg Prod.snd hm⟩

theorem relative_essential_binary (Q : Chart X T Y) (C : AmbientClone A) (B : Palette T Y)
    (read : ∀ t u, A.Colour (Q.sort t) (Q.sort u) → B.Colour t u) (hr : Q.Reads B read)
    (ha : (Q.binaryContext C B read hr).EdgeTransitive) (c : T) [Finite (B.Colour c c)]
    (d : B.Colour c c) (hactual : ∃ x y, orbital B c d x y)
    (hno : ∀ E : Setoid (Y c), (∀ a b a' b', B.colour c c a b = B.colour c c a' b' → (E.r a b ↔ E.r a' b')) →
      Finite (Quotient E) → ∀ a b, E.r a b)
    (hc : Connected (orbital B c d))
    (hex : ∃ n, 0 < n ∧ ∃ f : Operation Y n, Q.Local C f ∧ ¬ EssentiallyUnary (f c)) :
    ∃ f : Operation Y 2, Q.Local C f ∧ ¬ EssentiallyUnary (f c) := by
  obtain ⟨x,y,hxy⟩ := hactual
  have pairs (a b a' b' : Y c) (he : B.colour c c a b = B.colour c c a' b') := ha c c (a,b) (a',b') he
  have hpair (a b a' b' : Y c) (he : B.colour c c a b = B.colour c c a' b') :
      ∃ e : Y c ≃ Y c, e a = a' ∧ e b = b' ∧ ∀ z w, orbital B c d z w ↔ orbital B c d (e z) (e w) := by
    obtain ⟨b,_,hm⟩ := pairs a b a' b' he
    let e : Y c ≃ Y c := ⟨b.forward c,b.backward c,b.backward_forward c,b.forward_backward c⟩
    refine ⟨e,congrArg Prod.fst hm,congrArg Prod.snd hm,?_⟩
    intro z w
    change B.colour c c z w = d ↔ B.colour c c (b.forward c z) (b.forward c w) = d
    rw [b.preserves]
  have diag (a : Y c) : B.colour c c a a = B.identity c := (B.identity_iff _ _ _).mpr rfl
  have hn (a : Y c) : ∃ b, orbital B c d a b := by
    obtain ⟨b,_,hm⟩ := pairs x x a a ((diag x).trans (diag a).symm)
    refine ⟨b.forward c y,?_⟩
    have he : b.forward c x = a := congrArg Prod.fst hm
    change B.colour c c a (b.forward c y) = d
    rw [← he,b.preserves]
    exact hxy
  have hp (a : Y c) : ∃ b, orbital B c d b a := by
    obtain ⟨b,_,hm⟩ := pairs y y a a ((diag y).trans (diag a).symm)
    refine ⟨b.forward c x,?_⟩
    have he : b.forward c y = a := congrArg Prod.fst hm
    change B.colour c c (b.forward c x) a = d
    rw [← he,b.preserves]
    exact hxy
  have ex : ∃ n, 0 < n ∧ ∃ f, restriction Q C c n f ∧ ¬ EssentiallyUnary f := by
    obtain ⟨n,hn,f,hf,he⟩ := hex
    exact ⟨n,hn,f c,⟨f,hf,rfl⟩,he⟩
  obtain ⟨g,⟨f,hf,he⟩,hg⟩ := essential_binary (B.colour c c) hpair hno hc hn hp
    (restriction_minor Q C c) (restriction_align Q C B read hr ha c d) ex
  exact ⟨f,hf,he ▸ hg⟩

end Relative
end NspFormalization.ArityReduction
