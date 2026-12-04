import NspFormalization.BracketPlacement

namespace NspFormalization.OrderPlacement.LocalOrder
universe u v a i
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {J : S → Type v} {g : Assignment J X} {α : Type a} [LinearOrder α] [DenselyOrdered α]
variable (C : LocalOrder A g α) {ref : S}

private theorem finite_below (xs : List α) (l r : α) (hl : l < r)
    (h : ∀ x ∈ xs, x < r) : ∃ t, l < t ∧ t < r ∧ ∀ x ∈ xs, x < t := by
  induction xs with
  | nil => obtain ⟨t,ht,hr⟩ := exists_between hl; exact ⟨t,ht,hr,by simp⟩
  | cons x xs ih =>
    obtain ⟨t,ht,hr,hxs⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨b,hb,hbr⟩ := exists_between ((max_lt_iff).mpr ⟨hr,h x (by simp)⟩)
    refine ⟨b,lt_trans ht (lt_of_le_of_lt (le_max_left _ _) hb),hbr,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact lt_of_le_of_lt (le_max_right _ _) hb
    · exact lt_trans (hxs y hy) (lt_of_le_of_lt (le_max_left _ _) hb)

private theorem finite_above (xs : List α) (l r : α) (hl : l < r)
    (h : ∀ x ∈ xs, l < x) : ∃ t, l < t ∧ t < r ∧ ∀ x ∈ xs, t < x := by
  induction xs with
  | nil => obtain ⟨t,ht,hr⟩ := exists_between hl; exact ⟨t,ht,hr,by simp⟩
  | cons x xs ih =>
    obtain ⟨t,ht,hr,hxs⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨b,hb,hbr⟩ := exists_between ((lt_min_iff).mpr ⟨ht,h x (by simp)⟩)
    refine ⟨b,hb,lt_trans (lt_of_lt_of_le hbr (min_le_left _ _)) hr,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact lt_of_lt_of_le hbr (min_le_right _ _)
    · exact lt_trans (lt_of_lt_of_le hbr (min_le_left _ _)) (hxs y hy)

variable {B : Type v}

/-- An abstract pair of values for every block, with the pairs in the
    same strict order as the block values. -/
def PairedOrder (pos : B → α) (p : B × Bool → α) : Prop :=
  (∀ i, p (i,false) < p (i,true)) ∧
  (∀ i j, pos i < pos j → p (i,true) < p (j,false))

omit [DenselyOrdered α] in
private theorem paired_order_iff {pos : B → α} (hi : Function.Injective pos)
    {p : B × Bool → α} (hp : PairedOrder pos p) (x y : B × Bool) :
    p x < p y ↔ pos x.1 < pos y.1 ∨ (x.1 = y.1 ∧ x.2 = false ∧ y.2 = true) := by
  obtain ⟨i,b⟩ := x; obtain ⟨j,c⟩ := y
  have low (i : B) (b : Bool) : p (i,false) ≤ p (i,b) := by cases b <;> first | exact le_rfl | exact le_of_lt (hp.1 i)
  have high (i : B) (b : Bool) : p (i,b) ≤ p (i,true) := by cases b <;> first | exact le_rfl | exact le_of_lt (hp.1 i)
  have ordered (i j : B) (b c : Bool) (h : pos i < pos j) : p (i,b) < p (j,c) :=
    lt_of_le_of_lt (high i b) (lt_of_lt_of_le (hp.2 i j h) (low j c))
  rcases lt_trichotomy (pos i) (pos j) with h | h | h
  · exact ⟨fun _ => Or.inl h,fun _ => ordered i j b c h⟩
  · have he := hi h
    subst j
    cases b <;> cases c <;> simp [hp.1 i,not_lt_of_ge (le_of_lt (hp.1 i))]
  · constructor
    · intro h'
      exact (lt_asymm h' (ordered j i c b h)).elim
    · rintro (h' | ⟨he,_,_⟩)
      · exact (lt_asymm h' h).elim
      · change i = j at he; subst j; exact (lt_irrefl _ h).elim

omit [DenselyOrdered α] in
private theorem paired_injective {pos : B → α} (hi : Function.Injective pos)
    {p : B × Bool → α} (hp : PairedOrder pos p) : Function.Injective p := by
  intro x y he
  have h₁ : ¬ (pos x.1 < pos y.1 ∨ (x.1 = y.1 ∧ x.2 = false ∧ y.2 = true)) := by
    rw [← paired_order_iff hi hp,he]; exact lt_irrefl _
  have h₂ : ¬ (pos y.1 < pos x.1 ∨ (y.1 = x.1 ∧ y.2 = false ∧ x.2 = true)) := by
    rw [← paired_order_iff hi hp,he]; exact lt_irrefl _
  have hij := hi (le_antisymm (le_of_not_gt (fun h => h₂ (Or.inl h))) (le_of_not_gt (fun h => h₁ (Or.inl h))))
  apply Prod.ext hij
  obtain ⟨i,b⟩ := x; obtain ⟨j,c⟩ := y
  cases b <;> cases c <;> simp_all

/-- Choose genuine old bracketing pivots in a single gap. First choose
    all lower pivots, then upper pivots below every subsequent lower one. -/
theorem old_brackets [Finite B]
    (hdense : ∀ l r : α, l < r → ∃ x, C.Domain ref x ∧ l < C.value ref x ∧ C.value ref x < r)
    (pos : B → α) (l r : α) (hpos : ∀ i, l < pos i ∧ pos i < r) :
    ∃ p : B × Bool → X ref, (∀ i, C.Domain ref (p i)) ∧
      (∀ i, l < C.value ref (p i) ∧ C.value ref (p i) < r) ∧
      (∀ i, C.value ref (p (i,false)) < pos i ∧ pos i < C.value ref (p (i,true))) ∧
      PairedOrder pos (fun i => C.value ref (p i)) := by
  classical
  let : Fintype B := Fintype.ofFinite B
  let bs : List B := Finset.univ.toList
  have cover (i : B) : i ∈ bs := by simp [bs]
  have low (i : B) : ∃ x : X ref, C.Domain ref x ∧ l < C.value ref x ∧ C.value ref x < pos i ∧
      ∀ j, pos j < pos i → pos j < C.value ref x := by
    let xs := (bs.filter fun j => decide (pos j < pos i)).map pos
    obtain ⟨t,ht,hti,hts⟩ := finite_below xs l (pos i) (hpos i).1 (by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact of_decide_eq_true (List.mem_filter.mp hj).2)
    obtain ⟨x,hx,hxt,hxi⟩ := hdense t (pos i) hti
    refine ⟨x,hx,lt_trans ht hxt,hxi,fun j hji => lt_trans (hts _ ?_) hxt⟩
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨cover j,decide_eq_true hji⟩,rfl⟩
  let p₀ (i : B) := Classical.choose (low i)
  have p₀spec (i : B) := Classical.choose_spec (low i)
  have upper (i : B) : ∃ x : X ref, C.Domain ref x ∧ pos i < C.value ref x ∧ C.value ref x < r ∧
      ∀ j, pos i < pos j → C.value ref x < C.value ref (p₀ j) := by
    let xs := (bs.filter fun j => decide (pos i < pos j)).map (fun j => C.value ref (p₀ j))
    obtain ⟨t,hit,htr,hts⟩ := finite_above xs (pos i) r (hpos i).2 (by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact (p₀spec j).2.2.2 i (of_decide_eq_true (List.mem_filter.mp hj).2))
    obtain ⟨x,hx,hxi,hxt⟩ := hdense (pos i) t hit
    refine ⟨x,hx,hxi,lt_trans hxt htr,fun j hij => lt_trans hxt (hts _ ?_)⟩
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨cover j,decide_eq_true hij⟩,rfl⟩
  let p₁ (i : B) := Classical.choose (upper i)
  have p₁spec (i : B) := Classical.choose_spec (upper i)
  let p (i : B × Bool) := if i.2 then p₁ i.1 else p₀ i.1
  refine ⟨p,?_,?_,?_,?_⟩
  · rintro ⟨i,b⟩; cases b
    · exact (p₀spec i).1
    · exact (p₁spec i).1
  · rintro ⟨i,b⟩
    cases b
    · exact ⟨(p₀spec i).2.1,lt_trans (p₀spec i).2.2.1 (hpos i).2⟩
    · exact ⟨lt_trans (hpos i).1 (p₁spec i).2.1,(p₁spec i).2.2.1⟩
  · intro i; exact ⟨(p₀spec i).2.2.1,(p₁spec i).2.1⟩
  · exact ⟨fun i => lt_trans (p₀spec i).2.2.1 (p₁spec i).2.1,fun i j h => (p₁spec i).2.2.2 j h⟩

/-- Put actual bound pairs in the requested disjoint intervals and choose
    abstract target positions for the old pivots strictly between them. -/
theorem target_brackets
    (hdense : ∀ l r : α, l < r → ∃ x, C.Domain ref x ∧ l < C.value ref x ∧ C.value ref x < r)
    (pos lo hi : B → α) (hints : ∀ i, lo i < hi i)
    (hord : ∀ i j, pos i < pos j → hi i ≤ lo j) (hinj : Function.Injective pos) :
    ∃ q : B × Bool → X ref, ∃ t : B × Bool → α,
      (∀ i, C.Domain ref (q i)) ∧ (∀ i, lo i.1 < C.value ref (q i) ∧ C.value ref (q i) < hi i.1) ∧
      PairedOrder pos (fun i => C.value ref (q i)) ∧ PairedOrder pos t ∧
      (∀ i, C.value ref (q (i,false)) < t (i,false) ∧ t (i,true) < C.value ref (q (i,true))) ∧
      ∀ i j, t i ≠ C.value ref (q j) := by
  classical
  have ex (i : B) : ∃ x y : X ref, C.Domain ref x ∧ C.Domain ref y ∧ lo i < C.value ref x ∧
      C.value ref x < C.value ref y ∧ C.value ref y < hi i := by
    obtain ⟨x,hx,hxl,hxr⟩ := hdense (lo i) (hi i) (hints i)
    obtain ⟨y,hy,hyx,hyr⟩ := hdense (C.value ref x) (hi i) hxr
    exact ⟨x,y,hx,hy,hxl,hyx,hyr⟩
  let x (i : B) := Classical.choose (ex i)
  let y (i : B) := Classical.choose (Classical.choose_spec (ex i))
  have spec (i : B) := Classical.choose_spec (Classical.choose_spec (ex i))
  let q (i : B × Bool) := if i.2 then y i.1 else x i.1
  have qt (i : B) : ∃ a b : α, C.value ref (x i) < a ∧ a < b ∧ b < C.value ref (y i) := by
    obtain ⟨a,ha,hay⟩ := exists_between (spec i).2.2.2.1
    obtain ⟨b,hb,hby⟩ := exists_between hay
    exact ⟨a,b,ha,hb,hby⟩
  let a (i : B) := Classical.choose (qt i)
  let b (i : B) := Classical.choose (Classical.choose_spec (qt i))
  have ab (i : B) := Classical.choose_spec (Classical.choose_spec (qt i))
  let t (i : B × Bool) := if i.2 then b i.1 else a i.1
  have qi (i : B × Bool) : lo i.1 < C.value ref (q i) ∧ C.value ref (q i) < hi i.1 := by
    obtain ⟨i,c⟩ := i
    cases c
    · exact ⟨(spec i).2.2.1,lt_trans (spec i).2.2.2.1 (spec i).2.2.2.2⟩
    · exact ⟨lt_trans (spec i).2.2.1 (spec i).2.2.2.1,(spec i).2.2.2.2⟩
  have ti (i : B × Bool) : C.value ref (x i.1) < t i ∧ t i < C.value ref (y i.1) := by
    obtain ⟨i,c⟩ := i
    cases c
    · exact ⟨(ab i).1,lt_trans (ab i).2.1 (ab i).2.2⟩
    · exact ⟨lt_trans (ab i).1 (ab i).2.1,(ab i).2.2⟩
  have tints (i : B × Bool) : lo i.1 < t i ∧ t i < hi i.1 :=
    ⟨lt_trans (spec i.1).2.2.1 (ti i).1,lt_trans (ti i).2 (spec i.1).2.2.2.2⟩
  refine ⟨q,t,?_,qi,?_,?_,?_,?_⟩
  · rintro ⟨i,c⟩; cases c
    · exact (spec i).1
    · exact (spec i).2.1
  · exact ⟨fun i => (spec i).2.2.2.1,fun i j h => lt_of_lt_of_le (qi (i,true)).2 (le_trans (hord i j h) (le_of_lt (qi (j,false)).1))⟩
  · exact ⟨fun i => (ab i).2.1,fun i j h => lt_of_lt_of_le (tints (i,true)).2 (le_trans (hord i j h) (le_of_lt (tints (j,false)).1))⟩
  · intro i; exact ⟨(ab i).1,(ab i).2.2⟩
  · intro i j
    rcases lt_trichotomy (pos i.1) (pos j.1) with h | h | h
    · exact ne_of_lt (lt_of_lt_of_le (tints i).2 (le_trans (hord _ _ h) (le_of_lt (qi j).1)))
    · have he := hinj h
      obtain ⟨i,c⟩ := i; obtain ⟨j,k⟩ := j
      change i = j at he
      subst j
      cases k
      · exact ne_of_gt (ti (i,c)).1
      · exact ne_of_lt (ti (i,c)).2
    · exact ne_of_gt (lt_of_lt_of_le (qi j).2 (le_trans (hord _ _ h) (le_of_lt (tints i).1)))

/-- Actual placement in one gap, allowing arbitrarily many representatives
    of each moving child value (ties). All labels are preserved by a single
    automorphism fixing the physical exterior frame. -/
theorem place_in_gap {B I : Type v} [Finite B] {E : S → Type v}
    (e : Assignment E X) (hE : FiniteFamily E) (L : C.FibreLink ref)
    (hn : ∀ F : S → Type v, TriangleNormal A F)
    (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (htri : C.TriangleFreedom ref) (d : A.Colour ref ref) (hd : C.Forward d) (hm : C.SafeMenuOver e d)
    (hdense : ∀ l r : α, l < r → ∃ x, C.Domain ref x ∧ l < C.value ref x ∧ C.value ref x < r)
    (typ : I → S) (w : ∀ i, X (typ i)) (group : I → B) (pos : B → α)
    (hw : ∀ i, C.Domain (typ i) (w i)) (hval : ∀ i, C.value (typ i) (w i) = pos (group i))
    (hinj : Function.Injective pos) (l r : α) (lo hi : B → α)
    (hpos : ∀ i, l < pos i ∧ pos i < r) (hints : ∀ i, l ≤ lo i ∧ lo i < hi i ∧ hi i ≤ r)
    (hord : ∀ i j, pos i < pos j → hi i ≤ lo j)
    (hgap : ∀ t (x : E t), C.Domain t (e t x) → C.value t (e t x) ≤ l ∨ r ≤ C.value t (e t x)) :
    ∃ a : Relabelling A, (∀ t j, a.forward t (e t j) = e t j) ∧
      ∀ i, C.Domain (typ i) (a.forward (typ i) (w i)) ∧
        lo (group i) < C.value (typ i) (a.forward (typ i) (w i)) ∧
        C.value (typ i) (a.forward (typ i) (w i)) < hi (group i) := by
  obtain ⟨p,hp,hpg,hbr,hpo⟩ := C.old_brackets hdense pos l r hpos
  obtain ⟨q,t,hq,hqi,hqo,hto,htb,htsep⟩ := C.target_brackets hdense pos lo hi (fun i => (hints i).2.1) hord hinj
  have side (s : S) (x : E s) (i j : B × Bool) : C.SameSide s (e s x) (p i) (q j) := by
    by_cases h : C.Domain s (e s x)
    · rcases hgap s x h with h | h
      · exact Or.inr (Or.inl ⟨lt_of_le_of_lt h (hpg i).1,lt_of_le_of_lt (le_trans h (hints j.1).1) (hqi j).1⟩)
      · exact Or.inr (Or.inr ⟨lt_of_lt_of_le (hpg i).2 h,lt_of_lt_of_le (hqi j).2 (le_trans (hints j.1).2.2 h)⟩)
    · exact Or.inl h
  let : Fintype B := Fintype.ofFinite B
  let : Fintype Bool := Fintype.ofList [false,true] (by intro b; cases b <;> simp)
  let : Finite (B × Bool) := Finite.of_fintype _
  obtain ⟨a,ha,hc⟩ := C.move_reference e hE L hn hh htri d hd hm p q t hp hq
    (paired_injective hinj hto) (paired_injective hinj hqo)
    (fun i j => (paired_order_iff hinj hpo i j).trans (paired_order_iff hinj hto i j).symm) htsep side
  refine ⟨a,ha,fun i => ?_⟩
  let j := group i
  have hleft := hc (j,false) (j,false)
  have hright := hc (j,true) (j,true)
  have hdom := L.transfer C a (hw i) (hp (j,false)) hleft.1
  have h₁ : C.value ref (a.forward ref (p (j,false))) < C.value (typ i) (a.forward (typ i) (w i)) := by
    apply (C.reads ref _ _ _ hleft.1 hdom).mpr
    rw [a.preserves]
    apply (C.reads ref _ _ _ (hp (j,false)) (hw i)).mp
    rw [hval]; exact (hbr j).1
  have h₂ : C.value (typ i) (a.forward (typ i) (w i)) < C.value ref (a.forward ref (p (j,true))) := by
    apply (C.reads _ ref _ _ hdom hright.1).mpr
    rw [a.preserves]
    apply (C.reads _ ref _ _ (hw i) (hp (j,true))).mp
    rw [hval]; exact (hbr j).2
  exact ⟨hdom,lt_trans (hqi (j,false)).1 (lt_trans (hleft.2.2.mpr (htb j).1) h₁),
    lt_trans h₂ (lt_trans (hright.2.1.mpr (htb j).2) (hqi (j,true)).2)⟩

end NspFormalization.OrderPlacement.LocalOrder
