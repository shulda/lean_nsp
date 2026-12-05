import NspFormalization.RootedGrid

namespace NspFormalization.SelfSquares
open BinaryExtraction CutGeometry RootedGrid
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X} {s : S}

abbrev Rel (α : Type v) := α → α → Prop
abbrev LeRel {α : Type v} (R T : Rel α) := ∀ x y, R x y → T x y

def Occurs (p : A.Colour s s) : Prop := ∃ x y : X s, A.colour s s x y = p

def OutSquare (p : A.Colour s s) (x y : X s) : Prop :=
  ∃ z, A.colour s s x z = p ∧ A.colour s s y z = p

def InSquare (p : A.Colour s s) (x y : X s) : Prop :=
  ∃ z, A.colour s s z x = p ∧ A.colour s s z y = p

/-- The selected colour of an actual ordered word; no unused palette
    entries are assumed realized. -/
def Selects (f : Operation X 2) (p q r : A.Colour s s) : Prop :=
  ∀ a b c d : X s, A.colour s s a b = p → A.colour s s c d = q →
    A.colour s s (combine f s a c) (combine f s b d) = r

theorem select_of_test {f : Operation X 2} (hc : Canonical A f)
    {a b c d : X s} {p q r : A.Colour s s}
    (hp : A.colour s s a b = p) (hq : A.colour s s c d = q)
    (hr : A.colour s s (combine f s a c) (combine f s b d) = r) : Selects f p q r := by
  intro x y z t hx hy
  exact (hc s s (x,y) (z,t) (a,b) (c,d) (hx.trans hp.symm) (hy.trans hq.symm)).trans hr

theorem selects_one {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)
    {p q : A.Colour s s} (hp : Occurs p) (hq : Occurs q) :
    Selects f p q p ∨ Selects f p q q := by
  obtain ⟨a,b,ha⟩ := hp
  obtain ⟨c,d,hb⟩ := hq
  rcases output_choice hf (a,b) (c,d) with h | h
  · exact Or.inl (select_of_test hc ha hb (h.trans ha))
  · exact Or.inr (select_of_test hc ha hb (h.trans hb))

theorem combine_same {f : Operation X 2} (hf : ListPreserving A f)
    {a b c d : X s} {p : A.Colour s s}
    (h : A.colour s s a b = p) (h' : A.colour s s c d = p) :
    A.colour s s (combine f s a c) (combine f s b d) = p := by
  rcases output_choice hf (a,b) (c,d) with he | he
  · exact he.trans h
  · exact he.trans h'

theorem mono_triangle {f : Operation X 2} (hf : ListPreserving A f)
    (hi : Function.Injective (f s)) {p : A.Colour s s} (hp : Occurs p) :
    ∃ a b c : X s, A.colour s s a b = p ∧ A.colour s s b c = p ∧ A.colour s s a c = p := by
  obtain ⟨x,y,hxy⟩ := hp
  by_cases h : x = y
  · subst y; exact ⟨x,x,x,hxy,hxy,hxy⟩
  · exact ⟨combine f s x x,combine f s y x,combine f s y y,
      (combine_left_colour hf hi h x).trans hxy,
      (combine_right_colour hf hi y h).trans hxy,combine_same hf hxy hxy⟩

theorem monoLine_three {f : Operation X 2} (hf : ListPreserving A f)
    (hi : Function.Injective (f s)) {p : A.Colour s s} (hp : Occurs p) :
    ∃ l : Fin 3 → X s, MonoLine p l := by
  obtain ⟨a,b,c,hab,hbc,hac⟩ := mono_triangle hf hi hp
  let l (i : Fin 3) := if i = 0 then a else if i = 1 then b else c
  refine ⟨l,?_⟩
  intro i j hij
  have h : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simpa [l] using hab
  · simpa [l] using hac
  · simpa [l] using hbc

theorem out_transport (ha : PairAlign (A.colour s s)) {p : A.Colour s s}
    {a b c d : X s} (he : A.colour s s a b = A.colour s s c d) (h : OutSquare p a b) : OutSquare p c d := by
  obtain ⟨e,ea,eb,hcol⟩ := ha _ _ _ _ he
  obtain ⟨z,hz,hz'⟩ := h
  exact ⟨e z,by rw [← ea,hcol,hz],by rw [← eb,hcol,hz']⟩

theorem in_transport (ha : PairAlign (A.colour s s)) {p : A.Colour s s}
    {a b c d : X s} (he : A.colour s s a b = A.colour s s c d) (h : InSquare p a b) : InSquare p c d := by
  obtain ⟨e,ea,eb,hcol⟩ := ha _ _ _ _ he
  obtain ⟨z,hz,hz'⟩ := h
  exact ⟨e z,by rw [← ea,hcol,hz],by rw [← eb,hcol,hz']⟩

theorem out_contains {f : Operation X 2} (hf : ListPreserving A f)
    (hi : Function.Injective (f s)) (ha : PairAlign (A.colour s s))
    {p : A.Colour s s} {x y : X s} (h : A.colour s s x y = p) : OutSquare p x y := by
  obtain ⟨a,b,c,hab,hbc,hac⟩ := mono_triangle hf hi ⟨x,y,h⟩
  exact out_transport ha (hab.trans h.symm) ⟨c,hac,hbc⟩

theorem in_contains {f : Operation X 2} (hf : ListPreserving A f)
    (hi : Function.Injective (f s)) (ha : PairAlign (A.colour s s))
    {p : A.Colour s s} {x y : X s} (h : A.colour s s x y = p) : InSquare p x y := by
  obtain ⟨a,b,c,hab,hbc,hac⟩ := mono_triangle hf hi ⟨x,y,h⟩
  exact in_transport ha (hbc.trans h.symm) ⟨a,hab,hac⟩

/-- A duplicated source and the actual fork preserve the base colour by
    injectivity, and select the same spoke on both sides. -/
theorem out_dominates_left {f : Operation X 2} (hf : ListPreserving A f)
    (hi : Function.Injective (f s)) (ha : PairAlign (A.colour s s))
    {p q : A.Colour s s} (hp : Occurs p) (hsel : Selects f p q p) : LeRel (OutSquare q) (OutSquare p) := by
  obtain ⟨a,b,hab⟩ := hp
  intro x y h
  obtain ⟨z,hxz,hyz⟩ := h
  have hbase : A.colour s s (combine f s a x) (combine f s a y) = A.colour s s x y := by
    by_cases h : x = y
    · subst y; exact ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)
    · exact combine_right_colour hf hi a h
  exact out_transport ha hbase ⟨combine f s b z,hsel _ _ _ _ hab hxz,hsel _ _ _ _ hab hyz⟩

theorem in_dominates_left {f : Operation X 2} (hf : ListPreserving A f)
    (hi : Function.Injective (f s)) (ha : PairAlign (A.colour s s))
    {p q : A.Colour s s} (hp : Occurs p) (hsel : Selects f p q p) : LeRel (InSquare q) (InSquare p) := by
  obtain ⟨a,b,hab⟩ := hp
  intro x y h
  obtain ⟨z,hzx,hzy⟩ := h
  have hbase : A.colour s s (combine f s b x) (combine f s b y) = A.colour s s x y := by
    by_cases h : x = y
    · subst y; exact ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)
    · exact combine_right_colour hf hi b h
  exact in_transport ha hbase ⟨combine f s a z,hsel _ _ _ _ hab hzx,hsel _ _ _ _ hab hzy⟩

theorem out_dominates_right {f : Operation X 2} (hf : ListPreserving A f)
    (hi : Function.Injective (f s)) (ha : PairAlign (A.colour s s))
    {p q : A.Colour s s} (hq : Occurs q) (hsel : Selects f p q q) : LeRel (OutSquare p) (OutSquare q) := by
  obtain ⟨a,b,hab⟩ := hq
  intro x y h
  obtain ⟨z,hxz,hyz⟩ := h
  have hbase : A.colour s s (combine f s x a) (combine f s y a) = A.colour s s x y := by
    by_cases h : x = y
    · subst y; exact ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)
    · exact combine_left_colour hf hi h a
  exact out_transport ha hbase ⟨combine f s z b,hsel _ _ _ _ hxz hab,hsel _ _ _ _ hyz hab⟩

theorem in_dominates_right {f : Operation X 2} (hf : ListPreserving A f)
    (hi : Function.Injective (f s)) (ha : PairAlign (A.colour s s))
    {p q : A.Colour s s} (hq : Occurs q) (hsel : Selects f p q q) : LeRel (InSquare p) (InSquare q) := by
  obtain ⟨a,b,hab⟩ := hq
  intro x y h
  obtain ⟨z,hzx,hzy⟩ := h
  have hbase : A.colour s s (combine f s x b) (combine f s y b) = A.colour s s x y := by
    by_cases h : x = y
    · subst y; exact ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)
    · exact combine_left_colour hf hi h b
  exact in_transport ha hbase ⟨combine f s z a,hsel _ _ _ _ hzx hab,hsel _ _ _ _ hzy hab⟩

theorem out_converse {p : A.Colour s s} (hp : Occurs p) (x y : X s) :
    OutSquare (A.converse s s p) x y ↔ InSquare p x y := by
  obtain ⟨a,b,hab⟩ := hp
  have hinv : A.converse s s (A.converse s s p) = p := by
    rw [← hab,← A.colour_converse s s a b,← A.colour_converse s s b a]
  constructor
  · rintro ⟨z,h,h'⟩
    exact ⟨z,by rw [A.colour_converse s s x z,h,hinv],by rw [A.colour_converse s s y z,h',hinv]⟩
  · rintro ⟨z,h,h'⟩
    exact ⟨z,by rw [A.colour_converse s s z x,h],by rw [A.colour_converse s s z y,h']⟩

theorem in_converse {p : A.Colour s s} (hp : Occurs p) (x y : X s) :
    InSquare (A.converse s s p) x y ↔ OutSquare p x y := by
  obtain ⟨a,b,hab⟩ := hp
  have hinv : A.converse s s (A.converse s s p) = p := by
    rw [← hab,← A.colour_converse s s a b,← A.colour_converse s s b a]
  constructor
  · rintro ⟨z,h,h'⟩
    exact ⟨z,by rw [A.colour_converse s s z x,h,hinv],by rw [A.colour_converse s s z y,h',hinv]⟩
  · rintro ⟨z,h,h'⟩
    exact ⟨z,by rw [A.colour_converse s s x z,h],by rw [A.colour_converse s s y z,h']⟩

theorem squares_equal {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)
    (hi : Function.Injective (f s)) (ha : PairAlign (A.colour s s))
    {p : A.Colour s s} (hp : Occurs p) : OutSquare p = InSquare p := by
  have hq : Occurs (A.converse s s p) := by
    obtain ⟨a,b,h⟩ := hp
    exact ⟨b,a,(A.colour_converse s s a b).trans (congrArg (A.converse s s) h)⟩
  funext x y
  apply propext
  rcases selects_one hf hc hp hq with h | h
  · exact ⟨fun he => in_dominates_left hf hi ha hp h x y ((in_converse hp x y).mpr he),
      fun he => out_dominates_left hf hi ha hp h x y ((out_converse hp x y).mpr he)⟩
  · exact ⟨fun he => (out_converse hp x y).mp (out_dominates_right hf hi ha hq h x y he),
      fun he => (in_converse hp x y).mp (in_dominates_right hf hi ha hq h x y he)⟩

theorem squares_nested {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)
    (hi : Function.Injective (f s)) (ha : PairAlign (A.colour s s))
    {p q : A.Colour s s} (hp : Occurs p) (hq : Occurs q) :
    LeRel (OutSquare p) (OutSquare q) ∨ LeRel (OutSquare q) (OutSquare p) := by
  rcases selects_one hf hc hp hq with h | h
  · exact Or.inr (out_dominates_left hf hi ha hp h)
  · exact Or.inl (out_dominates_right hf hi ha hq h)

/-- The mixed fork also lands in the square of the selected colour. -/
theorem mixed_out_left {f : Operation X 2} (hf : ListPreserving A f)
    (hi : Function.Injective (f s)) (ha : PairAlign (A.colour s s))
    {p q : A.Colour s s} (hsel : Selects f p q p) {x y z : X s}
    (hp : A.colour s s x z = p) (hq : A.colour s s y z = q) : OutSquare p x y := by
  have hbase : A.colour s s (combine f s x x) (combine f s x y) = A.colour s s x y := by
    by_cases h : x = y
    · subst y; exact ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)
    · exact combine_right_colour hf hi x h
  exact out_transport ha hbase ⟨combine f s z z,combine_same hf hp hp,hsel _ _ _ _ hp hq⟩

theorem mixed_out_right {f : Operation X 2} (hf : ListPreserving A f)
    (hi : Function.Injective (f s)) (ha : PairAlign (A.colour s s))
    {p q : A.Colour s s} (hsel : Selects f p q q) {x y z : X s}
    (hp : A.colour s s x z = p) (hq : A.colour s s y z = q) : OutSquare q x y := by
  have hbase : A.colour s s (combine f s x y) (combine f s y y) = A.colour s s x y := by
    by_cases h : x = y
    · subst y; exact ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)
    · exact combine_left_colour hf hi h y
  exact out_transport ha hbase ⟨combine f s z z,hsel _ _ _ _ hp hq,combine_same hf hq hq⟩

theorem mixed_in_left {f : Operation X 2} (hf : ListPreserving A f)
    (hi : Function.Injective (f s)) (ha : PairAlign (A.colour s s))
    {p q : A.Colour s s} (hsel : Selects f p q p) {x y z : X s}
    (hp : A.colour s s z x = p) (hq : A.colour s s z y = q) : InSquare p x y := by
  have hbase : A.colour s s (combine f s x x) (combine f s x y) = A.colour s s x y := by
    by_cases h : x = y
    · subst y; exact ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)
    · exact combine_right_colour hf hi x h
  exact in_transport ha hbase ⟨combine f s z z,combine_same hf hp hp,hsel _ _ _ _ hp hq⟩

theorem mixed_in_right {f : Operation X 2} (hf : ListPreserving A f)
    (hi : Function.Injective (f s)) (ha : PairAlign (A.colour s s))
    {p q : A.Colour s s} (hsel : Selects f p q q) {x y z : X s}
    (hp : A.colour s s z x = p) (hq : A.colour s s z y = q) : InSquare q x y := by
  have hbase : A.colour s s (combine f s x y) (combine f s y y) = A.colour s s x y := by
    by_cases h : x = y
    · subst y; exact ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)
    · exact combine_left_colour hf hi h y
  exact in_transport ha hbase ⟨combine f s z z,hsel _ _ _ _ hp hq,combine_same hf hq hq⟩

/-- The nonempty realized part of any finite colour menu has a largest
    square, for both orientations of the product. -/
theorem largest_square [Finite (A.Colour s s)] {f : Operation X 2}
    (hf : ListPreserving A f) (hc : Canonical A f) (hi : Function.Injective (f s))
    (ha : PairAlign (A.colour s s)) (L : A.Colour s s → Prop)
    (hL : ∃ p, L p ∧ Occurs p) :
    ∃ p, L p ∧ Occurs p ∧ ∀ q, L q → Occurs q → LeRel (OutSquare q) (OutSquare p) := by
  classical
  have hm (l : List (A.Colour s s)) : ∃ p, L p ∧ Occurs p ∧
      ∀ q ∈ l, L q → Occurs q → LeRel (OutSquare q) (OutSquare p) := by
    induction l with
    | nil =>
      obtain ⟨p,hp,hp'⟩ := hL
      exact ⟨p,hp,hp',by simp⟩
    | cons c cs ih =>
      obtain ⟨p,hp,hp',hm⟩ := ih
      by_cases h : L c ∧ Occurs c
      · rcases squares_nested hf hc hi ha h.2 hp' with hl | hr
        · refine ⟨p,hp,hp',fun q hq hq' ho => ?_⟩
          rcases List.mem_cons.mp hq with rfl | he
          · exact hl
          · exact hm q he hq' ho
        · refine ⟨c,h.1,h.2,fun q hq hq' ho => ?_⟩
          rcases List.mem_cons.mp hq with rfl | he
          · exact fun _ _ he => he
          · exact fun x y he' => hr x y (hm q he hq' ho x y he')
      · refine ⟨p,hp,hp',fun q hq hq' ho => ?_⟩
        rcases List.mem_cons.mp hq with rfl | he
        · exact (h ⟨hq',ho⟩).elim
        · exact hm q he hq' ho
  let : Fintype (A.Colour s s) := Fintype.ofFinite _
  obtain ⟨p,hp,hp',hm⟩ := hm (Finset.univ.toList)
  exact ⟨p,hp,hp',fun q => hm q (by simp)⟩

/-- Mixed forks add no new base colours to the largest repeated square.
    The equality is on actual points, not just on formal colour products. -/
theorem menu_square [Finite (A.Colour s s)] {f : Operation X 2}
    (hf : ListPreserving A f) (hc : Canonical A f) (hi : Function.Injective (f s))
    (ha : PairAlign (A.colour s s)) (L : A.Colour s s → Prop)
    (hL : ∃ p, L p ∧ Occurs p) :
    ∃ p, L p ∧ Occurs p ∧
      (∀ x y, (∃ z, L (A.colour s s x z) ∧ L (A.colour s s y z)) ↔ OutSquare p x y) ∧
      (∀ x y, (∃ z, L (A.colour s s z x) ∧ L (A.colour s s z y)) ↔ InSquare p x y) := by
  obtain ⟨p,hp,ho,hm⟩ := largest_square hf hc hi ha L hL
  refine ⟨p,hp,ho,?_,?_⟩
  · intro x y
    constructor
    · rintro ⟨z,hx,hy⟩
      have hx' : Occurs (A.colour s s x z) := ⟨x,z,rfl⟩
      have hy' : Occurs (A.colour s s y z) := ⟨y,z,rfl⟩
      rcases selects_one hf hc hx' hy' with h | h
      · exact hm _ hx hx' x y (mixed_out_left hf hi ha h rfl rfl)
      · exact hm _ hy hy' x y (mixed_out_right hf hi ha h rfl rfl)
    · rintro ⟨z,hx,hy⟩; exact ⟨z,by rw [hx]; exact hp,by rw [hy]; exact hp⟩
  · intro x y
    constructor
    · rintro ⟨z,hx,hy⟩
      have hx' : Occurs (A.colour s s z x) := ⟨z,x,rfl⟩
      have hy' : Occurs (A.colour s s z y) := ⟨z,y,rfl⟩
      rw [← squares_equal hf hc hi ha ho]
      rcases selects_one hf hc hx' hy' with h | h
      · apply hm _ hx hx' x y
        rw [squares_equal hf hc hi ha hx']
        exact mixed_in_left hf hi ha h rfl rfl
      · apply hm _ hy hy' x y
        rw [squares_equal hf hc hi ha hy']
        exact mixed_in_right hf hi ha h rfl rfl
    · rintro ⟨z,hx,hy⟩; exact ⟨z,by rw [hx]; exact hp,by rw [hy]; exact hp⟩

def Inside (E : Setoid (X s)) (p : A.Colour s s) : Prop :=
  ∃ x y, E.r x y ∧ A.colour s s x y = p

theorem inside_occurs {E : Setoid (X s)} {p : A.Colour s s} (h : Inside E p) : Occurs p := by
  obtain ⟨x,y,_,h⟩ := h; exact ⟨x,y,h⟩

theorem inside_square {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E)
    {p : A.Colour s s} (hp : Inside E p) : LeRel (OutSquare p) E.r := by
  obtain ⟨a,b,hab,hc⟩ := hp
  intro x y h
  obtain ⟨z,hxz,hyz⟩ := h
  exact E.iseqv.trans ((hE _ _ _ _ (hxz.trans hc.symm)).mpr hab)
    (E.iseqv.symm ((hE _ _ _ _ (hyz.trans hc.symm)).mpr hab))

/-- Every invariant cut is the largest square of an actual colour
    occurring in that cut. -/
theorem max_square [Finite (A.Colour s s)] {f : Operation X 2}
    (hf : ListPreserving A f) (hc : Canonical A f) (hi : Function.Injective (f s))
    (ha : PairAlign (A.colour s s)) {E : Setoid (X s)}
    (hE : ColourInvariant (A.colour s s) E) (o : X s) :
    ∃ p : A.Colour s s, Inside (A := A) E p ∧ OutSquare p = E.r := by
  have hL : ∃ p : A.Colour s s, Inside (A := A) E p ∧ Occurs p :=
    ⟨A.identity s,⟨o,o,E.iseqv.refl o,(A.identity_iff _ _ _).mpr rfl⟩,o,o,(A.identity_iff _ _ _).mpr rfl⟩
  obtain ⟨p,hp,_,hm⟩ := largest_square hf hc hi ha (Inside E) hL
  refine ⟨p,hp,?_⟩
  funext x y; apply propext
  exact ⟨inside_square hE hp x y,fun h => hm (A.colour s s x y) ⟨x,y,h,rfl⟩ ⟨x,y,rfl⟩ x y
    (out_contains hf hi ha rfl)⟩

/-- The square of any external colour contains the whole cut, and is
    strictly larger, witnessed by that external edge. -/
theorem external_square [Finite (A.Colour s s)] {f : Operation X 2}
    (hf : ListPreserving A f) (hc : Canonical A f) (hi : Function.Injective (f s))
    (ha : PairAlign (A.colour s s)) {E : Setoid (X s)}
    (hE : ColourInvariant (A.colour s s) E) {x y : X s} (h : ¬ E.r x y) :
    LeRel E.r (OutSquare (A.colour s s x y)) ∧ ¬ LeRel (OutSquare (A.colour s s x y)) E.r := by
  obtain ⟨p,hp,he⟩ := max_square hf hc hi ha hE x
  have hnot : ¬ LeRel (OutSquare (A.colour s s x y)) E.r :=
    fun hl => h (hl x y (out_contains hf hi ha rfl))
  refine ⟨?_,hnot⟩
  rw [← he]
  rcases squares_nested hf hc hi ha (inside_occurs hp) ⟨x,y,rfl⟩ with hl | hl
  · exact hl
  · exact (hnot (he ▸ hl)).elim

/-- List preservation and square dominance imply that the induced
    operation reflects every invariant cut, not only equality. -/
theorem combine_cut_iff {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)
    (hi : Function.Injective (f s)) (ha : PairAlign (A.colour s s))
    {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E) (a b c d : X s) :
    E.r (combine f s a c) (combine f s b d) ↔ E.r a b ∧ E.r c d := by
  constructor
  · intro h
    rcases output_choice hf (a,b) (c,d) with he | he
    · have h₁ := (hE _ _ _ _ he).mp h
      have hs := select_of_test hc (p := A.colour s s a b) (q := A.colour s s c d) rfl rfl he
      exact ⟨h₁,inside_square hE ⟨a,b,h₁,rfl⟩ c d
        (out_dominates_left hf hi ha ⟨a,b,rfl⟩ hs c d (out_contains hf hi ha rfl))⟩
    · have h₂ := (hE _ _ _ _ he).mp h
      have hs := select_of_test hc (p := A.colour s s a b) (q := A.colour s s c d) rfl rfl he
      exact ⟨inside_square hE ⟨c,d,h₂,rfl⟩ a b
        (out_dominates_right hf hi ha ⟨c,d,rfl⟩ hs a b (out_contains hf hi ha rfl)),h₂⟩
  · rintro ⟨h,h'⟩; exact combine_cut hf hE h h'

def quotientCombine {f : Operation X 2} (hf : ListPreserving A f)
    {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E)
    (x y : Quotient E) : Quotient E :=
  Quotient.liftOn₂ x y (fun a b => Quotient.mk E (combine f s a b))
    (fun _ _ _ _ h h' => Quotient.sound (combine_cut hf hE h h'))

theorem quotientCombine_injective {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)
    (hi : Function.Injective (f s)) (ha : PairAlign (A.colour s s))
    {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E) :
    Function.Injective (fun q : Quotient E × Quotient E => quotientCombine hf hE q.1 q.2) := by
  rintro ⟨a,c⟩ ⟨b,d⟩ he
  induction a,b using Quotient.inductionOn₂ with
  | _ a b =>
    induction c,d using Quotient.inductionOn₂ with
    | _ c d =>
      have h := (combine_cut_iff hf hc hi ha hE a b c d).mp (Quotient.exact he)
      exact Prod.ext (Quotient.sound h.1) (Quotient.sound h.2)

/-- The actual grid needs no separate monochromatic-line premise. -/
theorem rooted_grid [∀ s t, Finite (A.Colour s t)] {J : S → Type v}
    (g : Assignment J X) (hJ : FiniteFamily J)
    {f : Operation X 2} (hf : ListPreserving A f) (hi : Function.Injective (f s))
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E) (ha : PointAlign (A.colour s s))
    (o : X s) {k : Nat} (r : Fin k → A.Colour s s) (hr : ∀ j, r j ≠ A.identity s)
    (hcut : ∀ j, Inside E (r j)) :
    ∃ z : X s, E.r o z ∧ ∀ j : Fin k, ∃ x y : X s, E.r o x ∧ E.r o y ∧
      rootProfile (A := A) g x = rootProfile (A := A) g z ∧ rootProfile (A := A) g y = rootProfile (A := A) g z ∧
      A.colour s s x y = r j := by
  apply rooted_real_grid g hJ hf hi hE ha o r hr
  intro j N
  obtain ⟨l,hl⟩ := monoLine_three hf hi (inside_occurs (hcut j))
  exact class_monoLine_of_triangle hn hE ha o (hr j) hl (hcut j) N

end NspFormalization.SelfSquares
