import NspFormalization.RealOrderGuard
import NspFormalization.BooleanCode

namespace NspFormalization.OrderPlacement
universe u v a
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {J : S → Type v} {g : Assignment J X} {s : S} {α : Type a} [LinearOrder α]

namespace Reference
variable (R : Reference A g s α)

def Between (x o y : R.Point) : Prop :=
  (R.val x < R.val o ∧ R.val o < R.val y) ∨ (R.val y < R.val o ∧ R.val o < R.val x)

theorem between_iff (x o y : R.Point) : R.Between x o y ↔
    (R.val o < R.val x ∨ R.val o < R.val y) ∧ (R.val x < R.val o ∨ R.val y < R.val o) := by
  unfold Between
  constructor
  · tauto
  · rintro ⟨h | h,h' | h'⟩
    · exact (lt_asymm h h').elim
    · exact Or.inr ⟨h',h⟩
    · exact Or.inl ⟨h',h⟩
    · exact (lt_asymm h h').elim

def BetweennessClosed {n : Nat} (F : (Fin n → R.Point) → R.Point) : Prop :=
  ∀ x o y : Fin n → R.Point, (∀ i, R.Between (x i) (o i) (y i)) → R.Between (F x) (F o) (F y)

theorem between_closed {n : Nat} {F : (Fin n → R.Point) → R.Point}
    (hmax : R.MaxClosed F) (hmin : R.MinClosed F) : R.BetweennessClosed F := by
  intro x o y h
  exact (R.between_iff _ _ _).mpr ⟨hmax o x y (fun i => (R.between_iff _ _ _).mp (h i) |>.1),
    hmin o x y (fun i => (R.between_iff _ _ _).mp (h i) |>.2)⟩

theorem point_between {x y : α} (h : x < y) : ∃ t : R.Point, x < R.val t ∧ R.val t < y := by
  obtain ⟨t,ht,hl,hr⟩ := R.dense x y h
  exact ⟨⟨t,ht⟩,hl,hr⟩

theorem point_below [NoMinOrder α] (x : α) : ∃ t : R.Point, R.val t < x := by
  obtain ⟨a,ha⟩ := exists_lt x
  obtain ⟨t,_,ht⟩ := R.point_between ha
  exact ⟨t,ht⟩

theorem point_above [NoMaxOrder α] (x : α) : ∃ t : R.Point, x < R.val t := by
  obtain ⟨a,ha⟩ := exists_gt x
  obtain ⟨t,ht,_⟩ := R.point_between ha
  exact ⟨t,ht⟩

/-- Two opposite-side constraints copy a bit, without requiring the two
    endpoints to be distinct. The intermediate reference point is private. -/
def SameSide (o x y : R.Point) : Prop := ∃ t : R.Point, R.Between x o t ∧ R.Between t o y

theorem sameSide_iff [NoMinOrder α] [NoMaxOrder α] (o x y : R.Point) : R.SameSide o x y ↔
    (R.val x < R.val o ∧ R.val y < R.val o) ∨ (R.val o < R.val x ∧ R.val o < R.val y) := by
  constructor
  · rintro ⟨t,hx,hy⟩
    rcases hx with ⟨hxo,hot⟩ | ⟨hto,hox⟩ <;> rcases hy with ⟨hto',hoy⟩ | ⟨hyo,hot'⟩
    · exact (lt_asymm hot hto').elim
    · exact Or.inl ⟨hxo,hyo⟩
    · exact Or.inr ⟨hox,hoy⟩
    · exact (lt_asymm hto hot').elim
  · rintro (⟨hx,hy⟩ | ⟨hx,hy⟩)
    · obtain ⟨t,ht⟩ := R.point_above (R.val o)
      exact ⟨t,Or.inl ⟨hx,ht⟩,Or.inr ⟨hy,ht⟩⟩
    · obtain ⟨t,ht⟩ := R.point_below (R.val o)
      exact ⟨t,Or.inr ⟨ht,hx⟩,Or.inl ⟨ht,hy⟩⟩

/-- Fresh copies of the first two bits are important: the original
    terminals may coincide, even in a nonconstant triple of bits. -/
def SideGadget (o x y z : R.Point) : Prop :=
  ∃ x' y' w : R.Point, R.SameSide o x x' ∧ R.SameSide o y y' ∧ R.Between x' w y' ∧ R.Between w o z

def Mixed (o x y z : R.Point) : Prop :=
  R.val x ≠ R.val o ∧ R.val y ≠ R.val o ∧ R.val z ≠ R.val o ∧
  (R.val x < R.val o ∨ R.val y < R.val o ∨ R.val z < R.val o) ∧
  (R.val o < R.val x ∨ R.val o < R.val y ∨ R.val o < R.val z)

theorem between_ne_left {x o y : R.Point} (h : R.Between x o y) : R.val x ≠ R.val o :=
  h.elim (fun h => ne_of_lt h.1) (fun h => ne_of_gt h.2)

theorem between_ne_right {x o y : R.Point} (h : R.Between x o y) : R.val y ≠ R.val o :=
  h.elim (fun h => ne_of_gt h.2) (fun h => ne_of_lt h.1)

theorem side_sound [NoMinOrder α] [NoMaxOrder α] {o x y z : R.Point} (h : R.SideGadget o x y z) : R.Mixed o x y z := by
  obtain ⟨x',y',w,hx,hy,hxy,hz⟩ := h
  have hxne : R.val x ≠ R.val o := by obtain ⟨t,ht,_⟩ := hx; exact R.between_ne_left ht
  have hyne : R.val y ≠ R.val o := by obtain ⟨t,ht,_⟩ := hy; exact R.between_ne_left ht
  have hzlo : R.val w < R.val o ∨ R.val z < R.val o := hz.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hzhi : R.val o < R.val w ∨ R.val o < R.val z := hz.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  refine ⟨hxne,hyne,R.between_ne_right hz,?_,?_⟩
  · rcases hzlo with hw | hzlo
    · have hlow : R.val x' < R.val o ∨ R.val y' < R.val o := hxy.elim
        (fun h => Or.inl (lt_trans h.1 hw)) (fun h => Or.inr (lt_trans h.1 hw))
      rcases hlow with h | h
      · rcases (R.sameSide_iff o x x').mp hx with h' | h'
        · exact Or.inl h'.1
        · exact (lt_asymm h h'.2).elim
      · rcases (R.sameSide_iff o y y').mp hy with h' | h'
        · exact Or.inr (Or.inl h'.1)
        · exact (lt_asymm h h'.2).elim
    · exact Or.inr (Or.inr hzlo)
  · rcases hzhi with hw | hzhi
    · have hhigh : R.val o < R.val x' ∨ R.val o < R.val y' := hxy.elim
        (fun h => Or.inr (lt_trans hw h.2)) (fun h => Or.inl (lt_trans hw h.2))
      rcases hhigh with h | h
      · rcases (R.sameSide_iff o x x').mp hx with h' | h'
        · exact (lt_asymm h h'.2).elim
        · exact Or.inl h'.1
      · rcases (R.sameSide_iff o y y').mp hy with h' | h'
        · exact (lt_asymm h h'.2).elim
        · exact Or.inr (Or.inl h'.1)
    · exact Or.inr (Or.inr hzhi)

theorem side_swap (o x y z : R.Point) : R.SideGadget o x y z ↔ R.SideGadget o y x z := by
  constructor <;> rintro ⟨a,b,w,ha,hb,hc,hd⟩ <;> exact ⟨b,a,w,hb,ha,Or.comm.mp hc,hd⟩

/-- If z is above the origin and x below it, put w below the origin;
    x' lies below w and y' on the required side above w. -/
theorem side_complete_low [NoMinOrder α] [NoMaxOrder α] {o x y z : R.Point}
    (hx : R.val x < R.val o) (hy : R.val y ≠ R.val o) (hz : R.val o < R.val z) : R.SideGadget o x y z := by
  obtain ⟨w,hw⟩ := R.point_below (R.val o)
  obtain ⟨a,ha⟩ := R.point_below (R.val w)
  have hcopy : R.SameSide o x a := (R.sameSide_iff _ _ _).mpr (Or.inl ⟨hx,lt_trans ha hw⟩)
  rcases lt_or_gt_of_ne hy with hy | hy
  · obtain ⟨b,hwb,hbo⟩ := R.point_between hw
    exact ⟨a,b,w,hcopy,(R.sameSide_iff _ _ _).mpr (Or.inl ⟨hy,hbo⟩),Or.inl ⟨ha,hwb⟩,Or.inl ⟨hw,hz⟩⟩
  · obtain ⟨b,hb⟩ := R.point_above (R.val o)
    exact ⟨a,b,w,hcopy,(R.sameSide_iff _ _ _).mpr (Or.inr ⟨hy,hb⟩),Or.inl ⟨ha,lt_trans hw hb⟩,Or.inl ⟨hw,hz⟩⟩

theorem reverse_between (x o y : R.Point) : R.reverse.Between x o y ↔ R.Between x o y := by
  change (R.val o < R.val x ∧ R.val y < R.val o ∨ R.val o < R.val y ∧ R.val x < R.val o) ↔ _
  unfold Between
  tauto

theorem reverse_same (o x y : R.Point) : R.reverse.SameSide o x y ↔ R.SameSide o x y := by
  unfold SameSide
  simp only [R.reverse_between]

theorem reverse_side (o x y z : R.Point) : R.reverse.SideGadget o x y z ↔ R.SideGadget o x y z := by
  unfold SideGadget
  simp only [R.reverse_same,R.reverse_between]

theorem side_complete [NoMinOrder α] [NoMaxOrder α] {o x y z : R.Point} (h : R.Mixed o x y z) : R.SideGadget o x y z := by
  rcases h with ⟨hx,hy,hz,hlo,hhi⟩
  rcases lt_or_gt_of_ne hz with hz | hz
  · apply (R.reverse_side _ _ _ _).mp
    rcases hhi with hx' | hy' | hz'
    · exact R.reverse.side_complete_low hx' hy hz
    · exact (R.reverse.side_swap _ _ _ _).mpr (R.reverse.side_complete_low hy' hx hz)
    · exact (lt_asymm hz hz').elim
  · rcases hlo with hx' | hy' | hz'
    · exact R.side_complete_low hx' hy hz
    · exact (R.side_swap _ _ _ _).mpr (R.side_complete_low hy' hx hz)
    · exact (lt_asymm hz hz').elim

theorem side_iff [NoMinOrder α] [NoMaxOrder α] (o x y z : R.Point) : R.SideGadget o x y z ↔ R.Mixed o x y z :=
  ⟨R.side_sound,R.side_complete⟩

theorem same_closed {n : Nat} {F : (Fin n → R.Point) → R.Point}
    (hF : R.BetweennessClosed F) (o : R.Point) (ho : F (fun _ => o) = o)
    (xs ys : Fin n → R.Point) (h : ∀ i, R.SameSide o (xs i) (ys i)) : R.SameSide o (F xs) (F ys) := by
  classical
  let ts (i : Fin n) := Classical.choose (h i)
  have spec (i : Fin n) := Classical.choose_spec (h i)
  refine ⟨F ts,?_,?_⟩
  · rw [← ho]; exact hF xs (fun _ => o) ts (fun i => (spec i).1)
  · rw [← ho]; exact hF ts (fun _ => o) ys (fun i => (spec i).2)

theorem side_closed {n : Nat} {F : (Fin n → R.Point) → R.Point}
    (hF : R.BetweennessClosed F) (o : R.Point) (ho : F (fun _ => o) = o)
    (xs ys zs : Fin n → R.Point) (h : ∀ i, R.SideGadget o (xs i) (ys i) (zs i)) :
    R.SideGadget o (F xs) (F ys) (F zs) := by
  classical
  let a (i : Fin n) := Classical.choose (h i)
  let b (i : Fin n) := Classical.choose (Classical.choose_spec (h i))
  let w (i : Fin n) := Classical.choose (Classical.choose_spec (Classical.choose_spec (h i)))
  have spec (i : Fin n) := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h i)))
  refine ⟨F a,F b,F w,R.same_closed hF o ho xs a (fun i => (spec i).1),
    R.same_closed hF o ho ys b (fun i => (spec i).2.1),
    hF a w b (fun i => (spec i).2.2.1),?_⟩
  rw [← ho]; exact hF w (fun _ => o) zs (fun i => (spec i).2.2.2)

/-- Nonconstant Boolean triples, expressed by the presence of both bits. -/
theorem nae_bits (b : Fin 3 → Bool) : BooleanCode.NotAllEqual b ↔
    (b 0 = false ∨ b 1 = false ∨ b 2 = false) ∧ (b 0 = true ∨ b 1 = true ∨ b 2 = true) := by
  have cover (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have present (i : Fin 3) (c : Bool) (h : b i = c) : b 0 = c ∨ b 1 = c ∨ b 2 = c := by
    rcases cover i with rfl | rfl | rfl <;> tauto
  constructor
  · rintro ⟨i,j,h⟩
    cases hi : b i <;> cases hj : b j <;> simp_all only [ne_eq,not_true_eq_false]
    · exact ⟨present i false hi,present j true hj⟩
    · exact ⟨present j false hj,present i true hi⟩
  · rintro ⟨hf,ht⟩
    have exf : ∃ i, b i = false := hf.elim (fun h => ⟨0,h⟩) (fun h => h.elim (fun h => ⟨1,h⟩) (fun h => ⟨2,h⟩))
    have ext : ∃ i, b i = true := ht.elim (fun h => ⟨0,h⟩) (fun h => h.elim (fun h => ⟨1,h⟩) (fun h => ⟨2,h⟩))
    obtain ⟨i,hi⟩ := exf
    obtain ⟨j,hj⟩ := ext
    exact ⟨i,j,by simp [hi,hj]⟩

def sideBit (o x : R.Point) : Bool := decide (R.val o < R.val x)

theorem mixed_bits (o : R.Point) (xs : Fin 3 → R.Point) : R.Mixed o (xs 0) (xs 1) (xs 2) ↔
    (∀ i, R.val (xs i) ≠ R.val o) ∧ BooleanCode.NotAllEqual (fun i => R.sideBit o (xs i)) := by
  have cover (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rw [nae_bits]
  constructor
  · rintro ⟨h0,h1,h2,hlo,hhi⟩
    refine ⟨fun i => by rcases cover i with rfl | rfl | rfl <;> assumption,?_,?_⟩
    · rcases hlo with h | h | h
      · exact Or.inl (by simp [sideBit,not_lt_of_ge (le_of_lt h)])
      · exact Or.inr (Or.inl (by simp [sideBit,not_lt_of_ge (le_of_lt h)]))
      · exact Or.inr (Or.inr (by simp [sideBit,not_lt_of_ge (le_of_lt h)]))
    · simpa only [sideBit,decide_eq_true_eq] using hhi
  · rintro ⟨hne,hlo,hhi⟩
    refine ⟨hne 0,hne 1,hne 2,?_,?_⟩
    · have low (i : Fin 3) (h : R.sideBit o (xs i) = false) : R.val (xs i) < R.val o := by
        have hn : ¬ R.val o < R.val (xs i) := by simpa [sideBit] using h
        exact lt_of_le_of_ne (le_of_not_gt hn) (hne i)
      rcases hlo with h | h | h
      · exact Or.inl (low 0 h)
      · exact Or.inr (Or.inl (low 1 h))
      · exact Or.inr (Or.inr (low 2 h))
    · simpa only [sideBit,decide_eq_true_eq] using hhi

end Reference
end NspFormalization.OrderPlacement
