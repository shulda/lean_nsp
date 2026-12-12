import NspFormalization.AlternatingWalks

namespace NspFormalization.AlternatingGuardCopy

open AlternatingWalks

universe u v x y

/-- A terminal pair remembers its actual parent, and exchanging its two
    endpoints changes the comparison bit within that parent. -/
structure Terminals (P : Type u) where
  Pair : Type v
  parent : Pair → P
  bit : Pair → Bool
  swap : Pair → Pair
  swap_parent : ∀ a, parent (swap a) = parent a
  swap_bit : ∀ a, bit (swap a) = !bit a

variable {P : Type u} {Q : Type v}
variable (L : Terminals.{u,x} P) (R : Terminals.{v,y} Q)
variable (guard : L.Pair → R.Pair → Prop)

/-- Each step uses the raw guard twice, exchanging the terminal pair on
    the target side of each directed implication. -/
abbrev Chain (a : L.Pair) (n : Nat) (b : L.Pair) : Prop :=
  Walk (fun l r => guard l (R.swap r)) (fun l r => guard (L.swap l) r) a n b

def Copies (n : Nat) (a b : L.Pair) : Prop :=
  Chain L R guard a n b ∧ Chain L R guard b n a

theorem chain_preserves_true
    (forbid : ∀ a b, guard a b → L.bit a = true → R.bit b = true → False)
    {a b : L.Pair} {n : Nat} (h : Chain L R guard a n b) :
    L.bit a = true → L.bit b = true := by
  induction h with
  | nil => exact id
  | @cons a b c n r ha hb _ ih =>
    intro htrue
    have hr : R.bit r = true := by
      by_contra hn
      have hf := Bool.eq_false_of_not_eq_true hn
      exact forbid a (R.swap r) ha htrue (by rw [R.swap_bit,hf]; rfl)
    apply ih
    by_contra hn
    have hf := Bool.eq_false_of_not_eq_true hn
    exact forbid (L.swap b) r hb (by rw [L.swap_bit,hf]; rfl) hr

theorem copies_sound
    (forbid : ∀ a b, guard a b → L.bit a = true → R.bit b = true → False)
    {a b : L.Pair} {n : Nat} (h : Copies L R guard n a b) :
    L.bit a = L.bit b := by
  have ab := chain_preserves_true L R guard forbid h.1
  have ba := chain_preserves_true L R guard forbid h.2
  cases ha : L.bit a <;> cases hb : L.bit b <;> simp_all

section Operations

variable {k : Nat} (opL : (Fin k → L.Pair) → L.Pair) (opR : (Fin k → R.Pair) → R.Pair)
variable (hL : ∀ xs, L.swap (opL xs) = opL (fun i => L.swap (xs i)))
variable (hR : ∀ xs, R.swap (opR xs) = opR (fun i => R.swap (xs i)))
variable (pres : ∀ xs ys, (∀ i, guard (xs i) (ys i)) → guard (opL xs) (opR ys))

include hL hR pres in
/-- The shared endpoint of each link is evaluated once, so the componentwise
    operation preserves the entire fixed-length chain. -/
theorem chain_preserved {n : Nat} {xs ys : Fin k → L.Pair}
    (h : ∀ i, Chain L R guard (xs i) n (ys i)) :
    Chain L R guard (opL xs) n (opL ys) := by
  induction n generalizing xs ys with
  | zero =>
    have he (i : Fin k) : xs i = ys i := (h i).toDirected.nil_eq
    have he' := congrArg opL (funext he)
    rw [he']
    exact .nil _
  | succ n ih =>
    have cut (i : Fin k) : ∃ (r : R.Pair) (x : L.Pair),
        guard (xs i) (R.swap r) ∧ guard (L.swap x) r ∧ Chain L R guard x n (ys i) := by
      cases h i with
      | cons r ha hb hh => exact ⟨r,_,ha,hb,hh⟩
    choose rs zs ha hb hw using cut
    refine .cons (opR rs) ?_ ?_ (ih hw)
    · rw [hR]
      exact pres xs _ ha
    · rw [hL]
      exact pres _ rs hb

include hL hR pres in
theorem copies_preserved {n : Nat} {xs ys : Fin k → L.Pair}
    (h : ∀ i, Copies L R guard n (xs i) (ys i)) :
    Copies L R guard n (opL xs) (opL ys) :=
  ⟨chain_preserved L R guard opL opR hL hR pres (fun i => (h i).1),
    chain_preserved L R guard opL opR hL hR pres (fun i => (h i).2)⟩

end Operations

variable {rho sigma : P → Q → Prop}
variable (apart : L.Pair → R.Pair → Prop)

/-- The two actual extending corners and the finite terminal placement
    needed to apply them along a walk. A single right pair must fit
    next to both neighboring left pairs. -/
structure Corners (rho sigma : P → Q → Prop) : Prop where
  ten : ∀ a b, rho (L.parent a) (R.parent b) → apart a b →
    L.bit a = true → R.bit b = false → guard a b
  zeroOne : ∀ a b, sigma (L.parent a) (R.parent b) → apart a b →
    L.bit a = false → R.bit b = true → guard a b
  apartSwapLeft : ∀ a b, apart a b → apart (L.swap a) b
  apartSwapRight : ∀ a b, apart a b → apart a (R.swap b)
  leftPair : ∀ p b, ∃ a : L.Pair, L.parent a = p ∧ L.bit a = b
  rightPair : ∀ (a a' : L.Pair) q b, ∃ r : R.Pair,
    R.parent r = q ∧ R.bit r = b ∧ apart a r ∧ apart a' r

section Placement

variable (leftPair : ∀ p b, ∃ a : L.Pair, L.parent a = p ∧ L.bit a = b)
variable (rightPair : ∀ (a a' : L.Pair) q b, ∃ r : R.Pair,
  R.parent r = q ∧ R.bit r = b ∧ apart a r ∧ apart a' r)
variable (bit : Bool)
variable (left : ∀ a b, rho (L.parent a) (R.parent b) → apart a b →
  L.bit a = bit → R.bit b = bit → guard a (R.swap b))
variable (right : ∀ a b, sigma (L.parent a) (R.parent b) → apart a b →
  L.bit a = bit → R.bit b = bit → guard (L.swap a) b)

include leftPair rightPair left right in
private theorem chain_of_walk {p q : P} {n : Nat} (h : Walk rho sigma p n q) (hn : 0 < n)
    (a b : L.Pair) (ha : L.parent a = p) (hb : L.parent b = q)
    (hba : L.bit a = bit) (hbb : L.bit b = bit) : Chain L R guard a n b := by
  induction h generalizing a b with
  | nil => omega
  | @cons p r q m t hrho hsigma rest ih =>
    cases m with
    | zero =>
      have he : r = q := rest.toDirected.nil_eq
      obtain ⟨d,hd,hbd,hd₀,hd₁⟩ := rightPair a b t bit
      exact .cons d (left a d (by rwa [ha,hd]) hd₀ hba hbd)
        (right b d (by rwa [hb,hd,← he]) hd₁ hbb hbd) (.nil b)
    | succ m =>
      obtain ⟨a',ha',hb'⟩ := leftPair r bit
      obtain ⟨d,hd,hbd,hd₀,hd₁⟩ := rightPair a a' t bit
      exact .cons d (left a d (by rwa [ha,hd]) hd₀ hba hbd)
        (right a' d (by rwa [ha',hd]) hd₁ hb' hbd)
        (ih (Nat.zero_lt_succ m) a' b ha' hb hb' hbb)

end Placement

variable (C : Corners L R guard apart rho sigma)

include C in
/-- With all bits true the forward path uses 10 then 01. With all bits
    false the reverse path uses 01 then 10. Either orientation gives
    a chain between the two prescribed left terminal pairs. -/
theorem chain_complete {p q : P} {n : Nat} (hn : 0 < n)
    (h : Walk rho sigma p n q) (h' : Walk sigma rho p n q)
    (a b : L.Pair) (ha : L.parent a = p) (hb : L.parent b = q) (he : L.bit a = L.bit b) :
    Chain L R guard a n b := by
  cases hbit : L.bit a
  · apply chain_of_walk L R guard apart C.leftPair C.rightPair false _ _ h' hn a b ha hb hbit (he.symm.trans hbit)
    · intro a r hs hp ha hr
      exact C.zeroOne a (R.swap r) (by rwa [R.swap_parent]) (C.apartSwapRight a r hp) ha
        (by rw [R.swap_bit,hr]; rfl)
    · intro a r hs hp ha hr
      exact C.ten (L.swap a) r (by rwa [L.swap_parent]) (C.apartSwapLeft a r hp)
        (by rw [L.swap_bit,ha]; rfl) hr
  · apply chain_of_walk L R guard apart C.leftPair C.rightPair true _ _ h hn a b ha hb hbit (he.symm.trans hbit)
    · intro a r hs hp ha hr
      exact C.ten a (R.swap r) (by rwa [R.swap_parent]) (C.apartSwapRight a r hp) ha
        (by rw [R.swap_bit,hr]; rfl)
    · intro a r hs hp ha hr
      exact C.zeroOne (L.swap a) r (by rwa [L.swap_parent]) (C.apartSwapLeft a r hp)
        (by rw [L.swap_bit,ha]; rfl) hr

include C in
/-- The independent chains in the two directions define equality of bits
    on terminal pairs over one prescribed left parent. -/
theorem copies_iff
    (forbid : ∀ a b, guard a b → L.bit a = true → R.bit b = true → False)
    {p : P} {n : Nat} (hn : 0 < n) (h : Walk rho sigma p n p) (h' : Walk sigma rho p n p)
    (a b : L.Pair) (ha : L.parent a = p) (hb : L.parent b = p) :
    Copies L R guard n a b ↔ L.bit a = L.bit b :=
  ⟨copies_sound L R guard forbid,fun he =>
    ⟨chain_complete L R guard apart C hn h h' a b ha hb he,
      chain_complete L R guard apart C hn h h' b a hb ha he.symm⟩⟩

end NspFormalization.AlternatingGuardCopy
