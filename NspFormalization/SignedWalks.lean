import NspFormalization.Compactness

namespace NspFormalization.SignedWalks

universe u v w
variable {α : Type u} {β : Type v}

abbrev Digraph (α : Type u) := α → α → Prop

def Step (R : Digraph α) (b : Bool) (x y : α) : Prop := if b then R x y else R y x

def sign (b : Bool) : Int := if b then 1 else -1

def weight : List Bool → Int
  | [] => 0
  | b :: bs => sign b + weight bs

inductive Walk (R : Digraph α) : α → List Bool → α → Prop
  | nil (x : α) : Walk R x [] x
  | cons {x y z : α} {b : Bool} {bs : List Bool} :
      Step R b x y → Walk R y bs z → Walk R x (b :: bs) z

variable {R : Digraph α}

theorem weight_append (bs cs : List Bool) : weight (bs ++ cs) = weight bs + weight cs := by
  induction bs with
  | nil => simp [weight]
  | cons b bs ih => simp [weight, ih, Int.add_assoc]

namespace Walk

theorem append {x y z : α} {bs cs : List Bool} (h : Walk R x bs y) (g : Walk R y cs z) :
    Walk R x (bs ++ cs) z := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h (ih g)

theorem nil_eq {x y : α} (h : Walk R x [] y) : x = y := by cases h; rfl

theorem single {x y : α} {b : Bool} (h : Step R b x y) : Walk R x [b] y := .cons h (.nil _)

theorem reverse {x y : α} {bs : List Bool} (h : Walk R x bs y) :
    ∃ cs, Walk R y cs x ∧ weight cs = -weight bs := by
  induction h with
  | nil x => exact ⟨[], .nil x, rfl⟩
  | @cons x y z b bs h _ ih =>
    obtain ⟨cs, hc, hw⟩ := ih
    have hb : Step R (!b) y x := by cases b <;> exact h
    refine ⟨cs ++ [!b], hc.append (single hb), ?_⟩
    rw [weight_append, hw]
    cases b <;> simp [weight, sign]

theorem map {R' : Digraph β} (f : α → β) (hf : ∀ x y, R x y → R' (f x) (f y))
    {x y : α} {bs : List Bool} (h : Walk R x bs y) : Walk R' (f x) bs (f y) := by
  induction h with
  | nil => exact .nil _
  | @cons x y z b bs h _ ih =>
    apply Walk.cons _ ih
    cases b <;> exact hf _ _ h

end Walk

def Signed (R : Digraph α) (x y : α) (k : Int) : Prop := ∃ bs, Walk R x bs y ∧ weight bs = k

def Connected (R : Digraph α) : Prop := ∀ x y, ∃ k, Signed R x y k

def Balanced (R : Digraph α) : Prop := ∀ x y, Signed R x y 0

namespace Signed

theorem refl (x : α) : Signed R x x 0 := ⟨[], .nil _, rfl⟩

theorem trans {x y z : α} {k l : Int} (h : Signed R x y k) (g : Signed R y z l) : Signed R x z (k+l) := by
  obtain ⟨bs,hb,hk⟩ := h
  obtain ⟨cs,hc,hl⟩ := g
  exact ⟨bs++cs,hb.append hc,by rw [weight_append,hk,hl]⟩

theorem symm {x y : α} {k : Int} (h : Signed R x y k) : Signed R y x (-k) := by
  obtain ⟨bs,hb,hk⟩ := h
  obtain ⟨cs,hc,hl⟩ := hb.reverse
  exact ⟨cs,hc,hl.trans (congrArg Neg.neg hk)⟩

theorem map {R' : Digraph β} (f : α → β) (hf : ∀ x y, R x y → R' (f x) (f y))
    {x y : α} {k : Int} (h : Signed R x y k) : Signed R' (f x) (f y) k := by
  obtain ⟨bs,hw,hk⟩ := h
  exact ⟨bs,hw.map f hf,hk⟩

theorem edge {x y : α} (h : R x y) : Signed R x y 1 := ⟨[true], Walk.single h, rfl⟩

theorem multiple {x : α} {k : Int} (h : Signed R x x k) (n : Nat) : Signed R x x ((n : Int)*k) := by
  induction n with
  | zero => simpa using (refl (R := R) x)
  | succ n ih => simpa [Int.natCast_succ, Int.add_mul] using ih.trans h

theorem integer_multiple {x : α} {k : Int} (h : Signed R x x k) (n : Int) : Signed R x x (n*k) := by
  cases n with
  | ofNat n => exact h.multiple n
  | negSucc n =>
    have he : Int.negSucc n * k = -(((n+1 : Nat) : Int)*k) := by
      rw [← Int.neg_mul]
      congr 1
    rw [he]
    exact (h.multiple (n+1)).symm

end Signed

def zeroSetoid (R : Digraph α) : Setoid α where
  r x y := Signed R x y 0
  iseqv := ⟨Signed.refl, fun h => by simpa using h.symm, fun h g => by simpa using h.trans g⟩

/-- Existence of a directed line through a specified vertex, with no
    injectivity assumption. -/
noncomputable def line (next prev : α → α) (x : α) : Int → α
  | .ofNat n => Nat.rec x (fun _ y => next y) n
  | .negSucc n => Nat.rec (prev x) (fun _ y => prev y) n

@[simp] theorem line_zero (next prev : α → α) (x : α) : line next prev x 0 = x := rfl

theorem line_edge (next prev : α → α) (hn : ∀ x, R x (next x)) (hp : ∀ x, R (prev x) x)
    (x : α) (k : Int) : R (line next prev x k) (line next prev x (k+1)) := by
  cases k with
  | ofNat n => exact hn _
  | negSucc n => cases n with
    | zero => exact hp _
    | succ n => exact hp _

theorem line_walk (l : Int → α) (hl : ∀ k, R (l k) (l (k+1))) (bs : List Bool) (k : Int) :
    Walk R (l k) bs (l (k + weight bs)) := by
  induction bs generalizing k with
  | nil => simpa [weight] using Walk.nil (R := R) (l k)
  | cons b bs ih =>
    have he : Step R b (l k) (l (k+sign b)) := by
      cases b
      · have hh := hl (k-1)
        have hk : k - 1 + 1 = k := by omega
        simpa [Step,sign,hk,Int.sub_eq_add_neg] using hh
      · exact hl k
    have h := Walk.cons he (ih (k+sign b))
    simpa [weight,Int.add_assoc] using h

/-- Every sign pattern of weight zero can be followed at any stationary
    coordinate, provided each vertex has a predecessor and successor. -/
theorem stationary (hn : ∀ x, ∃ y, R x y) (hp : ∀ x, ∃ y, R y x)
    (x : α) (bs : List Bool) (hw : weight bs = 0) : Walk R x bs x := by
  classical
  let next (x : α) := Classical.choose (hn x)
  let prev (x : α) := Classical.choose (hp x)
  have h := line_walk (line next prev x) (line_edge next prev (fun x => Classical.choose_spec (hn x)) (fun x => Classical.choose_spec (hp x)) x) bs 0
  simpa [hw] using h

/-- Simultaneous walks on a power with a fixed common sign pattern. -/
theorem power_walk {ι : Type w} (bs : List Bool) (x y : ι → α)
    (h : ∀ i, Walk R (x i) bs (y i)) : Walk (fun a b : ι → α => ∀ i, R (a i) (b i)) x bs y := by
  classical
  induction bs generalizing x y with
  | nil =>
    have he : x = y := funext (fun i => (h i).nil_eq)
    subst y
    exact .nil _
  | cons b bs ih =>
    have ex (i : ι) : ∃ z, Step R b (x i) z ∧ Walk R z bs (y i) := by
      cases h i with | cons he ht => exact ⟨_,he,ht⟩
    let z (i : ι) := Classical.choose (ex i)
    have hz (i : ι) := Classical.choose_spec (ex i)
    apply Walk.cons (y := z) _ (ih z y (fun i => (hz i).2))
    cases b <;> exact fun i => (hz i).1

/-- Balanced signed connectivity yields weak connectivity of all finite
    direct powers, by changing one coordinate at a time. -/
theorem power_connected {ι : Type w} [Finite ι] (hb : Balanced R)
    (hn : ∀ x, ∃ y, R x y) (hp : ∀ x, ∃ y, R y x) :
    Connected (fun x y : ι → α => ∀ i, R (x i) (y i)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  intro x y
  let update (f : ι → α) (i : ι) : ι → α := fun j => if j = i then y j else f j
  have one (f : ι → α) (i : ι) : Signed (fun a b : ι → α => ∀ j, R (a j) (b j)) f (update f i) 0 := by
    obtain ⟨bs,h,hw⟩ := hb (f i) (y i)
    refine ⟨bs,power_walk bs f (update f i) ?_, hw⟩
    intro j
    by_cases hj : j = i
    · subst j; simpa [update] using h
    · simpa [update,hj] using stationary hn hp (f j) bs hw
  have fold (is : List ι) (f : ι → α) : Signed (fun a b : ι → α => ∀ j, R (a j) (b j)) f (is.foldl update f) 0 := by
    induction is generalizing f with
    | nil => exact Signed.refl _
    | cons i is ih => simpa using (one f i).trans (ih (update f i))
  have done (is : List ι) (f : ι → α) (i : ι) (hi : i ∈ is ∨ f i = y i) : is.foldl update f i = y i := by
    induction is generalizing f with
    | nil => simpa using hi
    | cons j is ih =>
      apply ih
      by_cases he : i = j
      · exact Or.inr (by simp [update,he])
      · simpa [update,he] using hi
  let is := (Finset.univ : Finset ι).toList
  have h : is.foldl update x = y := funext (fun i => done is x i (Or.inl (by simp [is])))
  exact ⟨0,h ▸ fold is x⟩

/-- Every integer is the weight of some walk from a specified point. -/
theorem reachable_integer (hn : ∀ x, ∃ y, R x y) (hp : ∀ x, ∃ y, R y x)
    (x : α) (k : Int) : ∃ y, Signed R x y k := by
  have forward (n : Nat) : ∃ y, Signed R x y (n : Int) := by
    induction n with
    | zero => exact ⟨x, Signed.refl x⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨z, hz⟩ := hn y
      exact ⟨z, by simpa [Int.natCast_succ] using hy.trans (Signed.edge hz)⟩
  have backward (n : Nat) : ∃ y, Signed R x y (-(n : Int)) := by
    induction n with
    | zero => exact ⟨x, Signed.refl x⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨z, hz⟩ := hp y
      refine ⟨z, ?_⟩
      have h := hy.trans (Signed.edge hz).symm
      simpa [Int.natCast_succ, Int.neg_add, Int.add_comm] using h
  cases k with
  | ofNat n => exact forward n
  | negSucc n =>
    have he : Int.negSucc n = -((n+1 : Nat) : Int) := rfl
    rw [he]
    exact backward (n+1)

/-- A nonzero closed signed weight makes the zero-weight equivalence finite
    index in a connected graph with predecessors and successors. -/
theorem finite_zero_quotient (hc : Connected R) (hn : ∀ x, ∃ y, R x y)
    (hp : ∀ x, ∃ y, R y x) (x : α) (d : Int) (hd : 0 < d)
    (hloop : Signed R x x d) : Finite (Quotient (zeroSetoid R)) := by
  classical
  let rep (i : Fin d.toNat) : α := Classical.choose (reachable_integer hn hp x (i.val : Int))
  have hr (i : Fin d.toNat) : Signed R x (rep i) (i.val : Int) := Classical.choose_spec (reachable_integer hn hp x (i.val : Int))
  apply Finite.of_surjective (fun i : Fin d.toNat => (Quotient.mk (zeroSetoid R) (rep i)))
  intro q
  induction q using Quotient.inductionOn with
  | _ y =>
    obtain ⟨k, hk⟩ := hc x y
    have hnonneg : 0 ≤ k % d := Int.emod_nonneg _ (by omega)
    have hdcast : (d.toNat : Int) = d := Int.toNat_of_nonneg (by omega)
    let i : Fin d.toNat := ⟨(k % d).toNat, (Int.toNat_lt hnonneg).mpr (by rw [hdcast]; exact Int.emod_lt_of_pos _ hd)⟩
    refine ⟨i, Quotient.sound ?_⟩
    change Signed R (rep i) y 0
    have hi : (i.val : Int) = k % d := Int.toNat_of_nonneg hnonneg
    have h := (hr i).symm.trans ((hloop.integer_multiple (-(k / d))).trans hk)
    rw [hi, Int.neg_mul] at h
    have he := Int.ediv_mul_add_emod k d
    have hz : -(k % d) + (-(k / d * d) + k) = 0 := by omega
    rw [hz] at h
    exact h

/-- Same-colour pairs are carried to each other by graph automorphisms.
    The finite-colour assumption and exclusion of proper finite-index
    colour-invariant equivalences imply balanced signed connectivity. -/
theorem balanced_of_finite_colours {C : Type w} [Finite C] (colour : α → α → C)
    (hpair : ∀ a b c d, colour a b = colour c d →
      ∃ e : α ≃ α, e a = c ∧ e b = d ∧ ∀ x y, R x y ↔ R (e x) (e y))
    (hno : ∀ E : Setoid α, (∀ a b c d, colour a b = colour c d → (E.r a b ↔ E.r c d)) →
      Finite (Quotient E) → ∀ a b, E.r a b)
    (hc : Connected R) (hn : ∀ x, ∃ y, R x y) (hp : ∀ x, ∃ y, R y x) : Balanced R := by
  classical
  intro x y
  let z (n : Nat) : α := Classical.choose (reachable_integer hn hp x (n : Int))
  have hz (n : Nat) := Classical.choose_spec (reachable_integer hn hp x (n : Int))
  have hnot : ¬ Function.Injective (fun n : Nat => colour x (z n)) := fun hi =>
    Infinite.not_finite (Finite.of_injective _ hi)
  obtain ⟨n,m,he,hnm⟩ := Function.not_injective_iff.mp hnot
  obtain ⟨e,ex,ez,er⟩ := hpair x (z n) x (z m) he
  have h := (hz n).map e (fun a b hab => (er a b).mp hab)
  rw [ex,ez] at h
  have loop := h.trans (hz m).symm
  have hloop : ∃ d : Int, 0 < d ∧ Signed R x x d := by
    by_cases hlt : m < n
    · exact ⟨_, by omega, loop⟩
    · exact ⟨_, by omega, loop.symm⟩
  obtain ⟨d,hd,hl⟩ := hloop
  have inv (a b c d : α) (hcol : colour a b = colour c d) :
      (zeroSetoid R).r a b ↔ (zeroSetoid R).r c d := by
    constructor
    · intro h
      obtain ⟨e,ea,eb,er⟩ := hpair a b c d hcol
      change Signed R a b 0 at h
      change Signed R c d 0
      have hh := h.map e (fun a b hab => (er a b).mp hab)
      rwa [ea,eb] at hh
    · intro h
      obtain ⟨e,ec,ed,er⟩ := hpair c d a b hcol.symm
      change Signed R c d 0 at h
      change Signed R a b 0
      have hh := h.map e (fun a b hab => (er a b).mp hab)
      rwa [ec,ed] at hh
  exact hno (zeroSetoid R) inv (finite_zero_quotient hc hn hp x d hd hl) x y

end NspFormalization.SignedWalks
