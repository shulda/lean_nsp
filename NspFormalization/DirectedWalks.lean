import NspFormalization.SignedWalks

namespace NspFormalization.DirectedWalks
open SignedWalks

universe u v w
variable {α : Type u} {β : Type v}

inductive Directed (R : Digraph α) : α → Nat → α → Prop
  | nil (x : α) : Directed R x 0 x
  | cons {x y z : α} {n : Nat} : R x y → Directed R y n z → Directed R x (n+1) z

variable {R : Digraph α}

namespace Directed

theorem nil_eq {x y : α} (h : Directed R x 0 y) : x = y := by cases h; rfl

theorem edge {x y : α} (h : R x y) : Directed R x 1 y := .cons h (.nil _)

theorem append {x y z : α} {n m : Nat} (h : Directed R x n y) (g : Directed R y m z) :
    Directed R x (n+m) z := by
  induction h with
  | nil => simpa using g
  | cons h _ ih => simpa [Nat.add_right_comm] using Directed.cons h (ih g)

theorem multiple {x : α} {n : Nat} (h : Directed R x n x) (m : Nat) : Directed R x (m*n) x := by
  induction m with
  | zero => simpa using Directed.nil (R := R) x
  | succ m ih => simpa [Nat.succ_mul] using ih.append h

theorem map {R' : Digraph β} (f : α → β) (hf : ∀ a b, R a b → R' (f a) (f b))
    {x y : α} {n : Nat} (h : Directed R x n y) : Directed R' (f x) n (f y) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (hf _ _ h) ih

theorem to_signed {x y : α} {n : Nat} (h : Directed R x n y) : Signed R x y (n : Int) := by
  induction h with
  | nil => exact Signed.refl _
  | @cons x y z n h _ ih =>
    simpa [Int.natCast_succ,Int.add_comm] using (Signed.edge h).trans ih

end Directed

def StronglyConnected (R : Digraph α) : Prop := ∀ x y, ∃ n, Directed R x n y

def EventuallyConnected (R : Digraph α) : Prop := ∀ x y, ∃ N, ∀ n, N ≤ n → Directed R x n y

/-- The signed weight of a walk, corrected by endpoint potentials, is the
    difference of lengths of two directed returns at the reference point. -/
theorem signed_difference {root x y : α} (p q : α → Nat)
    (hp : ∀ x, Directed R root (p x) x) (hq : ∀ x, Directed R x (q x) root)
    {bs : List Bool} (h : Walk R x bs y) :
    ∃ a b : Nat, Directed R root a root ∧ Directed R root b root ∧
      (a : Int) - (b : Int) = weight bs + (p x : Int) - (p y : Int) := by
  induction h with
  | nil => exact ⟨0,0,.nil _,.nil _,by simp [weight]⟩
  | @cons x z y d bs he _ ih =>
    obtain ⟨a,b,ha,hb,hab⟩ := ih
    cases d
    · have h₀ := (hp z).append ((Directed.edge (R := R) (show R z x from he)).append (hq x))
      have h₁ := (hp x).append (hq x)
      refine ⟨a+(p x+q x), b+(p z+(1+q x)),ha.append h₁,hb.append h₀,?_⟩
      simp only [weight,sign,Bool.false_eq_true,ite_false,Int.natCast_add]
      omega
    · have h₀ := (hp x).append ((Directed.edge (R := R) (show R x z from he)).append (hq z))
      have h₁ := (hp z).append (hq z)
      refine ⟨a+(p x+(1+q z)), b+(p z+q z),ha.append h₀,hb.append h₁,?_⟩
      simp only [weight,sign,ite_true,Int.natCast_add]
      omega

/-- A strongly connected graph with balanced signed walks and a successor
    at the reference point has two positive consecutive return lengths. -/
theorem consecutive_returns (hc : StronglyConnected R) (hb : Balanced R) (x : α)
    (hn : ∃ y, R x y) : ∃ a : Nat, 0 < a ∧ Directed R x a x ∧ Directed R x (a+1) x := by
  classical
  obtain ⟨y,hy⟩ := hn
  let p (z : α) := Classical.choose (hc x z)
  let q (z : α) := Classical.choose (hc z x)
  have hp (z : α) : Directed R x (p z) z := Classical.choose_spec (hc x z)
  have hq (z : α) : Directed R z (q z) x := Classical.choose_spec (hc z x)
  obtain ⟨bs,hw,hlen⟩ := (Signed.edge hy).trans (hb y x)
  obtain ⟨a,b,ha,hb',he⟩ := signed_difference p q hp hq hw
  have hab : a = b+1 := by omega
  refine ⟨b+a, by omega, hb'.append ha, ?_⟩
  have eq : a+a = b+a+1 := by omega
  rw [← eq]
  exact ha.append ha

/-- Consecutive positive return lengths suffice for a simple quadratic
    padding bound. This avoids any external numerical-semigroup theorem. -/
theorem pad_consecutive {x : α} {a : Nat} (hpos : 0 < a) (ha : Directed R x a x)
    (hb : Directed R x (a+1) x) (n : Nat) (hn : a*a ≤ n) : Directed R x n x := by
  let q := n / a
  let r := n % a
  have hq : a ≤ q := (Nat.le_div_iff_mul_le hpos).mpr hn
  have hr : r < a := Nat.mod_lt n hpos
  have hle : r ≤ q := by omega
  have he : (q-r)*a+r*(a+1) = n := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hle, Nat.mul_comm q a]
    exact Nat.div_add_mod n a
  rw [← he]
  exact (ha.multiple (q-r)).append (hb.multiple r)

/-- The period-one conclusion in a form directly usable for synchronized
    walks. Balanced signed connectivity is proved separately from orbitals. -/
theorem eventually_of_balanced (hc : StronglyConnected R) (hb : Balanced R)
    (hn : ∀ x, ∃ y, R x y) : EventuallyConnected R := by
  intro x y
  obtain ⟨a,hpos,ha,ha'⟩ := consecutive_returns hc hb x (hn x)
  obtain ⟨l,hl⟩ := hc x y
  refine ⟨a*a+l,fun n h => ?_⟩
  have he : n-l+l = n := Nat.sub_add_cancel (by omega)
  rw [← he]
  exact (pad_consecutive hpos ha ha' (n-l) (by omega)).append hl

/-- Walks of the same length can be combined into a direct product walk. -/
theorem product_walk {Q : Digraph β} {x x' : α} {y y' : β} {n : Nat}
    (h : Directed R x n x') (g : Directed Q y n y') :
    Directed (fun a b : α × β => R a.1 b.1 ∧ Q a.2 b.2) (x,y) n (x',y') := by
  induction h generalizing y y' with
  | nil => cases g; exact .nil _
  | cons h _ ih =>
    cases g with
    | cons h' g' => exact .cons ⟨h,h'⟩ (ih g')

theorem product_eventually {Q : Digraph β} (hR : EventuallyConnected R) (hQ : EventuallyConnected Q) :
    EventuallyConnected (fun a b : α × β => R a.1 b.1 ∧ Q a.2 b.2) := by
  intro ⟨x,y⟩ ⟨x',y'⟩
  obtain ⟨a,ha⟩ := hR x x'
  obtain ⟨b,hb⟩ := hQ y y'
  exact ⟨max a b,fun n hn => product_walk (ha n (le_trans (Nat.le_max_left _ _) hn)) (hb n (le_trans (Nat.le_max_right _ _) hn))⟩

theorem eventually_strongly (h : EventuallyConnected R) : StronglyConnected R := by
  intro x y
  obtain ⟨N,hN⟩ := h x y
  exact ⟨N,hN N (le_refl _)⟩

/-- If an edge belongs to a positive directed return, then it can be
    traversed backwards by a walk of length one less than any positive
    multiple of that return length. -/
theorem repeat_return {x y : α} {n : Nat} (h : R x y) (g : Directed R y n x) (k : Nat) :
    Directed R y (n+k*(n+1)) x := by
  have cycle := (Directed.edge h).append g
  have he : 1+n = n+1 := Nat.add_comm _ _
  rw [he] at cycle
  exact g.append (cycle.multiple k)

/-- Returning edges in two arbitrary digraphs return in their product,
    without any period-one assumption. -/
theorem product_return {Q : Digraph β} {x x' : α} {y y' : β} {n m : Nat}
    (hR : R x x') (gR : Directed R x' n x) (hQ : Q y y') (gQ : Directed Q y' m y) :
    ∃ k, Directed (fun a b : α × β => R a.1 b.1 ∧ Q a.2 b.2) (x',y') k (x,y) := by
  have a := repeat_return hR gR m
  have b := repeat_return hQ gQ n
  have he : m+n*(m+1) = n+m*(n+1) := by
    simp only [Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_comm n m]
    omega
  rw [he] at b
  exact ⟨_,product_walk a b⟩

end NspFormalization.DirectedWalks
