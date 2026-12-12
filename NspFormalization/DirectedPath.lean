/-! Directed paths and reachability for arbitrary binary relations. -/

namespace NspFormalization.SignedWalks

universe u

abbrev Digraph (α : Type u) := α → α → Prop

end NspFormalization.SignedWalks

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

end Directed

def StronglyConnected (R : Digraph α) : Prop := ∀ x y, ∃ n, Directed R x n y

end NspFormalization.DirectedWalks

namespace NspFormalization.TransportReturns

open DirectedWalks

universe u
variable {D : Type u}

def Reach (R : D → D → Prop) (x y : D) : Prop := ∃ n, Directed R x n y

variable {R : D → D → Prop}

theorem reach_refl (x : D) : Reach R x x := ⟨0,.nil _⟩

theorem reach_trans {x y z : D} (h : Reach R x y) (g : Reach R y z) : Reach R x z := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := g
  exact ⟨n+m,hn.append hm⟩

end NspFormalization.TransportReturns
