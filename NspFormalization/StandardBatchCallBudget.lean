import NspFormalization.StandardParentBatchPrefix

namespace NspFormalization.StandardBatchCallBudget

open StandardParentBatch (budget budget_le width_le_budget_power)

/-- The number of batched display requests at a parent rank. -/
def parentBudget (n : Nat) : Nat := (n+1)*(budget (n^2)+2)

/-- The number of next-level requests used by one strict child call. -/
def childBudget (n : Nat) : Nat := (n+1)*((n+1)*n+n+2)

theorem budget_mono {m n : Nat} (h : m ≤ n) : budget m ≤ budget n :=
  budget_le m (budget n) (Nat.le_trans h (width_le_budget_power n))

theorem parentBudget_mono {m n : Nat} (h : m ≤ n) : parentBudget m ≤ parentBudget n := by
  apply Nat.mul_le_mul
  · exact Nat.succ_le_succ h
  · exact Nat.add_le_add_right (budget_mono (Nat.pow_le_pow_left h 2)) 2

theorem childBudget_mono {m n : Nat} (h : m ≤ n) : childBudget m ≤ childBudget n := by
  apply Nat.mul_le_mul
  · exact Nat.succ_le_succ h
  · exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul (Nat.succ_le_succ h) h) h) 2

theorem squared_budget_le (n : Nat) : budget (n^2) ≤ 2*budget n := by
  apply budget_le
  calc
    n^2 ≤ (2 ^ budget n)^2 := Nat.pow_le_pow_left (width_le_budget_power n) 2
    _ = 2 ^ (budget n * 2) := (Nat.pow_mul _ _ _).symm
    _ = 2 ^ (2*budget n) := by rw [Nat.mul_comm (budget n)]

private theorem parent_bound (n : Nat) : parentBudget n ≤ (n+1)*(2*(budget (n+1)+1)) := by
  apply Nat.mul_le_mul_left
  have hb : budget (n^2) ≤ 2*budget (n+1) :=
    Nat.le_trans (squared_budget_le n) (Nat.mul_le_mul_left 2 (budget_mono (Nat.le_succ n)))
  rw [Nat.mul_add]
  exact Nat.add_le_add_right hb _

private theorem child_bound (n : Nat) : childBudget n ≤ (n+1)*(2*(n+1)^2) := by
  apply Nat.mul_le_mul_left
  have hsq : (n+1)^2 = (n+1)*n+n+1 := by
    rw [Nat.pow_two, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  rw [hsq, Nat.two_mul]
  omega

/-- An explicit bound with fourth-degree growth and a binary-logarithm
    factor, valid also for the empty network. -/
theorem rank_budget_bound (n : Nat) :
    parentBudget n * childBudget n ≤ 4*(n+1)^4*(budget (n+1)+1) := by
  refine Nat.le_trans (Nat.mul_le_mul (parent_bound n) (child_bound n)) ?_
  apply Nat.le_of_eq
  have hp : (n+1)*(n+1)*(n+1)^2 = (n+1)^4 := by
    rw [← Nat.pow_two, ← Nat.pow_add]
  calc
    (n+1)*(2*(budget (n+1)+1))*((n+1)*(2*(n+1)^2))
        = (2*2)*((n+1)*(n+1)*(n+1)^2)*(budget (n+1)+1) := by ac_rfl
    _ = 4*(n+1)^4*(budget (n+1)+1) := by rw [hp]

end NspFormalization.StandardBatchCallBudget
