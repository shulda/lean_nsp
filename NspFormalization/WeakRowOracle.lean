import NspFormalization.WeakRow

namespace NspFormalization.RowSearch

universe b w

structure RowResult (B : Type b) where
  ties : Option (List B)
  calls : Nat
  stages : Nat

namespace Row
variable {B : Type b} {W : Type w} (R : Row B W) [DecidableEq B]

abbrev Oracle (B : Type b) := List B → List B → Bool

def OracleCorrect (oracle : Oracle B) : Prop := ∀ C S, oracle C S = true ↔ R.Sat C S

theorem pending_bound (C : List B) : (R.pending C).length ≤ R.targets.length := List.length_filter_le _ _

theorem pending_append (C S : List B) : R.pending (C ++ S) =
    (R.pending C).filter (fun x => decide (x ∉ S)) := by
  unfold pending
  rw [List.filter_filter]
  congr 1
  funext x
  by_cases hc : x ∈ C <;> by_cases hs : x ∈ S <;> simp [List.mem_append,hc,hs]

theorem pending_decreases (C S : List B) (hS : S ⊆ R.pending C) (hne : S ≠ []) :
    (R.pending (C++S)).length < (R.pending C).length := by
  rw [R.pending_append]
  have h := List.length_filter_le (fun x => decide (x ∉ S)) (R.pending C)
  apply lt_of_le_of_ne h
  intro he
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil S hne
  have ht := List.length_filter_eq_length_iff.mp he x (hS hx)
  exact (of_decide_eq_true ht) hx

/-- The scan is restarted after adding all members of a minimally failed
    strict set to the temporary centre. It never uses the full weak query
    as a recursive decision call. -/
def run (oracle : Oracle B) : Nat → List B → RowResult B
  | 0, _ => ⟨none,0,0⟩
  | fuel+1, C =>
    let todo := R.pending C
    if oracle C todo then ⟨some C,1,1⟩ else
      let bad := minimalFailed (oracle C) todo
      let cost := 1+todo.length
      if bad.isEmpty then ⟨none,cost,1⟩ else
        let res := run oracle fuel (C++bad)
        ⟨res.ties,cost+res.calls,1+res.stages⟩

def Outcome (res : RowResult B) : Prop := match res.ties with
  | none => ¬ ∃ a : W, R.Weak a
  | some C => R.Certified C

theorem run_correct (oracle : Oracle B) (hc : R.OracleCorrect oracle)
    (place : R.Placement) (combine : R.Combination)
    (fuel : Nat) (C : List B) (hC : C ⊆ R.targets) (hf : R.Forced C)
    (hmeasure : (R.pending C).length < fuel) : R.Outcome (R.run oracle fuel C) := by
  induction fuel generalizing C with
  | zero => omega
  | succ fuel ih =>
    let todo := R.pending C
    by_cases h : oracle C todo = true
    · have hcert := R.certified_of_pending C hf ((hc C todo).mp h)
      simpa [run,todo,h,Outcome] using hcert
    · have hfalse : oracle C todo = false := Bool.eq_false_iff.mpr h
      have mono : ∀ {xs ys : List B}, xs ⊆ ys → oracle C ys = true → oracle C xs = true :=
        fun hsub hpass => (hc C _).mpr (R.sat_mono hsub ((hc C _).mp hpass))
      let bad := minimalFailed (oracle C) todo
      obtain ⟨hsub,hbad,hmin⟩ := minimalFailed_spec (oracle C) mono todo hfalse
      have fail : ¬ R.Sat C bad := by
        intro hs
        have ht := (hc C bad).mpr hs
        simp [bad,hbad] at ht
      by_cases he : bad = []
      · have hn : ¬ ∃ a : W, R.Weak a := by
          rintro ⟨a,ha⟩
          exact fail (he ▸ R.weak_test_empty C hC hf ha)
        have hemp : bad.isEmpty = true := List.isEmpty_iff.mpr he
        simpa [run,todo,hfalse,bad,hemp,Outcome] using hn
      · have hlegal : R.Legal C bad := ⟨hC,
          fun x hx => ((R.mem_pending C x).mp (hsub hx)).1,
          fun x hx => ((R.mem_pending C x).mp (hsub hx)).2⟩
        have forced := R.minimal_forces_ties place combine C bad hlegal hf fail
          (fun y hy => (hc C _).mp (hmin y hy))
        have hd := R.pending_decreases C bad hsub he
        have hn : (R.pending (C++bad)).length < fuel := by omega
        have hnew : C++bad ⊆ R.targets := by
          intro x hx
          exact (List.mem_append.mp hx).elim (fun h => hC h) (fun h => hlegal.2.1 h)
        have hfnew : R.Forced (C++bad) := by
          intro a ha x hx
          exact (List.mem_append.mp hx).elim (fun h => hf a ha x h) (fun h => forced a ha x h)
        have hir := ih (C++bad) hnew hfnew hn
        have hemp : bad.isEmpty = false := Bool.eq_false_iff.mpr (fun h => he (List.isEmpty_iff.mp h))
        simpa [run,todo,hfalse,bad,hemp,Outcome] using hir

theorem run_bounds (oracle : Oracle B) (fuel : Nat) (C : List B) :
    (R.run oracle fuel C).calls ≤ fuel * (1+R.targets.length) ∧
      (R.run oracle fuel C).stages ≤ fuel := by
  induction fuel generalizing C with
  | zero => simp [run]
  | succ fuel ih =>
    have hb := R.pending_bound C
    by_cases h : oracle C (R.pending C) = true
    · simp [run,h,Nat.succ_mul]; omega
    · by_cases he : (minimalFailed (oracle C) (R.pending C)).isEmpty = true
      · simp [run,h,he,Nat.succ_mul]; omega
      · have ⟨hc,hs⟩ := ih (C++minimalFailed (oracle C) (R.pending C))
        simp [run,h,he,Nat.succ_mul]
        omega

def solve (oracle : Oracle B) : RowResult B := R.run oracle (R.targets.length+1) []

theorem solve_correct (oracle : Oracle B) (hc : R.OracleCorrect oracle) (place : R.Placement) (combine : R.Combination) :
    R.Outcome (R.solve oracle) :=
  R.run_correct oracle hc place combine _ [] (by simp) (by intro a ha x hx; simp at hx)
    (Nat.lt_succ_of_le (R.pending_bound []))

theorem solve_bound (oracle : Oracle B) : (R.solve oracle).calls ≤ (R.targets.length+1)^2 ∧
    (R.solve oracle).stages ≤ R.targets.length+1 := by
  have h := R.run_bounds oracle (R.targets.length+1) []
  simpa [solve,pow_two,Nat.add_comm 1] using h

end Row
end NspFormalization.RowSearch
