import NspFormalization.StandardParentBatchController

namespace NspFormalization.StandardParentBatchTrace

open StandardParentBatch StandardParentPartitionState StandardParentQueries StandardIndexEncoding
open Cslib.Logic.PL hiding occurrences

universe v p

/-- Bisection with the lengths of its tested prefixes in evaluation order. -/
def bisectTrace (test : Nat → Bool) : Nat → Nat → Nat → Nat × List Nat
  | 0, _, hi => (hi, [])
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then (hi, []) else
      let mid := lo + (hi - lo) / 2
      let tail := if test mid then bisectTrace test fuel mid hi else bisectTrace test fuel lo mid
      (tail.1, mid :: tail.2)

theorem bisectTrace_eq (test : Nat → Bool) (fuel lo hi : Nat) :
    let r := bisectTrace test fuel lo hi
    (r.1, r.2.length) = bisect test fuel lo hi := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ fuel ih =>
    by_cases h : hi ≤ lo + 1
    · simp [bisectTrace, bisect, h]
    · by_cases hm : test (lo + (hi - lo) / 2) = true
      · simp [bisectTrace, bisect, h, hm, ← ih (lo + (hi - lo) / 2) hi]
      · simp [bisectTrace, bisect, h, hm, ← ih lo (lo + (hi - lo) / 2)]

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {P : Type p} (R : ParentSearch.Scope A P)

abbrev Request (A : Palette.{0,v,0} S X) := Packet A × Tests S

/-- The parent controller with each oracle request recorded once, including
the two endpoints of a failing round and each midpoint that it probes. -/
def runTrace (oracle : Packet A → Tests S → Bool) (probeFuel : Nat) :
    Nat → Packet A → Bool × List (Request A)
  | 0, _ => (false, [])
  | fuel + 1, I =>
    if oracle I [] then
      let E := tests R I
      if oracle I E then (true, [(I, []), (I, E)]) else
        let r := bisectTrace (fun k => oracle I (E.take k)) probeFuel 0 E.length
        let round := (I, []) :: (I, E) :: r.2.map (fun k => (I, E.take k))
        match E[r.1 - 1]? with
        | none => (false, round)
        | some q =>
          let tail := runTrace oracle probeFuel fuel (StandardParentBatchController.merge I q)
          (tail.1, round ++ tail.2)
    else (false, [(I, [])])

theorem runTrace_eq (oracle : Packet A → Tests S → Bool) (probeFuel fuel : Nat) (I : Packet A) :
    let r := runTrace R oracle probeFuel fuel I
    (r.1, r.2.length) = StandardParentBatchController.run R oracle probeFuel fuel I := by
  induction fuel generalizing I with
  | zero => rfl
  | succ fuel ih =>
    by_cases h₀ : oracle I [] = true
    · by_cases hE : oracle I (tests R I) = true
      · simp [runTrace, StandardParentBatchController.run, h₀, hE]
      · simp only [runTrace, StandardParentBatchController.run, ite_eq_left h₀, ite_eq_right hE]
        rw [← bisectTrace_eq (fun k => oracle I ((tests R I).take k)) probeFuel 0 (tests R I).length]
        dsimp only
        split
        · rename_i hq
          rw [hq]
          apply Prod.ext
          · rfl
          · simp only [List.length_cons, List.length_map]
            omega
        · rename_i q hq
          rw [hq]
          dsimp only
          rw [← ih (StandardParentBatchController.merge I q)]
          apply Prod.ext
          · rfl
          · simp only [List.length_cons, List.length_append, List.length_map]
            omega
    · simp [runTrace, StandardParentBatchController.run, h₀]

/-- Every traced request stays in the merge-closed class of parent states,
and every one of its tests is available at that state. -/
theorem runTrace_requests (oracle : Packet A → Tests S → Bool) (probeFuel fuel : Nat)
    {allowed : Packet A → Prop} (hmerge : ∀ I q, allowed I → allowed (StandardParentBatchController.merge I q))
    (I : Packet A) (hI : allowed I) (req : Request A)
    (hreq : req ∈ (runTrace R oracle probeFuel fuel I).2) :
    allowed req.1 ∧ req.2 ⊆ tests R req.1 := by
  induction fuel generalizing I with
  | zero => simp [runTrace] at hreq
  | succ fuel ih =>
    have current {T : Tests S} (hT : T ⊆ tests R I) :
        allowed (I, T).1 ∧ (I, T).2 ⊆ tests R (I, T).1 := ⟨hI, hT⟩
    have round (m : List Nat)
        (h : req ∈ (I, []) :: (I, tests R I) :: m.map (fun k => (I, (tests R I).take k))) :
        allowed req.1 ∧ req.2 ⊆ tests R req.1 := by
      rcases List.mem_cons.mp h with rfl | h
      · exact current (by simp)
      rcases List.mem_cons.mp h with rfl | h
      · exact current (fun _ hx => hx)
      obtain ⟨k, _, eq⟩ := List.mem_map.mp h
      rw [← eq]
      exact current (List.take_subset _ _)
    by_cases h₀ : oracle I [] = true
    · by_cases hE : oracle I (tests R I) = true
      · simp only [runTrace, ite_eq_left h₀, ite_eq_left hE] at hreq
        exact round [] hreq
      · simp only [runTrace, ite_eq_left h₀, ite_eq_right hE] at hreq
        split at hreq
        · exact round _ hreq
        · rename_i q _
          rcases List.mem_append.mp hreq with h | h
          · exact round _ h
          · exact ih _ (hmerge I q hI) h
    · simp only [runTrace, ite_eq_right h₀, List.mem_singleton] at hreq
      subst req
      exact current (by simp)

theorem runTrace_original (oracle : Packet A → Tests S → Bool) (probeFuel fuel : Nat)
    (I : Packet A) (req : Request A) (hreq : req ∈ (runTrace R oracle probeFuel fuel I).2) :
    original req.1 = original I :=
  (runTrace_requests R oracle probeFuel fuel (allowed := fun K => original K = original I)
    (fun K q h => (StandardParentBatchController.original_merge K q).trans h)
    I rfl req hreq).1

variable [DecidableEq S]

def solveTrace (d : Nat) (oracle : Packet A → Tests S → Bool) (J : Packet A) :
    Bool × List (Request A) :=
  if valid d (J.1 ++ J.2) then
    let m := count R (initial J)
    runTrace R oracle (budget (m^2)) (m+1) (initial J)
  else (false, [])

theorem solveTrace_eq (d : Nat) (oracle : Packet A → Tests S → Bool) (J : Packet A) :
    let r := solveTrace R d oracle J
    (r.1, r.2.length) = StandardParentBatchController.solve R d oracle J := by
  by_cases hv : valid d (J.1 ++ J.2) = true
  · simpa only [solveTrace, StandardParentBatchController.solve, ite_eq_left hv] using
      runTrace_eq R oracle (budget ((count R (initial J))^2)) (count R (initial J)+1) (initial J)
  · simp [solveTrace, StandardParentBatchController.solve, hv]

theorem solveTrace_requests (d : Nat) (oracle : Packet A → Tests S → Bool)
    {allowed : Packet A → Prop} (hmerge : ∀ I q, allowed I → allowed (StandardParentBatchController.merge I q))
    (J : Packet A) (hJ : allowed (initial J)) (req : Request A)
    (hreq : req ∈ (solveTrace R d oracle J).2) :
    allowed req.1 ∧ req.2 ⊆ tests R req.1 := by
  by_cases hv : valid d (J.1 ++ J.2) = true
  · simp only [solveTrace, ite_eq_left hv] at hreq
    exact runTrace_requests R oracle _ _ hmerge _ hJ req hreq
  · simp [solveTrace, hv] at hreq

theorem solveTrace_original (d : Nat) (oracle : Packet A → Tests S → Bool)
    (J : Packet A) (req : Request A) (hreq : req ∈ (solveTrace R d oracle J).2) :
    original req.1 = J.1 ++ J.2 :=
  (solveTrace_requests R d oracle (allowed := fun K => original K = J.1 ++ J.2)
    (fun K q h => (StandardParentBatchController.original_merge K q).trans h)
    J (original_initial J) req hreq).1

theorem solveTrace_valid (d : Nat) (oracle : Packet A → Tests S → Bool)
    (J : Packet A) (req : Request A) (hreq : req ∈ (solveTrace R d oracle J).2) :
    valid (d+1) (req.1.1 ++ req.1.2) = true ∧ ValidTests R req.1 req.2 := by
  by_cases hv : valid d (J.1 ++ J.2) = true
  · have h := solveTrace_requests R d oracle
      (allowed := fun K => valid (d+1) (K.1 ++ K.2) = true)
      (fun K q h => StandardParentBatchController.merge_valid K q h)
      J (initial_valid d J hv) req hreq
    exact ⟨h.1, fun q hq => tests_valid R req.1 q (h.2 hq)⟩
  · simp [solveTrace, hv] at hreq

theorem solveTrace_calls (d : Nat) (oracle : Packet A → Tests S → Bool) (J : Packet A) :
    (solveTrace R d oracle J).2.length ≤
      (count R (initial J)+1)*(budget ((count R (initial J))^2)+2) := by
  have hl := congrArg Prod.snd (solveTrace_eq R d oracle J)
  exact hl.trans_le (StandardParentBatchController.solve_calls R oracle J)

omit [DecidableEq S] in
def traceWeight (cost : Packet A → Tests S → Nat) (requests : List (Request A)) : Nat :=
  (requests.map (fun req => cost req.1 req.2)).sum

omit [DecidableEq S] in
theorem traceWeight_le (cost : Packet A → Tests S → Nat) (requests : List (Request A))
    (bound : Nat) (h : ∀ req ∈ requests, cost req.1 req.2 ≤ bound) :
    traceWeight cost requests ≤ requests.length * bound := by
  induction requests with
  | nil => simp [traceWeight]
  | cons req tail ih =>
    have hr := h req List.mem_cons_self
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change cost req.1 req.2 + traceWeight cost tail ≤ (tail.length + 1) * bound
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (tail.length * bound) bound]
    exact Nat.add_le_add hr ht

theorem solveTrace_weight_le (d : Nat) (oracle : Packet A → Tests S → Bool) (J : Packet A)
    (cost : Packet A → Tests S → Nat) (bound : Nat)
    (h : ∀ req ∈ (solveTrace R d oracle J).2, cost req.1 req.2 ≤ bound) :
    traceWeight cost (solveTrace R d oracle J).2 ≤
      ((count R (initial J)+1)*(budget ((count R (initial J))^2)+2)) * bound := by
  have hw := traceWeight_le cost (solveTrace R d oracle J).2 bound h
  exact hw.trans (Nat.mul_le_mul_right bound (solveTrace_calls R d oracle J))

end NspFormalization.StandardParentBatchTrace
