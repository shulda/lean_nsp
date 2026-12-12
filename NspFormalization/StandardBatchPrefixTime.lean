import NspFormalization.StandardParentBatchPrefix
import NspFormalization.BitEncodingLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

namespace NspFormalization.StandardBatchPrefixTime

open StandardParentBatch (bisect budget)
open StandardParentStateSize (prod_length list_card_le_length)
open Cslib Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

private def step (test : Nat → Bool) (x : Nat × Nat) : Nat × Nat :=
  if x.2 ≤ x.1 + 1 then x else
    let m := x.1 + (x.2 - x.1) / 2
    if test m then (m,x.2) else (x.1,m)

private theorem iterate_done (test : Nat → Bool) (x : Nat × Nat) (h : x.2 ≤ x.1 + 1)
    (fuel : Nat) : (step test)^[fuel] x = x := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => rw [Function.iterate_succ_apply', ih]; simp [step,h]

private theorem iterate_bisect (test : Nat → Bool) (lo hi fuel : Nat) :
    ((step test)^[fuel] (lo,hi)).2 = (bisect test fuel lo hi).1 := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ fuel ih =>
    by_cases h : hi ≤ lo+1
    · rw [iterate_done test _ h]
      simp [bisect,h]
    · rw [Function.iterate_succ_apply]
      by_cases hm : test (lo+(hi-lo)/2) = true <;> simp [step,bisect,h,hm,ih]

private theorem step_bound (test : Nat → Bool) (x : Nat × Nat) (w : Nat)
    (hl : x.1 ≤ w) (hh : x.2 ≤ w) : (step test x).1 ≤ w ∧ (step test x).2 ≤ w := by
  have hm : x.1+(x.2-x.1)/2 ≤ w := by omega
  unfold step
  split
  · exact ⟨hl,hh⟩
  · dsimp only
    split <;> simp [hm,hl,hh]

variable {J T : Type} {ej : J ↪ List Bool} {et : T ↪ List Bool}

local notation "e" => encProd ej (encList et)
local notation "eu" => encProd encUnary encUnary
local notation "es" => encProd e eu

variable (oracle : J → List T → Bool)
variable (hOracle : ComputableInPolyTime (fun x : J × List T => oracle x.1 x.2) (encProd ej (encList et)) encBool)

private def test (oracle : J → List T → Bool) (p : J × List T) (k : Nat) :=
  oracle p.1 (p.2.take k)

include hOracle in
private theorem probe_time : ComputableInPolyTime
    (fun x : J × List T × Nat => oracle x.1 (x.2.1.take x.2.2))
    (encProd ej (encProd (encList et) encUnary)) encBool := by
  let rest := encProd (encList et) encUnary
  have htake : ComputableInPolyTime (fun x : List T × Nat => x.1.take x.2) rest (encList et) :=
    ComputableInPolyTime.takeUnary et
  have hquery : ComputableInPolyTime (fun x : J × List T × Nat => (x.1,x.2.1.take x.2.2))
      (encProd ej rest) e := (fst ej rest).prod (htake.comp (snd ej rest))
  exact hOracle.comp hquery

set_option maxHeartbeats 1500000 in
include hOracle in
private theorem bisect_step_time : ComputableInPolyTime
    (fun s : (J × List T) × (Nat × Nat) => step (test oracle s.1) s.2) es eu := by
  have ep := fst e eu
  have elo := (snd e eu).fst'
  have ehi := (snd e eu).snd'
  have he : ComputableInPolyTime (fun s : (J × List T) × (Nat × Nat) => s.1.2) es (encList et) := ep.snd'
  have hj : ComputableInPolyTime (fun s : (J × List T) × (Nat × Nat) => s.1.1) es ej := ep.fst'
  let Input := (J × List T) × (Nat × Nat)
  let mid (s : Input) := s.2.1+(s.2.2-s.2.1)/2
  have hm : ComputableInPolyTime mid es encUnary :=
    unary_add' elo ((unary_div_const 2).comp (unary_sub' ehi elo))
  have ht : ComputableInPolyTime (fun s : Input => test oracle s.1 (mid s)) es encBool :=
    (probe_time oracle hOracle).comp (hj.prod (he.prod hm))
  have hstop : ComputableInPolyTime (fun s : Input => decide (s.2.1+1 < s.2.2)) es encBool :=
    unary_lt' (unary_succ.comp elo) ehi
  have agree (x : Input) : step (test oracle x.1) x.2 =
      (if decide (x.2.1+1 < x.2.2) then
        if test oracle x.1 (mid x) then (mid x,x.2.2) else (x.2.1,mid x)
      else x.2) := by
    by_cases h : x.2.2 ≤ x.2.1+1
    · have h' := Nat.not_lt_of_ge h
      simp [step,h,h']
    · have h' := Nat.lt_of_not_ge h
      simp [step,mid,h,h']
  exact (ite hstop (ite ht (hm.prod ehi) (elo.prod hm)) (snd e eu)).of_enc_eq
    (fun x => congrArg eu (agree x))

set_option maxHeartbeats 1500000 in
include hOracle in
/-- The selected upper endpoint of bisection, retaining the packet and test list
    for every oracle call. -/
theorem bisect_prefix_time : ComputableInPolyTime
    (fun x : Nat × J × List T =>
      (bisect (fun k => oracle x.2.1 (x.2.2.take k)) x.1 0 x.2.2.length).1)
    (encProd encUnary e) encUnary := by
  let E := encProd encUnary e
  have hstart : ComputableInPolyTime
      (fun x : Nat × J × List T => (0,x.2.2.length)) E eu :=
    (const 0).prod (length_list' (snd encUnary e).snd')
  have hpoly : PolyBounded (fun x : Nat × J × List T => (E x).length)
      (fun x => 3*(E x).length+1) :=
    ⟨fun n => 3*n+1, (Cslib.PolynomiallyBounded.const 3).mul
      Cslib.PolynomiallyBounded.id |>.add (Cslib.PolynomiallyBounded.const 1), fun _ => le_rfl⟩
  let inv (x : Nat × J × List T) (_ : Nat) (s : Nat × Nat) : Prop :=
    s.1 ≤ x.2.2.length ∧ s.2 ≤ x.2.2.length
  have hi : ComputableInPolyTime
      (fun x : Nat × J × List T => ((step (test oracle x.2))^[x.1]) (0,x.2.2.length)) E eu :=
    (iterateWith_spec (step := fun p => step (test oracle p)) (snd encUnary e) (fst encUnary e) hstart (bisect_step_time oracle hOracle) inv
    (fun x => ⟨Nat.zero_le _,Nat.le_refl _⟩)
    (fun x _ s _ h => step_bound (test oracle x.2) s _ h.1 h.2)
    hpoly (fun x _ s _ h => by
      have hl := list_card_le_length et x.2.2
      have he : x.2.2.length ≤ (E x).length := by
        simp only [E,prod_length]
        omega
      have eunary (n : Nat) : (encUnary n).length = n := List.length_replicate
      rw [prod_length encUnary encUnary s]
      simp only [eunary]
      omega)).1
  apply hi.snd'.of_enc_eq
  intro x
  exact congrArg encUnary (iterate_bisect (test oracle x.2) 0 x.2.2.length x.1).symm

/-- The controller's probe budget is the library ceiling of the binary logarithm. -/
theorem budget_eq_clog (n : Nat) : budget n = Nat.clog 2 n := by
  exact Nat.le_antisymm (StandardParentBatch.budget_le n _ (Nat.le_pow_clog (by decide) _))
    ((Nat.clog_le_iff_le_pow (by decide)).mpr (StandardParentBatch.width_le_budget_power n))

theorem budget_time : ComputableInPolyTime budget encUnary encUnary :=
  (unary_clog_const 2).of_enc_eq (fun x => congrArg encUnary (budget_eq_clog x))

end NspFormalization.StandardBatchPrefixTime
