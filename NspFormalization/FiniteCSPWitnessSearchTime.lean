import NspFormalization.FiniteCSPWitnessSearch
import NspFormalization.BitEncodingLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

namespace NspFormalization.FiniteCSPWitnessSearch

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open StandardParentStateSize (prod_length list_cons_length mem_length_le)

variable {J V A : Type} (eJ : J ↪ List Bool) (eV : V ↪ List Bool) (eA : A ↪ List Bool)

local notation "ec" => encProd eV eA
local notation "eps" => encList ec
local notation "evs" => encList eV
local notation "eo" => Turing.MultiTapeTM.encOption eps

variable (oracle : J → Pins V A → Bool)
variable (hOracle : ComputableInPolyTime (fun p : J × Pins V A => oracle p.1 p.2)
  (encProd eJ (encList (encProd eV eA))) encBool)

private def extendPins (ask : Pins V A → Bool) (alphabet : List A) (current : Option (Pins V A)) (x : V) : Option (Pins V A) :=
  current.elim none fun p => (alphabet.find? fun a => ask ((x, a) :: p)).elim none fun a => some ((x, a) :: p)

private def checkPins (ask : Pins V A → Bool) (current : Option (Pins V A)) : Option (Pins V A) :=
  current.elim none fun p => if ask p then some p else none

private theorem fold_extend_none (ask : Pins V A → Bool) (alphabet : List A) (vars : List V) :
    vars.foldl (extendPins ask alphabet) none = none := by
  induction vars with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem search_eq_fold (ask : Pins V A → Bool) (alphabet : List A) (vars : List V) (pins : Pins V A) :
    search ask (fun _ => alphabet) vars pins = checkPins ask (vars.foldl (extendPins ask alphabet) (some pins)) := by
  induction vars generalizing pins with
  | nil => rfl
  | cons x xs ih =>
      cases h : alphabet.find? (fun a => ask ((x, a) :: pins)) with
      | none =>
        simp [search, extendPins, List.foldl_cons, h, fold_extend_none, checkPins]
      | some a =>
        simpa [search, extendPins, List.foldl_cons, h] using ih ((x, a) :: pins)

include hOracle in
private theorem extendPins_time (alphabet : List A) : ComputableInPolyTime
    (fun p : (J × Option (Pins V A)) × V => extendPins (oracle p.1.1) alphabet p.1.2 p.2)
    (encProd (encProd eJ eo) eV) eo := by
  let ecurr := encProd eJ eo
  let e := encProd ecurr eV
  let ei := encProd e eps
  let hc := (fst ecurr eV).snd'
  let hx := (fst e eps).snd'
  let hp := snd e eps
  have hf : ComputableInPolyTime (fun q : ((J × Option (Pins V A)) × V) × Pins V A =>
      alphabet.find? (fun a => oracle q.1.1.1 ((q.1.2, a) :: q.2)))
      ei (Turing.MultiTapeTM.encOption eA) := by
    apply findWithInput (const alphabet)
    let hi := fst ei eA
    let hnew := (cons ec).comp ((((hx.comp hi).prod (snd ei eA))).prod (hp.comp hi))
    exact hOracle.comp (hi.fst'.fst'.fst'.prod hnew)
  have hs : ComputableInPolyTime (fun q : (((J × Option (Pins V A)) × V) × Pins V A) × A =>
      some ((q.1.1.2, q.2) :: q.1.2)) (encProd ei eA) eo := by
    let hi := fst ei eA
    exact (optionSome eps).comp ((cons ec).comp (((hx.comp hi).prod (snd ei eA)).prod (hp.comp hi)))
  unfold extendPins
  exact optionElimWithInput hc (const none) (optionElimWithInput hf (const none) hs)

include hOracle in
private theorem checkPins_time : ComputableInPolyTime
    (fun p : J × Option (Pins V A) => checkPins (oracle p.1) p.2) (encProd eJ eo) eo := by
  let e := encProd eJ eo
  let hp := snd e eps
  let hq := hOracle.comp ((fst e eps).fst'.prod hp)
  unfold checkPins
  exact optionElimWithInput (snd eJ eo) (const none) (ComputableInPolyTime.ite hq ((optionSome eps).comp hp) (const none))

private theorem extendPins_length_le (k : Nat) (alphabet : List A) (hk : ∀ a ∈ alphabet, (eA a).length ≤ k)
    (ask : Pins V A → Bool) (state : Option (Pins V A)) (x : V) :
    (eo (extendPins ask alphabet state x)).length ≤ (eo state).length + (2 * k + 3) * (delimit (eV x)).length := by
  cases state with
  | none => exact Nat.le_add_right _ _
  | some p =>
    cases h : alphabet.find? (fun a => ask ((x, a) :: p)) with
    | none => simp [extendPins, h, Turing.MultiTapeTM.encOption_none]
    | some a =>
      have ha := hk a (List.mem_of_find?_eq_some h)
      simp only [extendPins, h, Option.elim_some, Turing.MultiTapeTM.encOption_some,
        List.length_cons, list_cons_length, prod_length, length_delimit]
      have ht : 2 * k + 1 ≤ (2 * k + 1) * (2 * (eV x).length + 1) := Nat.le_mul_of_pos_right _ (by omega)
      rw [show 2 * k + 3 = 2 + (2 * k + 1) by omega, Nat.add_mul]
      omega

private theorem fold_extend_length_le (k : Nat) (alphabet : List A) (hk : ∀ a ∈ alphabet, (eA a).length ≤ k)
    (ask : Pins V A → Bool) (state : Option (Pins V A)) (vars : List V) :
    (eo (vars.foldl (extendPins ask alphabet) state)).length ≤ (eo state).length + (2 * k + 3) * (evs vars).length := by
  induction vars generalizing state with
  | nil => exact Nat.le_add_right _ _
  | cons x vars ih =>
    have he := extendPins_length_le eV eA k alphabet hk ask state x
    have hl := ih (extendPins ask alphabet state x)
    simp only [List.foldl_cons, list_cons_length, length_delimit, Nat.mul_add] at *
    omega

include hOracle in
/-- Recovering a fixed-alphabet witness from an encoded feasibility oracle takes
    polynomial bit-time. Each partial assignment grows only linearly in the
    encoding of the supplied list of positions. -/
theorem search_time (alphabet : List A) :
    ComputableInPolyTime
      (fun p : J × (List V × Pins V A) => search (oracle p.1) (fun _ => alphabet) p.2.1 p.2.2)
      (encProd eJ (encProd evs eps)) eo := by
  let E := encProd eJ (encProd evs eps)
  let X := J × (List V × Pins V A)
  let I := fun p : X => (E p).length
  let k := (encList eA alphabet).length
  have hk (a : A) (ha : a ∈ alphabet) : (eA a).length ≤ k :=
    mem_length_le eA alphabet a ha
  let C := 2 * k + 3
  let B (p : X) := (1 + C) * I p + 1
  have hB : PolyBounded (fun p => (E p).length) B :=
    ⟨fun n => (1 + C) * n + 1,
      ((Cslib.PolynomiallyBounded.const (1 + C)).mul Cslib.PolynomiallyBounded.id).add
        (Cslib.PolynomiallyBounded.const 1), fun _ => le_rfl⟩
  let hpar := fst eJ (encProd evs eps)
  let hvars := (snd eJ (encProd evs eps)).fst'
  let hini := (optionSome eps).comp (snd eJ (encProd evs eps)).snd'
  let step (q : J) := extendPins (oracle q) alphabet
  have hstates (p : X) (i : Nat) (_ : i ≤ p.2.1.length) :
      (eo ((p.2.1.take i).foldl (step p.1) (some p.2.2))).length ≤ B p := by
    have hle := fold_extend_length_le eV eA k alphabet hk (oracle p.1) (some p.2.2) (p.2.1.take i)
    have htake : (evs (p.2.1.take i)).length ≤ (evs p.2.1).length := by
      conv_rhs => rw [← List.take_append_drop i p.2.1, encList_append, List.length_append]
      exact Nat.le_add_right _ _
    have hvarsLen : (evs p.2.1).length ≤ I p := by simp only [I, E, prod_length]; omega
    have hpinsLen : (eps p.2.2).length ≤ I p := by simp only [I, E, prod_length]; omega
    have hvarsBits := Nat.mul_le_mul_left C (htake.trans hvarsLen)
    simp only [B, C, step, Turing.MultiTapeTM.encOption_some, List.length_cons, Nat.add_mul, one_mul] at *
    omega
  have hloop := foldlWith hpar hvars hini (extendPins_time eJ eV eA oracle hOracle alphabet) hB hstates
  apply ((checkPins_time eJ eV eA oracle hOracle).comp (hpar.prod hloop)).of_enc_eq
  intro p
  exact congrArg eo (search_eq_fold (oracle p.1) alphabet p.2.1 p.2.2)

/-- Accept only if the pinned witness is found and passes the independent check. -/
def certify (positions : J → List V) (alphabet : List A) (accept : J → Pins V A → Bool) (x : J) : Bool :=
  (search (oracle x) (fun _ => alphabet) (positions x) []).elim false (accept x)

include hOracle in
/-- For a fixed alphabet, decoding the list of positions, finding pins, and
    verifying the resulting certificate preserve polynomial bit-time. -/
theorem certify_time (positions : J → List V) (alphabet : List A) (accept : J → Pins V A → Bool)
    (hpositions : ComputableInPolyTime positions eJ evs)
    (haccept : ComputableInPolyTime (fun p : J × Pins V A => accept p.1 p.2) (encProd eJ eps) encBool) :
    ComputableInPolyTime (certify oracle positions alphabet accept) eJ encBool := by
  have hsearch := (search_time eJ eV eA oracle hOracle alphabet).comp
    (id'.prod (hpositions.prod (const (encOut := eps) [])))
  exact optionElimWithInput hsearch (const false) haccept

end NspFormalization.FiniteCSPWitnessSearch
