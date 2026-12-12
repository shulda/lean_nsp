import NspFormalization.FiniteCSPPackedWitness
import NspFormalization.StandardParentStateSize

namespace NspFormalization.FiniteCSPPackedLists

open FiniteCSPWitnessSearch (search)
open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open StandardParentStateSize (prod_length list_cons_length)

variable {V A : Type} (eV : V ↪ List Bool) (eA : A ↪ List Bool)

local notation "Pins" => FiniteCSPWitnessSearch.Pins V A
local notation "ec" => encProd eV eA
local notation "eps" => encList ec
local notation "ed" => encProd eV (encList eA)
local notation "eds" => encDomainList eV eA
local notation "eb" => encBank eV eA
local notation "evs" => encList eV
local notation "eo" => Turing.MultiTapeTM.encOption eps

abbrev encPackedProblem : PackedProblem V A ↪ List Bool := encProd eds eb

local notation "epp" => encPackedProblem eV eA

variable [DecidableEq V] [DecidableEq A]

theorem pinDomainList_time : ComputableInPolyTime
    (fun p : Pins × DomainList V A => pinDomainList p.1 p.2) (encProd eps eds) eds := by
  unfold pinDomainList
  let e := encProd eps eds
  let ei := encProd e ed
  let ej := encProd ei eA
  apply mapWithInput (snd eps eds)
  apply (snd e ed).fst'.prod
  apply filterWithInput (snd e ed).snd'
  apply allWithInput (fst ei eA).fst'.fst'
  let hp := snd ej ec
  let hv := (fst ej ec).fst'.snd'.fst'
  let ha := (fst ej ec).snd'
  apply (ComputableInPolyTime.ite (decide_eq' hp.fst' hv) (decide_eq' hp.snd' ha) (const true)).of_enc_eq
  rintro ⟨⟨⟨⟨_, _⟩, x, _⟩, a⟩, y, b⟩
  by_cases h : y = x <;> simp [h]

theorem pinProblem_time : ComputableInPolyTime
    (fun p : Pins × PackedProblem V A => pinProblem p.1 p.2) (encProd eps epp) epp := by
  let hpin := fst eps epp
  let hin := snd eps epp
  have hd := (pinDomainList_time eV eA).comp (hpin.prod hin.fst')
  exact hd.prod ((restrictBank_time eV eA).comp (hd.prod hin.snd'))

variable (solve : PackedProblem V A → Bool)
variable (hsolve : ComputableInPolyTime solve (encPackedProblem eV eA) encBool)

def askPinned (problem : PackedProblem V A) (pins : Pins) : Bool := solve (pinProblem pins problem)

include hsolve in
theorem askPinned_time : ComputableInPolyTime
    (fun p : PackedProblem V A × Pins => askPinned solve p.1 p.2) (encProd epp eps) encBool :=
  hsolve.comp ((pinProblem_time eV eA).comp ((snd epp eps).prod (fst epp eps)))

private def extendPins (ask : Pins → Bool) (alphabet : List A) (current : Option Pins) (x : V) : Option Pins :=
  current.elim none fun p => (alphabet.find? fun a => ask ((x, a) :: p)).elim none fun a => some ((x, a) :: p)

private def checkPins (ask : Pins → Bool) (current : Option Pins) : Option Pins :=
  current.elim none fun p => if ask p then some p else none

omit [DecidableEq V] [DecidableEq A] in
private theorem fold_extend_none (ask : Pins → Bool) (alphabet : List A) (vars : List V) :
    vars.foldl (extendPins ask alphabet) none = none := by
  induction vars with
  | nil => rfl
  | cons _ _ ih => exact ih

omit [DecidableEq V] [DecidableEq A] in
private theorem search_eq_fold (ask : Pins → Bool) (alphabet : List A) (vars : List V) (pins : Pins) :
    search ask (fun _ => alphabet) vars pins = checkPins ask (vars.foldl (extendPins ask alphabet) (some pins)) := by
  induction vars generalizing pins with
  | nil => rfl
  | cons x xs ih =>
      cases h : alphabet.find? (fun a => ask ((x, a) :: pins)) with
      | none =>
        simp [search, extendPins, List.foldl_cons, h, fold_extend_none, checkPins]
      | some a =>
        simpa [search, extendPins, List.foldl_cons, h] using ih ((x, a) :: pins)

include hsolve in
private theorem extendPins_time (alphabet : List A) : ComputableInPolyTime
    (fun p : (PackedProblem V A × Option Pins) × V => extendPins (askPinned solve p.1.1) alphabet p.1.2 p.2)
    (encProd (encProd epp eo) eV) eo := by
  let ecurr := encProd epp eo
  let e := encProd ecurr eV
  let ei := encProd e eps
  let hc := (fst ecurr eV).snd'
  let hx := (fst e eps).snd'
  let hp := snd e eps
  have hf : ComputableInPolyTime (fun q : ((PackedProblem V A × Option Pins) × V) × Pins =>
      alphabet.find? (fun a => askPinned solve q.1.1.1 ((q.1.2, a) :: q.2)))
      ei (Turing.MultiTapeTM.encOption eA) := by
    apply findWithInput (const alphabet)
    let hi := fst ei eA
    let hnew := (cons ec).comp ((((hx.comp hi).prod (snd ei eA))).prod (hp.comp hi))
    exact (askPinned_time eV eA solve hsolve).comp (hi.fst'.fst'.fst'.prod hnew)
  have hs : ComputableInPolyTime (fun q : (((PackedProblem V A × Option Pins) × V) × Pins) × A =>
      some ((q.1.1.2, q.2) :: q.1.2)) (encProd ei eA) eo := by
    let hi := fst ei eA
    exact (optionSome eps).comp ((cons ec).comp (((hx.comp hi).prod (snd ei eA)).prod (hp.comp hi)))
  unfold extendPins
  exact optionElimWithInput hc (const none) (optionElimWithInput hf (const none) hs)

include hsolve in
private theorem checkPins_time : ComputableInPolyTime
    (fun p : PackedProblem V A × Option Pins => checkPins (askPinned solve p.1) p.2) (encProd epp eo) eo := by
  let e := encProd epp eo
  let hp := snd e eps
  let hq := (askPinned_time eV eA solve hsolve).comp ((fst e eps).fst'.prod hp)
  unfold checkPins
  exact optionElimWithInput (snd epp eo) (const none) (ComputableInPolyTime.ite hq ((optionSome eps).comp hp) (const none))

omit [DecidableEq V] [DecidableEq A] in
private theorem extendPins_length_le (k : Nat) (alphabet : List A) (hk : ∀ a ∈ alphabet, (eA a).length ≤ k)
    (ask : Pins → Bool) (state : Option Pins) (x : V) :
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

omit [DecidableEq V] [DecidableEq A] in
private theorem fold_extend_length_le (k : Nat) (alphabet : List A) (hk : ∀ a ∈ alphabet, (eA a).length ≤ k)
    (ask : Pins → Bool) (state : Option Pins) (vars : List V) :
    (eo (vars.foldl (extendPins ask alphabet) state)).length ≤ (eo state).length + (2 * k + 3) * (evs vars).length := by
  induction vars generalizing state with
  | nil => exact Nat.le_add_right _ _
  | cons x vars ih =>
    have he := extendPins_length_le eV eA k alphabet hk ask state x
    have hl := ih (extendPins ask alphabet state x)
    simp only [List.foldl_cons, list_cons_length, length_delimit, Nat.mul_add] at *
    omega

include hsolve in
/-- The extra work of recovering a satisfying assignment via packed pinning is polynomial.
All intermediate pins are bounded by a linear function of the input encoding for a fixed alphabet. -/
theorem findPackedWitness_time (alphabet : List A) :
    ComputableInPolyTime (fun p : PackedProblem V A × (List V × Pins) => findPackedWitness solve alphabet p.1 p.2.1 p.2.2)
      (encProd epp (encProd evs eps)) eo := by
  let E := encProd epp (encProd evs eps)
  let X := PackedProblem V A × (List V × Pins)
  let I := fun p : X => (E p).length
  let k := (alphabet.map (fun a => (eA a).length)).foldl max 0
  have hk (a : A) (ha : a ∈ alphabet) : (eA a).length ≤ k := by
    have hfold (m : Nat) (l : List Nat) (n : Nat) (hn : n ≤ m ∨ n ∈ l) : n ≤ l.foldl max m := by
      induction l generalizing m with
      | nil => simpa using hn
      | cons x l ih =>
        apply ih
        rcases hn with hn | hn
        · exact Or.inl (hn.trans (Nat.le_max_left _ _))
        · rcases List.mem_cons.mp hn with rfl | hn
          · exact Or.inl (Nat.le_max_right _ _)
          · exact Or.inr hn
    exact hfold 0 _ _ (Or.inr (List.mem_map.mpr ⟨a, ha, rfl⟩))
  let C := 2 * k + 3
  let B (p : X) := (1 + C) * I p + 1
  have hB : PolyBounded (fun p => (E p).length) B :=
    ⟨fun n => (1 + C) * n + 1,
      ((Cslib.PolynomiallyBounded.const (1 + C)).mul Cslib.PolynomiallyBounded.id).add
        (Cslib.PolynomiallyBounded.const 1), fun _ => le_rfl⟩
  let hpar := fst epp (encProd evs eps)
  let hvars := (snd epp (encProd evs eps)).fst'
  let hini := (optionSome eps).comp (snd epp (encProd evs eps)).snd'
  let step (q : PackedProblem V A) := extendPins (askPinned solve q) alphabet
  have hstates (p : X) (i : Nat) (_ : i ≤ p.2.1.length) :
      (eo ((p.2.1.take i).foldl (step p.1) (some p.2.2))).length ≤ B p := by
    have hle := fold_extend_length_le eV eA k alphabet hk (askPinned solve p.1) (some p.2.2) (p.2.1.take i)
    have htake : (evs (p.2.1.take i)).length ≤ (evs p.2.1).length := by
      conv_rhs => rw [← List.take_append_drop i p.2.1, encList_append, List.length_append]
      exact Nat.le_add_right _ _
    have hvarsLen : (evs p.2.1).length ≤ I p := by simp only [I, E, prod_length]; omega
    have hpinsLen : (eps p.2.2).length ≤ I p := by simp only [I, E, prod_length]; omega
    have hvarsBits := Nat.mul_le_mul_left C (htake.trans hvarsLen)
    simp only [B, C, step, Turing.MultiTapeTM.encOption_some, List.length_cons, Nat.add_mul, one_mul] at *
    omega
  have hloop := foldlWith hpar hvars hini (extendPins_time eV eA solve hsolve alphabet) hB hstates
  apply ((checkPins_time eV eA solve hsolve).comp (hpar.prod hloop)).of_enc_eq
  intro p
  exact congrArg eo (search_eq_fold (askPinned solve p.1) alphabet p.2.1 p.2.2)

omit [DecidableEq A] in
/-- Looking up a value in the resulting finite witness is polynomial as well. -/
theorem packedAssignment_time (fallback : A) :
    ComputableInPolyTime (fun p : Pins × V => FiniteCSPWitnessSearch.assignment fallback p.1 p.2)
      (encProd eps eV) eA := by
  let e := encProd eps eV
  have hf : ComputableInPolyTime
      (fun p : Pins × V => p.1.find? (fun q => decide (q.1 = p.2))) e (Turing.MultiTapeTM.encOption ec) := by
    apply findWithInput (fst eps eV)
    exact decide_eq' (snd e ec).fst' (fst e ec).snd'
  apply (optionElimWithInput (body := fun (_ : Pins × V) (q : V × A) => q.2) hf (const fallback) (snd e ec).snd').of_enc_eq
  rintro ⟨p, x⟩
  unfold FiniteCSPWitnessSearch.assignment
  cases p.find? (fun q => decide (q.1 = x)) <;> rfl

end NspFormalization.FiniteCSPPackedLists
