import NspFormalization.FiniteCSPPackedMarotiStep
import NspFormalization.FiniteCSPPackedWitnessTime

namespace NspFormalization.FiniteCSPPackedMarotiStep

open FiniteCSPPackedLists FiniteCSPSolverTime
open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {V A : Type} [DecidableEq V] [DecidableEq A] (eV : V ↪ List Bool) (eA : A ↪ List Bool)

local notation "eas" => encList eA
local notation "ec" => encProd eV eA
local notation "eb" => encBank eV eA
local notation "ed" => encProd eV eas
local notation "eds" => encDomainList eV eA
local notation "es" => encState eV eA
local notation "eux" => encState ec eA
local notation "ep" => encList (encProd ec eA)
local notation "eop" => Turing.MultiTapeTM.encOption ep
local notation "AuxPins" => FiniteCSPWitnessSearch.Pins (V × A) A

variable (f : A → A → A)
variable (hF : ComputableInPolyTime (fun p : A × A => f p.1 p.2) (encProd eA eA) eA)

omit [DecidableEq V] in
include hF in
theorem isPermutational_time : ComputableInPolyTime
    (fun p : List A × A => isPermutational f p.1 p.2) (encProd eas eA) encBool := by
  unfold isPermutational
  let e := encProd eas eA
  let e1 := encProd e eA
  apply allWithInput (fst eas eA)
  apply anyWithInput (fst e eA).fst'
  let hp := fst e1 eA
  exact decide_eq' (hF.comp ((snd e1 eA).prod hp.fst'.snd')) hp.snd'

omit [DecidableEq V] in
include hF in
theorem permutationalDomains_time : ComputableInPolyTime (permutationalDomains (V := V) f) eds eds := by
  unfold permutationalDomains
  apply mapWithInput id'
  apply (snd eds ed).fst'.prod
  apply filterWithInput (snd eds ed).snd'
  let e := encProd eds ed
  exact (isPermutational_time eA f hF).comp ((fst e eA).snd'.snd'.prod (snd e eA))

omit [DecidableEq V] in
include hF in
theorem nonpermutationalCandidates_time :
    ComputableInPolyTime (nonpermutationalCandidates (V := V) f) eds (encList ec) := by
  unfold nonpermutationalCandidates
  apply flatMapWithInput id'
  let e := encProd eds ed
  have hfilter : ComputableInPolyTime (fun q : DomainList V A × (V × List A) =>
      q.2.2.filter (fun a => !(isPermutational f q.2.2 a))) e eas := by
    apply filterWithInput (snd eds ed).snd'
    exact bool_not.comp ((isPermutational_time eA f hF).comp ((fst e eA).snd'.snd'.prod (snd e eA)))
  apply mapWithInput hfilter
  exact (fst e eA).snd'.fst'.prod (snd e eA)

include hF in
theorem directState_time : ComputableInPolyTime (directState (V := V) f) es es := by
  have hd := (permutationalDomains_time eV eA f hF).comp (fst eds eb)
  exact hd.prod ((restrictBank_time eV eA).comp (hd.prod (snd eds eb)))

theorem domainsFromWitness_time (fallback : A) :
    ComputableInPolyTime (fun p : AuxPins × DomainList V A => domainsFromWitness fallback p.1 p.2)
      (encProd ep eds) eds := by
  unfold domainsFromWitness
  apply mapWithInput (snd ep eds)
  apply (snd (encProd ep eds) ed).fst'.prod
  apply mapWithInput (snd (encProd ep eds) ed).snd'
  let e := encProd (encProd ep eds) ed
  let hx := fst e eA
  exact (packedAssignment_time ec eA fallback).comp (hx.fst'.fst'.prod (hx.snd'.fst'.prod (snd e eA)))

theorem findAuxWitness_time (alphabet : List A) (solve : State (V × A) A → Bool)
    (hsolve : ComputableInPolyTime solve eux encBool) :
    ComputableInPolyTime (findAuxWitness alphabet solve) eux eop := by
  let euds := encDomainList ec eA
  let euBank := encBank ec eA
  let euEntry := encProd ec eas
  have hv : ComputableInPolyTime (fun s : State (V × A) A => s.1.map Prod.fst) eux (encList ec) :=
    mapWithInput (fst euds euBank) (snd eux euEntry).fst'
  exact (findPackedWitness_time ec eA solve hsolve alphabet).comp (id'.prod (hv.prod (const [])))

private theorem findSomeWithInput {X T B : Type} {eX : X ↪ List Bool} {eT : T ↪ List Bool} {eB : B ↪ List Bool}
    {items : X → List T} {visit : X → T → Option B}
    (hitems : ComputableInPolyTime items eX (encList eT))
    (hvisit : ComputableInPolyTime (fun p : X × T => visit p.1 p.2) (encProd eX eT) (Turing.MultiTapeTM.encOption eB)) :
    ComputableInPolyTime (fun x => (items x).findSome? (visit x)) eX (Turing.MultiTapeTM.encOption eB) := by
  let e := Turing.MultiTapeTM.encOption eB
  let hmap := mapWithInput hitems hvisit
  let hf := findWithInput (test := fun (_ : X) (o : Option B) => o.isSome) hmap (optionIsSome (snd eX e))
  apply ((optionGetD e).comp (hf.prod (const none))).of_enc_eq
  intro x
  apply congrArg e
  change (items x).findSome? (visit x) = (((items x).map (visit x)).find? Option.isSome).getD none
  induction items x with
  | nil => rfl
  | cons a t ih =>
    cases h : visit x a <;> simp [h, ih]

include hF in
theorem advanceMaroti_time (alphabet : List A) (fallback : A)
    (compile : State V A → V × A → State (V × A) A)
    (hcompile : ComputableInPolyTime (fun p : State V A × (V × A) => compile p.1 p.2) (encProd es ec) eux)
    (solveDirect : State V A → Bool) (hDirect : ComputableInPolyTime solveDirect es encBool)
    (solveAux : State (V × A) A → Bool) (hAux : ComputableInPolyTime solveAux eux encBool) :
    ComputableInPolyTime (advanceMaroti f alphabet fallback compile solveDirect solveAux) es (encReaction eds) := by
  let hd := fst eds eb
  have hc := (nonpermutationalCandidates_time eV eA f hF).comp hd
  have hw := findSomeWithInput (visit := fun s pin => findAuxWitness alphabet solveAux (compile s pin)) hc ((findAuxWitness_time eV eA alphabet solveAux hAux).comp hcompile)
  have hdecision := hDirect.comp (directState_time eV eA f hF)
  have hnew := (domainsFromWitness_time eV eA fallback).comp ((snd es ep).prod (fst es ep).fst')
  have hnewStep : ComputableInPolyTime (fun p : State V A × AuxPins => ((none : Option Bool),
      domainsFromWitness fallback p.2 p.1.1)) (encProd es ep) (encReaction eds) := (const none).prod hnew
  unfold advanceMaroti
  exact ComputableInPolyTime.ite hdecision ((const (some true)).prod hd)
    (optionElimWithInput hw ((const (some false)).prod hd) hnewStep)

end NspFormalization.FiniteCSPPackedMarotiStep
