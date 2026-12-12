import NspFormalization.DalmauDenseSearch
import NspFormalization.FiniteSaturationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

namespace NspFormalization.FiniteGMM.DalmauNonempty

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} [Inhabited A] (eA : A ↪ List Bool)

/-- The scan is over the actual row length, independently of any binary variable labels. -/
theorem denseCombine_time [Finite A] (w : A → A → A → A) : ComputableInPolyTime
    (fun p : List A × (List A × List A) => denseCombine w p.1 p.2.1 p.2.2)
    (encProd (encList eA) (encProd (encList eA) (encList eA))) (encList eA) := by
  let er := encList eA
  let ei := encProd er (encProd er er)
  unfold denseCombine
  apply mapWithInput (unary_range' (length_list' (fst er (encProd er er))))
  have rows := fst ei encUnary
  have i := snd ei encUnary
  have hx := listGetDWithInput rows.fst' i default
  have hy := listGetDWithInput rows.snd'.fst' i default
  have hz := listGetDWithInput rows.snd'.snd' i default
  have hw : ComputableInPolyTime (fun p : A × (A × A) => w p.1 p.2.1 p.2.2)
      (encProd eA (encProd eA eA)) eA := of_finite _
  exact hw.comp (hx.prod (hy.prod hz))

/-- Scope lookups read binary positions directly. -/
theorem denseProjection_time : ComputableInPolyTime
    (fun p : List Nat × List A => denseProjection p.1 p.2)
    (encProd (encList encNat) (encList eA)) (encList eA) := by
  let eScope := encList encNat
  let eInput := encProd eScope (encList eA)
  unfold denseProjection
  apply mapWithInput (fst eScope (encList eA))
  exact listGetD_binary default (fst eInput encNat).snd' (snd eInput encNat)

/-- A fixed saturation budget permits input-dependent scopes, rows and tests. -/
theorem denseSearch_time [Finite A] [DecidableEq A] (w : A → A → A → A) (fuel : Nat)
    {Params : Type} {eParams : Params ↪ List Bool} {accept : Params → List A → Bool}
    (haccept : ComputableInPolyTime (fun p : Params × List A => accept p.1 p.2)
      (encProd eParams (encList eA)) encBool) :
    ComputableInPolyTime
      (fun p : (Params × List Nat) × List (List A) => denseSearch w fuel p.2 p.1.2 (accept p.1.1))
      (encProd (encProd eParams (encList encNat)) (encList (encList eA)))
      (Turing.MultiTapeTM.encOption (encList eA)) := by
  let es := encProd eParams (encList encNat)
  let er := encList eA
  have hkey : ComputableInPolyTime (fun p : (Params × List Nat) × List A => denseProjection p.1.2 p.2)
      (encProd es er) er :=
    (denseProjection_time eA).comp ((fst es er).snd'.prod (snd es er))
  have htest : ComputableInPolyTime (fun p : (Params × List Nat) × List A => accept p.1.1 p.2)
      (encProd es er) encBool :=
    haccept.comp ((fst es er).fst'.prod (snd es er))
  exact FiniteSaturationTime.search_time
    (key := fun p : Params × List Nat => denseProjection p.2)
    (accept := fun p : Params × List Nat => accept p.1)
    (denseCombine_time eA w) hkey fuel htest

end NspFormalization.FiniteGMM.DalmauNonempty
