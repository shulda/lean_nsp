import NspFormalization.DalmauNonempty
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

namespace NspFormalization.FiniteSaturationTime

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open FiniteGMM.DalmauNonempty (candidates fresh grow saturate)

/-- A fixed number of polynomial saturation rounds is polynomial in the
original encoded state, even when the states include input-sized rows. -/
theorem iterate_time {State : Type} {enc : State ↪ List Bool} {round : State → State}
    (hround : ComputableInPolyTime round enc enc) (fuel : Nat) :
    ComputableInPolyTime (round^[fuel]) enc enc := by
  induction fuel with
  | zero => exact id'
  | succ fuel ih =>
    rw [Function.iterate_succ]
    exact ih.comp hround

section Saturation

variable {Row Key Params : Type} [DecidableEq Key]
variable {eRow : Row ↪ List Bool} {eKey : Key ↪ List Bool} {eParams : Params ↪ List Bool}
variable {combine : Row → Row → Row → Row} {key : Params → Row → Key}
variable (hcombine : ComputableInPolyTime (fun x : Row × (Row × Row) => combine x.1 x.2.1 x.2.2)
  (encProd eRow (encProd eRow eRow)) eRow)
variable (hkey : ComputableInPolyTime (fun x : Params × Row => key x.1 x.2) (encProd eParams eRow) eKey)

include hcombine in
theorem candidates_time : ComputableInPolyTime (candidates combine) (encList eRow) (encList eRow) := by
  unfold candidates
  let eRows := encList eRow
  let e1 := encProd eRows eRow
  let e2 := encProd e1 eRow
  apply flatMapWithInput id'
  apply flatMapWithInput (fst eRows eRow)
  have hx := fst e1 eRow
  apply mapWithInput hx.fst'
  have hy := fst e2 eRow
  exact hcombine.comp ((hx.snd'.comp hy).prod (((snd e1 eRow).comp hy).prod (snd e2 eRow)))

include hcombine hkey in
/-- Finding the new witness is polynomial jointly in the rows and the parameters
that select the key, such as the variable positions of a constraint scope. -/
theorem fresh_time : ComputableInPolyTime (fun x : Params × List Row => fresh combine (key x.1) x.2)
    (encProd eParams (encList eRow)) (Turing.MultiTapeTM.encOption eRow) := by
  unfold fresh
  let eState := encProd eParams (encList eRow)
  let eTest := encProd eState eRow
  have hrows := (candidates_time hcombine).comp (snd eParams (encList eRow))
  apply findWithInput hrows
  apply bool_not.comp
  apply anyWithInput (fst eState eRow).snd'
  have hp := fst eTest eRow
  have hpar := hp.fst'.fst'
  exact decide_eq' (hkey.comp (hpar.prod hp.snd')) (hkey.comp (hpar.prod (snd eTest eRow)))

include hcombine hkey in
theorem grow_time : ComputableInPolyTime (fun x : Params × List Row => grow combine (key x.1) x.2)
    (encProd eParams (encList eRow)) (encList eRow) := by
  let eState := encProd eParams (encList eRow)
  have hrows := snd eParams (encList eRow)
  have hprepend : ComputableInPolyTime (fun x : (Params × List Row) × Row => x.2 :: x.1.2)
      (encProd eState eRow) (encList eRow) :=
    (cons eRow).comp ((snd eState eRow).prod (fst eState eRow).snd')
  apply (optionElimWithInput (body := fun (x : Params × List Row) row => row :: x.2)
    (fresh_time hcombine hkey) hrows hprepend).of_enc_eq
  intro x
  unfold grow
  cases fresh combine (key x.1) x.2 <;> rfl

include hcombine hkey in
/-- Keep the scope parameters unchanged during a template-fixed number of rounds. -/
theorem saturate_time (fuel : Nat) : ComputableInPolyTime
    (fun x : Params × List Row => saturate combine (key x.1) fuel x.2)
    (encProd eParams (encList eRow)) (encList eRow) := by
  let step (x : Params × List Row) := (x.1, grow combine (key x.1) x.2)
  have hstep : ComputableInPolyTime step (encProd eParams (encList eRow)) (encProd eParams (encList eRow)) :=
    (fst eParams (encList eRow)).prod (grow_time hcombine hkey)
  have hrun (p : Params) (rows : List Row) : step^[fuel] (p,rows) = (p,saturate combine (key p) fuel rows) := by
    induction fuel generalizing rows with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply,saturate,Function.iterate_succ_apply]
      exact ih _
  apply (iterate_time hstep fuel).snd'.of_enc_eq
  rintro ⟨p,rows⟩
  exact congrArg (fun x : Params × List Row => encList eRow x.2) (hrun p rows).symm

include hcombine hkey in
/-- The witness test can read the same context and the candidate's projected key. -/
theorem search_time (fuel : Nat) {accept : Params → Key → Bool}
    (haccept : ComputableInPolyTime (fun x : Params × Key => accept x.1 x.2)
      (encProd eParams eKey) encBool) :
    ComputableInPolyTime (fun x : Params × List Row =>
      (saturate combine (key x.1) fuel x.2).find? fun r => accept x.1 (key x.1 r))
      (encProd eParams (encList eRow)) (Turing.MultiTapeTM.encOption eRow) := by
  let eState := encProd eParams (encList eRow)
  have hs := saturate_time hcombine hkey fuel
  apply findWithInput hs
  have hp := (fst eState eRow).fst'
  exact haccept.comp (hp.prod (hkey.comp (hp.prod (snd eState eRow))))

end Saturation

end NspFormalization.FiniteSaturationTime
