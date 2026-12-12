import NspFormalization.StandardBatchPrefixTime
import NspFormalization.StandardParentBatchCompilerTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

namespace NspFormalization.StandardParentBatchControllerTime

open StandardParentBatch StandardParentBatchController StandardParentBatchCompilerTime
open StandardParentQueries StandardIndexEncoding
open StandardParentPartitionState (initial initial_time count encTagPair)
open StandardParentStateSize (HeaderState initial_header encState state_bound prod_length)
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

universe v p
variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable {P : Type p} (R : ParentSearch.Scope A P)

private abbrev State (A : Palette.{0,v,0} S X) := StandardParentStateSize.State A

variable (oracle : Packet A → Tests S → Bool)

private def failureIndex (probeFuel : Nat) (I : Packet A) (E : Tests S) : Nat :=
  (bisect (fun k => oracle I (E.take k)) probeFuel 0 E.length).1 - 1

private def step (probeFuel : Nat) (s : State A) : State A :=
  let (on,b,I) := s
  if on then
    if oracle I [] then
      let E := tests R I
      if oracle I E then (false,true,I) else
        match E[failureIndex oracle probeFuel I E]? with
        | none => (false,false,I)
        | some q => (true,false,merge I q)
    else (false,false,I)
  else (on,b,I)

private theorem iterate_inactive (probeFuel : Nat) (b : Bool) (I : Packet A) (n : Nat) :
    ((step R oracle probeFuel)^[n]) (false,b,I) = (false,b,I) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem iterate_run (probeFuel n : Nat) (I : Packet A) :
    (((step R oracle probeFuel)^[n]) (true,false,I)).2.1 = (run R oracle probeFuel n I).1 := by
  induction n generalizing I with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : oracle I [] = true
    · by_cases hf : oracle I (tests R I) = true
      · simp [step, h, hf, iterate_inactive, run]
      · simp only [step, run, ite_true, ite_eq_left h, ite_eq_right hf, failureIndex]
        split
        · rename_i hq
          rw [hq,iterate_inactive]
        · rename_i q hq
          rw [hq]
          exact ih _
    · simp [step, h, iterate_inactive, run]

private theorem step_header (probeFuel : Nat) (J : Packet A) (s : State A)
    (h : HeaderState J s.2.2) : HeaderState J (step R oracle probeFuel s).2.2 := by
  rcases s with ⟨on,b,I⟩
  unfold step
  dsimp only
  split
  · split
    · split
      · exact h
      · split
        · exact h
        · rename_i q hq
          exact merge_header R J I q (List.mem_of_getElem? hq) h
    · exact h
  · exact h

section Time

variable [Finite S] [∀ s t, Finite (A.Colour s t)]
variable (hOracle : ComputableInPolyTime (fun x : Packet A × Tests S => oracle x.1 x.2)
  (encProd encPacket (encTests A)) encBool)

include hOracle in
private theorem step_time : ComputableInPolyTime
    (fun x : Nat × State A => step R oracle x.1 x.2) (encProd encUnary encState) encState := by
  let es := encProd encUnary (encState (A := A))
  let et := encTagPair A
  let ec := encState (A := A)
  let ep := encPacket (A := A)
  have hf := fst encUnary ec
  have hs := snd encUnary ec
  have hI := hs.snd'.snd'
  have he : ComputableInPolyTime (fun x : Nat × State A => tests R x.2.2.2) es (encList et) :=
    (tests_time R).comp hI
  have h0 := hOracle.comp (hI.prod (const []))
  have hall := hOracle.comp (hI.prod he)
  have hi := (unary_sub' (StandardBatchPrefixTime.bisect_prefix_time oracle hOracle) (const 1)).comp
    (hf.prod (hI.prod he))
  let finished (ok : Bool) (I : Packet A) : State A := (false,ok,I)
  let mergeWith (I : Packet A) (q : Tag S × Tag S) : State A := (true,false,merge I q)
  have hfin (b : Bool) : ComputableInPolyTime (fun x : Nat × State A => finished b x.2.2.2) es ec :=
    (const false).prod ((const b).prod hI)
  have hm : ComputableInPolyTime (fun p : Packet A × (Tag S × Tag S) => mergeWith p.1 p.2)
      (encProd ep et) ec := (const true).prod ((const false).prod merge_time)
  have hq : ComputableInPolyTime (fun x : Nat × State A =>
      (tests R x.2.2.2)[failureIndex oracle x.1 x.2.2.2 (tests R x.2.2.2)]?)
      es (encSilentOption et) := ComputableInPolyTime.getElem? he hi
  have hmerge : ComputableInPolyTime (fun p : (Nat × State A) × (Tag S × Tag S) =>
      mergeWith p.1.2.2.2 p.2) (encProd es et) ec :=
    hm.comp ((hI.comp (fst es et)).prod (snd es et))
  have hselect := optionElimWithInput (body := fun (x : Nat × State A) q => mergeWith x.2.2.2 q)
    hq (hfin false) hmerge
  have h := ite hs.fst' (ite h0 (ite hall (hfin true) hselect) (hfin false)) hs
  apply h.of_enc_eq
  rintro ⟨f,on,b,I⟩
  change encState (step R oracle f (on,b,I)) = encState (if on then
    if oracle I [] then if oracle I (tests R I) then finished true I else
      ((tests R I)[failureIndex oracle f I (tests R I)]?).elim (finished false I) (mergeWith I)
    else finished false I else (on,b,I))
  cases hk : (tests R I)[failureIndex oracle f I (tests R I)]? <;>
    simp only [step,hk,Option.elim,finished,mergeWith]

include hOracle in
/-- Bit-time for the exact decision returned by the batched parent controller.
    Its call-count output is independent of the acceptance bit used by the solver. -/
theorem solve_time [DecidableEq S] (n : Nat) : ComputableInPolyTime
    (fun J => (solve R n oracle J).1) encPacket encBool := by
  let ep := encPacket (A := A)
  let ei := encProd encUnary ep
  let es := encState (A := A)
  let m (J : Packet A) := count R (initial J)
  let p (J : Packet A) := budget (m J ^ 2)
  have hm : ComputableInPolyTime m ep encUnary := (count_time R).comp initial_time
  have hp : ComputableInPolyTime p ep encUnary := by
    simpa only [p,pow_two,Function.comp_def] using
      StandardBatchPrefixTime.budget_time.comp (unary_mul' hm hm)
  have hf : ComputableInPolyTime (fun x : Nat × Packet A => m x.2+1) ei encUnary :=
    unary_succ.comp (hm.comp (snd encUnary ep))
  have hs : ComputableInPolyTime (fun x : Nat × Packet A => (true,false,initial x.2)) ei es :=
    (const true).prod ((const false).prod (initial_time.comp (snd encUnary ep)))
  let inv (x : Nat × Packet A) (_ : Nat) (s : State A) := HeaderState x.2 s.2.2
  let bound (k : Nat) := 6+(2*k+2)*k
  have hpoly : Cslib.PolynomiallyBounded bound := by
    have H := (Cslib.PolynomiallyBounded.const 2).mul Cslib.PolynomiallyBounded.id
    exact (Cslib.PolynomiallyBounded.const 6).add
        ((H.add (Cslib.PolynomiallyBounded.const 2)).mul Cslib.PolynomiallyBounded.id)
  have hbound : PolyBounded (fun x : Nat × Packet A => (ei x).length)
      (fun x => bound (ei x).length) := ⟨bound,hpoly,fun _ => le_rfl⟩
  have hit := (iterateWith_spec (fst encUnary ep) hf hs (step_time R oracle hOracle) inv
    (fun x => initial_header x.2)
    (fun x _ s _ h => step_header R oracle x.1 x.2 s h)
    hbound (fun x _ s _ h => by
      have hsbound := state_bound x.2 s h
      have hn : (ep x.2).length ≤ (ei x).length := by
        change (ep x.2).length ≤ (encProd encUnary ep x).length
        rw [prod_length]
        omega
      have hh := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 2) hn
      change (es s).length ≤ 6+(2*(ep x.2).length+2)*(ep x.2).length at hsbound
      change (es s).length ≤ 6+(2*(ei x).length+2)*(ei x).length
      exact hsbound.trans (Nat.add_le_add_left hh 6))).1
  have hr : ComputableInPolyTime
      (fun J => (run R oracle (p J) (m J+1) (initial J)).1) ep encBool := by
    apply (hit.snd'.fst'.comp (hp.prod id')).of_enc_eq
    intro J
    exact congrArg encBool (iterate_run R oracle (p J) (m J+1) (initial J)).symm
  have hI := fst (encInput A) (encInput A)
  have hJ := snd (encInput A) (encInput A)
  have hv := (valid_time n).comp (listAppend' hI hJ)
  apply (ite hv hr (const false)).of_enc_eq
  intro J
  by_cases h : valid n (J.1 ++ J.2) = true <;> simp [solve,h,m,p]

end Time

end NspFormalization.StandardParentBatchControllerTime
