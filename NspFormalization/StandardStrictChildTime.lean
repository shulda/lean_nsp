import NspFormalization.StandardStrictTrialTime
import NspFormalization.StandardStrictChildController
import NspFormalization.StandardParentBatchCompilerTime

namespace NspFormalization.StandardStrictChildTime

open StandardStrictTrialTime
open StandardStrictChildController (ScanResult scan displays blocks test)
open StandardIndexEncoding (valid_time)
open StandardRowQueries (Packet encPacket compiled_time baseRow encRow)
open StandardRowOrder (Order encOrder)
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

private abbrev Report := Nat × Decision
private def encReport : Report ↪ List Bool := encProd encNat encDecision
private abbrev ScanOutput := Order × (Nat × Order)
private def encOutput : ScanOutput ↪ List Bool := encProd encOrder (encProd encNat encOrder)

private def encodeScan : ScanResult → ScanOutput
  | .complete os => (os,2,[])
  | .merge d xs => ([],3,xs.map fun x => (d,x))
  | .reject => ([],1,[])

private def label (r : Report) : Order := r.2.2.map fun x => (r.1,x)

private def firstIncomplete (rs : List Report) : Option Report := rs.find? fun r => !decide (r.2.1 = 2)

private def readReports (rs : List Report) : ScanOutput :=
  match firstIncomplete rs with
  | none => (rs.flatMap label,2,[])
  | some r => if r.2.1 = 3 then ([],3,label r) else ([],1,[])

private theorem firstIncomplete_cons (r : Report) (rs : List Report) :
    firstIncomplete (r::rs) = if r.2.1 = 2 then firstIncomplete rs else some r := by
  by_cases h : r.2.1 = 2 <;> simp [firstIncomplete,h]

private theorem report_pass (r : Report) (rs : List Report) (h : r.2.1 = 2) :
    readReports (r::rs) =
      if (readReports rs).2.1 = 2 then (label r ++ (readReports rs).1,2,[]) else readReports rs := by
  have he : firstIncomplete (r::rs) = firstIncomplete rs := by
    rw [firstIncomplete_cons,ite_eq_left h]
  cases hr : firstIncomplete rs with
  | none => simp [readReports,he,hr]
  | some q => by_cases hq : q.2.1 = 3 <;> simp [readReports,he,hr,hq]

variable [DecidableEq S]

private def report (n : Nat) (next : Packet A → Bool) (I : Packet A) (d : Nat) : Report :=
  (d,project (RowSearch.Family.strictTrial (test n next I d) (blocks I d)).outcome)

private theorem readReports_agrees (n : Nat) (next : Packet A → Bool) (I : Packet A) (ds : Ids) :
    readReports (ds.map (report n next I)) = encodeScan (scan n next I ds) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases h : (RowSearch.Family.strictTrial (test n next I d) (blocks I d)).outcome with
    | reject => simp [report,h,project,scan,encodeScan,readReports,firstIncomplete]
    | merge xs => simp [report,h,project,scan,encodeScan,readReports,firstIncomplete,label]
    | order xs =>
      rw [List.map_cons,report_pass _ _ (by simp [report,h,project]),ih]
      cases hs : scan n next I ds <;> simp [report,h,project,scan,hs,encodeScan,label]

private theorem label_time : ComputableInPolyTime label encReport encOrder := by
  unfold label
  apply mapWithInput (snd encNat encDecision).snd'
  exact (fst encReport encNat).fst'.prod (snd encReport encNat)

private theorem readReports_time : ComputableInPolyTime readReports (encList encReport) encOutput := by
  let e := encList encReport
  have hfind : ComputableInPolyTime firstIncomplete e (Turing.MultiTapeTM.encOption encReport) := by
    apply findWithInput id'
    exact bool_not.comp (decide_eq' (snd e encReport).snd'.fst' (const 2))
  have harr := (optionGetD encReport).comp (hfind.prod (const (0,1,[])))
  have hmerge := decide_eq' harr.snd'.fst' (const 3)
  have horder : ComputableInPolyTime (fun rs : List Report => rs.flatMap label) e encOrder :=
    flatMapWithInput id' (label_time.comp (snd e encReport))
  apply (ite (optionIsSome hfind)
    (ite hmerge ((const (encOut := encOrder) []).prod ((const (encOut := encNat) 3).prod (label_time.comp harr)))
      (const (encOut := encOutput) ([],1,[])))
    (horder.prod (const (encOut := encProd encNat encOrder) (2,[])))).of_enc_eq
  intro rs
  apply congrArg encOutput
  cases h : firstIncomplete rs <;> simp [readReports,h]

variable [Finite S] [∀ s t, Finite (A.Colour s t)]

omit [DecidableEq S] in
private theorem displays_time : ComputableInPolyTime (displays (A := A)) encPacket encIds :=
  NspFormalization.StandardParentBatchCompilerTime.dedup_time.comp
    (mapWithInput StandardRowOrder.active_time (snd encPacket StandardRowState.encBlockKey).fst')

private noncomputable def encDisplayInput : (Packet A × Nat) ↪ List Bool := encProd encPacket encNat

omit [DecidableEq S] in
private theorem blocks_time : ComputableInPolyTime (fun p : Packet A × Nat => blocks p.1 p.2)
    encDisplayInput encIds :=
  NspFormalization.StandardParentBatchCompilerTime.dedup_time.comp
    (StandardRowTable.centres_time.comp ((snd encPacket encNat).prod ((const []).prod (fst encPacket encNat))))

section SavedOracle

variable {J : Type} {ej : J ↪ List Bool} (oracle : J → Packet A → Bool)
variable (hOracle : ComputableInPolyTime (fun x : J × Packet A => oracle x.1 x.2)
  (encProd ej encPacket) encBool)

include hOracle in
private theorem weakSolve_time (n : Nat) : ComputableInPolyTime
    (fun x : J × StandardWeakRowQuery.Request A => StandardWeakStarCompiler.solve n (oracle x.1) x.2)
    (encProd ej StandardWeakRowQuery.encRequest) encBool := by
  let er := StandardWeakRowQuery.encRequest (A := A)
  have hq := snd ej er
  have hg := (StandardWeakStarCompiler.solve_time n (fun _ : Packet A => true) (const true)).comp hq
  have hq' := hOracle.comp ((fst ej er).prod (StandardWeakStarCompiler.compiled_time.comp hq))
  convert bool_and.comp (hg.prod hq') using 1
  funext x
  simp [StandardWeakStarCompiler.solve]

set_option maxHeartbeats 6000000 in
include hOracle in
private theorem report_time (n : Nat) : ComputableInPolyTime
    (fun p : J × (Packet A × Nat) => report n (oracle p.1) p.2.1 p.2.2)
    (encProd ej encDisplayInput) encReport := by
  let e := encProd ej (encDisplayInput (A := A))
  have hp := fst e encRequest
  have hq := snd e encRequest
  have hd := hp.snd'.snd'
  have hI := hp.snd'.fst'
  let In := (J × (Packet A × Nat)) × Request
  have hrow : ComputableInPolyTime (fun x : In => (x.1.2.2,x.2.1,true,x.2.2))
      (encProd e encRequest) encRow :=
    hd.prod (hq.fst'.prod ((const (encOut := encBool) true).prod hq.snd'))
  have hparam : ComputableInPolyTime (fun x : In => ((x.1.2.2,x.2.1,true,x.2.2),[]))
      (encProd e encRequest) StandardWeakRowQuery.encTest :=
    hrow.prod (const (encOut := encIds) [])
  have hx : ComputableInPolyTime (fun x : In =>
      (x.1.1,(((x.1.2.2,x.2.1,true,x.2.2),[]),x.1.2.1))) (encProd e encRequest)
      (encProd ej StandardWeakRowQuery.encRequest) :=
    hp.fst'.prod (hparam.prod hI)
  let ask (p : J × (Packet A × Nat)) := test n (oracle p.1) p.2.1 p.2.2
  have ht : ComputableInPolyTime (fun p : In => ask p.1 p.2.1 p.2.2) (encProd e encRequest) encBool :=
    (weakSolve_time oracle hOracle n).comp hx
  let Dom := J × (Packet A × Nat)
  let proj (p : Dom × Ids) := project (RowSearch.Family.strictTrial (ask p.1) p.2).outcome
  have htrial : ComputableInPolyTime proj (encProd e encIds) encDecision := trial_time (ej := e) ask ht
  have hblocks : ComputableInPolyTime (fun p : Dom => blocks p.2.1 p.2.2) e encIds :=
    blocks_time.comp (snd ej (encDisplayInput (A := A)))
  let args (p : Dom) : Dom × Ids := (p,blocks p.2.1 p.2.2)
  have hargs : ComputableInPolyTime args e (encProd e encIds) := id'.prod hblocks
  have hproj : ComputableInPolyTime (proj ∘ args) e encDecision := htrial.comp hargs
  exact ((snd ej (encDisplayInput (A := A))).snd'.prod hproj).of_enc_eq (fun _ => rfl)

include hOracle in
private theorem round_time (n : Nat) : ComputableInPolyTime
    (fun p : J × Packet A => StandardStrictChildController.round n (oracle p.1) p.2)
    (encProd ej encPacket) StandardChildController.encResult := by
  let e := encProd ej (encPacket (A := A))
  have hI := snd ej (encPacket (A := A))
  have hr : ComputableInPolyTime (fun p : J × Packet A => (displays p.2).map (report n (oracle p.1) p.2))
      e (encList encReport) := by
    apply mapWithInput (displays_time.comp hI)
    let hp := fst e encNat
    exact (report_time oracle hOracle n).comp (hp.fst'.prod (hp.snd'.prod (snd e encNat)))
  apply (hI.prod (readReports_time.comp hr)).of_enc_eq
  rintro ⟨j,I⟩
  have h := readReports_agrees n (oracle j) I (displays I)
  apply congrArg StandardChildController.encResult
  change StandardStrictChildController.round n (oracle j) I =
    (I,readReports ((displays I).map (report n (oracle j) I)))
  rw [h]
  cases hs : scan n (oracle j) I (displays I) <;> simp [StandardStrictChildController.round,hs,encodeScan]

include hOracle in
private theorem baseTest_time (n : Nat) : ComputableInPolyTime
    (fun x : J × Packet A => StandardChildController.baseTest n (oracle x.1) x.2)
    (encProd ej encPacket) encBool := by
  open StandardRowQueries in
  have hp := snd ej (encPacket (A := A))
  have hg := (StandardChildController.baseTest_time n (fun _ : Packet A => true) (const true)).comp hp
  have hq := compiled_time.comp ((const (encOut := encRow) baseRow).prod hp)
  have hq' := hOracle.comp ((fst ej encPacket).prod hq)
  convert bool_and.comp (hg.prod hq') using 1
  funext x
  simp [StandardChildController.baseTest]

include hOracle in
private theorem finalTest_time (n : Nat) : ComputableInPolyTime
    (fun x : J × StandardRowOrder.Request A => StandardRowOrder.solve n (oracle x.1) x.2)
    (encProd ej StandardRowOrder.encRequest) encBool := by
  let er := StandardRowOrder.encRequest (A := A)
  have hq := snd ej er
  have hg := (StandardRowOrder.solve_time n (fun _ : Packet A => true) (const true)).comp hq
  have hq' := hOracle.comp ((fst ej er).prod (StandardRowOrder.compiled_time.comp hq))
  convert bool_and.comp (hg.prod hq') using 1
  funext x
  simp [StandardRowOrder.solve]

include hOracle in
private theorem dispatch_time (n : Nat) : ComputableInPolyTime
    (fun x : J × (Packet A × StandardChildController.RoundResult A) =>
      StandardChildController.dispatch n (oracle x.1) x.2.1 x.2.2)
    (encProd ej (encProd encPacket StandardChildController.encResult)) StandardChildController.encState := by
  open StandardChildController in
  let e := encProd (encPacket (A := A)) (encResult (A := A))
  have hx := snd ej e
  have hI := hx.fst'
  have hr := hx.snd'
  have ht := hr.snd'.snd'.fst'
  have hc := hr.snd'.snd'.snd'
  have hg := mergeGuard_time.comp (hI.prod hc)
  have hm := merged_time.comp (hI.prod hc)
  have hf := (finalTest_time oracle hOracle n).comp ((fst ej e).prod (hr.snd'.fst'.prod hI))
  have h := ite (decide_eq' ht (const 2)) ((const (encOut := encBool) false).prod (hf.prod hI))
    (ite (bool_and.comp ((decide_eq' ht (const 3)).prod hg))
      ((const true).prod ((const false).prod hm)) ((const false).prod ((const false).prod hI)))
  apply h.of_enc_eq
  intro x
  simp [dispatch, encState]

set_option maxHeartbeats 1500000 in
include hOracle in
/-- The strict child runtime is polynomial with an input-dependent next-query oracle,
    provided that the oracle is jointly polynomial in its saved parameter and query. -/
theorem solve_saved_time (n : Nat) : ComputableInPolyTime
    (fun x : J × Packet A => StandardStrictChildController.solve n (oracle x.1) x.2)
    (encProd ej encPacket) encBool := by
  open StandardChildController in
  let e := encPacket (A := A)
  let es := encState (A := A)
  have hJ := fst ej es
  have hs := snd ej es
  have hI := hs.snd'.snd'
  have hb := (baseTest_time oracle hOracle n).comp (hJ.prod hI)
  have hr := (round_time oracle hOracle n).comp (hJ.prod hI)
  have hd := (dispatch_time oracle hOracle n).comp (hJ.prod (hI.prod hr))
  have hstep : ComputableInPolyTime
      (fun x : J × State A => step n (oracle x.1) (StandardStrictChildController.round n (oracle x.1)) x.2)
      (encProd ej es) es :=
    ite hs.fst' (ite hb hd ((const false).prod ((const false).prod hI))) hs
  have hp : Cslib.PolynomiallyBounded (fun n => 6+(2*n+2)*n) :=
    (Cslib.PolynomiallyBounded.const 6).add ((((Cslib.PolynomiallyBounded.const 2).mul
      Cslib.PolynomiallyBounded.id).add (Cslib.PolynomiallyBounded.const 2)).mul
      Cslib.PolynomiallyBounded.id)
  have hi := iterate_saved_time fuel_time start_time hstep
    (fun x s => StandardRowStateSize.ChildState x s.2.2) StandardRowStateSize.initial_state
    (fun j x s h => step_state n (oracle j) (StandardStrictChildController.round n (oracle j)) x s h)
    (fun n => 6+(2*n+2)*n) hp (by intro x y h; dsimp only; gcongr) state_bound
  have hf := snd ej e
  have hv := (valid_time (A := A) (n+1)).comp (listAppend' hf.fst' hf.snd')
  exact bool_and.comp (hv.prod hi.snd'.fst')

end SavedOracle
end NspFormalization.StandardStrictChildTime
