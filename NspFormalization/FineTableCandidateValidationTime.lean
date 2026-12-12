import NspFormalization.FineTableCandidateValidation
import NspFormalization.FiniteCSPWitnessSearchCounts
import NspFormalization.FiniteCSPWitnessSearchTime
import NspFormalization.FiniteCSPWitnessVerificationTime
import NspFormalization.StandardFiniteDetachment

namespace NspFormalization.FineTableCandidateValidation

open Cslib.Complexity Cslib.Logic.PL Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open FineTableNativePins (Input RawPair RawPins rawPairs rawKey pinAtomRaw pinInputRaw)
open FiniteCSPWitnessSearch (certify checkAssignment search searchCounted)
open StandardCertificate (Domain RawVar)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable [Fintype S] [DecidableEq S] [∀ s t, Fintype (A.Colour s t)]
variable [∀ s t, DecidableEq (A.Colour s t)]

omit [Fintype S] [∀ s t, Fintype (A.Colour s t)] in
/-- The native verification tries at most one fixed palette per ordered
    occurrence pair, followed by its final feasibility query. -/
theorem nativePinCalls_le (sorts : List S) (C : PaletteEnumeration A)
    (F : Input A) (candidate : Input A → Bool) :
    (searchCounted (fun pins => candidate (pinInputRaw F pins))
      (fun _ => FineTableEffective.fullDomain sorts C) (rawPairs F) []).2 ≤
      4 * F.length ^ 2 * (FineTableEffective.fullDomain sorts C).length + 1 := by
  have hcount := FiniteCSPWitnessSearch.searchCounted_calls_const
    (fun pins => candidate (pinInputRaw F pins)) (FineTableEffective.fullDomain sorts C) (rawPairs F) []
  have hatoms : (StandardNetwork.atoms F).length ≤ F.length := List.length_filterMap_le _ _
  have htags := (StandardNetwork.tags_length_le (StandardNetwork.atoms F)).trans
    (Nat.mul_le_mul_left 2 hatoms)
  have hpairs : (rawPairs F).length ≤ 4 * F.length ^ 2 := by
    let ts := StandardNetwork.tags (StandardNetwork.atoms F)
    calc
      (rawPairs F).length = ts.length * ts.length := List.length_product ts ts
      _ ≤ (2 * F.length) * (2 * F.length) := Nat.mul_le_mul htags htags
      _ = _ := by ring
  exact hcount.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hpairs) 1)

local notation "eN" => StandardNetwork.encoding A
local notation "eTag" => StandardCertificateTime.encTag (A := A)
local notation "ePair" => encProd eTag eTag
local notation "eValue" => FixedAlphabetEncoding.encFinite (Domain A)
local notation "ePin" => encProd ePair eValue
local notation "ePins" => encList ePin
local notation "eRawVar" => encProd encNat encNat
local notation "eRawPins" => encList (encProd eRawVar eValue)

omit [DecidableEq S] [∀ s t, DecidableEq (A.Colour s t)] in
private theorem positions_time :
    ComputableInPolyTime (fun F : Input A => (StandardCertificateTime.tags F).product
      (StandardCertificateTime.tags F)) eN (encList ePair) := by
  have h : ComputableInPolyTime (fun ts : List (S × Nat) => ts.product ts)
      (encList eTag) (encList ePair) := by
    unfold List.product
    apply flatMapWithInput id'
    exact mapWith id' (snd (encList eTag) eTag) (fst (encList eTag) eTag)
  exact h.comp StandardCertificateTime.tags_time

private theorem pinConstraint_time : ComputableInPolyTime
    (fun p : RawPair S × Domain A => (pinAtomRaw p.1 p.2).toConstraint)
    ePin (StandardCertificateTime.encInC (A := A)) := by
  let hin := fst ePair eValue
  let hval := snd ePair eValue
  let sym (p : S × S × Domain A) : StandardNetwork.Rel A :=
    .inr ⟨p.1, p.2.1, fun c => decide (StandardCertificate.tag A p.1 p.2.1 c = p.2.2)⟩
  have hsym := (of_finite (encIn := encProd (StandardCertificateTime.encSort (A := A))
      (encProd (StandardCertificateTime.encSort (A := A)) eValue))
    (encOut := StandardNetwork.encRel A) sym).comp
      (hin.fst'.fst'.prod (hin.snd'.fst'.prod hval))
  have hnames := (cons encNat).comp (hin.fst'.snd'.prod
    ((cons encNat).comp (hin.snd'.snd'.prod (const []))))
  exact encConstraint_mk_polyTime hsym hnames

/-- Building the queries uses only a fixed finite symbol lookup and appending
    the singleton constraints, even for an arbitrary pin sequence. -/
theorem pinInputRaw_time : ComputableInPolyTime
    (fun p : Input A × RawPins A => pinInputRaw p.1 p.2) (encProd eN ePins) eN :=
  listAppend' (fst eN ePins) ((ComputableInPolyTime.map pinConstraint_time).comp (snd eN ePins))

omit [DecidableEq S] [∀ s t, DecidableEq (A.Colour s t)] in
private theorem namedPins_time : ComputableInPolyTime
    (fun pins : RawPins A => pins.map (fun p => (rawKey p.1,p.2))) ePins eRawPins := by
  apply ComputableInPolyTime.map
  let p := fst ePair eValue
  exact (p.fst'.snd'.prod p.snd'.snd').prod (snd ePair eValue)

variable (T : FineTableEffective.Triangles A) (sorts : List S) (C : PaletteEnumeration A) (hasPoint : Bool)

/-- For each fixed effective table, the pinning and independent verification
    around any polynomial candidate is polynomial in the same bit encoding. -/
theorem validateCandidateRaw_time (candidate : Input A → Bool)
    (hCandidate : ComputableInPolyTime candidate eN encBool) :
    ComputableInPolyTime (fun F => validateCandidateRaw T sorts C hasPoint F candidate) eN encBool := by
  let oracle (F : Input A) (pins : RawPins A) := candidate (pinInputRaw F pins)
  let positions (F : Input A) := (StandardCertificateTime.tags F).product (StandardCertificateTime.tags F)
  let check (F : Input A) (pins : RawPins A) :=
    checkAssignment (StandardCertificate.arity A) (FineTableEffective.sem T) none
      (StandardCertificateTime.raw F) (pins.map (fun p => (rawKey p.1,p.2)))
  have horacle : ComputableInPolyTime (fun p : Input A × RawPins A => oracle p.1 p.2)
      (encProd eN ePins) encBool := hCandidate.comp pinInputRaw_time
  have hcheck : ComputableInPolyTime (fun p : Input A × RawPins A => check p.1 p.2)
      (encProd eN ePins) encBool :=
    (FiniteCSPWitnessSearch.checkAssignment_time (StandardCertificate.encRel A) eRawVar eValue
      (StandardCertificate.arity A) (FineTableEffective.sem T) none).comp
        ((StandardCertificateTime.raw_time.comp (fst eN ePins)).prod
          (namedPins_time.comp (snd eN ePins)))
  have hcert := FiniteCSPWitnessSearch.certify_time eN ePair eValue oracle horacle positions
    (FineTableEffective.fullDomain sorts C) check positions_time hcheck
  have hvalid : ComputableInPolyTime (StandardNetwork.valid (A := A)) eN encBool :=
    StandardFiniteDetachment.valid_time.of_enc_eq (fun F => congrArg encBool (StandardFiniteDetachment.valid_eq F).symm)
  apply (ComputableInPolyTime.ite (bool_and.comp ((const hasPoint).prod hvalid)) hcert (const false)).of_enc_eq
  intro F
  apply congrArg encBool
  change validateCandidateRaw T sorts C hasPoint F candidate =
    if hasPoint && StandardNetwork.valid F then
      certify oracle positions (FineTableEffective.fullDomain sorts C) check F else false
  by_cases h : (hasPoint && StandardNetwork.valid F) = true
  · have hguards : hasPoint = true ∧ StandardNetwork.valid F = true := by
      simpa only [Bool.and_eq_true] using h
    have hv := hguards.2
    have hw := ((StandardNetwork.valid_iff F).mp hv).1
    have htags := StandardCertificateTime.tags_eq F hw
    have hraw := StandardCertificateTime.raw_eq F hw
    simp only [validateCandidateRaw, ite_eq_left h, certify, positions, htags, rawPairs, oracle]
    cases hs : search (fun pins => candidate (pinInputRaw F pins))
        (fun _ => FineTableEffective.fullDomain sorts C) (rawPairs F) [] with
    | none => simp [rawPairs] at hs; simp [hs]
    | some pins =>
      simp only [rawPairs] at hs
      simp only [hs, Option.elim_some]
      change (StandardCertificate.raw (StandardNetwork.atoms F)).eval (FineTableEffective.sem T)
          (readbackRaw pins) = check F pins
      apply Bool.eq_iff_iff.mpr
      simp [check, hraw, FiniteCSPWitnessSearch.checkAssignment_spec, readbackRaw,
        StandardCertificate.raw_wellFormed]
  · simp only [validateCandidateRaw, ite_eq_right h]

/-- The finite list of candidates is fixed with the table. The verifier's
    existential choice over this list adds only a fixed number of runs. -/
theorem validateFamilyRaw_time (candidates : List (Input A → Bool))
    (hCandidates : ∀ c ∈ candidates, ComputableInPolyTime c eN encBool) :
    ComputableInPolyTime (fun F => validateFamilyRaw T sorts C hasPoint F candidates) eN encBool := by
  induction candidates with
  | nil => exact const false
  | cons c cs ih =>
    exact bool_or.comp ((validateCandidateRaw_time T sorts C hasPoint c (hCandidates c List.mem_cons_self)).prod
      (ih (fun d hd => hCandidates d (List.mem_cons_of_mem _ hd))))

end NspFormalization.FineTableCandidateValidation
