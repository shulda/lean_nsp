import NspFormalization.FineTableNativePins
import NspFormalization.FineTablePromiseValidation

namespace NspFormalization.FineTableCandidateValidation

open Cslib.Complexity Cslib.Logic.PL
open FiniteCSPWitnessSearch (Respects search search_complete search_sound assignment)
open StandardNetwork (Atom atoms tags)
open StandardCertificate (Domain RawVar Passes raw)
open FineTableNativePins (Input Pair pairs key pinInput RawPair RawPins
  rawPair rawPairs rawKey erasePins pinInputRaw)

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}

/-- Read a certificate assignment using only the already occurring ordered
    pairs of native names. All other pair variables use the dummy value. -/
def readback {F : Input A} (pins : FineTableNativePins.Pins F) : RawVar → Domain A :=
  assignment none (pins.map fun p => (key p.1,p.2))

private theorem readback_eq {F : Input A} {pins : FineTableNativePins.Pins F} {f : RawVar → Domain A}
    (hr : ∀ p ∈ pins, f (key p.1) = p.2) (p : Pair F) (c : Domain A) (h : (p,c) ∈ pins) :
    readback pins (key p) = f (key p) := by
  let named := pins.map fun q => (key q.1,q.2)
  change assignment none named (key p) = f (key p)
  cases he : named.find? (fun q => decide (q.1 = key p)) with
  | none =>
    have hm : (key p,c) ∈ named := List.mem_map.mpr ⟨(p,c),h,rfl⟩
    exact ((List.find?_eq_none.mp he) (key p,c) hm (by simp)).elim
  | some q =>
    have hq : q.1 = key p := of_decide_eq_true
      (List.find?_some (p := fun q : RawVar × Domain A => decide (q.1 = key p)) he)
    have hm : q ∈ pins.map (fun q => (key q.1,q.2)) := List.mem_of_find?_eq_some he
    obtain ⟨r,hmem,rfl⟩ := List.mem_map.mp hm
    rw [assignment,he]
    exact (hr r hmem).symm.trans (congrArg f hq)

private theorem passes_readback {F : Input A} {pins : FineTableNativePins.Pins F} {f : RawVar → Domain A}
    (hf : Passes (atoms F) f) (hr : ∀ p ∈ pins, f (key p.1) = p.2)
    (covers : ∀ p : Pair F, ∃ c, (p,c) ∈ pins) : Passes (atoms F) (readback pins) := by
  have hagree (p : S × Nat) (hp : p ∈ tags (atoms F)) (q : S × Nat) (hq : q ∈ tags (atoms F)) :
      readback pins (p.2,q.2) = f (p.2,q.2) := by
    let k : Pair F := (⟨p,hp⟩,⟨q,hq⟩)
    obtain ⟨c,hc⟩ := covers k
    exact readback_eq hr k c hc
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp q hq
    simpa only [hagree p hp q hq] using hf.typed p hp q hq
  · intro p hp
    simpa only [hagree p hp p hp] using hf.diagonal p hp
  · intro p hp q hq
    simpa only [hagree p hp q hq,hagree q hq p hp] using hf.converse p hp q hq
  · intro p hp q hq r hr
    simpa only [hagree p hp q hq,hagree q hq r hr,hagree p hp r hr] using hf.triangles p hp q hq r hr
  · intro s t L n m ha
    have hp : (s,n) ∈ tags (atoms F) := StandardNetwork.mem_tags ha (by simp [Atom.tags])
    have hq : (t,m) ∈ tags (atoms F) := StandardNetwork.mem_tags ha (by simp [Atom.tags])
    simpa only [hagree (s,n) hp (t,m) hq] using hf.inputs s t L n m ha

variable [DecidableEq S] [∀ s t, Fintype (A.Colour s t)]
variable [∀ s t, DecidableEq (A.Colour s t)]
variable (T : FineTableEffective.Triangles A) (sorts : List S) (C : PaletteEnumeration A)
variable (hasPoint : Bool)

/-- Search under one candidate by solving genuine native networks with
    larger input lists, then verify the completed finite certificate. -/
def validateCandidate (F : Input A) (candidate : Input A → Bool) : Bool :=
  if hasPoint && StandardNetwork.valid F then
    match search (fun pins => candidate (pinInput F pins))
      (fun _ => FineTableEffective.fullDomain sorts C) (pairs F) [] with
    | none => false
    | some pins => (raw (atoms F)).eval (FineTableEffective.sem T) (readback pins)
  else false

/-- Soundness is independent of every answer made by the candidate. -/
theorem validateCandidate_sound (hT : FineTableEffective.Exact T)
    (hPoint : hasPoint = true ↔ Nonempty (Sigma X))
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (F : Input A) (candidate : Input A → Bool)
    (h : validateCandidate T sorts C hasPoint F candidate = true) : F ∈ StandardNetwork.problem A := by
  unfold validateCandidate at h
  split at h
  · rename_i he
    have hg : hasPoint = true ∧ StandardNetwork.valid F = true := by simpa only [Bool.and_eq_true] using he
    let : Nonempty (Sigma X) := hPoint.mp hg.1
    apply (StandardNetwork.problem_iff_valid F).mpr
    refine ⟨hg.2,(StandardCertificate.raw_correct _ ((StandardNetwork.valid_iff F).mp hg.2).2 hn).mp ?_⟩
    split at h
    · simp at h
    · rename_i pins _
      rw [FineTableEffective.sem_eq T hT] at h
      exact ⟨readback pins,h⟩
  · simp at h

private def Good (F : Input A) (a : Pair F → Domain A) : Prop :=
  ∃ f : RawVar → Domain A, (raw (atoms F)).eval (StandardCertificate.sem A) f = true ∧
    ∀ p, a p = f (key p)

omit [∀ s t, Fintype (A.Colour s t)] in
private theorem ask_correct [Nonempty (Sigma X)] (F : Input A) (hv : StandardNetwork.valid F = true)
    (hn : ∀ J : S → Type v, TriangleNormal A J) (candidate : Input A → Bool)
    (hc : ∀ F, candidate F = true ↔ F ∈ StandardNetwork.problem A) (pins : FineTableNativePins.Pins F) :
    candidate (pinInput F pins) = true ↔ ∃ a : Pair F → Domain A, Good F a ∧ Respects a pins := by
  rw [hc,FineTableNativePins.pin_query_iff F pins hv hn]
  constructor
  · rintro ⟨f,hf,hpin⟩
    exact ⟨fun p => f (key p),⟨f,hf,fun _ => rfl⟩,hpin⟩
  · rintro ⟨a,⟨f,hf,ha⟩,hpin⟩
    exact ⟨f,hf,fun p hp => (ha p.1).symm.trans (hpin p hp)⟩

/-- A candidate that is correct on native problems is still correct on
    every query made during pinning. Hence it supplies a certificate on
    positive inputs. -/
theorem validateCandidate_complete (hT : FineTableEffective.Exact T) (hs : ∀ s, s ∈ sorts)
    (hPoint : hasPoint = true ↔ Nonempty (Sigma X))
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (F : Input A) (candidate : Input A → Bool)
    (hc : ∀ F, candidate F = true ↔ F ∈ StandardNetwork.problem A)
    (hF : F ∈ StandardNetwork.problem A) : validateCandidate T sorts C hasPoint F candidate = true := by
  have hNonempty : Nonempty (Sigma X) := by
    obtain ⟨_,f,_⟩ := hF
    exact ⟨f 0⟩
  let : Nonempty (Sigma X) := hNonempty
  have hv := ((StandardNetwork.problem_iff_valid F).mp hF).1
  have hbase : candidate (pinInput F []) = true := (hc _).mpr (by simpa [pinInput] using hF)
  have he := ask_correct F hv hn candidate hc
  obtain ⟨pins,hpins⟩ := search_complete he
    (fun a _ p => FineTableEffective.fullDomain_covers sorts C hs (a p))
    (xs := pairs F) ((he []).mp hbase)
  obtain ⟨⟨a,⟨f,hf,ha⟩,hr⟩,_,hcover⟩ := search_sound he hpins
  have hread : Passes (atoms F) (readback pins) := passes_readback
    ((StandardCertificate.raw_eval_iff (atoms F) f).mp hf)
    (fun p hp => (ha p.1).symm.trans (hr p hp))
    (fun p => hcover p (FineTableNativePins.mem_pairs F p))
  have hy : (raw (atoms F)).eval (FineTableEffective.sem T) (readback pins) = true := by
    rw [FineTableEffective.sem_eq T hT]
    exact (StandardCertificate.raw_eval_iff (atoms F) (readback pins)).mpr hread
  simp [validateCandidate,hPoint.mpr hNonempty,hv,hpins,hy]

def validateFamily (F : Input A) (candidates : List (Input A → Bool)) : Bool :=
  candidates.any (validateCandidate T sorts C hasPoint F)

theorem validateFamily_iff (hT : FineTableEffective.Exact T) (hs : ∀ s, s ∈ sorts)
    (hPoint : hasPoint = true ↔ Nonempty (Sigma X)) (hn : ∀ J : S → Type v, TriangleNormal A J)
    (candidates : List (Input A → Bool))
    (coverage : ∃ q ∈ candidates, ∀ F, q F = true ↔ F ∈ StandardNetwork.problem A) (F : Input A) :
    validateFamily T sorts C hasPoint F candidates = true ↔ F ∈ StandardNetwork.problem A := by
  constructor
  · intro h
    obtain ⟨q,_,hq⟩ := List.any_eq_true.mp h
    exact validateCandidate_sound T sorts C hasPoint hT hPoint hn F q hq
  · intro hF
    obtain ⟨q,hq,hc⟩ := coverage
    exact List.any_eq_true.mpr ⟨q,hq,validateCandidate_complete T sorts C hasPoint hT hs hPoint hn F q hc hF⟩

section Runtime

private theorem search_relabel {V W D : Type} (erase : V → W) (domain : W → List D)
    (ask : FiniteCSPWitnessSearch.Pins V D → Bool) (ask' : FiniteCSPWitnessSearch.Pins W D → Bool)
    (hask : ∀ pins, ask' (pins.map (Prod.map erase id)) = ask pins)
    (xs : List V) (pins : FiniteCSPWitnessSearch.Pins V D) :
    search ask' domain (xs.map erase) (pins.map (Prod.map erase id)) =
      (search ask (domain ∘ erase) xs pins).map (List.map (Prod.map erase id)) := by
  induction xs generalizing pins with
  | nil =>
    simp only [List.map_nil,search,hask]
    cases ask pins <;> rfl
  | cons x xs ih =>
    have he (v : D) : ask' ((erase x,v) :: pins.map (Prod.map erase id)) = ask ((x,v) :: pins) :=
      hask ((x,v) :: pins)
    simp only [List.map_cons,search,Function.comp_apply,he]
    cases h : (domain (erase x)).find? (fun v => ask ((x,v) :: pins)) with
    | none => rfl
    | some v => exact ih ((x,v) :: pins)

/-- The runtime carries plain pairs of native names, with no membership
    predicates in its input or state. -/
def readbackRaw (pins : RawPins A) : RawVar → Domain A :=
  assignment none (pins.map fun p => (rawKey p.1,p.2))

omit [DecidableEq S] [∀ s t, Fintype (A.Colour s t)]
    [∀ s t, DecidableEq (A.Colour s t)] in
theorem readback_erase (F : Input A) (pins : FineTableNativePins.Pins F) : readbackRaw (erasePins pins) = readback pins := by
  simp [readbackRaw,readback,erasePins,key,List.map_map,Function.comp_def]

def validateCandidateRaw (F : Input A) (candidate : Input A → Bool) : Bool :=
  if hasPoint && StandardNetwork.valid F then
    match search (fun pins => candidate (pinInputRaw F pins))
      (fun _ => FineTableEffective.fullDomain sorts C) (rawPairs F) [] with
    | none => false
    | some pins => (raw (atoms F)).eval (FineTableEffective.sem T) (readbackRaw pins)
  else false

/-- Erasing the membership proofs does not change validation or the sequence
    of queries. In particular the runtime uses the same singleton lists. -/
theorem validateCandidateRaw_eq (F : Input A) (candidate : Input A → Bool) :
    validateCandidateRaw T sorts C hasPoint F candidate = validateCandidate T sorts C hasPoint F candidate := by
  let D := FineTableEffective.fullDomain sorts C
  have hs : (search (fun pins => candidate (pinInput F pins)) (fun _ => D) (pairs F) []).map erasePins =
      search (fun pins => candidate (pinInputRaw F pins)) (fun _ => D) (rawPairs F) [] := by
    symm
    change (search (fun pins => candidate (pinInputRaw F pins)) (fun _ => D) (rawPairs F) []) =
      (search (fun pins => candidate (pinInput F pins)) (fun _ => D) (pairs F) []).map
        (List.map (Prod.map (rawPair (F := F)) id))
    simpa only [FineTableNativePins.map_pairs,List.map_nil,Function.comp_def] using
      search_relabel (rawPair (F := F)) (fun _ => D) (fun pins => candidate (pinInput F pins))
        (fun pins => candidate (pinInputRaw F pins))
        (fun p => congrArg candidate (FineTableNativePins.pinInput_erase F p)) (pairs F) []
  unfold validateCandidateRaw validateCandidate
  split
  · change (match search (fun pins => candidate (pinInputRaw F pins)) (fun _ => D) (rawPairs F) [] with
      | none => false
      | some pins => (raw (atoms F)).eval (FineTableEffective.sem T) (readbackRaw pins)) =
      (match search (fun pins => candidate (pinInput F pins)) (fun _ => D) (pairs F) [] with
      | none => false
      | some pins => (raw (atoms F)).eval (FineTableEffective.sem T) (readback pins))
    rw [← hs]
    cases search (fun pins => candidate (pinInput F pins)) (fun _ => D) (pairs F) [] with
    | none => rfl
    | some pins => simp only [Option.map_some,readback_erase F pins]
  · rfl

def validateFamilyRaw (F : Input A) (candidates : List (Input A → Bool)) : Bool :=
  candidates.any (validateCandidateRaw T sorts C hasPoint F)

theorem validateFamilyRaw_eq (F : Input A) (candidates : List (Input A → Bool)) :
    validateFamilyRaw T sorts C hasPoint F candidates = validateFamily T sorts C hasPoint F candidates := by
  have h : validateCandidateRaw T sorts C hasPoint F = validateCandidate T sorts C hasPoint F :=
    funext (validateCandidateRaw_eq T sorts C hasPoint F)
  simp only [validateFamilyRaw,validateFamily,h]

theorem validateFamilyRaw_sound (hT : FineTableEffective.Exact T)
    (hPoint : hasPoint = true ↔ Nonempty (Sigma X)) (hn : ∀ J : S → Type v, TriangleNormal A J)
    (F : Input A) (candidates : List (Input A → Bool))
    (h : validateFamilyRaw T sorts C hasPoint F candidates = true) : F ∈ StandardNetwork.problem A := by
  obtain ⟨q,_,hq⟩ := List.any_eq_true.mp h
  rw [validateCandidateRaw_eq] at hq
  exact validateCandidate_sound T sorts C hasPoint hT hPoint hn F q hq

theorem validateFamilyRaw_iff (hT : FineTableEffective.Exact T) (hs : ∀ s, s ∈ sorts)
    (hPoint : hasPoint = true ↔ Nonempty (Sigma X)) (hn : ∀ J : S → Type v, TriangleNormal A J)
    (candidates : List (Input A → Bool))
    (coverage : ∃ q ∈ candidates, ∀ F, q F = true ↔ F ∈ StandardNetwork.problem A) (F : Input A) :
    validateFamilyRaw T sorts C hasPoint F candidates = true ↔ F ∈ StandardNetwork.problem A := by
  rw [validateFamilyRaw_eq]
  exact validateFamily_iff T sorts C hasPoint hT hs hPoint hn candidates coverage F

/-- Under the coverage guarantee, a missed positive input gives finite
    evidence for hardness of the native problem. -/
theorem np_complete_of_missed [Fintype S] (hT : FineTableEffective.Exact T) (hs : ∀ s, s ∈ sorts)
    (hPoint : hasPoint = true ↔ Nonempty (Sigma X)) (hn : ∀ J : S → Type v, TriangleNormal A J)
    (candidates : List (Input A → Bool))
    (coverage : (¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) →
      ∃ q ∈ candidates, ∀ F, q F = true ↔ F ∈ StandardNetwork.problem A)
    (F : Input A) (hF : F ∈ StandardNetwork.problem A)
    (hMiss : validateFamilyRaw T sorts C hasPoint F candidates = false) :
    NPComplete (StandardNetwork.encoding A) (StandardNetwork.problem A) := by
  refine ⟨StandardCertificateTime.mem_NP A hn, ?_⟩
  by_contra hnHard
  have hy := (validateFamilyRaw_iff T sorts C hasPoint hT hs hPoint hn candidates
    (coverage hnHard) F).mpr hF
  exact Bool.false_ne_true (hMiss.symm.trans hy)

end Runtime

end NspFormalization.FineTableCandidateValidation
