import NspFormalization.FineTableEffective
import NspFormalization.FiniteCSPWitnessSearch

namespace NspFormalization.FineTablePromiseValidation

open Cslib.Complexity Cslib.Logic.PL
open FiniteCSPWitnessSearch (Respects search search_complete search_sound assignment)

universe v

section Verification

variable {D R : Type}
variable (arity : R → Nat) (sem : R → List D → Bool) (values : List D) (fallback : D)

def occurringNames (F : CSP R Nat) : List Nat := F.flatMap Constraint.scope

/-- Use a proposed decision oracle to pin the values of a certificate.
    Test the whole certificate before trusting any oracle answer. -/
def validate (F : CSP R Nat) (ask : FiniteCSPWitnessSearch.Pins Nat D → Bool) : Bool :=
  F.validArity arity &&
    match search ask (fun _ => values) (occurringNames F) [] with
    | none => false
    | some pins => F.eval sem (assignment fallback pins)

/-- Soundness needs no assumption on a candidate oracle. -/
theorem validate_sound (F : CSP R Nat) (ask : FiniteCSPWitnessSearch.Pins Nat D → Bool)
    (h : validate arity sem values fallback F ask = true) : F ∈ ExactCSPSAT D arity sem := by
  simp only [validate, Bool.and_eq_true] at h
  obtain ⟨hw,hp⟩ := h
  rw [ExactCSPSAT.mem_iff]
  refine ⟨by rwa [← CSP.validArity_eq_true_iff], ?_⟩
  cases he : search ask (fun _ => values) (occurringNames F) [] with
  | none => simp [he] at hp
  | some pins => exact ⟨assignment fallback pins,by simpa only [he] using hp⟩

/-- The correctness required of the good candidate concerns the very same
    instance with every tuple of additional pins. -/
def Correct (F : CSP R Nat) (ask : FiniteCSPWitnessSearch.Pins Nat D → Bool) : Prop :=
  ∀ pins, ask pins = true ↔ ∃ a : Nat → D, F.eval sem a = true ∧ Respects a pins

theorem validate_complete (F : CSP R Nat) (ask : FiniteCSPWitnessSearch.Pins Nat D → Bool)
    (covers : ∀ a, a ∈ values) (hask : Correct sem F ask) (hF : F ∈ ExactCSPSAT D arity sem) :
    validate arity sem values fallback F ask = true := by
  rw [ExactCSPSAT.mem_iff] at hF
  obtain ⟨hw,a,ha⟩ := hF
  obtain ⟨pins,hpins⟩ := search_complete hask (fun a _ x => covers (a x))
    (xs := occurringNames F) (pins := []) ⟨a,ha,by simp [Respects]⟩
  obtain ⟨⟨a',ha',hr⟩,_,hx⟩ := search_sound hask hpins
  have hAgree (x : Nat) (h : x ∈ occurringNames F) : assignment fallback pins x = a' x := by
    obtain ⟨b,hb⟩ := hx x h
    cases hfind : pins.find? (fun p => decide (p.1 = x)) with
    | none => exact ((List.find?_eq_none.mp hfind) (x,b) hb (by simp)).elim
    | some p =>
      have hp : p.1 = x :=
        of_decide_eq_true (List.find?_some (p := fun p : Nat × D => decide (p.1 = x)) hfind)
      rw [assignment,hfind]
      exact (hr p (List.mem_of_find?_eq_some hfind)).symm.trans (congrArg a' hp)
  have he : F.eval sem (assignment fallback pins) = true := by
    rw [CSP.eval, List.all_eq_true] at ha' ⊢
    intro c hc
    change sem c.rel (c.scope.map (assignment fallback pins)) = true
    rw [List.map_congr_left (fun x hx => hAgree x (List.mem_flatMap.mpr ⟨c,hc,hx⟩))]
    exact ha' c hc
  have valid : F.validArity arity = true := by rwa [CSP.validArity_eq_true_iff]
  simp [validate,valid,hpins,he]

/-- Accept from a finite family if some candidate yields a verified certificate. -/
def validateCandidates (F : CSP R Nat) (candidates : List (FiniteCSPWitnessSearch.Pins Nat D → Bool)) : Bool :=
  candidates.any (validate arity sem values fallback F)

theorem validateCandidates_sound (F : CSP R Nat) (candidates : List (FiniteCSPWitnessSearch.Pins Nat D → Bool))
    (h : validateCandidates arity sem values fallback F candidates = true) :
    F ∈ ExactCSPSAT D arity sem := by
  obtain ⟨ask,_,hask⟩ := List.any_eq_true.mp h
  exact validate_sound arity sem values fallback F ask hask

theorem validateCandidates_complete (F : CSP R Nat) (candidates : List (FiniteCSPWitnessSearch.Pins Nat D → Bool))
    (covers : ∀ a, a ∈ values) (h : ∃ ask ∈ candidates, Correct sem F ask)
    (hF : F ∈ ExactCSPSAT D arity sem) :
    validateCandidates arity sem values fallback F candidates = true := by
  obtain ⟨ask,hm,hask⟩ := h
  exact List.any_eq_true.mpr ⟨ask,hm,validate_complete arity sem values fallback F ask covers hask hF⟩

end Verification

section Native

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable [Fintype S] [DecidableEq S] [∀ s t, Fintype (A.Colour s t)]
variable [∀ s t, DecidableEq (A.Colour s t)]
variable (T : FineTableEffective.Triangles A) (sorts : List S) (C : PaletteEnumeration A) (hasPoint : Bool)

/-- Verify a candidate's answer on the native network via the existing fine
    certificate compiler and the effective finite certificate relations. -/
def nativeValidate (F : CSP (StandardNetwork.Rel A) Nat)
    (candidates : List (FiniteCSPWitnessSearch.Pins Nat (StandardCertificate.Domain A) → Bool)) : Bool :=
  validateCandidates (StandardCertificate.arity A) (FineTableEffective.sem T) (FineTableEffective.fullDomain sorts C) none
    (StandardCertificate.compileTotal hasPoint F) candidates

theorem nativeValidate_sound (hT : FineTableEffective.Exact T)
    (hPoint : hasPoint = true ↔ Nonempty (Sigma X))
    (normal : ∀ F : S → Type v, TriangleNormal A F)
    (F : CSP (StandardNetwork.Rel A) Nat)
    (candidates : List (FiniteCSPWitnessSearch.Pins Nat (StandardCertificate.Domain A) → Bool))
    (h : nativeValidate T sorts C hasPoint F candidates = true) : F ∈ StandardNetwork.problem A := by
  have hsem := FineTableEffective.sem_eq T hT
  have hc := validateCandidates_sound _ _ _ _ _ _ h
  rw [hsem] at hc
  exact (StandardCertificate.compileTotal_correct hasPoint hPoint normal F).mp hc

theorem nativeValidate_complete (hT : FineTableEffective.Exact T) (hs : ∀ s, s ∈ sorts)
    (hPoint : hasPoint = true ↔ Nonempty (Sigma X))
    (normal : ∀ F : S → Type v, TriangleNormal A F)
    (F : CSP (StandardNetwork.Rel A) Nat)
    (candidates : List (FiniteCSPWitnessSearch.Pins Nat (StandardCertificate.Domain A) → Bool))
    (h : ∃ ask ∈ candidates, Correct (FineTableEffective.sem T) (StandardCertificate.compileTotal hasPoint F) ask)
    (hF : F ∈ StandardNetwork.problem A) : nativeValidate T sorts C hasPoint F candidates = true := by
  apply validateCandidates_complete _ _ _ _ _ _ (FineTableEffective.fullDomain_covers sorts C hs) h
  rw [FineTableEffective.sem_eq T hT]
  exact (StandardCertificate.compileTotal_correct hasPoint hPoint normal F).mpr hF

/-- A missed positive instance certifies hardness if the family includes a
    correct candidate in every nonhard template. -/
theorem np_complete_of_missed (hT : FineTableEffective.Exact T) (hs : ∀ s, s ∈ sorts)
    (hPoint : hasPoint = true ↔ Nonempty (Sigma X))
    (normal : ∀ F : S → Type v, TriangleNormal A F)
    (F : CSP (StandardNetwork.Rel A) Nat)
    (candidates : List (FiniteCSPWitnessSearch.Pins Nat (StandardCertificate.Domain A) → Bool))
    (coverage : (¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) →
      ∃ ask ∈ candidates,
        Correct (FineTableEffective.sem T) (StandardCertificate.compileTotal hasPoint F) ask)
    (hF : F ∈ StandardNetwork.problem A)
    (hMiss : nativeValidate T sorts C hasPoint F candidates = false) :
    NPComplete (StandardNetwork.encoding A) (StandardNetwork.problem A) := by
  refine ⟨StandardCertificateTime.mem_NP A normal, ?_⟩
  by_contra hn
  have hYes := nativeValidate_complete T sorts C hasPoint hT hs hPoint normal F candidates (coverage hn) hF
  exact Bool.false_ne_true (hMiss.symm.trans hYes)

end Native

end NspFormalization.FineTablePromiseValidation
