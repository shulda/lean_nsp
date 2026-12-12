import NspFormalization.FiniteCSPPackedWitnessTime
import NspFormalization.FiniteCSPRelationTable

namespace NspFormalization.FiniteCSPWitnessSearch

open Cslib.Complexity Cslib.Logic.PL Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {R V A : Type} [DecidableEq V] [Fintype A] [DecidableEq A]

/-- Check the finite relation tables on the decoded pins. The table lookup
    rejects a constraint of the wrong arity as well as a wrong tuple. -/
noncomputable def checkAssignment (arity : R → Nat) (sem : R → List A → Bool) (fallback : A)
    (F : CSP R V) (pins : Pins V A) : Bool :=
  F.all fun c => FiniteCSPRelationTable.accepts arity sem c.rel (c.scope.map (assignment fallback pins))

theorem checkAssignment_spec (arity : R → Nat) (sem : R → List A → Bool) (fallback : A)
    (F : CSP R V) (pins : Pins V A) : checkAssignment arity sem fallback F pins = true ↔
      F.WellFormed arity ∧ F.eval sem (assignment fallback pins) = true := by
  simp only [checkAssignment, CSP.eval, Constraint.eval, List.all_eq_true, FiniteCSPRelationTable.accepts_iff,
    List.length_map]
  constructor
  · intro h
    exact ⟨fun c hc => (h c hc).1,fun c hc => (h c hc).2⟩
  · rintro ⟨hw,he⟩ c hc
    exact ⟨hw c hc,he c hc⟩

variable [Finite R]

/-- The final certificate test is polynomial for the fixed finite relation
    language, even if an arbitrary oracle produced the pins. -/
theorem checkAssignment_time (eR : R ↪ List Bool) (eV : V ↪ List Bool) (eA : A ↪ List Bool)
    (arity : R → Nat) (sem : R → List A → Bool) (fallback : A) :
    ComputableInPolyTime (fun p : CSP R V × Pins V A => checkAssignment arity sem fallback p.1 p.2)
      (encProd (encCSP eR eV) (encList (encProd eV eA))) encBool := by
  let eF := encCSP eR eV
  let eP := encList (encProd eV eA)
  let eC := encConstraint eR eV
  let eX := encProd eF eP
  let e := encProd eX eC
  unfold checkAssignment
  apply allWithInput (fst eF eP)
  have hc := snd eX eC
  have hscope := encConstraint_scope_polyTime hc
  have hrel := encConstraint_rel_polyTime hc
  have hvalues : ComputableInPolyTime
      (fun p : (CSP R V × Pins V A) × Constraint R V => p.2.scope.map (assignment fallback p.1.2))
      e (encList eA) := by
    apply mapWithInput hscope
    exact (FiniteCSPPackedLists.packedAssignment_time eV eA fallback).comp
      ((fst e eV).fst'.snd'.prod (snd e eV))
  exact (FiniteCSPRelationTable.accepts_time eR eA arity sem).comp (hrel.prod hvalues)

end NspFormalization.FiniteCSPWitnessSearch
