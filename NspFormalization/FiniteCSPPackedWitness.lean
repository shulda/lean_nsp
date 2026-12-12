import NspFormalization.FiniteCSPPackedListsRestrict
import NspFormalization.FiniteCSPWitnessSearch

namespace NspFormalization.FiniteCSPPackedLists

open FiniteCSPThreeMinimal FiniteCSPRetraction FiniteCSPWitnessSearch

universe u v w
variable {A : Type u} {V : Type v} {K : Type w} {scope : K → Finset V}

abbrev PackedProblem (V : Type v) (A : Type u) := DomainList V A × Bank V A

variable [DecidableEq A] [DecidableEq V]

/-- Apply the requested unary pins by filtering the complete domain lists. Conflicting pins
empty the domain and pins outside its original values also empty it. -/
def pinDomainList (pins : FiniteCSPWitnessSearch.Pins V A) (domains : DomainList V A) : DomainList V A :=
  domains.map fun d => (d.1, d.2.filter fun b => pins.all fun p => decide (p.1 = d.1 → p.2 = b))

def pinProblem (pins : FiniteCSPWitnessSearch.Pins V A) (problem : PackedProblem V A) : PackedProblem V A :=
  let domains := pinDomainList pins problem.1
  (domains, restrictBank domains problem.2)

theorem pinDomainList_models (pins : FiniteCSPWitnessSearch.Pins V A) {D : V → Finset A} {domains : DomainList V A}
    (hd : DomainModels D domains) : DomainModels (pinDomains D pins) (pinDomainList pins domains) := by
  constructor
  · intro x
    obtain ⟨l, hl⟩ := hd.1 x
    exact ⟨_, List.mem_map.mpr ⟨(x, l), hl, rfl⟩⟩
  · intro x l hl
    obtain ⟨⟨y, ys⟩, hy, he⟩ := List.mem_map.mp hl
    obtain rfl : y = x := congrArg Prod.fst he
    obtain rfl : ys.filter (fun b => pins.all fun p => decide (p.1 = y → p.2 = b)) = l := congrArg Prod.snd he
    ext b
    have hb : b ∈ ys ↔ b ∈ D y := List.mem_toFinset.symm.trans (by rw [hd.2 y ys hy])
    simp [pinDomains, hb]

theorem pinProblem_refines (pins : FiniteCSPWitnessSearch.Pins V A) {D : V → Finset A} {rows : Tables A scope}
    {problem : PackedProblem V A} (hd : DomainModels D problem.1) (hb : BankModels rows problem.2) :
    DomainModels (pinDomains D pins) (pinProblem pins problem).1 ∧
      BankModels (restrictValues (pinDomains D pins) rows) (pinProblem pins problem).2 :=
  ⟨pinDomainList_models pins hd, restrictBank_refines (pinDomainList_models pins hd) hb⟩

/-- Lift the Boolean solver for packed problems to the existing search-to-decision algorithm. -/
def findPackedWitness (solve : PackedProblem V A → Bool) (alphabet : List A) (problem : PackedProblem V A)
    (vars : List V) (pins : FiniteCSPWitnessSearch.Pins V A) : Option (FiniteCSPWitnessSearch.Pins V A) :=
  search (fun p => solve (pinProblem p problem)) (fun _ => alphabet) vars pins

theorem findPackedWitness_spec (solve : PackedProblem V A → Bool) (alphabet : List A)
    {D : V → Finset A} {rows : Tables A scope} {problem : PackedProblem V A}
    {vars : List V} {pins : FiniteCSPWitnessSearch.Pins V A} (hvalues : ∀ x a, a ∈ D x → a ∈ alphabet)
    (hsolve : ∀ p : FiniteCSPWitnessSearch.Pins V A, solve (pinProblem p problem) = true ↔
      ∃ a, DomainSolution (pinDomains D p) (restrictValues (pinDomains D p) rows) a) :
    (∀ result, findPackedWitness solve alphabet problem vars pins = some result →
      (∃ a, DomainSolution D rows a ∧ Respects a result) ∧
      (∀ p ∈ pins, p ∈ result) ∧ (∀ x ∈ vars, ∃ b, (x, b) ∈ result)) ∧
    ((∃ result, findPackedWitness solve alphabet problem vars pins = some result) ↔
      ∃ a, DomainSolution D rows a ∧ Respects a pins) := by
  let ask := fun p => solve (pinProblem p problem)
  have hask (p : FiniteCSPWitnessSearch.Pins V A) : ask p = true ↔ ∃ a, DomainSolution D rows a ∧ Respects a p := by
    simpa [ask, domainSolution_pin_iff] using hsolve p
  have hsound (result : FiniteCSPWitnessSearch.Pins V A) (h : findPackedWitness solve alphabet problem vars pins = some result) :
      (∃ a, DomainSolution D rows a ∧ Respects a result) ∧
        (∀ p ∈ pins, p ∈ result) ∧ (∀ x ∈ vars, ∃ b, (x, b) ∈ result) := search_sound hask h
  refine ⟨hsound, ?_, ?_⟩
  · rintro ⟨result, hr⟩
    obtain ⟨⟨a, ha, hp⟩, hincl, _⟩ := hsound result hr
    exact ⟨a, ha, fun p hp' => hp p (hincl p hp')⟩
  · exact search_complete (xs := vars) hask (fun a ha x => hvalues x (a x) (ha.2 x))

/-- Read the returned assignment when the variable list covers the domain of the problem. -/
theorem findPackedWitness_assignment (solve : PackedProblem V A → Bool) (alphabet : List A)
    {D : V → Finset A} {rows : Tables A scope} {problem : PackedProblem V A}
    {vars : List V} {pins result : FiniteCSPWitnessSearch.Pins V A} (fallback : A) (hvars : ∀ x, x ∈ vars)
    (hsolve : ∀ p : FiniteCSPWitnessSearch.Pins V A, solve (pinProblem p problem) = true ↔
      ∃ a, DomainSolution (pinDomains D p) (restrictValues (pinDomains D p) rows) a)
    (hr : findPackedWitness solve alphabet problem vars pins = some result) :
    DomainSolution D rows (assignment fallback result) ∧ Respects (assignment fallback result) pins := by
  have hask (p : FiniteCSPWitnessSearch.Pins V A) : solve (pinProblem p problem) = true ↔
      ∃ a, DomainSolution D rows a ∧ Respects a p := by
    simpa [domainSolution_pin_iff] using hsolve p
  exact search_assignment hask fallback hvars hr

end NspFormalization.FiniteCSPPackedLists
