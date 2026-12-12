import NspFormalization.FiniteCSPStrandAssembly
import NspFormalization.FiniteCSPMarotiStep

namespace NspFormalization.FiniteCSPStrandStep

open Cslib.Logic FiniteCSPThreeMinimal FiniteCSPRetraction FiniteCSPStrandExclusion
open FiniteCSPComponentSelection (domainOp)
open FiniteCSPStrandAssembly (selected_solution_iff_strands)
open FiniteCSPMarotiStep (StepSpec Result)
open FiniteTermTheorem (Term)
open StandardLeafTable (indexed WNU3)
open BulatovComponents (IsTerminalComponent)

universe u v w
variable {A : Type u} {V : Type v} {K : Type w} {scope : K → Finset V}
variable [DecidableEq A] [DecidableEq V]

/-- Solve the selected strand instances. An unsuccessful strand forces
    removal of its chosen values from the original domains. -/
def step (domain chosen : V → Finset A) (strand : V → Finset V) (vars : List V)
    (solve : V → Bool) : Result A V :=
  match vars.find? (fun x => !solve x) with
  | none => .accept
  | some x => .narrow (excludedDomains chosen domain (strand x))

variable [Fintype V]

theorem step_correct {w : A → A → A → A} (hc : Term.Conservative w) (hw : WNU3 w)
    (domain chosen : V → Finset A) (rows : Tables A scope)
    (hop : ∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k))))
    (hdom : ∀ k a, a ∈ rows k → ∀ j : scope k, a j ∈ domain j.val)
    (hproj : ∀ k (j : scope k) (b : domain j.val), ∃ a ∈ rows k, a j = b.val)
    (hC : ∀ x, IsTerminalComponent (domainOp hc (domain x : Set A)) {a | a.val ∈ chosen x})
    (hne : ∀ k, ∃ a ∈ rows k, ∀ j : scope k, a j ∈ chosen j.val)
    (strand : V → Finset V) (hs : ∀ x y, y ∈ strand x ↔ Reach rows chosen x y)
    (vars : List V) (hv : ∀ x, x ∈ vars) (solve : V → Bool)
    (hsolve : ∀ x, solve x = true ↔ ∃ g, DomainSolution (strandDomains chosen domain (strand x))
      (strandTables rows chosen domain (strand x)) g) :
    StepSpec domain rows (step domain chosen strand vars solve) := by
  cases hfind : vars.find? (fun x => !solve x) with
  | none =>
    have he (x : V) : solve x = true := by
      simpa using List.find?_eq_none.mp hfind x (hv x)
    obtain ⟨a,ha,_⟩ :=
      (selected_solution_iff_strands domain rows chosen hc hw hop hdom hproj hC hne strand hs).mpr
        (fun x => (hsolve x).mp (he x))
    simpa only [step,hfind,StepSpec] using (show ∃ a, DomainSolution domain rows a from ⟨a,ha⟩)
  | some x =>
    simp only [step,hfind,StepSpec]
    have hfalse : solve x = false := by
      simpa using List.find?_some (p := fun x => !solve x) hfind
    have hu : ¬ ∃ g, DomainSolution (strandDomains chosen domain (strand x))
        (strandTables rows chosen domain (strand x)) g :=
      fun h => Bool.false_ne_true (hfalse.symm.trans ((hsolve x).mpr h))
    have hconnected := isStrand_connected rows chosen (keep := strand x) ⟨x,hs x⟩
    obtain ⟨b,hb⟩ := (hC x).nonempty
    exact ⟨excludedDomains_subset chosen domain (strand x),
      excluded_domainMass_lt chosen domain (strand x)
        ⟨x,(hs x x).mpr .refl,b.val,Finset.mem_inter.mpr ⟨b.property,hb⟩⟩,
      exists_congr (excluded_solution_iff rows chosen domain (strand x) hconnected hu)⟩

end NspFormalization.FiniteCSPStrandStep
