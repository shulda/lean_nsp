import NspFormalization.FiniteCSPConsistentDomains
import NspFormalization.FiniteCSPComponentCompletion
import NspFormalization.FiniteCSPMarotiStep

namespace NspFormalization.FiniteCSPPreparedStep

open FiniteCSPThreeMinimal FiniteCSPRetraction FiniteCSPConsistentDomains
open FiniteCSPMarotiStep (StepSpec Result)
open Cslib.Logic
open FiniteCSPComponentSelection (complete_components domainOp SupportedOn)
open BulatovComponents (IsTerminalComponent)
open FiniteTermTheorem (Term)
open StandardLeafTable (indexed WNU3)

universe u v w
variable {A : Type u} {V : Type v} {K : Type w} {scope : K → Finset V}
variable [DecidableEq A]

private theorem solution_shrink_iff {D E : V → Finset A} (h : ∀ x, E x ⊆ D x)
    (rows : Tables A scope) (a : V → A) :
    DomainSolution E (restrictValues E rows) a ↔ DomainSolution D rows a ∧ ∀ x, a x ∈ E x := by
  constructor
  · intro hs
    exact ⟨⟨fun k => (Finset.mem_filter.mp (hs.1 k)).1,fun x => h x (hs.2 x)⟩,hs.2⟩
  · rintro ⟨hs,he⟩
    exact ⟨fun k => Finset.mem_filter.mpr ⟨hs.1 k,fun x => he x.val⟩,he⟩

variable [DecidableEq V] [DecidableEq K] [Fintype A] [Fintype V] [Fintype K]

/-- A step may analyze the normalized tables but iterate on restrictions of
    the source tables. Normalization preserves each assignment's validity. -/
theorem stepSpec_of_prepare (D : V → Finset A) (rows : Tables A scope) {r : Result A V}
    (h : StepSpec (liveDomain (prepare D rows)) (prepare D rows) r) : StepSpec D rows r := by
  cases r with
  | accept =>
    obtain ⟨a,ha⟩ := h
    exact ⟨a,(prepare_solution_iff D rows a).mp ha⟩
  | reject =>
    rintro ⟨a,ha⟩
    exact h ⟨a,(prepare_solution_iff D rows a).mpr ha⟩
  | narrow E =>
    obtain ⟨hsub,hlt,he⟩ := h
    have hlive := prepare_liveDomain_subset D rows
    have hED (x : V) := (hsub x).trans (hlive x)
    have hmass : domainMass (liveDomain (prepare D rows)) ≤ domainMass D :=
      Finset.sum_le_sum fun x _ => Finset.card_le_card (hlive x)
    refine ⟨hED,hlt.trans_le hmass,?_⟩
    have hE (a : V → A) : DomainSolution E (restrictValues E rows) a ↔
        DomainSolution E (restrictValues E (prepare D rows)) a := by
      rw [solution_shrink_iff hED,solution_shrink_iff hsub,prepare_solution_iff]
    exact (exists_congr hE).trans (he.trans (exists_congr (prepare_solution_iff D rows)))

/-- When propagation leaves every table nonempty, its actual live domains
    admit a common choice of terminal components supported by all tables. -/
theorem prepared_components {w : A → A → A → A} (hc : Term.Conservative w) (hw : WNU3 w)
    (D : V → Finset A) (rows : Tables A scope)
    (hop : ∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k))))
    (hn : ∀ k, (prepare D rows k).Nonempty) :
    let E := liveDomain (prepare D rows)
    ∃ C : V → Finset A,
      (∀ x, IsTerminalComponent (domainOp hc (E x : Set A)) {a | a.val ∈ C x}) ∧
      ∀ k, ∃ a ∈ prepare D rows k, ∀ j, a j ∈ C j.val := by
  classical
  let T := prepare D rows
  let E := liveDomain T
  let C₀ (x : V) : Set (E x) := ∅
  have hstable : Supported T := threeMinimal_supported _
  have hrespects : FiniteCSPCenteredCopies.Respects (fun x => (E x : Set A)) T :=
    fun k a ha j => (mem_liveDomain_iff hstable k j (a j)).mpr ⟨a,ha,rfl⟩
  have hpoly : ∀ k, IsPolymorphism (indexed w) (T k : Set (Tuple A (withSmall (withDomains scope) k))) := by
    refine prepare_preserves D hop ?_
    intro xs
    rcases hc (xs 0) (xs 1) (xs 2) with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  have h₀ : SupportedOn T ∅ C₀ := by
    intro k
    obtain ⟨a,ha⟩ := hn k
    exact ⟨a,ha,by simp⟩
  obtain ⟨C,hC,_,hrows⟩ := complete_components hc hw (withSmall_covers _) hstable hrespects
    (fun x _ hb => partial_of_liveDomain hstable x hb) hpoly ∅ C₀ (by simp) h₀
  let chosen (x : V) := ((E x).attach.filter (fun a => a ∈ C x)).image Subtype.val
  have mem_chosen (x : V) (b : A) : b ∈ chosen x ↔ b ∈ Subtype.val '' C x := by
    simp [chosen]
  refine ⟨chosen,fun x => ?_,fun k => ?_⟩
  · have he : {a : E x | a.val ∈ chosen x} = C x := by
      ext b
      change b.val ∈ chosen x ↔ b ∈ C x
      simp [mem_chosen,Set.mem_image,Subtype.val_injective.eq_iff]
    exact he.symm ▸ hC x
  · obtain ⟨a,ha,hpick⟩ := hrows k
    exact ⟨a,ha,fun j => (mem_chosen j.val (a j)).mpr (hpick j)⟩

end NspFormalization.FiniteCSPPreparedStep
