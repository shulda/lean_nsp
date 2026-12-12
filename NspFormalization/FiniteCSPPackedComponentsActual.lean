import NspFormalization.FiniteCSPPackedComponents
import NspFormalization.FiniteCSPDomainTests

namespace NspFormalization.FiniteCSPPackedLists

open BulatovComponents Cslib.Logic FiniteCSPThreeMinimal FiniteCSPCenteredCopies
open FiniteCSPComponentSelection FiniteCSPConsistentDomains FiniteCSPDomainTests
open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3 indexed)

universe u v k
variable {A : Type u} {V : Type v} {K : Type k} {scope : K → Finset V}
variable [DecidableEq A] [DecidableEq V]
variable {w : A → A → A → A}

private theorem terminalList_models {D : Finset A} {l : List A} (hsub : l.toFinset ⊆ D) (a : A) :
    a ∈ l ↔ a ∈ Subtype.val '' {b : D | b.val ∈ l.toFinset} := by
  constructor
  · intro h
    have hl := List.mem_toFinset.mpr h
    exact ⟨⟨a,hsub hl⟩,hl,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    exact List.mem_toFinset.mp hb

omit [DecidableEq V] in
/-- The actual-domain reachability decoder provides precisely the candidates
    required by the packed greedy selection. -/
theorem terminalCandidates_models (alphabet : List A) (hA : ∀ a, a ∈ alphabet)
    (hc : Term.Conservative w) {D : V → Finset A} {domains : DomainList V A}
    (hd : DomainModels D domains) : ComponentCandidates hc D domains (terminalCandidates alphabet w) := by
  intro x l hl
  refine ⟨?_,?_⟩
  · intro c hm
    obtain ⟨hsub,hT⟩ := terminalCandidates_sound alphabet hA hc (hd.2 x l hl) hm
    exact ⟨{b : D x | b.val ∈ c.toFinset},hT,terminalList_models hsub⟩
  · intro E hE
    obtain ⟨c,hm,he⟩ := terminalCandidates_complete alphabet hA hc (hd.2 x l hl) hE
    have hs := (terminalCandidates_sound alphabet hA hc (hd.2 x l hl) hm).1
    exact ⟨c,hm,fun a => he ▸ terminalList_models hs a⟩

variable [Fintype A] [Fintype V] [DecidableEq K] [Fintype K]

/-- Select the actual terminal components of the live domains of a prepared
    bank, and keep a row in every table compatible with the selection. -/
theorem selectPreparedComponents_correct (alphabet : List A) (hA : ∀ a, a ∈ alphabet)
    (hc : Term.Conservative w) (hw : WNU3 w) (D : V → Finset A)
    (rows : Tables A scope) (hop : ∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k))))
    {bank : Bank V A} (hb : BankModels (prepare D rows) bank)
    {domains : DomainList V A} (hd : DomainModels (liveDomain (prepare D rows)) domains)
    (hne : ∀ k, (prepare D rows k).Nonempty) :
    let T := prepare D rows
    let L := liveDomain T
    ∃ out E, selectComponents (terminalCandidates alphabet w) bank domains [] = some out ∧
      DomainModels E out ∧
      (∀ x, E x ⊆ L x ∧ IsTerminalComponent (domainOp hc (L x : Set A)) {a | a.val ∈ E x}) ∧
      ∀ k, ∃ a ∈ T k, ∀ j, a j ∈ E j.val := by
  let T := prepare D rows
  let L := liveDomain T
  have hstable : Supported T := threeMinimal_supported _
  have hrows : Respects (fun x => (L x : Set A)) T :=
    fun k a ha j => (mem_liveDomain_iff hstable k j (a j)).mpr ⟨a,ha,rfl⟩
  have hpoly : ∀ k, IsPolymorphism (indexed w) (T k : Set (Tuple A (withSmall (withDomains scope) k))) := by
    refine prepare_preserves D hop ?_
    intro xs
    rcases hc (xs 0) (xs 1) (xs 2) with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  exact selectComponents_correct hc hw (withSmall_covers _) hstable hrows
    (fun x _ hb => partial_of_liveDomain hstable x hb) hpoly hne hb hd
    (terminalCandidates_models alphabet hA hc hd)

end NspFormalization.FiniteCSPPackedLists
