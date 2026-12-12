import NspFormalization.FiniteCSPPackedDriver
import NspFormalization.FiniteCSPPackedMarotiTime
import NspFormalization.FiniteCSPPackedMarotiStepTime

namespace NspFormalization.FiniteCSPPackedMarotiStep

open Cslib.Logic FiniteCSPPackedLists FiniteCSPPackedMaroti FiniteCSPPackedDriver FiniteCSPMarotiLevel
open FiniteCSPRetraction FiniteCSPThreeMinimal FiniteCSPMarotiRows FiniteCSPMarotiCompile FiniteCSPWitnessSearch
open FiniteCSPMarotiPolymorphism FiniteCSPSolverTime
open StandardLeafTable (indexed WNU3)
open FiniteTermTheorem (Term)

variable {A : Type} [DecidableEq A]

/-- The compact case calls the same lower-rank oracle on the direct and padded auxiliary states. -/
def compactAdvance (w : A → A → A → A) (alphabet : List A) (fallback : A) : Advance A := fun solve V _ state =>
  advanceMaroti (binary w) alphabet fallback
    (fun s pin => (paddedDomainList (binary w) alphabet fallback s.1, pinnedBank (binary w) s.1 s.2 pin))
    (solve V) (solve (V × A)) state

variable {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K] [Fintype K] [Fintype A] {scope : K → Finset V}

omit [Fintype V] [Fintype A] in
private theorem restrictBank_arity {domains : DomainList V A} {bank : Bank V A} {n : Nat}
    (h : ∀ t ∈ bank, t.1.length ≤ n) : ∀ t ∈ restrictBank domains bank, t.1.length ≤ n := by
  intro t ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  exact h e he

omit [DecidableEq V] in
private theorem padded_level_le (w : A → A → A → A) (fallback : A) (D : V → Finset A)
    (z : Expanded D) :
    semilatticeLevel w (paddedDomain (binary w) fallback D) ≤ semilatticeLevel w (expandedDomains (binary w) D) := by
  let j (p : V × A) : Expanded D := if h : p.2 ∈ D p.1 then ⟨p.1, ⟨p.2,h⟩⟩ else z
  apply semilatticeLevel_le_of_subsets_or_small j
  intro p
  by_cases hp : p.2 ∈ D p.1
  · left
    have hj : j p = (⟨p.1, ⟨p.2,hp⟩⟩ : Expanded D) := by
      unfold j
      split
      · rfl
      · next h => exact (h hp).elim
    rw [hj]
    simp [paddedDomain,hp,expandedDomains]
  · right
    simp [paddedDomain,hp]

theorem compactAdvance_correct (w : A → A → A → A) (hc : Term.Conservative w) (hw : WNU3 w)
    (alphabet : List A) (hA : ∀ a, a ∈ alphabet) (fallback : A) {n depth : Nat} (hn : 1 ≤ n)
    (solve : Oracle A) (hsolve : OracleCorrectBelow w n depth solve)
    (D : V → Finset A) (rows : Tables A scope) (state : State V A)
    (hd : DomainModels D state.1) (hb : BankModels rows state.2) (hbound : ∀ t ∈ state.2, t.1.length ≤ n)
    (hpoly : ∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k))))
    (hlevel : 0 < semilatticeLevel w D) (hconn : MaximalNonfreeConnected w D) (hrank : branchRank w D ≤ depth) :
    ReactionCorrect D rows (compactAdvance w alphabet fallback solve V state) := by
  have hcon (xs : Fin 3 → A) : ∃ j, indexed w xs = xs j := by
    rcases hc (xs 0) (xs 1) (xs 2) with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  have hf := binary_closed hc D
  have hDirect : solve V (directState (binary w) state) = true ↔ ∃ a,
      DomainSolution (permutationalValues (binary w) D) (restrictValues (permutationalValues (binary w) D) rows) a := by
    have he := directState_refines (binary w) hd hb hf
    exact hsolve V _ _ _ _ he.1 he.2 (restrictBank_arity hbound) (restrictValues_preserves _ hpoly hcon)
      ((branchRank_lt_of_level_lt ((semilatticeLevel_permutationalValues_eq_zero hc hw D).symm ▸ hlevel)).trans_le hrank)
  let compile (s : State V A) (p : V × A) : State (V × A) A :=
    (paddedDomainList (binary w) alphabet fallback s.1, pinnedBank (binary w) s.1 s.2 p)
  have auxCorrect (z : Expanded D) :
      let aux := compile state (z.1, z.2.val)
      let E := paddedDomain (binary w) fallback D
      let T := namedTables (binary w) D rows z.1 z.2
      (∀ a, findAuxWitness alphabet (solve (V × A)) aux = some a →
        DomainSolution E T (assignment fallback a)) ∧
      ((∃ a, findAuxWitness alphabet (solve (V × A)) aux = some a) ↔ ∃ g, DomainSolution E T g) := by
    dsimp only
    let aux := compile state (z.1, z.2.val)
    let E := paddedDomain (binary w) fallback D
    let T := namedTables (binary w) D rows z.1 z.2
    have hD : DomainModels E aux.1 := paddedDomainList_models (binary w) alphabet hA fallback hd
    have hB : BankModels T aux.2 := pinnedBank_refines (binary w) hd hb z.1 z.2
    have hvars (q : V × A) : q ∈ aux.1.map Prod.fst := by
      obtain ⟨s, hs⟩ := hD.1 q
      exact List.mem_map.mpr ⟨(q,s), hs,rfl⟩
    have hw' (k : Key D rows z.1) : IsPolymorphism (indexed w)
        (T k : Set (Tuple A (namedScope D rows z.1 k))) :=
      namedTables_preserves (binary w) D rows z.1 z.2 k (pinnedTables_preserve_wnu hc hw hpoly D z.1 z.2 k)
    have ha_bound : ∀ t ∈ aux.2, t.1.length ≤ n := by
      simpa only [aux, compile, max_eq_right hn] using
        pinnedBank_arity_le (binary w) state.1 state.2 (z.1,z.2.val) n hbound
    have hpin (p : FiniteCSPWitnessSearch.Pins (V × A) A) : solve (V × A) (pinProblem p aux) = true ↔
        ∃ a, DomainSolution (pinDomains E p) (restrictValues (pinDomains E p) T) a := by
      have hp := pinProblem_refines p hD hB
      have hlt : semilatticeLevel w (pinDomains E p) < semilatticeLevel w D :=
        ((semilatticeLevel_mono id (pinDomains_subset E p)).trans (padded_level_le w fallback D z)).trans_lt
          (semilatticeLevel_expanded_lt_of_maximal hc hw D hconn hlevel)
      exact hsolve (V × A) _ _ _ _ hp.1 hp.2 (restrictBank_arity ha_bound)
        (restrictValues_preserves _ hw' hcon) ((branchRank_lt_of_level_lt hlt).trans_le hrank)
    refine ⟨fun p hp => (findPackedWitness_assignment _ alphabet fallback hvars hpin hp).1, ?_⟩
    have hr := findPackedWitness_spec (vars := aux.1.map Prod.fst) (pins := [])
      (solve (V × A)) alphabet (fun _ _ _ => hA _) hpin
    simpa [findAuxWitness, Respects] using hr.2
  change ReactionCorrect D rows (advanceMaroti (binary w) alphabet fallback compile (solve V) (solve (V × A)) state)
  have hSound : ∀ (z : Expanded D), z.2.val ∉ permutationalValues (binary w) D z.1 →
      ∀ p : FiniteCSPWitnessSearch.Pins (V × A) A,
        findAuxWitness alphabet (solve (V × A)) (compile state (z.1,z.2.val)) = some p →
        AuxiliarySolution (binary w) D rows (decoded fallback p) ∧
          Pinned (binary w) D (decoded fallback p) z.1 z.2 := by
    intro z _ p hp
    have he := (auxCorrect z).1 p hp
    exact (pinnedTables_solution_iff D rows (binary w) z.1 z.2 _).mp
      ((padded_solution_iff (binary w) fallback D rows z.1 z.2 _).mp he).1
  have hComplete : ∀ (z : Expanded D), z.2.val ∉ permutationalValues (binary w) D z.1 →
      (∃ g, AuxiliarySolution (binary w) D rows g ∧ Pinned (binary w) D g z.1 z.2) →
      ∃ p, findAuxWitness alphabet (solve (V × A)) (compile state (z.1,z.2.val)) = some p := by
    intro z _ h
    exact (auxCorrect z).2.mpr ((padded_sat_iff (binary w) fallback D rows z.1 z.2).mpr h)
  have hs := advanceMaroti_spec (binary w) alphabet fallback compile (solve V) (solve (V × A)) hd hf
    (rowCompatible_of_wnu hpoly) hDirect hSound hComplete
  rcases h : advanceMaroti (binary w) alphabet fallback compile (solve V) (solve (V × A)) state with ⟨o, s⟩
  cases o <;> simpa only [ReactionCorrect, Sat, h] using hs

section Runtime
open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

omit [Fintype V] in
theorem compactAdvance_time (w : A → A → A → A) (alphabet : List A) (fallback : A)
    (solve : Oracle A) (eV : V ↪ List Bool) (eA : A ↪ List Bool)
    (hDirect : ComputableInPolyTime (solve V) (encState eV eA) encBool)
    (hAux : ComputableInPolyTime (solve (V × A)) (encState (encProd eV eA) eA) encBool) :
    ComputableInPolyTime (compactAdvance w alphabet fallback solve V) (encState eV eA)
      (encReaction (encDomainList eV eA)) := by
  have hf : ComputableInPolyTime (fun p : A × A => binary w p.1 p.2) (encProd eA eA) eA := of_finite _
  exact advanceMaroti_time eV eA (binary w) hf alphabet fallback _
    (pinnedState_time eV eA (binary w) hf alphabet fallback) (solve V) hDirect (solve (V × A)) hAux

end Runtime

end NspFormalization.FiniteCSPPackedMarotiStep
