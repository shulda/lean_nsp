import NspFormalization.FiniteCSPPackedPrepare
import NspFormalization.FiniteCSPPackedComponentsActual
import NspFormalization.FiniteCSPPackedComponentsTime
import NspFormalization.FiniteCSPPackedStrandStep
import NspFormalization.FiniteGMMBaseState

namespace NspFormalization.FiniteCSPPackedAdvance

open Cslib.Logic FiniteCSPPackedLists FiniteCSPPackedDriver FiniteCSPPackedPrepare
open FiniteCSPMarotiLevel FiniteCSPThreeMinimal FiniteCSPConsistentDomains FiniteCSPSolverTime
open FiniteCSPPackedStrandStep FiniteCSPDomainTests
open StandardLeafTable (indexed WNU3)
open FiniteTermTheorem (Term)

variable {A : Type} [DecidableEq A]

/-- The compact-domain backend receives only prepared instances of
    positive level whose largest nonfree domains are connected. -/
def CompactCorrect (w : A → A → A → A) (bound : Nat) (compact : Advance A) : Prop :=
  ∀ (depth : Nat) (lower : Oracle A), OracleCorrectBelow w bound depth lower →
    ∀ (V : Type) [DecidableEq V] [Fintype V] (K : Type) [DecidableEq K] [Fintype K]
      {scope : K → Finset V} (D : V → Finset A) (rows : Tables A scope) (state : State V A),
      DomainModels D state.1 → BankModels rows state.2 → (∀ e ∈ state.2, e.1.length ≤ bound) →
      (∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k)))) →
      (∀ k a, a ∈ rows k → ∀ j : scope k, a j ∈ D j.val) →
      0 < semilatticeLevel w D → MaximalNonfreeConnected w D → branchRank w D ≤ depth →
      ReactionCorrect D rows (compact lower V state)

/-- Dispatch on the live-domain state. The outer caller keeps the original
    bank for the next local domain restriction. -/
def onPrepared (alphabet : List A) (fallback : A) (w : A → A → A → A)
    (base : Oracle A) (compact : Advance A) (lower : Oracle A) (V : Type) [DecidableEq V]
    (state : State V A) : Reaction (DomainList V A) :=
  if hasEmptyTable state.2 then (some false,[])
  else if decide (listLevel alphabet w state.1 = 0) then (some (base V state),[])
  else if maximalConnected alphabet w state.1 then compact lower V state
  else (selectComponents (terminalCandidates alphabet w) state.2 state.1 []).elim
    (some false,[]) (fun chosen => advanceStrands fallback (lower V) chosen state)

def advance (alphabet : List A) (fallback : A) (w : A → A → A → A)
    (base : Oracle A) (compact : Advance A) : Advance A :=
  fun lower V _ s => onPrepared alphabet fallback w base compact lower V (prepareState alphabet s)

variable [Fintype A] [Inhabited A]

noncomputable def gmmBase (eA : A ↪ List Bool) {w : A → A → A → A}
    (hc : Term.Conservative w) (hw : WNU3 w) (bound : Nat) : Oracle A :=
  fun _ _ s => FiniteGMMBaseState.solve eA hc hw bound s

theorem advance_correct (alphabet : List A) (hA : ∀ a, a ∈ alphabet) (fallback : A)
    (eA : A ↪ List Bool) {w : A → A → A → A} (hc : Term.Conservative w) (hw : WNU3 w)
    (bound : Nat) (hbound : 3 ≤ bound) (compact : Advance A) (hcompact : CompactCorrect w bound compact) :
    AdvanceCorrect w bound (advance alphabet fallback w (gmmBase eA hc hw bound) compact) := by
  intro depth lower horacle V _ _ K _ _ scope D rows state hd hb hsize hop hrank
  apply reactionCorrect_of_prepare D rows
  let p := prepareState alphabet state
  let T := prepare D rows
  let E := liveDomain T
  obtain ⟨hE,hT⟩ := prepareState_refines alphabet hA hd hb
  change ReactionCorrect E T (onPrepared alphabet fallback w (gmmBase eA hc hw bound) compact lower V p)
  by_cases hempty : hasEmptyTable p.2 = true
  · simp only [onPrepared,hempty,ite_true,ReactionCorrect,Bool.false_eq_true,false_iff]
    obtain ⟨k,hk⟩ := (hasEmptyTable_iff hT).mp hempty
    rintro ⟨a,hs,_⟩
    have he : (fun x : withSmall (withDomains scope) k => a x.val) ∈ T k := hs k
    change T k = ∅ at hk
    rw [hk] at he
    exact Finset.notMem_empty _ he
  have hwf (k) : IsPolymorphism (indexed w) (T k : Set (Tuple A (withSmall (withDomains scope) k))) := by
    apply prepare_preserves D hop _ k
    intro xs
    rcases hc (xs 0) (xs 1) (xs 2) with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  have hsize' := prepare_scope_le alphabet state bound hbound hsize
  have hstable : Supported T := threeMinimal_supported _
  have hdom (k) (a) (ha : a ∈ T k) (j : withSmall (withDomains scope) k) : a j ∈ E j.val :=
    (mem_liveDomain_iff hstable k j _).mpr ⟨a,ha,rfl⟩
  have hl := listLevel_eq alphabet hA (w := w) hE
  by_cases hzero : listLevel alphabet w p.1 = 0
  · simp only [onPrepared,hempty,decide_eq_true_eq,hzero,ite_true,ReactionCorrect,gmmBase]
    have hf := (semilatticeLevel_eq_zero_iff E).mp (hl.symm.trans hzero)
    exact FiniteGMMBaseState.solve_spec eA hc hw hf hwf hE hT
      (fun e he => (hsize' e he).trans (Nat.le_max_right _ _))
  have hrank' := (branchRank_restriction_le (w := w) (prepare_liveDomain_subset D rows)).trans hrank
  by_cases hmax : maximalConnected alphabet w p.1 = true
  · simp only [onPrepared,hempty,decide_eq_true_eq,ite_false,hzero,hmax,ite_true]
    exact hcompact depth lower horacle V ((K ⊕ V) ⊕ SmallIndex V) E T p hE hT hsize' hwf hdom
      (Nat.pos_of_ne_zero (fun hh => hzero (hl.trans hh))) ((maximalConnected_iff alphabet hA hE).mp hmax) hrank'
  have hne (k) : (T k).Nonempty := by
    by_contra hn
    exact hempty ((hasEmptyTable_iff hT).mpr ⟨k,Finset.not_nonempty_iff_eq_empty.mp hn⟩)
  obtain ⟨chosen,C,hchosen,hC,ht,hrows⟩ :=
    selectPreparedComponents_correct alphabet hA hc hw D rows hop hT hE hne
  have hchosen' : selectComponents (terminalCandidates alphabet w) p.2 p.1 [] = some chosen := hchosen
  simp only [onPrepared,hempty,decide_eq_true_eq,ite_false,hzero,hmax,hchosen']
  exact advanceStrands_correct fallback hc hw horacle hE hT hC hsize' hwf hdom
    (fun k j b => (mem_liveDomain_iff hstable k j b.val).mp b.property)
    (fun x => (ht x).2) hrows (fun h => hmax ((maximalConnected_iff alphabet hA hE).mpr h)) hrank'

section Runtime

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {V : Type} [DecidableEq V]

omit [Fintype A] [Inhabited A] in
theorem onPrepared_time (eA : A ↪ List Bool) (eV : V ↪ List Bool)
    (alphabet : List A) (hA : ∀ a, a ∈ alphabet) (fallback : A) (w : A → A → A → A)
    (base : Oracle A) (compact : Advance A) (lower : Oracle A)
    (hbase : ComputableInPolyTime (base V) (encState eV eA) encBool)
    (hcompact : ComputableInPolyTime (compact lower V) (encState eV eA) (encReaction (encDomainList eV eA)))
    (hlower : ComputableInPolyTime (lower V) (encState eV eA) encBool) :
    ComputableInPolyTime (onPrepared alphabet fallback w base compact lower V)
      (encState eV eA) (encReaction (encDomainList eV eA)) := by
  let eD := encDomainList eV eA
  let eB := encBank eV eA
  let eS := encState eV eA
  let eR := encReaction eD
  have hEmpty := (hasEmptyTable_time eA eV).comp (snd eD eB)
  have hLevel := decide_eq' ((listLevel_time alphabet hA eA eV w).comp (fst eD eB)) (const 0)
  have hMax := (maximalConnected_time alphabet hA eA eV w).comp (fst eD eB)
  have hChoose := (selectActualComponents_time eV eA alphabet hA w).comp ((snd eD eB).prod (fst eD eB))
  have hStrands : ComputableInPolyTime
      (fun s : State V A => (selectComponents (terminalCandidates alphabet w) s.2 s.1 []).elim
        (some false,[]) (fun chosen => advanceStrands fallback (lower V) chosen s)) eS eR := by
    exact optionElimWithInput (body := fun s chosen => advanceStrands fallback (lower V) chosen s)
      hChoose (const (some false,[]))
      ((advanceStrands_time eV eA fallback hlower).comp ((snd eS eD).prod (fst eS eD)))
  have hAnswer : ComputableInPolyTime (fun b : Bool => some b) encBool (Cslib.Encoding.encOption encBool) :=
    of_finite _
  have hDone : ComputableInPolyTime (fun s : State V A => (some (base V s),[])) eS eR :=
    (hAnswer.comp hbase).prod (const [])
  exact ComputableInPolyTime.ite hEmpty (const (some false,[]))
    (ComputableInPolyTime.ite hLevel hDone
      (ComputableInPolyTime.ite hMax hcompact hStrands))

theorem advance_time (eA : A ↪ List Bool) (alphabet : List A) (hA : ∀ a, a ∈ alphabet)
    (fallback : A) {w : A → A → A → A} (hc : Term.Conservative w) (hw : WNU3 w)
    (bound : Nat) (compact : Advance A) (hcompact : AdvancePolynomial eA compact) :
    AdvancePolynomial eA (advance alphabet fallback w (gmmBase eA hc hw bound) compact) := by
  intro lower hlower X _ eX
  exact (onPrepared_time eA eX alphabet hA fallback w _ compact lower
    (FiniteGMMBaseState.solve_time eA eX hc hw bound) (hcompact lower hlower X eX) (hlower X eX)).comp
    (prepareState_time eA eX alphabet)

end Runtime

end NspFormalization.FiniteCSPPackedAdvance
