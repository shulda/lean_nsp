import NspFormalization.FiniteCSPPackedStrandChild
import NspFormalization.FiniteCSPPackedStrands
import NspFormalization.FiniteCSPStrandStep
import NspFormalization.FiniteCSPPackedDriver

namespace NspFormalization.FiniteCSPPackedStrandStep

open FiniteCSPPackedLists FiniteCSPPackedStrandChild FiniteCSPThreeMinimal
open FiniteCSPRetraction FiniteCSPStrandExclusion FiniteCSPSolverTime
open Cslib.Logic
open FiniteCSPComponentSelection (domainOp)
open BulatovComponents (IsTerminalComponent)
open FiniteTermTheorem (Term)
open StandardLeafTable (indexed WNU3)

variable {A V : Type} [DecidableEq A] [DecidableEq V]

/-- Remove the selected values at the named variables, preserving every
    occurrence in the list of domains. -/
def excludeDomains (keep : List V) (chosen domains : DomainList V A) : DomainList V A :=
  domains.map fun e => (e.1, if keeps keep e.1 then e.2.filter (fun a => !allows chosen (e.1,a)) else e.2)

theorem excludeDomains_models (keep : List V) {D C : V → Finset A} {domains chosen : DomainList V A}
    (hD : DomainModels D domains) (hC : DomainModels C chosen) :
    DomainModels (excludedDomains C D keep.toFinset) (excludeDomains keep chosen domains) := by
  constructor
  · intro x
    obtain ⟨l,hl⟩ := hD.1 x
    exact ⟨_,List.mem_map.mpr ⟨(x,l),hl,rfl⟩⟩
  · intro x l hl
    obtain ⟨⟨y,s⟩,hs,he⟩ := List.mem_map.mp hl
    have hyp : y = x := congrArg Prod.fst he
    subst y
    have hse := congrArg Prod.snd he
    dsimp at hse
    subst l
    by_cases hx : x ∈ keep
    · have hkeep := (keeps_iff keep x).mpr hx
      have hn (a : A) : allows chosen (x,a) = false ↔ a ∉ C x := by
        exact Bool.eq_false_iff.trans (not_congr (allows_iff hC x a))
      ext a
      simp [excludedDomains,hx,hkeep,hn,← hD.2 x s hs]
    · have hkeep : keeps keep x = false := Bool.eq_false_iff.mpr (fun h => hx ((keeps_iff keep x).mp h))
      simp [excludedDomains,hx,hkeep,hD.2 x s hs]

/-- The selected strand at a name occurring in the live domains. -/
def strandAt (chosen : DomainList V A) (state : State V A) (x : V) : List V :=
  FiniteCSPPackedStrands.strand chosen state.2 (state.1.map Prod.fst) x

/-- Solve one child per scanned variable. A first failed strand removes its
    selected values; if all child tests succeed the node accepts. -/
def advanceStrands (fallback : A) (lower : State V A → Bool) (chosen : DomainList V A)
    (state : State V A) : Reaction (DomainList V A) :=
  match (state.1.map Prod.fst).find? (fun x => !lower (child fallback (strandAt chosen state x) chosen state)) with
  | none => (some true,state.1)
  | some x => (none,excludeDomains (strandAt chosen state x) chosen state.1)

section Correctness

open FiniteCSPPackedDriver FiniteCSPMarotiLevel FiniteCSPVariableProjection
open FiniteCSPMarotiStep (StepSpec)

variable {K : Type} {scope : K → Finset V} [Fintype V] [DecidableEq K] [Fintype K]

omit [DecidableEq V] [Fintype V] [DecidableEq K] [Fintype K] in
private theorem sat_restrictValues_iff (E : V → Finset A) (rows : Tables A scope) :
    Sat E (restrictValues E rows) ↔ Sat E rows := by
  apply exists_congr
  intro a
  constructor
  · intro h
    exact ⟨fun k => (Finset.mem_filter.mp (h.1 k)).1,h.2⟩
  · intro h
    exact ⟨fun k => Finset.mem_filter.mpr ⟨h.1 k,fun x => h.2 x.val⟩,h.2⟩

omit [DecidableEq K] [Fintype K] in
/-- The packed scan implements the typed strand reduction when each child
    test decides the satisfiability of its actual projected strand. -/
theorem advanceStrands_correct_of_tests (fallback : A) {w : A → A → A → A}
    (hc : Term.Conservative w) (hw : WNU3 w) (lower : State V A → Bool)
    {D C : V → Finset A} {rows : Tables A scope} {state : State V A} {chosen : DomainList V A}
    (hd : DomainModels D state.1) (hb : BankModels rows state.2) (hchosen : DomainModels C chosen)
    (hop : ∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k))))
    (hdom : ∀ k a, a ∈ rows k → ∀ j : scope k, a j ∈ D j.val)
    (hproj : ∀ k (j : scope k) (b : D j.val), ∃ a ∈ rows k, a j = b.val)
    (hC : ∀ x, IsTerminalComponent (domainOp hc (D x : Set A)) {a | a.val ∈ C x})
    (hne : ∀ k, ∃ a ∈ rows k, ∀ j : scope k, a j ∈ C j.val)
    (htest : ∀ x, let keep := strandAt chosen state x
      lower (child fallback keep chosen state) = true ↔
        ∃ g, DomainSolution (strandDomains C D keep.toFinset) (strandTables rows C D keep.toFinset) g) :
    ReactionCorrect D rows (advanceStrands fallback lower chosen state) := by
  let vars := state.1.map Prod.fst
  let keep (x : V) := strandAt chosen state x
  let test (x : V) := lower (child fallback (keep x) chosen state)
  have hv (x : V) : x ∈ vars := by
    obtain ⟨l,hl⟩ := hd.1 x
    exact List.mem_map.mpr ⟨(x,l),hl,rfl⟩
  have hreflect (x y : V) : y ∈ (keep x).toFinset ↔ Reach rows C x y := by
    rw [List.mem_toFinset]
    exact FiniteCSPPackedStrands.mem_strand_iff hchosen hb vars hv x y
  have hStep := FiniteCSPStrandStep.step_correct hc hw D C rows hop hdom hproj hC hne
    (fun x => (keep x).toFinset) hreflect vars hv test htest
  change ReactionCorrect D rows
    (match vars.find? (fun x => !test x) with
      | none => (some true,state.1)
      | some x => (none,excludeDomains (keep x) chosen state.1))
  cases hs : vars.find? (fun x => !test x) with
  | none =>
    simp only [ReactionCorrect,true_iff]
    simpa [FiniteCSPStrandStep.step,hs,StepSpec,Sat] using hStep
  | some x =>
    simp only [ReactionCorrect]
    simp only [FiniteCSPStrandStep.step,hs,StepSpec] at hStep
    let E := excludedDomains C D (keep x).toFinset
    obtain ⟨hsub,hlt,hiff⟩ := hStep
    exact ⟨E,excludeDomains_models (keep x) hd hchosen,hsub,hlt,
      (sat_restrictValues_iff E rows).symm.trans hiff⟩

/-- Each packed strand child stays in the same fixed relation arity bound.
    The lower-rank oracle can therefore decide all tests of this branch. -/
theorem advanceStrands_correct (fallback : A) {w : A → A → A → A}
    (hc : Term.Conservative w) (hw : WNU3 w) {arityBound depth : Nat} {lower : Oracle A}
    (horacle : OracleCorrectBelow w arityBound depth lower)
    {D C : V → Finset A} {rows : Tables A scope} {state : State V A} {chosen : DomainList V A}
    (hd : DomainModels D state.1) (hb : BankModels rows state.2) (hchosen : DomainModels C chosen)
    (hsize : ∀ e ∈ state.2, e.1.length ≤ arityBound)
    (hop : ∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k))))
    (hdom : ∀ k a, a ∈ rows k → ∀ j : scope k, a j ∈ D j.val)
    (hproj : ∀ k (j : scope k) (b : D j.val), ∃ a ∈ rows k, a j = b.val)
    (hC : ∀ x, IsTerminalComponent (domainOp hc (D x : Set A)) {a | a.val ∈ C x})
    (hne : ∀ k, ∃ a ∈ rows k, ∀ j : scope k, a j ∈ C j.val)
    (hn : ¬ MaximalNonfreeConnected w D) (hrank : branchRank w D ≤ depth) :
    ReactionCorrect D rows (advanceStrands fallback (lower V) chosen state) := by
  refine advanceStrands_correct_of_tests fallback hc hw _ hd hb hchosen hop hdom hproj hC hne ?_
  intro x keep
  let E := paddedDomains fallback keep.toFinset D C
  let T := ambientTables (subTables keep.toFinset rows)
  let input := child fallback keep chosen state
  have hinput : ∀ e ∈ input.2, e.1.length ≤ arityBound := by
    intro e he
    change e ∈ projectBank keep state.2 at he
    obtain ⟨e',he',rfl⟩ := List.mem_map.mp he
    exact (List.length_filter_le _ _).trans (hsize e' he')
  have hl := horacle V K E T input (childDomains_models fallback keep hd hchosen)
    (projectBank_refines keep hb) hinput (child_preserves keep.toFinset rows hop)
    ((child_rank_lt hc fallback keep.toFinset D C hn hC).trans_le hrank)
  exact hl.trans (child_sat_iff fallback keep.toFinset rows D C)

end Correctness

section Runtime

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable (eV : V ↪ List Bool) (eA : A ↪ List Bool)

private theorem excludeDomains_time : ComputableInPolyTime
    (fun p : (List V × DomainList V A) × DomainList V A => excludeDomains p.1.1 p.1.2 p.2)
    (encProd (encProd (encList eV) (encDomainList eV eA)) (encDomainList eV eA))
    (encDomainList eV eA) := by
  let eL := encList eV
  let eDA := encProd eV (encList eA)
  let eD := encDomainList eV eA
  let eP := encProd (encProd eL eD) eD
  let e := encProd eP eDA
  unfold excludeDomains
  apply mapWithInput (snd (encProd eL eD) eD)
  have hx := (snd eP eDA).fst'
  have hm := (keeps_time eV).comp ((fst eP eDA).fst'.fst'.prod hx)
  have hchosen : ComputableInPolyTime
      (fun p : ((List V × DomainList V A) × DomainList V A) × (V × List A) =>
        p.2.2.filter (fun a => !allows p.1.1.2 (p.2.1,a))) e (encList eA) := by
    apply filterWithInput (snd eP eDA).snd'
    exact bool_not.comp ((allows_time eV eA).comp
      ((fst e eA).fst'.fst'.snd'.prod ((hx.comp (fst e eA)).prod (snd e eA))))
  exact hx.prod (ComputableInPolyTime.ite hm hchosen (snd eP eDA).snd')

omit [DecidableEq A] [DecidableEq V] in
private theorem keys_time : ComputableInPolyTime
    (fun ds : DomainList V A => ds.map Prod.fst) (encDomainList eV eA) (encList eV) := by
  apply mapWithInput id'
  exact (snd (encDomainList eV eA) (encProd eV (encList eA))).fst'

private theorem strandAt_time : ComputableInPolyTime
    (fun p : (DomainList V A × State V A) × V => strandAt p.1.1 p.1.2 p.2)
    (encProd (encProd (encDomainList eV eA) (encState eV eA)) eV) (encList eV) := by
  let e := encProd (encDomainList eV eA) (encState eV eA)
  have hpre := fst e eV
  have hchosen := hpre.fst'
  have hstate := hpre.snd'
  have hkeys := (keys_time eV eA).comp hstate.fst'
  exact (FiniteCSPPackedStrands.strand_time eV eA).comp
    (((hchosen.prod hstate.snd').prod hkeys).prod (snd e eV))

/-- The executable strand scan and exclusion are polynomial relative to the
    lower decision callback. Variable names have arbitrary binary encodings. -/
theorem advanceStrands_time (fallback : A) {lower : State V A → Bool}
    (hlower : ComputableInPolyTime lower (encState eV eA) encBool) :
    ComputableInPolyTime (fun p : DomainList V A × State V A => advanceStrands fallback lower p.1 p.2)
    (encProd (encDomainList eV eA) (encState eV eA)) (encReaction (encDomainList eV eA)) := by
  let eD := encDomainList eV eA
  let eS := encState eV eA
  let e := encProd eD eS
  let eScan := encProd e eV
  have hChosen := (fst e eV).fst'
  have hState := (fst e eV).snd'
  have hKeep := strandAt_time eV eA
  have hTest := bool_not.comp (hlower.comp ((child_time eV eA fallback).comp ((hKeep.prod hChosen).prod hState)))
  have hfind : ComputableInPolyTime
      (fun p : DomainList V A × State V A => (p.2.1.map Prod.fst).find?
        (fun x => !lower (child fallback (strandAt p.1 p.2 x) p.1 p.2))) e
      (Turing.MultiTapeTM.encOption eV) :=
    findWithInput ((keys_time eV eA).comp (snd eD eS).fst') hTest
  have hYes : ComputableInPolyTime (fun p : DomainList V A × State V A => (some true,p.2.1))
      e (encReaction eD) := (const (some true)).prod (snd eD eS).fst'
  have hNo : ComputableInPolyTime
      (fun p : (DomainList V A × State V A) × V => (none,excludeDomains (strandAt p.1.1 p.1.2 p.2) p.1.1 p.1.2.1))
      eScan (encReaction eD) :=
    (const none).prod ((excludeDomains_time eV eA).comp ((hKeep.prod hChosen).prod hState.fst'))
  apply (optionElimWithInput (body := fun (p : DomainList V A × State V A) (x : V) =>
    (none,excludeDomains (strandAt p.1 p.2 x) p.1 p.2.1)) hfind hYes hNo).of_enc_eq
  rintro ⟨chosen,state⟩
  unfold advanceStrands
  cases (state.1.map Prod.fst).find? (fun x => !lower (child fallback (strandAt chosen state x) chosen state)) <;> rfl

end Runtime

end NspFormalization.FiniteCSPPackedStrandStep
