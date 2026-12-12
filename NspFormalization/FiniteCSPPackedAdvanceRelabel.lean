import NspFormalization.FiniteCSPPackedAdvance
import NspFormalization.FiniteCSPPackedDriverNaturality
import NspFormalization.FiniteCSPPackedNaturality

namespace NspFormalization.FiniteCSPPackedAdvance

open FiniteCSPPackedLists FiniteCSPPackedDriver FiniteCSPPackedPrepare
open FiniteCSPPackedStrandStep FiniteCSPDomainTests FiniteCSPNativeEndpoint

variable {A V W : Type} [DecidableEq A] [DecidableEq V] [DecidableEq W]

private theorem prepareState_relabel (alphabet : List A) (f : V ↪ W) (s : State V A) :
    prepareState alphabet (relabelState f s) = relabelState f (prepareState alphabet s) := by
  have hbank := prepareDomains_relabel f.injective alphabet s
  have hvars : (relabelState f s).1.map Prod.fst = (s.1.map Prod.fst).map f := by
    simp [relabelState,List.map_map,Function.comp_def]
  simp only [prepareState]
  rw [hbank,hvars,readDomains_relabel f.injective]
  rfl

omit [DecidableEq A] [DecidableEq V] [DecidableEq W] in
private theorem hasEmptyTable_relabel (f : V → W) (bank : Bank V A) :
    hasEmptyTable (bank.map (relabelEntry f)) = hasEmptyTable bank := by
  simp [hasEmptyTable,relabelEntry,List.any_map,Function.comp_def]

omit [DecidableEq V] [DecidableEq W] in
private theorem listLevel_relabel (alphabet : List A) (w : A → A → A → A) (f : V → W)
    (domains : DomainList V A) : listLevel alphabet w (domains.map (Prod.map f id)) =
      listLevel alphabet w domains := by
  simp [listLevel,List.map_map,Function.comp_def]

omit [DecidableEq V] [DecidableEq W] in
private theorem maximalConnected_relabel (alphabet : List A) (w : A → A → A → A) (f : V → W)
    (domains : DomainList V A) : maximalConnected alphabet w (domains.map (Prod.map f id)) =
      maximalConnected alphabet w domains := by
  simp [maximalConnected,listLevel_relabel,List.all_map,Function.comp_def]

/-- The preparatory and routing steps commute with injective relabeling
    whenever the supplied backends do. -/
theorem advance_relabelInvariant (alphabet : List A) (fallback : A) (w : A → A → A → A)
    (base : Oracle A) (hbase : RelabelInvariant base) (compact : Advance A)
    (hcompact : AdvanceRelabelInvariant compact)
    (hstrands : ∀ (lower : Oracle A), RelabelInvariant lower → ∀ (U W : Type)
      [DecidableEq U] [DecidableEq W] (f : U ↪ W) (chosen : DomainList U A) (s : State U A),
      advanceStrands fallback (lower W) (chosen.map (Prod.map f id)) (relabelState f s) =
        relabelReaction f (advanceStrands fallback (lower U) chosen s)) :
    AdvanceRelabelInvariant (advance alphabet fallback w base compact) := by
  intro lower hlower U W _ _ f s
  unfold advance
  rw [prepareState_relabel]
  let p := prepareState alphabet s
  change onPrepared alphabet fallback w base compact lower W (relabelState f p) =
    relabelReaction f (onPrepared alphabet fallback w base compact lower U p)
  have h₁ : hasEmptyTable (relabelState f p).2 = hasEmptyTable p.2 :=
    hasEmptyTable_relabel f p.2
  have h₂ : listLevel alphabet w (relabelState f p).1 = listLevel alphabet w p.1 :=
    listLevel_relabel alphabet w f p.1
  have h₃ : maximalConnected alphabet w (relabelState f p).1 = maximalConnected alphabet w p.1 :=
    maximalConnected_relabel alphabet w f p.1
  have h₄ : selectComponents (terminalCandidates alphabet w) (relabelState f p).2 (relabelState f p).1 [] =
      (selectComponents (terminalCandidates alphabet w) p.2 p.1 []).map (List.map (Prod.map f id)) :=
    selectComponents_relabel f.injective (terminalCandidates alphabet w) p.2 p.1 []
  simp only [onPrepared,h₁,h₂,h₃,h₄,decide_eq_true_eq]
  by_cases hEmpty : hasEmptyTable p.2 = true
  · simp [hEmpty,relabelReaction]
  simp only [hEmpty,Bool.false_eq_true,ite_false]
  by_cases hLevel : listLevel alphabet w p.1 = 0
  · simp [hLevel,hbase U W f p,relabelReaction]
  simp only [hLevel,ite_false]
  by_cases hConnected : maximalConnected alphabet w p.1 = true
  · simpa only [hConnected,ite_true] using hcompact lower hlower U W f p
  simp only [hConnected,Bool.false_eq_true,ite_false]
  cases selectComponents (terminalCandidates alphabet w) p.2 p.1 [] with
  | none => rfl
  | some chosen => exact hstrands lower hlower U W f chosen p

end NspFormalization.FiniteCSPPackedAdvance
