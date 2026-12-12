import NspFormalization.FiniteCSPPackedStrandStep
import NspFormalization.FiniteCSPPackedDriverNaturality
import NspFormalization.FiniteCSPPackedNaturality

namespace NspFormalization.FiniteCSPPackedStrandStep

open FiniteCSPPackedLists FiniteCSPPackedStrands FiniteCSPPackedStrandChild
open FiniteCSPPackedDriver FiniteCSPNativeEndpoint

variable {A V W : Type} [DecidableEq A] [DecidableEq V] [DecidableEq W]

omit [DecidableEq A] in
private theorem keep_relabel (f : V ↪ W) (keep : List V) (x : V) :
    keeps (keep.map f) (f x) = keeps keep x := by
  simp [keeps,List.any_map,Function.comp_def,f.injective.eq_iff]

private theorem allows_on_relabel (f : V ↪ W) (chosen : DomainList V A) (x : V) (a : A) :
    allows (chosen.map (Prod.map f id)) (f x,a) = allows chosen (x,a) :=
  allows_relabel f.injective chosen (x,a)

private theorem rowSelected_relabel (f : V ↪ W) (chosen : DomainList V A) (r : Row V A) (x : V) :
    rowSelected (chosen.map (Prod.map f id)) (r.map (Prod.map f id)) (f x) = rowSelected chosen r x := by
  simp only [rowSelected,List.any_map,Function.comp_def,allows_relabel f.injective,Prod.map_fst,
    f.injective.eq_iff]

private theorem entryEdge_relabel (f : V ↪ W) (chosen : DomainList V A) (e : Entry V A) (x y : V) :
    entryEdge (chosen.map (Prod.map f id)) (relabelEntry f e) (f x) (f y) = entryEdge chosen e x y := by
  simp only [entryEdge,relabelEntry,List.all_map,Function.comp_def,keep_relabel,rowSelected_relabel]

private theorem localEdge_relabel (f : V ↪ W) (chosen : DomainList V A) (bank : Bank V A) (x y : V) :
    localEdge (chosen.map (Prod.map f id)) (bank.map (relabelEntry f)) (f x) (f y) =
      localEdge chosen bank x y := by
  simp only [localEdge,List.any_map,Function.comp_def,entryEdge_relabel]

omit [DecidableEq A] in
private theorem reachable_relabel (f : V ↪ W) (edge : V → V → Bool) (edge' : W → W → Bool)
    (hEdge : ∀ x y, edge' (f x) (f y) = edge x y) (vars : List V) (x : V) :
    FiniteDirectedReach.reachable (vars.map f) edge' (f x) =
      (FiniteDirectedReach.reachable vars edge x).map f := by
  have hExpand (seen : List V) : FiniteDirectedReach.expand (vars.map f) edge' (seen.map f) =
      (FiniteDirectedReach.expand vars edge seen).map f := by
    simp [FiniteDirectedReach.expand,List.filter_map,List.any_map,Function.comp_def,hEdge,f.injective.eq_iff]
  have hRun (n : Nat) (seen : List V) :
      (FiniteDirectedReach.expand (vars.map f) edge')^[n] (seen.map f) =
        ((FiniteDirectedReach.expand vars edge)^[n] seen).map f := by
    induction n generalizing seen with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,hExpand]
      exact ih _
  rw [FiniteDirectedReach.reachable,FiniteDirectedReach.reachable,List.length_map]
  exact hRun _ [x]

private theorem strandAt_relabel (f : V ↪ W) (chosen : DomainList V A) (state : State V A) (x : V) :
    strandAt (chosen.map (Prod.map f id)) (relabelState f state) (f x) =
      (strandAt chosen state x).map f := by
  have hVars : (relabelState f state).1.map Prod.fst = (state.1.map Prod.fst).map f := by
    simp [relabelState,List.map_map,Function.comp_def]
  unfold strandAt FiniteCSPPackedStrands.strand
  rw [hVars]
  exact reachable_relabel f _ _ (localEdge_relabel f chosen state.2) _ x

private theorem child_relabel (fallback : A) (f : V ↪ W) (keep : List V)
    (chosen : DomainList V A) (state : State V A) :
    child fallback (keep.map f) (chosen.map (Prod.map f id)) (relabelState f state) =
      relabelState f (child fallback keep chosen state) := by
  simp [child,relabelState,childDomains,projectBank_relabel f.injective,List.map_map,Function.comp_def,
    allows_on_relabel]

private theorem exclude_relabel (f : V ↪ W) (keep : List V)
    (chosen domains : DomainList V A) :
    excludeDomains (keep.map f) (chosen.map (Prod.map f id)) (domains.map (Prod.map f id)) =
      (excludeDomains keep chosen domains).map (Prod.map f id) := by
  simp [excludeDomains,List.map_map,Function.comp_def,allows_on_relabel]

/-- The scan picks the same first failing strand after injective relabeling.
    The ordered domain lists and all occurrences at that strand are retained. -/
theorem advanceStrands_relabel (fallback : A) (lower : Oracle A) (hlower : RelabelInvariant lower)
    (f : V ↪ W) (chosen : DomainList V A) (s : State V A) :
    advanceStrands fallback (lower W) (chosen.map (Prod.map f id)) (relabelState f s) =
      relabelReaction f (advanceStrands fallback (lower V) chosen s) := by
  let bad (x : V) := !lower V (child fallback (strandAt chosen s x) chosen s)
  let bad' (x : W) := !lower W (child fallback
    (strandAt (chosen.map (Prod.map f id)) (relabelState f s) x)
    (chosen.map (Prod.map f id)) (relabelState f s))
  have hbad (x : V) : bad' (f x) = bad x := by
    simp only [bad,bad',strandAt_relabel,child_relabel,hlower V W f]
  have hVars : (relabelState f s).1.map Prod.fst = (s.1.map Prod.fst).map f := by
    simp [relabelState,List.map_map,Function.comp_def]
  have hscan : ((relabelState f s).1.map Prod.fst).find? bad' =
      ((s.1.map Prod.fst).find? bad).map f := by
    simp [hVars,List.find?_map,Function.comp_def,hbad]
  change (match ((relabelState f s).1.map Prod.fst).find? bad' with
    | none => (some true,(relabelState f s).1)
    | some x => (none,excludeDomains (strandAt (chosen.map (Prod.map f id)) (relabelState f s) x)
        (chosen.map (Prod.map f id)) (relabelState f s).1)) =
    relabelReaction f (match (s.1.map Prod.fst).find? bad with
      | none => (some true,s.1)
      | some x => (none,excludeDomains (strandAt chosen s x) chosen s.1))
  rw [hscan]
  cases (s.1.map Prod.fst).find? bad with
  | none => rfl
  | some x =>
    change (none,excludeDomains (strandAt (chosen.map (Prod.map f id)) (relabelState f s) (f x))
      (chosen.map (Prod.map f id)) (s.1.map (Prod.map f id))) =
      (none,(excludeDomains (strandAt chosen s x) chosen s.1).map (Prod.map f id))
    rw [strandAt_relabel,exclude_relabel]

end NspFormalization.FiniteCSPPackedStrandStep
