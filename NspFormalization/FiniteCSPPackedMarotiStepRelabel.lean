import NspFormalization.FiniteGMMBaseRelabel
import NspFormalization.FiniteCSPPackedMarotiAdvance
import NspFormalization.FiniteCSPPackedMarotiNaturality

namespace NspFormalization.FiniteCSPPackedLists

open FiniteCSPPackedDriver
open FiniteCSPNativeEndpoint (RelabelInvariant)
open FiniteCSPWitnessSearch (search assignment)

variable {A V W : Type} [DecidableEq A] [DecidableEq V] [DecidableEq W]

local notation "Pins" => FiniteCSPWitnessSearch.Pins

/-- The same pins and domain entries survive under injective variable relabeling. -/
theorem pinDomainList_relabel (f : V ↪ W) (pins : Pins V A) (domains : DomainList V A) :
    pinDomainList (pins.map (Prod.map f id)) (domains.map (Prod.map f id)) =
      (pinDomainList pins domains).map (Prod.map f id) := by
  simp [pinDomainList, List.map_map, List.all_map, Function.comp_def]

theorem pinProblem_relabel (f : V ↪ W) (pins : Pins V A) (state : State V A) :
    pinProblem (pins.map (Prod.map f id)) (relabelState f state) =
      relabelState f (pinProblem pins state) := by
  simp only [pinProblem, relabelState, pinDomainList_relabel, relabel_restrictBank]

omit [DecidableEq A] [DecidableEq V] [DecidableEq W] in
private theorem search_relabel (f : V → W) (alphabet : List A) (ask : Pins V A → Bool) (ask' : Pins W A → Bool)
    (hask : ∀ pins, ask' (pins.map (Prod.map f id)) = ask pins) (vars : List V) (pins : Pins V A) :
    search ask' (fun _ => alphabet) (vars.map f) (pins.map (Prod.map f id)) =
      (search ask (fun _ => alphabet) vars pins).map (List.map (Prod.map f id)) := by
  induction vars generalizing pins with
  | nil =>
    simp only [List.map_nil, search, hask]
    cases ask pins <;> rfl
  | cons x xs ih =>
    have he (b : A) : ask' ((f x, b) :: pins.map (Prod.map f id)) = ask ((x, b) :: pins) := hask ((x, b) :: pins)
    simp only [List.map_cons, search, he]
    cases h : alphabet.find? (fun b => ask ((x, b) :: pins)) with
    | none => rfl
    | some b => exact ih ((x, b) :: pins)

theorem findPackedWitness_relabel (solve : Oracle A) (hsolve : RelabelInvariant solve) (alphabet : List A)
    (f : V ↪ W) (state : State V A) (vars : List V) (pins : Pins V A) :
    findPackedWitness (solve W) alphabet (relabelState f state) (vars.map f) (pins.map (Prod.map f id)) =
      (findPackedWitness (solve V) alphabet state vars pins).map (List.map (Prod.map f id)) := by
  apply search_relabel
  intro p
  rw [pinProblem_relabel, hsolve V W f]

omit [DecidableEq A] in
theorem assignment_relabel (f : V ↪ W) (fallback : A) (pins : Pins V A) (x : V) :
    assignment fallback (pins.map (Prod.map f id)) (f x) = assignment fallback pins x := by
  simp [assignment, List.find?_map, Option.map_map, Function.comp_def]

end NspFormalization.FiniteCSPPackedLists

namespace NspFormalization.FiniteCSPPackedMarotiStep

open FiniteCSPPackedLists FiniteCSPPackedDriver
open FiniteCSPNativeEndpoint (RelabelInvariant)

variable {A V W : Type} [DecidableEq A] [DecidableEq V] [DecidableEq W]

local notation "Pins" => FiniteCSPWitnessSearch.Pins

omit [DecidableEq V] [DecidableEq W] in
theorem permutationalDomains_relabel (f : A → A → A) (g : V → W) (domains : DomainList V A) :
    permutationalDomains f (domains.map (Prod.map g id)) =
      (permutationalDomains f domains).map (Prod.map g id) := by
  simp [permutationalDomains, List.map_map, Function.comp_def]

omit [DecidableEq V] [DecidableEq W] in
theorem nonpermutationalCandidates_relabel (f : A → A → A) (g : V → W) (domains : DomainList V A) :
    nonpermutationalCandidates f (domains.map (Prod.map g id)) =
      (nonpermutationalCandidates f domains).map (Prod.map g id) := by
  simp [nonpermutationalCandidates, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]

theorem directState_relabel (f : A → A → A) (g : V ↪ W) (state : State V A) :
    directState f (relabelState g state) = relabelState g (directState f state) := by
  simp only [directState, relabelState, permutationalDomains_relabel, relabel_restrictBank]

/-- Rename the source variable and preserve the value indexing an auxiliary label. -/
abbrev auxiliaryRelabel (g : V ↪ W) : V × A ↪ W × A := g.prodMap (Function.Embedding.refl A)

theorem domainsFromWitness_relabel (g : V ↪ W) (fallback : A) (pins : Pins (V × A) A)
    (domains : DomainList V A) :
    domainsFromWitness fallback (pins.map (Prod.map (auxiliaryRelabel g) id)) (domains.map (Prod.map g id)) =
      (domainsFromWitness fallback pins domains).map (Prod.map g id) := by
  simp only [domainsFromWitness, List.map_map]
  apply List.map_congr_left
  intro d _
  simp only [Function.comp_apply, Prod.map, id_eq, Prod.mk.injEq, true_and]
  apply List.map_congr_left
  intro b _
  exact assignment_relabel (auxiliaryRelabel g) fallback pins (d.1, b)

theorem findAuxWitness_relabel (solve : Oracle A) (hsolve : RelabelInvariant solve) (alphabet : List A)
    (g : V ↪ W) (state : State (V × A) A) :
    findAuxWitness alphabet (solve (W × A)) (relabelState (auxiliaryRelabel g) state) =
      (findAuxWitness alphabet (solve (V × A)) state).map (List.map (Prod.map (auxiliaryRelabel g) id)) := by
  have hv : ((relabelState (auxiliaryRelabel g) state).1.map Prod.fst) =
      (state.1.map Prod.fst).map (auxiliaryRelabel g) := by
    simp [relabelState, List.map_map, Function.comp_def]
  unfold findAuxWitness
  rw [hv]
  exact findPackedWitness_relabel solve hsolve alphabet (auxiliaryRelabel g) state (state.1.map Prod.fst) []

/-- Naturality of the compact controller follows from naturality of the auxiliary compiler
and the lower decision oracle. No well-formedness condition on the packed input is needed. -/
theorem advanceMaroti_relabel (f : A → A → A) (alphabet : List A) (fallback : A)
    (solve : Oracle A) (hsolve : RelabelInvariant solve) (g : V ↪ W) (state : State V A)
    (compile : State V A → V × A → State (V × A) A)
    (compile' : State W A → W × A → State (W × A) A)
    (hcompile : ∀ s pin, compile' (relabelState g s) (Prod.map g id pin) =
      relabelState (auxiliaryRelabel g) (compile s pin)) :
    advanceMaroti f alphabet fallback compile' (solve W) (solve (W × A)) (relabelState g state) =
      let r := advanceMaroti f alphabet fallback compile (solve V) (solve (V × A)) state
      (r.1, r.2.map (Prod.map g id)) := by
  let attempt (p : V × A) := findAuxWitness alphabet (solve (V × A)) (compile state p)
  let attempt' (p : W × A) := findAuxWitness alphabet (solve (W × A)) (compile' (relabelState g state) p)
  have he (p : V × A) : attempt' (Prod.map g id p) = (attempt p).map (List.map (Prod.map (auxiliaryRelabel g) id)) := by
    simp only [attempt, attempt', hcompile, findAuxWitness_relabel solve hsolve]
  have hscan : (nonpermutationalCandidates f (relabelState g state).1).findSome? attempt' =
      ((nonpermutationalCandidates f state.1).findSome? attempt).map (List.map (Prod.map (auxiliaryRelabel g) id)) := by
    simp only [relabelState, nonpermutationalCandidates_relabel, List.findSome?_map, List.map_findSome?]
    congr 1
    funext p
    exact he p
  simp only [advanceMaroti, directState_relabel, hsolve V W g]
  by_cases hd : solve V (directState f state) = true
  · simp [hd, relabelState]
  · simp only [hd]
    change ((nonpermutationalCandidates f (relabelState g state).1).findSome? attempt').elim _ _ = _
    rw [hscan]
    cases (nonpermutationalCandidates f state.1).findSome? attempt with
    | none => rfl
    | some p =>
      exact congrArg (fun ds => ((none : Option Bool), ds)) (domainsFromWitness_relabel g fallback p state.1)

/-- The actual lower-rank compact branch is natural in its variable names. -/
theorem compactAdvance_relabel (w : A → A → A → A) (alphabet : List A) (fallback : A)
    (solve : Oracle A) (hsolve : RelabelInvariant solve) (g : V ↪ W) (state : State V A) :
    compactAdvance w alphabet fallback solve W (relabelState g state) =
      let r := compactAdvance w alphabet fallback solve V state
      (r.1, r.2.map (Prod.map g id)) := by
  unfold compactAdvance
  apply advanceMaroti_relabel _ _ _ solve hsolve
  intro s pin
  exact FiniteCSPPackedMaroti.pinnedState_relabel g.injective (FiniteCSPMarotiLevel.binary w) alphabet fallback s pin

end NspFormalization.FiniteCSPPackedMarotiStep
