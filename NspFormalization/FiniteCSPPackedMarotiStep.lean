import NspFormalization.FiniteCSPPackedRelabel
import NspFormalization.FiniteCSPPackedWitness
import NspFormalization.FiniteCSPMarotiStep
import NspFormalization.FiniteCSPSolverTime

namespace NspFormalization.FiniteCSPPackedMarotiStep

open FiniteCSPPackedLists FiniteCSPThreeMinimal FiniteCSPRetraction FiniteCSPMarotiRows
open FiniteCSPSolverTime

variable {V A : Type} [DecidableEq V] [DecidableEq A]

/-- The right translation by `a` hits every value in the displayed domain. -/
def isPermutational (f : A → A → A) (values : List A) (a : A) : Bool :=
  values.all fun b => values.any fun c => decide (f c a = b)

def permutationalDomains (f : A → A → A) (domains : DomainList V A) : DomainList V A :=
  domains.map fun e => (e.1, e.2.filter (isPermutational f e.2))

def nonpermutationalCandidates (f : A → A → A) (domains : DomainList V A) : List (V × A) :=
  domains.flatMap fun e => (e.2.filter fun a => !(isPermutational f e.2 a)).map fun a => (e.1, a)

omit [DecidableEq V] in
theorem isPermutational_iff (f : A → A → A) {D : V → Finset A} {x : V} {l : List A}
    (hl : l.toFinset = D x) (hf : FiniteCSPMarotiRows.Closed f D) {d : A} (hd : d ∈ l) :
    isPermutational f l d = true ↔ d ∈ permutationalValues f D x := by
  have hm (a : A) : a ∈ l ↔ a ∈ D x := List.mem_toFinset.symm.trans (by rw [hl])
  simp only [isPermutational, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, hm, permutationalValues,
    Finset.mem_filter, (hm d).mp hd, true_and]
  constructor
  · intro h
    apply Finset.Subset.antisymm
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact hf x b d hb ((hm d).mp hd)
    · intro a ha
      exact Finset.mem_image.mpr (h a ha)
  · intro h a ha
    exact Finset.mem_image.mp (h.symm ▸ ha)

omit [DecidableEq V] in
theorem permutationalDomains_models (f : A → A → A) {D : V → Finset A} {domains : DomainList V A}
    (hd : DomainModels D domains) (hf : FiniteCSPMarotiRows.Closed f D) :
    DomainModels (permutationalValues f D) (permutationalDomains f domains) := by
  constructor
  · intro x
    obtain ⟨l, hl⟩ := hd.1 x
    exact ⟨_, List.mem_map.mpr ⟨(x, l), hl, rfl⟩⟩
  · intro x l hl
    obtain ⟨⟨y, s⟩, hs, he⟩ := List.mem_map.mp hl
    obtain rfl : y = x := congrArg Prod.fst he
    obtain rfl : s.filter (isPermutational f s) = l := congrArg Prod.snd he
    ext a
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨fun ⟨ha, hp⟩ => (isPermutational_iff f (hd.2 y s hs) hf ha).mp hp, fun ha => by
      have hm := List.mem_toFinset.mp (hd.2 y s hs ▸ (Finset.mem_filter.mp ha).1)
      exact ⟨hm, (isPermutational_iff f (hd.2 y s hs) hf hm).mpr ha⟩⟩

omit [DecidableEq V] in
theorem mem_nonpermutationalCandidates (f : A → A → A) {D : V → Finset A} {domains : DomainList V A}
    (hd : DomainModels D domains) (hf : FiniteCSPMarotiRows.Closed f D) (x : V) (a : A) :
    (x, a) ∈ nonpermutationalCandidates f domains ↔ a ∈ D x ∧ a ∉ permutationalValues f D x := by
  constructor
  · intro h
    obtain ⟨⟨y, l⟩, hl, hmem⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hmem
    obtain rfl : y = x := congrArg Prod.fst he
    obtain rfl : b = a := congrArg Prod.snd he
    obtain ⟨hb', hp⟩ := List.mem_filter.mp hb
    have hdl := hd.2 y l hl
    exact ⟨hdl ▸ List.mem_toFinset.mpr hb', fun h => by
      rw [(isPermutational_iff f hdl hf hb').mpr h] at hp
      contradiction⟩
  · rintro ⟨ha, hp⟩
    obtain ⟨l, hl⟩ := hd.1 x
    have hdl := hd.2 x l hl
    have hb := List.mem_toFinset.mp (hdl ▸ ha)
    refine List.mem_flatMap.mpr ⟨(x, l), hl, List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨hb, ?_⟩, rfl⟩⟩
    have he := fun h => hp ((isPermutational_iff f hdl hf hb).mp h)
    cases hh : isPermutational f l a with
    | false => rfl
    | true => exact (he hh).elim

local notation "AuxPins" => FiniteCSPWitnessSearch.Pins (V × A) A

/-- Iterate over the original domain values when extracting the images, so padding variables
never contribute values to the original instance. -/
def domainsFromWitness (fallback : A) (pins : AuxPins) (domains : DomainList V A) : DomainList V A :=
  domains.map fun e => (e.1, e.2.map fun a => FiniteCSPWitnessSearch.assignment fallback pins (e.1, a))

theorem domainsFromWitness_models {D : V → Finset A} {domains : DomainList V A}
    (hd : DomainModels D domains) (fallback : A) (pins : AuxPins) (p : (x : V) → D x → D x)
    (hp : ∀ x b, (p x b).val = FiniteCSPWitnessSearch.assignment fallback pins (x, b.val)) :
    DomainModels (images D p) (domainsFromWitness fallback pins domains) := by
  constructor
  · intro x
    obtain ⟨l, hl⟩ := hd.1 x
    exact ⟨_, List.mem_map.mpr ⟨(x, l), hl, rfl⟩⟩
  · intro x l hl
    obtain ⟨⟨y, s⟩, hs, he⟩ := List.mem_map.mp hl
    obtain rfl : y = x := congrArg Prod.fst he
    obtain rfl : s.map (fun a => FiniteCSPWitnessSearch.assignment fallback pins (y, a)) = l := congrArg Prod.snd he
    have hmem (a : A) : a ∈ s ↔ a ∈ D y := List.mem_toFinset.symm.trans (by rw [hd.2 y s hs])
    ext a
    simp only [List.mem_toFinset, List.mem_map, images, Finset.mem_image, Finset.mem_attach, true_and]
    exact ⟨fun ⟨b, hb, he⟩ => ⟨⟨b, (hmem b).mp hb⟩, (hp _ _).trans he⟩,
      fun ⟨b, he⟩ => ⟨b.val, (hmem b.val).mpr b.property, (hp _ _).symm.trans he⟩⟩

def directState (f : A → A → A) (state : State V A) : State V A :=
  let ds := permutationalDomains f state.1
  (ds, restrictBank ds state.2)

theorem directState_refines (f : A → A → A) {D : V → Finset A} {K : Type} {scope : K → Finset V}
    {rows : Tables A scope} {state : State V A} (hd : DomainModels D state.1) (hb : BankModels rows state.2)
    (hf : FiniteCSPMarotiRows.Closed f D) :
    DomainModels (permutationalValues f D) (directState f state).1 ∧
      BankModels (restrictValues (permutationalValues f D) rows) (directState f state).2 :=
  ⟨permutationalDomains_models f hd hf, restrictBank_refines (permutationalDomains_models f hd hf) hb⟩

def findAuxWitness (alphabet : List A) (solve : State (V × A) A → Bool) (state : State (V × A) A) : Option AuxPins :=
  findPackedWitness solve alphabet state (state.1.map Prod.fst) []

/-- One compact-instance step. The direct restriction is tried first. A successful auxiliary
witness provides the next domains; otherwise the current instance is decided. -/
def advanceMaroti (f : A → A → A) (alphabet : List A) (fallback : A)
    (compile : State V A → V × A → State (V × A) A)
    (solveDirect : State V A → Bool) (solveAux : State (V × A) A → Bool) (state : State V A) :
    Reaction (DomainList V A) :=
  if solveDirect (directState f state) then (some true, state.1) else
    ((nonpermutationalCandidates f state.1).findSome? (fun pin => findAuxWitness alphabet solveAux (compile state pin))).elim
      (some false, state.1) (fun pins => (none, domainsFromWitness fallback pins state.1))

def decoded {D : V → Finset A} (fallback : A) (pins : AuxPins) (z : Expanded D) : A :=
  FiniteCSPWitnessSearch.assignment fallback pins (z.1, z.2.val)

/-- The compact step needs only the indicated correct direct decision and complete, sound
auxiliary witness callback. The compiler's own pin tests provide that contract. -/
theorem advanceMaroti_spec [Fintype V] (f : A → A → A) (alphabet : List A) (fallback : A)
    (compile : State V A → V × A → State (V × A) A)
    (solveDirect : State V A → Bool) (solveAux : State (V × A) A → Bool) {state : State V A}
    {D : V → Finset A} {K : Type} {scope : K → Finset V} {rows : Tables A scope}
    (hd : DomainModels D state.1) (hf : FiniteCSPMarotiRows.Closed f D) (hc : rowCompatible f rows)
    (hdirect : solveDirect (directState f state) = true ↔ ∃ a,
      DomainSolution (permutationalValues f D) (restrictValues (permutationalValues f D) rows) a)
    (hsound : ∀ z : Expanded D, z.2.val ∉ permutationalValues f D z.1 → ∀ p : AuxPins,
      findAuxWitness alphabet solveAux (compile state (z.1, z.2.val)) = some p →
      AuxiliarySolution f D rows (decoded fallback p) ∧ Pinned f D (decoded fallback p) z.1 z.2)
    (hcomplete : ∀ z : Expanded D, z.2.val ∉ permutationalValues f D z.1 →
      (∃ g, AuxiliarySolution f D rows g ∧ Pinned f D g z.1 z.2) →
      ∃ p, findAuxWitness alphabet solveAux (compile state (z.1, z.2.val)) = some p) :
    match advanceMaroti f alphabet fallback compile solveDirect solveAux state with
    | (some b, _) => b = true ↔ ∃ a, DomainSolution D rows a
    | (none, proposed) => ∃ E, DomainModels E proposed ∧ (∀ x, E x ⊆ D x) ∧
        domainMass E < domainMass D ∧ ((∃ a, DomainSolution E rows a) ↔ ∃ a, DomainSolution D rows a) := by
  cases h : solveDirect (directState f state) with
  | true =>
    obtain ⟨a, ha⟩ := hdirect.mp h
    have horig : DomainSolution D rows a :=
      ⟨fun k => (Finset.mem_filter.mp (ha.1 k)).1, fun x => (Finset.mem_filter.mp (ha.2 x)).1⟩
    simpa [advanceMaroti, h] using (show ∃ a, DomainSolution D rows a from ⟨a, horig⟩)
  | false =>
    cases ht : (nonpermutationalCandidates f state.1).findSome?
        (fun pin => findAuxWitness alphabet solveAux (compile state pin)) with
    | none =>
      simp only [advanceMaroti, h, Bool.false_eq_true, ite_false, ht, Option.elim_none, false_iff]
      rintro ⟨a, ha⟩
      rcases solution_has_branch f D rows hf ha with hfirst | ⟨x, d, hn, haux⟩
      · exact Bool.false_ne_true (h.symm.trans (hdirect.mpr ⟨a, hfirst⟩))
      · have hb : d.val ∉ permutationalValues f D x := fun hm => hn ((mem_permutationalValues f D hf x d).mp hm)
        have hz := (mem_nonpermutationalCandidates f hd hf x d.val).mpr ⟨d.property, hb⟩
        obtain ⟨p, hp⟩ := hcomplete ⟨x, d⟩ hb haux
        rw [List.findSome?_eq_none_iff.mp ht _ hz] at hp
        contradiction
    | some pins =>
      simp only [advanceMaroti, h, Bool.false_eq_true, ite_false, ht, Option.elim_some]
      obtain ⟨xs, ⟨x, a⟩, ys, he, hp, _⟩ := List.findSome?_eq_some_iff.mp ht
      have hm : (x, a) ∈ nonpermutationalCandidates f state.1 := by rw [he]; simp
      obtain ⟨ha, han⟩ := (mem_nonpermutationalCandidates f hd hf x a).mp hm
      let d : D x := ⟨a, ha⟩
      obtain ⟨haux, hpin⟩ := hsound ⟨x, d⟩ han pins hp
      obtain ⟨p, hcp, hep⟩ := extracts_consistent f D rows hf hc haux
      have hns : ¬ Function.Surjective (p x) := by
        have heq : p x = rightTranslation f D hf x d := by
          funext b
          exact Subtype.ext ((hep x b).trans (hpin b))
        rw [heq, ← mem_permutationalValues f D hf x d]
        exact han
      refine ⟨images D p, domainsFromWitness_models hd fallback pins p hep, images_subset D p,
        domainMass_lt D p ⟨x, hns⟩, ?_⟩
      refine Iff.trans ?_ (retract_sat_iff D p hcp)
      exact ⟨fun ⟨v, hv⟩ => ⟨v, fun k => Finset.mem_filter.mpr ⟨hv.1 k, fun y => hv.2 y.val⟩, hv.2⟩,
        fun ⟨v, hv⟩ => ⟨v, fun k => (Finset.mem_filter.mp (hv.1 k)).1, hv.2⟩⟩

end NspFormalization.FiniteCSPPackedMarotiStep
