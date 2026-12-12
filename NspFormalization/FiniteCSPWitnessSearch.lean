import NspFormalization.FiniteCSPRetraction

namespace NspFormalization.FiniteCSPWitnessSearch

open FiniteCSPThreeMinimal FiniteCSPRetraction

universe u v w
variable {A : Type u} {V : Type v} {K : Type w} {scope : K → Finset V}

abbrev Pins (V : Type v) (A : Type u) := List (V × A)

def Respects (a : V → A) (pins : Pins V A) : Prop :=
  ∀ p ∈ pins, a p.1 = p.2

/-- At each variable test the values in order and extend only the first
    feasible choice. The query at the end also covers an empty variable list. -/
def search (ask : Pins V A → Bool) (domain : V → List A) :
    List V → Pins V A → Option (Pins V A)
  | [], pins => if ask pins then some pins else none
  | x :: xs, pins =>
    match (domain x).find? (fun b => ask ((x,b) :: pins)) with
    | none => none
    | some b => search ask domain xs ((x,b) :: pins)

variable {ask : Pins V A → Bool} {domain : V → List A} {good : (V → A) → Prop}
variable (hask : ∀ pins, ask pins = true ↔ ∃ a, good a ∧ Respects a pins)

include hask

/-- A successful search yields feasible pins, retains the initial pins,
    and chooses a value for every variable in the supplied list. -/
theorem search_sound {xs : List V} {pins result : Pins V A}
    (h : search ask domain xs pins = some result) :
    (∃ a, good a ∧ Respects a result) ∧
      (∀ p ∈ pins, p ∈ result) ∧ (∀ x ∈ xs, ∃ b, (x,b) ∈ result) := by
  induction xs generalizing pins with
  | nil =>
    by_cases hq : ask pins = true
    · have he : pins = result := by simpa [search,hq] using h
      subst result
      exact ⟨(hask _).mp hq,fun _ hp => hp,by simp⟩
    · simp [search,hq] at h
  | cons x xs ih =>
    cases hf : (domain x).find? (fun b => ask ((x,b) :: pins)) with
    | none => simp [search,hf] at h
    | some b =>
      have hr := ih (by simpa only [search,hf] using h)
      refine ⟨hr.1,fun p hp => hr.2.1 p (List.mem_cons_of_mem _ hp),?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨b,hr.2.1 _ List.mem_cons_self⟩
      · exact hr.2.2 y hy

/-- Every feasible partial assignment yields a result if the candidate lists
    cover the values of the satisfying assignments. -/
theorem search_complete (hcover : ∀ a, good a → ∀ x, a x ∈ domain x)
    {xs : List V} {pins : Pins V A} (h : ∃ a, good a ∧ Respects a pins) :
    ∃ result, search ask domain xs pins = some result := by
  induction xs generalizing pins with
  | nil => exact ⟨pins,by simp [search,(hask _).mpr h]⟩
  | cons x xs ih =>
    cases hf : (domain x).find? (fun b => ask ((x,b) :: pins)) with
    | none =>
      obtain ⟨a,ha,hp⟩ := h
      have hy : ask ((x,a x) :: pins) = true := (hask _).mpr ⟨a,ha,by
        intro p hp'
        rcases List.mem_cons.mp hp' with rfl | hp'
        · rfl
        · exact hp p hp'⟩
      exact False.elim ((List.find?_eq_none.mp hf _ (hcover a ha x)) hy)
    | some b =>
      have hs : ask ((x,b) :: pins) = true :=
        List.find?_some (p := fun b => ask ((x,b) :: pins)) hf
      simpa only [search,hf] using ih ((hask _).mp hs)

omit hask

section Decode

variable [DecidableEq V]

def assignment (fallback : A) (pins : Pins V A) (x : V) : A :=
  ((pins.find? fun p => decide (p.1 = x)).map Prod.snd).getD fallback

theorem assignment_eq (fallback : A) {pins : Pins V A} {a : V → A}
    (ha : Respects a pins) (hcover : ∀ x, ∃ b, (x,b) ∈ pins) :
    assignment fallback pins = a := by
  funext x
  cases he : pins.find? (fun p => decide (p.1 = x)) with
  | none =>
    obtain ⟨b,hb⟩ := hcover x
    exact False.elim ((List.find?_eq_none.mp he _ hb) (decide_eq_true rfl))
  | some p =>
    have hx : p.1 = x :=
      of_decide_eq_true (List.find?_some (p := fun p : V × A => decide (p.1 = x)) he)
    rw [assignment,he]
    exact (ha p (List.mem_of_find?_eq_some he)).symm.trans (congrArg a hx)

include hask in
theorem search_assignment (fallback : A) {xs : List V} {pins result : Pins V A}
    (hcover : ∀ x, x ∈ xs)
    (h : search ask domain xs pins = some result) :
    good (assignment fallback result) ∧ Respects (assignment fallback result) pins := by
  obtain ⟨⟨a,ha,hr⟩,hp,hx⟩ := search_sound hask h
  rw [assignment_eq fallback hr (fun x => hx x (hcover x))]
  exact ⟨ha,fun p ht => hr p (hp p ht)⟩

end Decode

section Tables

variable [DecidableEq A] [DecidableEq V]

/-- Unary pins are implemented by shrinking the existing domains. Inconsistent
    pins give an empty domain at their variable. -/
def pinDomains (D : V → Finset A) (pins : Pins V A) (x : V) : Finset A :=
  (D x).filter (fun b => pins.all fun p => decide (p.1 = x → p.2 = b))

theorem pinDomains_subset (D : V → Finset A) (pins : Pins V A) (x : V) :
    pinDomains D pins x ⊆ D x := fun _ h => (Finset.mem_filter.mp h).1

theorem domainSolution_pin_iff (D : V → Finset A) (rows : Tables A scope)
    (pins : Pins V A) (a : V → A) :
    DomainSolution (pinDomains D pins) (restrictValues (pinDomains D pins) rows) a ↔
      DomainSolution D rows a ∧ Respects a pins := by
  constructor
  · intro h
    refine ⟨⟨fun k => (Finset.mem_filter.mp (h.1 k)).1,
      fun x => pinDomains_subset D pins x (h.2 x)⟩,?_⟩
    intro p hp
    have hall := (Finset.mem_filter.mp (h.2 p.1)).2
    exact ((of_decide_eq_true (List.all_eq_true.mp hall p hp)) rfl).symm
  · rintro ⟨h,hp⟩
    have hd (x : V) : a x ∈ pinDomains D pins x := by
      refine Finset.mem_filter.mpr ⟨h.2 x,List.all_eq_true.mpr ?_⟩
      intro p hmem
      exact decide_eq_true (fun hx => (hp p hmem).symm.trans (congrArg a hx))
    exact ⟨fun k => Finset.mem_filter.mpr ⟨h.1 k,fun x => hd x.val⟩,hd⟩

/-- Search-to-decision reduction for the current tables. The solver is called
    only on restrictions of the current domains and tables. -/
def findSolution (solve : (V → Finset A) → Tables A scope → Bool)
    (D : V → Finset A) (rows : Tables A scope) (vars : List V) (values : V → List A)
    (fallback : A) : Option (V → A) :=
  let ask := fun p => solve (pinDomains D p) (restrictValues (pinDomains D p) rows)
  (search ask values vars []).map (assignment fallback)

theorem findSolution_spec (solve : (V → Finset A) → Tables A scope → Bool)
    (D : V → Finset A) (rows : Tables A scope) (vars : List V) (values : V → List A)
    (fallback : A) (hvars : ∀ x, x ∈ vars) (hvalues : ∀ x b, b ∈ D x → b ∈ values x)
    (hsolve : ∀ p, solve (pinDomains D p) (restrictValues (pinDomains D p) rows) = true ↔
      ∃ a, DomainSolution (pinDomains D p) (restrictValues (pinDomains D p) rows) a) :
    (∀ a, findSolution solve D rows vars values fallback = some a → DomainSolution D rows a) ∧
      ((∃ a, findSolution solve D rows vars values fallback = some a) ↔
        ∃ a, DomainSolution D rows a) := by
  let ask := fun p => solve (pinDomains D p) (restrictValues (pinDomains D p) rows)
  have hask (p : Pins V A) : ask p = true ↔ ∃ a, DomainSolution D rows a ∧ Respects a p := by
    simpa only [ask,domainSolution_pin_iff] using hsolve p
  have hs (a : V → A) (h : findSolution solve D rows vars values fallback = some a) :
      DomainSolution D rows a := by
    change (search ask values vars []).map (assignment fallback) = some a at h
    obtain ⟨pins,hp,hval⟩ := Option.map_eq_some_iff.mp h
    rw [← hval]
    exact (search_assignment hask fallback hvars hp).1
  refine ⟨hs,fun ⟨a,ha⟩ => ⟨a,hs a ha⟩,?_⟩
  rintro ⟨a,ha⟩
  obtain ⟨p,hp⟩ := search_complete (xs := vars) hask (fun b hb x => hvalues x (b x) (hb.2 x))
    (pins := []) ⟨a,ha,by simp [Respects]⟩
  refine ⟨assignment fallback p,?_⟩
  change (search ask values vars []).map (assignment fallback) = some (assignment fallback p)
  simp only [hp,Option.map_some]

end Tables

end NspFormalization.FiniteCSPWitnessSearch
