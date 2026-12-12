import NspFormalization.FiniteCSPRetraction

namespace NspFormalization.FiniteCSPConsistentDomains

open Cslib.Logic FiniteCSPThreeMinimal FiniteCSPRetraction
open scoped BigOperators

universe u v w i
variable {A : Type u} {V : Type v} {K : Type w} {scope : K → Finset V}
variable [DecidableEq A]

def withDomains (scope : K → Finset V) : K ⊕ V → Finset V := Sum.elim scope fun x => {x}

/-- Store the domain of every variable as a unary table before normalization. -/
def addDomains (D : V → Finset A) (rows : Tables A scope) : Tables A (withDomains scope)
  | .inl k => rows k
  | .inr x => (D x).image fun b => fun _ => b

theorem solution_addDomains_iff (D : V → Finset A) (rows : Tables A scope) (a : V → A) :
    Solution (addDomains D rows) a ↔ DomainSolution D rows a := by
  constructor
  · intro h
    refine ⟨fun k => h (.inl k),fun x => ?_⟩
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp (h (.inr x))
    have hx : x ∈ withDomains scope (.inr x) := Finset.mem_singleton_self x
    exact (congrFun he ⟨x,hx⟩) ▸ hb
  · rintro ⟨hs,hd⟩ (k | x)
    · exact hs k
    · apply Finset.mem_image.mpr
      refine ⟨a x,hd x,funext fun y => ?_⟩
      have hy : y.val = x := Finset.mem_singleton.mp y.property
      exact (congrArg a hy).symm

theorem addDomains_preserves {I : Type i} {op : (I → A) → A} (D : V → Finset A)
    {rows : Tables A scope} (h : ∀ k, IsPolymorphism op (rows k : Set (Tuple A (scope k))))
    (hc : ∀ xs, ∃ j, op xs = xs j) (k : K ⊕ V) :
    IsPolymorphism op (addDomains D rows k : Set (Tuple A (withDomains scope k))) := by
  cases k with
  | inl k => exact h k
  | inr x =>
    intro a ha
    choose b hb hb' using fun j => Finset.mem_image.mp (ha j)
    obtain ⟨j,hj⟩ := hc b
    refine Finset.mem_image.mpr ⟨b j,hb j,funext fun y => ?_⟩
    have he : b = fun i => a i y := funext fun i => congrFun (hb' i) y
    exact hj.symm.trans (congrArg op he)

variable [DecidableEq V]

/-- Read the live domain from the unary constraint attached to a variable. -/
def liveDomain (rows : Tables A (withSmall (withDomains scope))) (x : V) : Finset A :=
  (rows (.inl (.inr x))).image fun a => a ⟨x,Finset.mem_singleton_self x⟩

theorem mem_liveDomain_iff {rows : Tables A (withSmall (withDomains scope))}
    (hs : Supported rows) (k : (K ⊕ V) ⊕ SmallIndex V)
    (x : withSmall (withDomains scope) k) (b : A) :
    b ∈ liveDomain rows x.val ↔ ∃ a ∈ rows k, a x = b := by
  constructor
  · intro h
    obtain ⟨a,ha,ha'⟩ := Finset.mem_image.mp h
    obtain ⟨t,ht,he⟩ := hs (.inl (.inr x.val)) a ha k
    exact ⟨t,ht,(he.eq_on (Finset.mem_singleton_self x.val) x.property).symm.trans ha'⟩
  · rintro ⟨a,ha,ha'⟩
    obtain ⟨t,ht,he⟩ := hs k a ha (.inl (.inr x.val))
    exact Finset.mem_image.mpr ⟨t,ht,(he.eq_on x.property (Finset.mem_singleton_self x.val)).symm.trans ha'⟩

theorem solution_liveDomain_iff {rows : Tables A (withSmall (withDomains scope))} (a : V → A) :
    DomainSolution (liveDomain rows) rows a ↔ Solution rows a := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  intro x
  exact Finset.mem_image.mpr ⟨fun y => a y.val,h (.inl (.inr x)),rfl⟩

theorem partial_of_liveDomain {rows : Tables A (withSmall (withDomains scope))}
    (hs : Supported rows) (x : V) {b : A} (hb : b ∈ liveDomain rows x) :
    Partial rows (fun _ : ({x} : Finset V) => b) := by
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hb
  have hconst : a = fun _ => b := by
    funext y
    have hy : y = ⟨x,Finset.mem_singleton_self x⟩ :=
      Subtype.ext (Finset.mem_singleton.mp y.property)
    exact (congrArg a hy).trans he
  exact hconst ▸ (partial_iff_mem hs (.inl (.inr x)) a).mpr ha

variable [Fintype A] [Fintype V] [DecidableEq K] [Fintype K]

/-- Normalize after adding unary constraints, so support propagation also
    filters the domains of variables absent from the source constraints. -/
def prepare (D : V → Finset A) (rows : Tables A scope) : Tables A (withSmall (withDomains scope)) :=
  threeMinimal (addDomains D rows)

theorem prepare_solution_iff (D : V → Finset A) (rows : Tables A scope) (a : V → A) :
    DomainSolution (liveDomain (prepare D rows)) (prepare D rows) a ↔ DomainSolution D rows a :=
  (solution_liveDomain_iff _).trans
    ((threeMinimal_solution_iff _ _).trans (solution_addDomains_iff _ _ _))

theorem prepare_liveDomain_subset (D : V → Finset A) (rows : Tables A scope) (x : V) :
    liveDomain (prepare D rows) x ⊆ D x := by
  intro a ha
  obtain ⟨r,hr,he⟩ := Finset.mem_image.mp ha
  have hsub := propagate_subset (mass (addSmall (addDomains D rows))) (addSmall (addDomains D rows))
    (.inl (.inr x)) hr
  obtain ⟨b,hb,hrb⟩ := Finset.mem_image.mp hsub
  exact ((congrFun hrb ⟨x,Finset.mem_singleton_self x⟩).trans he) ▸ hb

theorem prepare_preserves {I : Type i} {op : (I → A) → A} (D : V → Finset A)
    {rows : Tables A scope} (h : ∀ k, IsPolymorphism op (rows k : Set (Tuple A (scope k))))
    (hc : ∀ xs, ∃ j, op xs = xs j) (k : (K ⊕ V) ⊕ SmallIndex V) :
    IsPolymorphism op (prepare D rows k : Set (Tuple A (withSmall (withDomains scope) k))) :=
  threeMinimal_preserves (addDomains_preserves D h hc) k

omit [DecidableEq A] [Fintype A] [Fintype V] [DecidableEq K] [Fintype K] in
theorem prepared_arity_le (bound : Nat) (h : ∀ k, (scope k).card ≤ bound)
    (k : (K ⊕ V) ⊕ SmallIndex V) : (withSmall (withDomains scope) k).card ≤ max 3 bound := by
  rcases k with (k | x) | j
  · exact (h k).trans (Nat.le_max_right _ _)
  · exact (show 1 ≤ max 3 bound from (by decide : 1 ≤ 3).trans (Nat.le_max_left _ _))
  · exact (smallScope_card_le j).trans (Nat.le_max_left _ _)

omit [DecidableEq A] [DecidableEq V] [DecidableEq K] [Fintype K] in
theorem domainMass_le_card (D : V → Finset A) :
    domainMass D ≤ Fintype.card V * Fintype.card A := by
  calc
    domainMass D ≤ ∑ _x : V, Fintype.card A :=
      Finset.sum_le_sum fun x _ => Finset.card_le_univ (D x)
    _ = _ := by simp

end NspFormalization.FiniteCSPConsistentDomains
