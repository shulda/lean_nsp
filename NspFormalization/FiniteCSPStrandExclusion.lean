import NspFormalization.FiniteCSPMarotiPolymorphism
import NspFormalization.FiniteCSPVariableProjection

namespace NspFormalization.FiniteCSPStrandExclusion

open Cslib.Logic FiniteCSPThreeMinimal FiniteCSPRetraction FiniteCSPVariableProjection
open scoped BigOperators

universe u v w i
variable {A : Type u} {V : Type v} {K : Type w} {scope : K → Finset V}
variable (rows : Tables A scope) (chosen : V → Finset A)

/-- A source table synchronizes membership in the two chosen components. -/
def Local (x y : V) : Prop :=
  ∃ (k : K) (hx : x ∈ scope k) (hy : y ∈ scope k), ∀ a ∈ rows k,
    a ⟨x,hx⟩ ∈ chosen x ↔ a ⟨y,hy⟩ ∈ chosen y

theorem local_symm {x y : V} (h : Local rows chosen x y) : Local rows chosen y x := by
  obtain ⟨k,hx,hy,h⟩ := h
  exact ⟨k,hy,hx,fun a ha => (h a ha).symm⟩

abbrev Reach := Relation.ReflTransGen (Local rows chosen)

def Connected (keep : Finset V) : Prop := ∀ x ∈ keep, ∀ y ∈ keep, Reach rows chosen x y

/-- A global strand is the reachability class of any of its members. -/
def IsStrand (keep : Finset V) : Prop := ∃ x, ∀ y, y ∈ keep ↔ Reach rows chosen x y

theorem isStrand_connected {keep : Finset V} (h : IsStrand rows chosen keep) :
    Connected rows chosen keep := by
  obtain ⟨root,hr⟩ := h
  intro x hx y hy
  have hback : Reach rows chosen x root := by
    have hpath := (hr x).mp hx
    clear hx
    induction hpath with
    | refl => exact .refl
    | tail _ hxy ih => exact (Relation.ReflTransGen.single (local_symm rows chosen hxy)).trans ih
  exact hback.trans ((hr y).mp hy)

theorem solution_sync {a : V → A} (ha : Solution rows a) {x y : V} (h : Reach rows chosen x y) :
    a x ∈ chosen x ↔ a y ∈ chosen y := by
  induction h with
  | refl => rfl
  | tail _ he ih =>
    obtain ⟨k,hx,hy,hk⟩ := he
    exact ih.trans (hk (fun z => a z.val) (ha k))

variable [DecidableEq V] [DecidableEq A] (domain : V → Finset A) (keep : Finset V)

/-- The selected component values that are present in each current strand domain. -/
def strandDomains (x : keep) : Finset A := domain x.val ∩ chosen x.val

/-- Project to the strand and restrict the projected tables to the selected domains. -/
def strandTables : Tables A (fun k => subScope keep (scope k)) :=
  restrictValues (strandDomains chosen domain keep) (subTables keep rows)

omit [DecidableEq V] in
private theorem assignment_mem_strandDomains {a : V → A}
    (ha : ∀ x, a x ∈ domain x) (hchosen : ∀ x ∈ keep, a x ∈ chosen x) (x : keep) :
    a x.val ∈ strandDomains chosen domain keep x :=
  Finset.mem_inter.mpr ⟨ha x.val,hchosen x.val x.property⟩

/-- An original solution using the selected components on the strand solves its projection. -/
theorem restrict_solution {a : V → A} (ha : DomainSolution domain rows a)
    (hchosen : ∀ x ∈ keep, a x ∈ chosen x) :
    DomainSolution (strandDomains chosen domain keep) (strandTables rows chosen domain keep) (fun x => a x.val) := by
  refine ⟨fun k => Finset.mem_filter.mpr ⟨?_,fun z => ?_⟩,
    assignment_mem_strandDomains chosen domain keep ha.2 hchosen⟩
  · exact Finset.mem_image.mpr ⟨fun z => a z.val,ha.1 k,rfl⟩
  · exact assignment_mem_strandDomains chosen domain keep ha.2 hchosen z.val

/-- Failure on a connected strand rules its selected components out of every original solution. -/
theorem avoids_of_strand_unsat (hc : Connected rows chosen keep)
    (hu : ¬ ∃ g, DomainSolution (strandDomains chosen domain keep) (strandTables rows chosen domain keep) g)
    {a : V → A} (ha : DomainSolution domain rows a) : ∀ x ∈ keep, a x ∉ chosen x := by
  intro x hx hax
  apply hu
  exact ⟨_,restrict_solution rows chosen domain keep ha fun y hy =>
    (solution_sync rows chosen ha.1 (hc x hx y hy)).mp hax⟩

/-- Discard selected component values from the strand, leaving other domains in place. -/
def excludedDomains (x : V) : Finset A := if x ∈ keep then domain x \ chosen x else domain x

def excludedTables : Tables A scope := restrictValues (excludedDomains chosen domain keep) rows

theorem excludedDomains_subset (x : V) : excludedDomains chosen domain keep x ⊆ domain x := by
  by_cases hx : x ∈ keep
  · simpa only [excludedDomains,hx,ite_true] using Finset.sdiff_subset (s := domain x) (t := chosen x)
  · simp [excludedDomains,hx]

/-- Strand exclusion preserves the exact set of full assignments solving the input. -/
theorem excluded_solution_iff (hc : Connected rows chosen keep)
    (hu : ¬ ∃ g, DomainSolution (strandDomains chosen domain keep) (strandTables rows chosen domain keep) g)
    (a : V → A) :
    DomainSolution (excludedDomains chosen domain keep) (excludedTables rows chosen domain keep) a ↔
      DomainSolution domain rows a := by
  constructor
  · intro h
    exact ⟨fun k => (Finset.mem_filter.mp (h.1 k)).1,
      fun x => excludedDomains_subset chosen domain keep x (h.2 x)⟩
  · intro h
    have hav := avoids_of_strand_unsat rows chosen domain keep hc hu h
    have hdom (x : V) : a x ∈ excludedDomains chosen domain keep x := by
      by_cases hx : x ∈ keep
      · exact by simpa [excludedDomains,hx] using ⟨h.2 x,hav x hx⟩
      · simpa [excludedDomains,hx] using h.2 x
    exact ⟨fun k => Finset.mem_filter.mpr ⟨h.1 k,fun z => hdom z.val⟩,hdom⟩

/-- Removing at least one current domain value strictly decreases the total domain size. -/
theorem excluded_domainMass_lt [Fintype V] (hn : ∃ x ∈ keep, (domain x ∩ chosen x).Nonempty) :
    domainMass (excludedDomains chosen domain keep) < domainMass domain := by
  obtain ⟨x,hx,b,hb⟩ := hn
  have hb' := Finset.mem_inter.mp hb
  have hproper : excludedDomains chosen domain keep x ⊂ domain x :=
    Finset.ssubset_iff_subset_ne.mpr ⟨excludedDomains_subset chosen domain keep x,by
      intro he
      have hm : b ∈ excludedDomains chosen domain keep x := he.symm ▸ hb'.1
      have hbn : b ∉ chosen x := (Finset.mem_sdiff.mp (by simpa [excludedDomains,hx] using hm)).2
      exact hbn hb'.2⟩
  exact Finset.sum_lt_sum (fun y _ => Finset.card_le_card (excludedDomains_subset chosen domain keep y))
    ⟨x,Finset.mem_univ _,Finset.card_lt_card hproper⟩

theorem strandTables_preserves {I : Type i} {op : (I → A) → A}
    (hop : ∀ k, IsPolymorphism op (rows k : Set (Tuple A (scope k))))
    (hc : ∀ xs, ∃ j, op xs = xs j) (k : K) :
    IsPolymorphism op (strandTables rows chosen domain keep k : Set (Tuple A (subScope keep (scope k)))) :=
  restrictValues_preserves _ (subTables_preserves keep hop) hc k

theorem excludedTables_preserves {I : Type i} {op : (I → A) → A}
    (hop : ∀ k, IsPolymorphism op (rows k : Set (Tuple A (scope k))))
    (hc : ∀ xs, ∃ j, op xs = xs j) (k : K) :
    IsPolymorphism op (excludedTables rows chosen domain keep k : Set (Tuple A (scope k))) :=
  restrictValues_preserves _ hop hc k

theorem strandTables_card_le (k : K) : (strandTables rows chosen domain keep k).card ≤ (rows k).card :=
  (Finset.card_filter_le _ _).trans Finset.card_image_le

theorem excludedTables_card_le (k : K) : (excludedTables rows chosen domain keep k).card ≤ (rows k).card :=
  Finset.card_filter_le _ _

end NspFormalization.FiniteCSPStrandExclusion
