import CslibFrontier.Logics.Polymorphism
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

namespace NspFormalization.FiniteCSPThreeMinimal

open Cslib.Logic
open scoped BigOperators

universe u v w i

variable {A : Type u} {V : Type v} {K : Type w}

abbrev Tuple (A : Type u) (scope : Finset V) := (x : scope) → A

/-- A collection of explicit relation tables with fixed variable scopes. -/
abbrev Tables (A : Type u) (scope : K → Finset V) := (k : K) → Finset (Tuple A (scope k))

variable [DecidableEq V] {scope : K → Finset V}

/-- The two rows have equal projections to the intersection of their scopes. -/
def Agrees {s t : Finset V} (a : Tuple A s) (b : Tuple A t) : Prop :=
  ∀ x : (s ∩ t : Finset V), a ⟨x.val,(Finset.mem_inter.mp x.property).1⟩ =
    b ⟨x.val,(Finset.mem_inter.mp x.property).2⟩

instance [DecidableEq A] {s t : Finset V} (a : Tuple A s) (b : Tuple A t) : Decidable (Agrees a b) :=
  inferInstanceAs (Decidable (∀ x : (s ∩ t : Finset V),
    a ⟨x.val,(Finset.mem_inter.mp x.property).1⟩ = b ⟨x.val,(Finset.mem_inter.mp x.property).2⟩))

theorem Agrees.eq_on {s t : Finset V} {a : Tuple A s} {b : Tuple A t} (h : Agrees a b)
    {x : V} (hs : x ∈ s) (ht : x ∈ t) : a ⟨x,hs⟩ = b ⟨x,ht⟩ :=
  h ⟨x,Finset.mem_inter.mpr ⟨hs,ht⟩⟩

theorem Agrees.eq {s : Finset V} {a b : Tuple A s} (h : Agrees a b) : a = b := by
  funext x
  exact h.eq_on x.property x.property

def Solution (rows : Tables A scope) (a : V → A) : Prop := ∀ k, (fun x => a x.val) ∈ rows k

/-- A partial assignment agrees on each overlap with a row of that constraint. -/
def Partial (rows : Tables A scope) {s : Finset V} (a : Tuple A s) : Prop :=
  ∀ k, ∃ b ∈ rows k, Agrees a b

/-- Every surviving row has support in each table on the common variables. -/
def Supported (rows : Tables A scope) : Prop :=
  ∀ k (a : Tuple A (scope k)), a ∈ rows k → Partial rows a

section Propagation

variable [DecidableEq A] [DecidableEq K] [Fintype K]

private def selectRow (k : K) (entry : (j : K) × Tuple A (scope j)) : Option (Tuple A (scope k)) :=
  if h : entry.1 = k then some (h ▸ entry.2) else none

omit [DecidableEq V] [DecidableEq A] [Fintype K] in
private theorem selectRow_eq {entry : (j : K) × Tuple A (scope j)} {k : K} {row : Tuple A (scope k)}
    (h : selectRow k entry = some row) : entry = ⟨k,row⟩ := by
  rcases entry with ⟨j,a⟩
  by_cases h' : j = k
  · subst j
    simpa [selectRow] using h
  · simp [selectRow,h'] at h

private def tableAt (entries : Finset ((j : K) × Tuple A (scope j))) (k : K) : Finset (Tuple A (scope k)) :=
  entries.filterMap (selectRow k) (fun _ _ _ ha hb =>
    (selectRow_eq (Option.mem_def.mp ha)).trans (selectRow_eq (Option.mem_def.mp hb)).symm)

/-- Materialize all rows before the next pass reads the resulting tables. -/
def tabulate (rows : Tables A scope) : Tables A scope :=
  let entries := Finset.univ.sigma rows
  fun k => tableAt entries k

omit [DecidableEq V] [DecidableEq A] in
theorem tabulate_eq (rows : Tables A scope) : tabulate rows = rows := by
  funext k
  ext a
  change a ∈ tableAt (Finset.univ.sigma rows) k ↔ a ∈ rows k
  constructor
  · intro h
    obtain ⟨p,hp,ha⟩ := (Finset.mem_filterMap _).mp h
    rw [selectRow_eq ha] at hp
    exact (Finset.mem_sigma.mp hp).2
  · intro h
    exact (Finset.mem_filterMap _).mpr ⟨⟨k,a⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,h⟩,by simp [selectRow]⟩

/-- One simultaneous pass of support deletion. -/
def pass (rows : Tables A scope) : Tables A scope :=
  tabulate (fun k => (rows k).filter (fun a => ∀ j, ∃ b : rows j, Agrees a b.val))

theorem mem_pass {rows : Tables A scope} {k : K} {a : Tuple A (scope k)} :
    a ∈ pass rows k ↔ a ∈ rows k ∧ Partial rows a := by
  rw [pass,tabulate_eq,Finset.mem_filter]
  refine and_congr_right (fun _ => ?_)
  exact ⟨fun h j => let ⟨b,hb⟩ := h j; ⟨b.val,b.property,hb⟩,
    fun h j => let ⟨b,hb,he⟩ := h j; ⟨⟨b,hb⟩,he⟩⟩

theorem pass_subset (rows : Tables A scope) (k : K) : pass rows k ⊆ rows k :=
  fun _ ha => (mem_pass.mp ha).1

theorem pass_eq_iff (rows : Tables A scope) : pass rows = rows ↔ Supported rows := by
  constructor
  · intro h k a ha
    exact (mem_pass.mp (show a ∈ pass rows k from h.symm ▸ ha)).2
  · intro h
    funext k
    exact Finset.Subset.antisymm (pass_subset rows k) (fun a ha => mem_pass.mpr ⟨ha,h k a ha⟩)

theorem solution_pass_iff (rows : Tables A scope) (a : V → A) :
    Solution (pass rows) a ↔ Solution rows a :=
  ⟨fun h k => pass_subset rows k (h k),
    fun h k => mem_pass.mpr ⟨h k,fun j => ⟨fun x => a x.val,h j,fun _ => rfl⟩⟩⟩

/-- Support propagation preserves every common polymorphism of the tables. -/
theorem pass_preserves {I : Type i} {op : (I → A) → A} {rows : Tables A scope}
    (h : ∀ k, IsPolymorphism op (rows k : Set (Tuple A (scope k)))) (k : K) :
    IsPolymorphism op (pass rows k : Set (Tuple A (scope k))) := by
  classical
  intro a ha
  have hr (j : I) := mem_pass.mp (ha j)
  apply mem_pass.mpr
  refine ⟨h k a (fun j => (hr j).1),?_⟩
  intro l
  choose b hb hmatch using fun j => (hr j).2 l
  refine ⟨fun x => op (fun j => b j x),h l b hb,?_⟩
  intro x
  exact congrArg op (funext fun j => hmatch j x)

/-- Total number of rows which can still be removed. -/
def mass (rows : Tables A scope) : Nat := ∑ k, (rows k).card

theorem pass_eq_or_mass_lt (rows : Tables A scope) : pass rows = rows ∨ mass (pass rows) < mass rows := by
  classical
  by_cases h : pass rows = rows
  · exact Or.inl h
  · right
    have hex : ∃ k, pass rows k ≠ rows k := not_forall.mp (fun h => ‹pass rows ≠ rows› (funext h))
    obtain ⟨k,hk⟩ := hex
    exact Finset.sum_lt_sum (fun j _ => Finset.card_le_card (pass_subset rows j))
      ⟨k,Finset.mem_univ _,Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨pass_subset rows k,hk⟩)⟩

/-- Iterate with explicit fuel, keeping the underlying scopes unchanged. -/
def propagate : Nat → Tables A scope → Tables A scope
  | 0, rows => rows
  | n+1, rows => propagate n (pass rows)

theorem propagate_of_fixed {rows : Tables A scope} (h : pass rows = rows) (n : Nat) :
    propagate n rows = rows := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [propagate,h,ih]

theorem propagate_fixed (n : Nat) (rows : Tables A scope) (h : mass rows ≤ n) :
    pass (propagate n rows) = propagate n rows := by
  induction n generalizing rows with
  | zero =>
    rcases pass_eq_or_mass_lt rows with hf | hl
    · exact hf
    · omega
  | succ n ih =>
    rcases pass_eq_or_mass_lt rows with hf | hl
    · simpa only [propagate_of_fixed hf] using hf
    · exact ih (pass rows) (by omega)

theorem propagate_solution_iff (n : Nat) (rows : Tables A scope) (a : V → A) :
    Solution (propagate n rows) a ↔ Solution rows a := by
  induction n generalizing rows with
  | zero => rfl
  | succ n ih => exact (ih (pass rows)).trans (solution_pass_iff rows a)

theorem propagate_preserves {I : Type i} {op : (I → A) → A} (n : Nat) (rows : Tables A scope)
    (h : ∀ k, IsPolymorphism op (rows k : Set (Tuple A (scope k)))) (k : K) :
    IsPolymorphism op (propagate n rows k : Set (Tuple A (scope k))) := by
  induction n generalizing rows with
  | zero => exact h k
  | succ n ih => exact ih (pass rows) (pass_preserves h)

theorem propagate_subset (n : Nat) (rows : Tables A scope) (k : K) : propagate n rows k ⊆ rows k := by
  induction n generalizing rows with
  | zero => exact fun _ h => h
  | succ n ih => exact (ih (pass rows)).trans (pass_subset rows k)

/-- At most the initial number of rows is needed to reach support closure. -/
def enforce (rows : Tables A scope) : Tables A scope := propagate (mass rows) rows

theorem enforce_supported (rows : Tables A scope) : Supported (enforce rows) :=
  (pass_eq_iff _).mp (propagate_fixed _ _ (le_refl _))

theorem enforce_solution_iff (rows : Tables A scope) (a : V → A) :
    Solution (enforce rows) a ↔ Solution rows a := propagate_solution_iff _ _ _

theorem enforce_preserves {I : Type i} {op : (I → A) → A} {rows : Tables A scope}
    (h : ∀ k, IsPolymorphism op (rows k : Set (Tuple A (scope k)))) (k : K) :
    IsPolymorphism op (enforce rows k : Set (Tuple A (scope k))) := propagate_preserves _ _ h k

end Propagation

def restrict {s t : Finset V} (h : s ⊆ t) (b : Tuple A t) : Tuple A s :=
  fun x => b ⟨x.val,h x.property⟩

def project [DecidableEq A] {s t : Finset V} (h : s ⊆ t) (rows : Finset (Tuple A t)) : Finset (Tuple A s) :=
  rows.image (restrict h)

/-- At a fixed point all tables have the same projection to every shared
    subscope, in particular the pair overlap of any two triple scopes. -/
theorem project_eq [DecidableEq A] {rows : Tables A scope} (h : Supported rows)
    (j k : K) {s : Finset V} (hj : s ⊆ scope j) (hk : s ⊆ scope k) :
    project hj (rows j) = project hk (rows k) := by
  have forward (j k : K) (hj : s ⊆ scope j) (hk : s ⊆ scope k) :
      project hj (rows j) ⊆ project hk (rows k) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨c,hc,he⟩ := h j b hb k
    exact Finset.mem_image.mpr ⟨c,hc,funext fun x => (he.eq_on (hj x.property) (hk x.property)).symm⟩
  exact Finset.Subset.antisymm (forward j k hj hk) (forward k j hk hj)

theorem partial_restrict {rows : Tables A scope} {s t : Finset V} (h : s ⊆ t) {b : Tuple A t}
    (hb : Partial rows b) : Partial rows (restrict h b) := by
  intro k
  obtain ⟨c,hc,he⟩ := hb k
  refine ⟨c,hc,?_⟩
  intro x
  exact he.eq_on (h (Finset.mem_inter.mp x.property).1) (Finset.mem_inter.mp x.property).2

/-- In a stabilized table, the surviving rows are exactly the partial
    solutions on its scope. -/
theorem partial_iff_mem {rows : Tables A scope} (h : Supported rows) (k : K) (a : Tuple A (scope k)) :
    Partial rows a ↔ a ∈ rows k := by
  refine ⟨fun ha => ?_,h k a⟩
  obtain ⟨b,hb,he⟩ := ha k
  exact he.eq.symm ▸ hb

/-- A partial solution extends to any table scope containing its variables. -/
theorem extend_to_scope {rows : Tables A scope} (h : Supported rows) (k : K)
    {s : Finset V} (hs : s ⊆ scope k) {a : Tuple A s} (ha : Partial rows a) :
    ∃ b : Tuple A (scope k), Partial rows b ∧ restrict hs b = a := by
  obtain ⟨b,hb,he⟩ := ha k
  refine ⟨b,h k b hb,?_⟩
  funext x
  exact (he.eq_on x.property (hs x.property)).symm

def CoversSmall (scope : K → Finset V) : Prop :=
  ∀ s : Finset V, s.card ≤ 3 → ∃ k, scope k = s

theorem extend_to_small {rows : Tables A scope} (h : Supported rows) (hc : CoversSmall scope)
    {s t : Finset V} (hs : s ⊆ t) (ht : t.card ≤ 3) {a : Tuple A s} :
    Partial rows a ↔ ∃ b : Tuple A t, Partial rows b ∧ restrict hs b = a := by
  refine ⟨fun ha => ?_,fun ⟨b,hb,he⟩ => he ▸ partial_restrict hs hb⟩
  obtain ⟨k,hk⟩ := hc t ht
  subst t
  exact extend_to_scope h k hs ha

/- Allowing absent entries gives all scopes of size at most three, including
the empty scope, with only a cube of the variable alphabet as index set. -/
abbrev SmallIndex (V : Type v) := Option V × Option V × Option V

def smallScope (i : SmallIndex V) : Finset V :=
  (i.1.toList ++ i.2.1.toList ++ i.2.2.toList).toFinset

theorem smallScope_card_le (i : SmallIndex V) : (smallScope i).card ≤ 3 := by
  have ho (x : Option V) : x.toList.length ≤ 1 := by cases x <;> simp
  refine (List.toFinset_card_le _).trans ?_
  simp only [List.length_append]
  have h₁ := ho i.1
  have h₂ := ho i.2.1
  have h₃ := ho i.2.2
  omega

theorem smallScope_surj (t : Finset V) (ht : t.card ≤ 3) : ∃ i : SmallIndex V, smallScope i = t := by
  have hlen : t.toList.length ≤ 3 := by simpa using ht
  have hset : t.toList.toFinset = t := Finset.toList_toFinset _
  rcases he : t.toList with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,l⟩⟩⟩⟩ <;> rw [he] at hset
  · exact ⟨(none,none,none),hset⟩
  · exact ⟨(some a,none,none),hset⟩
  · exact ⟨(some a,some b,none),hset⟩
  · exact ⟨(some a,some b,some c),hset⟩
  · simp only [he,List.length_cons] at hlen
    omega

def withSmall (scope : K → Finset V) : K ⊕ SmallIndex V → Finset V :=
  Sum.elim scope smallScope

theorem withSmall_covers (scope : K → Finset V) : CoversSmall (withSmall scope) := by
  intro t ht
  obtain ⟨k,hk⟩ := smallScope_surj t ht
  exact ⟨.inr k,hk⟩

variable [Fintype A]

/-- Add the initially unrestricted relations on the small scopes. -/
def addSmall (rows : Tables A scope) : Tables A (withSmall scope)
  | .inl k => rows k
  | .inr _ => Finset.univ

theorem addSmall_solution_iff (rows : Tables A scope) (a : V → A) :
    Solution (addSmall rows) a ↔ Solution rows a := by
  refine ⟨fun h k => h (.inl k),fun h k => ?_⟩
  cases k with
  | inl k => exact h k
  | inr k => exact Finset.mem_univ _

theorem addSmall_preserves {I : Type i} {op : (I → A) → A} {rows : Tables A scope}
    (h : ∀ k, IsPolymorphism op (rows k : Set (Tuple A (scope k)))) (k : K ⊕ SmallIndex V) :
    IsPolymorphism op (addSmall rows k : Set (Tuple A (withSmall scope k))) := by
  cases k with
  | inl k => exact h k
  | inr k => exact fun _ _ => Finset.mem_univ _

variable [DecidableEq A] [DecidableEq K] [Fintype K] [Fintype V]

omit [DecidableEq A] [DecidableEq K] in
/-- The additional tables contribute at most a cube of the variable alphabet
    times a cube of the value alphabet to the initial row budget. -/
theorem mass_addSmall_le (rows : Tables A scope) : mass (addSmall rows) ≤
    mass rows + (Fintype.card V + 1)^3 * (Fintype.card A + 1)^3 := by
  unfold mass
  rw [Fintype.sum_sum_type]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _ : SmallIndex V, (Fintype.card A + 1)^3 := by
      apply Finset.sum_le_sum
      intro i _
      change Fintype.card (Tuple A (smallScope i)) ≤ _
      rw [Fintype.card_fun,Fintype.card_coe]
      exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (smallScope_card_le i))
    _ = _ := by
      simp [Finset.sum_const,SmallIndex,Fintype.card_prod,pow_succ,Nat.nsmul_eq_mul,Nat.mul_assoc]

/-- Add all small scopes and reach a fixed point of support deletion. -/
def threeMinimal (rows : Tables A scope) : Tables A (withSmall scope) := enforce (addSmall rows)

theorem threeMinimal_supported (rows : Tables A scope) : Supported (threeMinimal rows) :=
  enforce_supported _

theorem threeMinimal_rows_le (rows : Tables A scope) : mass (threeMinimal rows) ≤
    mass rows + (Fintype.card V + 1)^3 * (Fintype.card A + 1)^3 := by
  refine le_trans ?_ (mass_addSmall_le rows)
  exact Finset.sum_le_sum (fun k _ => Finset.card_le_card (propagate_subset _ (addSmall rows) k))

theorem threeMinimal_solution_iff (rows : Tables A scope) (a : V → A) :
    Solution (threeMinimal rows) a ↔ Solution rows a :=
  (enforce_solution_iff _ _).trans (addSmall_solution_iff _ _)

theorem threeMinimal_preserves {I : Type i} {op : (I → A) → A} {rows : Tables A scope}
    (h : ∀ k, IsPolymorphism op (rows k : Set (Tuple A (scope k)))) (k : K ⊕ SmallIndex V) :
    IsPolymorphism op (threeMinimal rows k : Set (Tuple A (withSmall scope k))) :=
  enforce_preserves (addSmall_preserves h) k

theorem threeMinimal_extend (rows : Tables A scope) {s t : Finset V}
    (hs : s ⊆ t) (ht : t.card ≤ 3) (a : Tuple A s) :
    Partial (threeMinimal rows) a ↔
      ∃ b : Tuple A t, Partial (threeMinimal rows) b ∧ restrict hs b = a :=
  extend_to_small (threeMinimal_supported rows) (withSmall_covers scope) hs ht

end NspFormalization.FiniteCSPThreeMinimal
