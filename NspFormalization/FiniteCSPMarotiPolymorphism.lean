import NspFormalization.FiniteCSPMarotiCompile
import NspFormalization.FiniteCSPMarotiLevel

namespace NspFormalization

open Cslib.Logic FiniteCSPThreeMinimal

universe u v w i
variable {A : Type u} {V : Type v} {K : Type w} {scope : K → Finset V}

namespace FiniteCSPRetraction

variable [DecidableEq A]

/-- Filtering a table to explicit unary domains preserves its conservative
    polymorphisms. -/
theorem restrictValues_preserves {I : Type i} {op : (I → A) → A}
    {rows : Tables A scope} (D : V → Finset A)
    (hop : ∀ k, IsPolymorphism op (rows k : Set (Tuple A (scope k))))
    (hc : ∀ xs, ∃ j, op xs = xs j) (k : K) :
    IsPolymorphism op (restrictValues D rows k : Set (Tuple A (scope k))) := by
  intro a ha
  have hin (j : I) := Finset.mem_filter.mp (ha j)
  apply Finset.mem_filter.mpr
  refine ⟨hop k a (fun j => (hin j).1),?_⟩
  intro x
  obtain ⟨j,hj⟩ := hc (fun j => a j x)
  change op (fun j => a j x) ∈ D x.val
  rw [hj]
  exact (hin j).2 x

theorem retract_preserves {I : Type i} {op : (I → A) → A}
    {rows : Tables A scope} (D : V → Finset A) (p : (x : V) → D x → D x)
    (hop : ∀ k, IsPolymorphism op (rows k : Set (Tuple A (scope k))))
    (hc : ∀ xs, ∃ j, op xs = xs j) (k : K) :
    IsPolymorphism op (retract D p rows k : Set (Tuple A (scope k))) :=
  restrictValues_preserves (images D p) hop hc k

end FiniteCSPRetraction

namespace FiniteCSPMarotiPolymorphism

open FiniteCSPMarotiRows (rowCompatible)
open FiniteCSPMarotiLevel (binary binary_absorb_left)
open FiniteCSPMarotiCompile (Key pinnedScope pinnedTables pinnedTables_preserves)
open FiniteTermTheorem (Term)
open StandardLeafTable (indexed WNU3)

variable {w : A → A → A → A} {rows : Tables A scope}

/-- The normalized binary term acts on compatible original rows. -/
theorem rowCompatible_of_wnu
    (hop : ∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k)))) :
    rowCompatible (binary w) rows := by
  intro k a b ha hb
  let c : Tuple A (scope k) := fun x => w (a x) (b x) (b x)
  have hc : c ∈ rows k := hop k ![a,b,b] (by intro j; fin_cases j <;> assumption)
  exact hop k ![a,a,c] (by intro j; fin_cases j <;> assumption)

/-- A compiled pin preserves the specific WNU of the source tables. -/
theorem pinnedTables_preserve_wnu [DecidableEq A] (hc : Term.Conservative w) (hw : WNU3 w)
    (hop : ∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k))))
    (D : V → Finset A) (x : V) (d : D x) (k : Key D rows x) :
    IsPolymorphism (indexed w)
      (pinnedTables D rows (binary w) x d k : Set (Tuple A (pinnedScope D rows x k))) := by
  apply pinnedTables_preserves D rows (binary w) (binary_absorb_left hc hw)
    (rowCompatible_of_wnu hop) hop
  intro xs
  rcases hc (xs 0) (xs 1) (xs 2) with h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

end FiniteCSPMarotiPolymorphism

end NspFormalization
