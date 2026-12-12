import NspFormalization.FiniteCSPThreeMinimal
import Mathlib.Data.Finset.Union

namespace NspFormalization.FiniteCSPPackedTables

open FiniteCSPThreeMinimal

universe u v w
variable {A : Type u} {V : Type v} {K : Type w} {scope : K → Finset V}

/-- Materialized dependent tables. Each entry holds an entire constraint table. -/
abbrev Bank (A : Type u) (scope : K → Finset V) := Finset ((k : K) × Finset (Tuple A (scope k)))

variable [DecidableEq V] [DecidableEq A] [DecidableEq K] [Fintype K]

def pack (rows : Tables A scope) : Bank A scope :=
  Finset.univ.map ⟨fun k => ⟨k,rows k⟩,fun _ _ h => congrArg Sigma.fst h⟩

def tables (bank : Bank A scope) : Tables A scope := fun k =>
  bank.biUnion (fun e => if h : e.1 = k then h ▸ e.2 else ∅)

omit [DecidableEq V] in
theorem tables_pack (rows : Tables A scope) : tables (pack rows) = rows := by
  funext k
  ext a
  constructor
  · intro h
    obtain ⟨e,he,ha⟩ := Finset.mem_biUnion.mp h
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp he
    change a ∈ (if h : j = k then h ▸ rows j else ∅) at ha
    by_cases h' : j = k
    · subst j
      simpa using ha
    · simp [h'] at ha
  · intro ha
    apply Finset.mem_biUnion.mpr
    refine ⟨⟨k,rows k⟩,Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩,?_⟩
    change a ∈ (if h : k = k then h ▸ rows k else ∅)
    simpa using ha

/-- The iteration state is data, so later passes read already computed rows. -/
def pass (bank : Bank A scope) : Bank A scope :=
  let rows := tables bank
  pack (fun k => (rows k).filter (fun a => ∀ j, ∃ b : rows j, Agrees a b.val))

theorem tables_pass (bank : Bank A scope) : tables (pass bank) = FiniteCSPThreeMinimal.pass (tables bank) := by
  rw [pass,tables_pack,FiniteCSPThreeMinimal.pass,tabulate_eq]

def run : Nat → Bank A scope → Bank A scope
  | 0, bank => bank
  | n+1, bank => run n (pass bank)

theorem tables_run (n : Nat) (bank : Bank A scope) : tables (run n bank) = propagate n (tables bank) := by
  induction n generalizing bank with
  | zero => rfl
  | succ n ih => simpa only [run,propagate,tables_pass] using ih (pass bank)

variable [Fintype V] [Fintype A]

/-- Executable normalization storing the actual table bank at every pass. -/
def normalize (rows : Tables A scope) : Bank A (withSmall scope) :=
  let augmented := addSmall rows
  run (mass augmented) (pack augmented)

theorem tables_normalize (rows : Tables A scope) : tables (normalize rows) = threeMinimal rows := by
  rw [normalize,tables_run,tables_pack,threeMinimal,enforce]

end NspFormalization.FiniteCSPPackedTables
