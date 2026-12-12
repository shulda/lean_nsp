import NspFormalization.DalmauFixedTime
import NspFormalization.FiniteGMMBaseCompletion
import NspFormalization.FixedAlphabetEncoding

namespace NspFormalization.FiniteGMMBaseTables

open Cslib.Complexity Cslib.Encoding Cslib.Logic Cslib.Logic.PL
open FiniteGMM
open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3 indexed)

variable {A : Type} [DecidableEq A]

/-- A fixed language of explicit finite tables of arity at most `max 1 bound`,
    with the closure condition certified in each symbol. -/
abbrev Symbol (w : A → A → A → A) (bound : Nat) :=
  {t : (n : Fin (max 1 bound + 1)) × Finset (Fin n.val → A) //
    IsPolymorphism (indexed (baseCompletion w)) (t.2 : Set (Fin t.1.val → A))}

instance [Finite A] (w : A → A → A → A) (bound : Nat) : Finite (Symbol w bound) := by
  unfold Symbol
  infer_instance

def arity {w : A → A → A → A} {bound : Nat} (r : Symbol w bound) : Nat := r.val.1.val

def sem {w : A → A → A → A} {bound : Nat} (r : Symbol w bound) (xs : List A) : Bool :=
  if h : xs.length = arity r then
    decide ((fun i : Fin r.val.1.val => xs.get (Fin.cast h.symm i)) ∈ r.val.2)
  else false

@[simp] theorem sem_ofFn {w : A → A → A → A} {bound : Nat} (r : Symbol w bound)
    (a : Fin (arity r) → A) : sem r (List.ofFn a) = true ↔ a ∈ r.val.2 := by
  simp [sem, Fin.cast]
  rfl

theorem hasPolymorphism (w : A → A → A → A) (bound : Nat) :
    CSP.HasPolymorphism (arity (w := w) (bound := bound)) sem (indexed (baseCompletion w)) := by
  intro r a ha
  exact (sem_ofFn r _).mpr (r.property a (fun j => (sem_ofFn r _).mp (ha j)))

variable [Fintype A] [Inhabited A]

/-- The receiving language only depends on the global operation and arity bound. -/
theorem tableLanguage_mem_P (w : A → A → A → A) (bound : Nat) (hc : Term.Conservative w)
    (hw : WNU3 w) : ExactCSPSAT A (arity (w := w) (bound := bound)) sem ∈
      Cslib.Complexity.P (encCSP (FixedAlphabetEncoding.encFinite (Symbol w bound)) encNat) :=
  DalmauSolver.gmm_mem_P (FixedAlphabetEncoding.encFinite A)
    (FixedAlphabetEncoding.encFinite (Symbol w bound)) arity sem
    (baseCompletion_isGMM hc hw) (hasPolymorphism w bound)

end NspFormalization.FiniteGMMBaseTables
