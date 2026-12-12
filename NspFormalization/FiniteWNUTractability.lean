import NspFormalization.StandardLeafTable

namespace NspFormalization

open Cslib.Logic.PL Cslib.Complexity

/-- Polynomial-time exact-arity CSP decision for a fixed finite template
admitting a conservative ternary weak near-unanimity polymorphism. -/
def FineWNUCertificate.FiniteWNUTractability : Prop :=
  ∀ (D R : Type) [Finite D] [Nonempty D] [Finite R]
    (arity : R → Nat) (sem : R → List D → Bool) (enc : R ↪ List Bool),
    (∃ g : D → D → D → D,
      (∀ a b c, g a b c = a ∨ g a b c = b ∨ g a b c = c) ∧
      StandardLeafTable.WNU3 g ∧ CSP.HasPolymorphism arity sem (StandardLeafTable.indexed g)) →
    ExactCSPSAT D arity sem ∈ P (encCSP enc Cslib.Encoding.encNat)

/-- The finite tractability contract independently of the fine-colour certificate. -/
abbrev FiniteWNUTractability := FineWNUCertificate.FiniteWNUTractability

end NspFormalization
