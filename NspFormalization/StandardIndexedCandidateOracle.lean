import NspFormalization.StandardIndexedTableReadout
import NspFormalization.FiniteCSPPackedFinal

namespace NspFormalization.StandardIndexedCandidateOracle

open Cslib.Complexity Cslib.Encoding Cslib.Logic.PL Turing.MultiTapeTM
open StandardIndexedTableReadout (Data Domain sem)
open StandardIndexedCertificate (RawDomain Rel arity encoding encRel)

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable [Fintype S] [DecidableEq S] [∀ s t, Fintype (A.Colour s t)]
variable [∀ s t, DecidableEq (A.Colour s t)] {m : Nat}

/-- Every WNU-certified decorated table has an exact polynomial-time decision
    oracle, even when its masks have no geometric interpretation. -/
theorem exists_oracle (B : Data A m)
    (hw : ∃ f : Domain B → Domain B → Domain B → Domain B,
      (∀ a b c, f a b c = a ∨ f a b c = b ∨ f a b c = c) ∧
      StandardLeafTable.WNU3 f ∧ CSP.HasPolymorphism arity (sem B) (StandardLeafTable.indexed f)) :
    ∃ query : CSP (Rel A m) Nat → Bool,
      ComputableInPolyTime query (encoding A m) encBool ∧
      ∀ F, query F = true ↔ F ∈ ExactCSPSAT (Domain B) arity (sem B) := by
  let : Fintype (RawDomain A m) := inferInstance
  let : Finite (Domain B) := Finite.of_injective Subtype.val Subtype.val_injective
  let : Nonempty (Domain B) := ⟨⟨none,rfl⟩⟩
  obtain ⟨query,hq,hs⟩ := FiniteCSPPackedSolver.finiteWNUTractability (Domain B) (Rel A m)
    arity (sem B) (encRel A m) hw
  exact ⟨query,hq,fun F => (hs F).symm⟩

end NspFormalization.StandardIndexedCandidateOracle
