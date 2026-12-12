import NspFormalization.FineTableSiggers
import NspFormalization.HierarchicalRankCoverage

namespace NspFormalization.ZeroRankSiggers

open Cslib.Complexity FineTableWNUBridge FiniteTermTheorem
open HierarchicalRankCoverage NativeSiteRecurrence

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

/-- With no selected ranks, coverage forces recurrence of the original palette. -/
theorem recurrent_of_no_ranks
    (hzero : ¬ Nonempty (allHierarchy hom normal nonhard).Rank) : RecurrentRanks A := by
  apply recurrentRanks_of_self
  rintro s r ⟨x,y,rfl⟩
  by_contra hacyclic
  obtain ⟨k,_⟩ := all_coverage hom normal nonhard s x y hacyclic
  exact hzero ⟨k⟩

/-- The zero-rank branch yields a conservative Siggers polymorphism on the
    original realized colours and the original fine-table relations. -/
theorem native_siggers_of_no_ranks
    (hzero : ¬ Nonempty (allHierarchy hom normal nonhard).Rank) :
    ∃ g : (p : S × S) → (Fin 4 → Colour A p) → Colour A p,
      (∀ p, Siggers (g p)) ∧ (∀ p (x : Fin 4 → Colour A p), ∃ i, g p x = x i) ∧
      ∀ r (x : Fin 4 → ∀ i : (table A).Position r, Colour A ((table A).sort r i)),
        (∀ k, (table A).holds r (x k)) →
        (table A).holds r (fun i => g ((table A).sort r i) (fun k => x k i)) :=
  FineTableSiggers.native_siggers normal hom nonhard
    (recurrent_of_no_ranks hom normal nonhard hzero)

end NspFormalization.ZeroRankSiggers
