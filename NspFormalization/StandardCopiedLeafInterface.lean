import NspFormalization.HierarchicalIndexTable
import NspFormalization.HierarchicalRankCoverage

namespace NspFormalization.StandardGroupedSearch

open Cslib.Complexity
open HierarchicalRankCoverage HierarchicalCopiedAge SafeBandProjectedAge AgeExtensionSchedule
open HierarchicalIndexTable (RawCopyOp CopyLaws)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (ha : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

local notation "Hactual" => allHierarchy ha hn hh
local instance copiedLeafRankFinite : Finite (Hactual).Rank := all_rank_finite ha hn hh

/-- The finite copied ages carrying the conservative operation required by
    the existing leaf compiler. -/
def CopiesAvailable : Prop :=
  ∀ n : (Hactual).Rank → Nat, (∀ k, 3 ≤ n k) →
    ∃ N : Model.{0,v,0} (copyLanguage (nativeScheme Hactual n) A),
      ExactAge Hactual (nativeScheme Hactual n) N ∧
      ∃ f : RawCopyOp (A := A) Hactual (nativeScheme Hactual n), CopyLaws Hactual N f

end NspFormalization.StandardGroupedSearch
