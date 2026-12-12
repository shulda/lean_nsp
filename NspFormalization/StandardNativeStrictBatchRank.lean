import NspFormalization.StandardParentBatchController
import NspFormalization.StandardHierarchyPrefix
import NspFormalization.StandardNativeDisplayUniformOrientation
import NspFormalization.StandardNativeOrientedQueries
import NspFormalization.StandardStrictChildController

namespace NspFormalization.StandardNativeStrictBatchRank

open BinaryExtraction Cslib.Complexity HierarchicalProjectionReadout
open StandardParentQueries StandardHierarchyPrefix
open StandardNativeDisplayUniformOrientation (sortDirection)
open StandardNativeOrientedQueries (orientedNext)

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

local notation "H" => HierarchicalRankCoverage.allHierarchy hom normal nonhard

local instance rootFinite : Finite (H).RootType :=
  HierarchicalRankCoverage.all_root_finite hom normal nonhard
local instance properFinite (k : ActualCutForest.CutIndex.Kind A) : Finite ((H).ProperType k) :=
  HierarchicalRankCoverage.all_proper_finite hom normal nonhard k

noncomputable def answer (p : Level (A := A)) (n : Nat) (next : Packet A → Bool)
    (I : Packet A) (E : StandardParentBatch.Tests S) : Bool :=
  let raw := StandardParentBatch.compile (levelScope H p) (levelComponent H p) I E
  StandardStrictChildController.solve n (orientedNext (sortDirection H p) raw next) raw

/-- The guarded native rank uses the strict-row solver for each batched
    parent request. Its second projection counts those requests. -/
noncomputable def rankRun (p : Level (A := A)) (n : Nat) (next : Packet A → Bool)
    (J : Packet A) : Bool × Nat :=
  StandardParentBatchController.solve (levelScope H p) n (answer hom normal nonhard p n next) J

theorem rankRun_calls (p : Level (A := A)) (n : Nat) (next : Packet A → Bool) (J : Packet A) :
    let m := StandardParentPartitionState.count (levelScope H p) (StandardParentPartitionState.initial J)
    (rankRun hom normal nonhard p n next J).2 ≤ (m+1)*(StandardParentBatch.budget (m^2)+2) :=
  StandardParentBatchController.solve_calls (levelScope H p) (d := n)
    (answer hom normal nonhard p n next) J

end NspFormalization.StandardNativeStrictBatchRank
