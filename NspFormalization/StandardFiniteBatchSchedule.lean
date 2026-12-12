import NspFormalization.StandardFiniteBatchReadout
import NspFormalization.StandardNativeStrictBatchSearch

namespace NspFormalization.StandardFiniteBatchSchedule

open StandardFiniteBatchReadout (Readout rank ofScope native_rank)
open StandardParentQueries (Packet)
open StandardHierarchyPrefix
open BinaryExtraction Cslib.Complexity
open StandardNativeDisplayUniformOrientation (sortDirection)

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable [DecidableEq S]

/-- The comparison search consumes a finite sequence of table readouts. -/
noncomputable def solve (leaf : Packet A → Bool) : Nat → List (Readout A) → Packet A → Bool
  | _, [] => leaf
  | n, r :: rs => fun I => (rank r n (solve leaf (n+1) rs) I).1

variable [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

local notation "H" => HierarchicalRankCoverage.allHierarchy hom normal nonhard
local instance rootFinite : Finite (H).RootType :=
  HierarchicalRankCoverage.all_root_finite hom normal nonhard
local instance properFinite (k : ActualCutForest.CutIndex.Kind A) : Finite ((H).ProperType k) :=
  HierarchicalRankCoverage.all_proper_finite hom normal nonhard k

noncomputable def readout (p : Level (A := A)) : Readout A :=
  ofScope (levelScope H p) (levelComponent H p) (sortDirection H p)

/-- Compiling the literal schedule into finite readouts preserves its entire
    recursion on every input and for every proposed leaf solver. -/
theorem solve_levels (leaf : Packet A → Bool) (n : Nat) (L : List (Level (A := A))) :
    solve leaf n (L.map (readout hom normal nonhard)) =
      StandardGroupedSearch.solveLevels
        (fun p i next J => (StandardNativeStrictBatchRank.rankRun hom normal nonhard p i next J).1)
        leaf n L := by
  induction L generalizing n with
  | nil => rfl
  | cons p L ih =>
    funext J
    change (rank (readout hom normal nonhard p) n
        (solve leaf (n+1) (L.map (readout hom normal nonhard))) J).1 =
      (StandardNativeStrictBatchRank.rankRun hom normal nonhard p n
        (StandardGroupedSearch.solveLevels
          (fun q i next I => (StandardNativeStrictBatchRank.rankRun hom normal nonhard q i next I).1)
          leaf (n+1) L) J).1
    rw [ih]
    exact congrArg Prod.fst (native_rank hom normal nonhard p n _ J)

variable [∀ s, Nonempty (X s)]

/-- An exact leaf for the actual schedule makes its table readouts decide
    every original native network. -/
theorem solve_native (hp : Nonempty (Sigma X)) (L : List (Level (A := A)))
    (ho : L.Pairwise Before) (hall : ∀ p, p ∈ L) (leaf : Packet A → Bool)
    (hl : StandardSearchRecursion.Decides (mask H (StandardGroupedSearch.processed L L.length)) leaf)
    (F : StandardCertificateTime.Input A) :
    solve leaf 0 (L.map (readout hom normal nonhard))
      (StandardSearchRecursion.inputPacket (StandardSearchRecursion.rootInput F)) = true ↔
      F ∈ StandardNetwork.problem A := by
  rw [solve_levels hom normal nonhard]
  exact StandardNativeStrictBatchSearch.solve_correct hom normal nonhard hp L ho hall leaf hl F

end NspFormalization.StandardFiniteBatchSchedule
