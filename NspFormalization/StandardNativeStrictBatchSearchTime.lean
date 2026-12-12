import NspFormalization.StandardParentBatchControllerTime
import NspFormalization.StandardStrictChildTime
import NspFormalization.StandardNativeStrictBatchSearch

namespace NspFormalization.StandardNativeStrictBatchSearchTime

open BinaryExtraction Cslib.Complexity HierarchicalProjectionReadout
open StandardParentQueries (Packet encPacket)
open StandardHierarchyPrefix
open StandardNativeDisplayUniformOrientation (sortDirection)
open StandardNativeOrientedQueries (orientedNext orientedNext_time)
open StandardNativeStrictBatchRank (answer rankRun)
open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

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

set_option maxHeartbeats 4000000 in
/-- The windowed strict-child oracle, including its initial batch compiler
    and packet-dependent orientation, runs in polynomial bit-time. -/
theorem answer_time (p : Level (A := A)) (n : Nat) (next : Packet A → Bool)
    (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (fun x : Packet A × StandardParentBatch.Tests S =>
      answer hom normal nonhard p n next x.1 x.2)
      (encProd encPacket (StandardParentBatchCompilerTime.encTests A)) encBool := by
  let D := sortDirection H p
  let saved := fun raw => orientedNext D raw next
  have horacle : ComputableInPolyTime (fun x : Packet A × Packet A => saved x.1 x.2)
      (encProd encPacket encPacket) encBool := orientedNext_time D next hn
  have hc := StandardStrictChildTime.solve_saved_time saved horacle n
  have hcompile := StandardParentBatchCompilerTime.compile_time (levelScope H p) (levelComponent H p)
  have hpair : ComputableInPolyTime (fun raw : Packet A => (raw,raw))
      encPacket (encProd encPacket encPacket) := id'.prod id'
  exact (hc.comp (hpair.comp hcompile)).of_enc_eq (fun _ => rfl)

/-- The exact rank decision used by the revised recursive solver is polynomial
    in the native packet encoding whenever its next-level procedure is. -/
theorem rank_time (p : Level (A := A)) (n : Nat) (next : Packet A → Bool)
    (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (fun J => (rankRun hom normal nonhard p n next J).1) encPacket encBool :=
  StandardParentBatchControllerTime.solve_time (levelScope H p) (answer hom normal nonhard p n next)
    (answer_time hom normal nonhard p n next hn) n

private theorem levels_time (leaf : Packet A → Bool)
    (hl : ComputableInPolyTime leaf encPacket encBool) (L : List (Level (A := A))) (n : Nat) :
    ComputableInPolyTime
      (StandardGroupedSearch.solveLevels
        (fun p n next J => (rankRun hom normal nonhard p n next J).1) leaf n L)
      encPacket encBool := by
  induction L generalizing n with
  | nil => exact hl
  | cons p L ih => exact rank_time hom normal nonhard p n _ (ih (n+1))

/-- The revised solver on the original CSLib native encoding is polynomial
    for a fixed schedule and a polynomial leaf solver. -/
theorem solve_time (leaf : Packet A → Bool)
    (hl : ComputableInPolyTime leaf encPacket encBool) (L : List (Level (A := A))) :
    ComputableInPolyTime (StandardNativeStrictBatchSearch.solve hom normal nonhard leaf L)
      (StandardNetwork.encoding A) encBool :=
  (levels_time hom normal nonhard leaf hl L 0).comp
    (StandardSearchRecursion.inputPacket_time.comp StandardSearchRecursion.rootInput_time)

end NspFormalization.StandardNativeStrictBatchSearchTime
