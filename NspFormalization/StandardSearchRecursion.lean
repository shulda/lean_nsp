import NspFormalization.StandardSearchCore
import NspFormalization.StandardHierarchicalIndex

namespace NspFormalization.StandardSearchRecursion

open StandardIndexEncoding Cslib.Complexity

universe v p
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [DecidableEq S]

section HierarchyLeaf

open HierarchicalProjectionReadout HierarchicalCopiedAge SafeBandProjectedAge HierarchicalProjectionMatch
open BinaryExtraction AgeExtensionSchedule
open HierarchicalIndexTable (CopyLaws RawCopyOp)
open HierarchicalIndexReindex (mask)
open StandardIndexedCertificate (Mask)

variable [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable [∀ s, Nonempty (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}

/-- Connect the native recursive solver to the existing finite indexed table,
    with its conservative WNU and copy-operation premises left explicit. -/
theorem native_mem_P_of_hierarchy_leaf (H : Hierarchy hom normal nonhard)
    [Finite H.Rank] (rs : List (RankConfig.{v,p} A)) (e : Fin rs.length ≃ H.Rank)
    (M : (n : Nat) → Mask A n) (hp : Nonempty (Sigma X))
    (hroot : RootMask (M 0)) (hg : RankGeometries M 0 rs)
    (hleaf : M rs.length = mask H e)
    (hfinite : FineWNUCertificate.FiniteWNUTractability)
    (available : ∀ n : H.Rank → Nat, (∀ k, 3 ≤ n k) →
      ∃ N : Model.{0,v,0} (copyLanguage (nativeScheme H n) A),
        ExactAge H (nativeScheme H n) N ∧
          ∃ f : RawCopyOp (A := A) H (nativeScheme H n), CopyLaws H N f) :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) := by
  apply native_mem_P M hp rs hroot hg
  rw [hleaf]
  exact StandardHierarchicalIndex.native_mem_P H e hfinite available

end HierarchyLeaf

end NspFormalization.StandardSearchRecursion
