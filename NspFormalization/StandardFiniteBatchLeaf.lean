import NspFormalization.StandardIndexedTableReadout
import NspFormalization.StandardFiniteBatchSchedule

namespace NspFormalization.StandardFiniteBatchLeaf

open StandardIndexEncoding StandardHierarchyPrefix HierarchicalProjectionReadout BinaryExtraction
open Cslib.Complexity
open Cslib.Logic.PL (CSP Constraint)
open StandardParentQueries (Packet)
open StandardIndexedTableReadout (Data Domain Exact sem)

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable [DecidableEq S]
variable {d m : Nat}

/-- The expanded indices are read by a finite map from component slots to
    parent slots. The oracle takes a CSP over the readout leaf table. -/
def leaf (slot : Fin m → Fin d) (query : CSP (StandardIndexedCertificate.Rel A m) Nat → Bool)
    (I : Packet A) : Bool :=
  let F := I.1 ++ I.2
  if valid d F then
    let expand (a : Name) : Name := (a.1, List.ofFn fun i : Fin m => a.2.getD (slot i).val 0)
    query (StandardIndexedCertificate.compile m true (F.map (Constraint.relabel expand)))
  else false

variable [Finite S] [∀ s t, Fintype (A.Colour s t)] [∀ s t, DecidableEq (A.Colour s t)]
variable [∀ s, Countable (X s)] [∀ s, Nonempty (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (ls : Fin d → Level (A := A))
variable (e : Fin m ≃ H.Rank) (D : Covers H ls)

/-- The exact leaf of an actual schedule is determined by the finite slot
    map and the leaf readout. -/
theorem leaf_correct (hp : Nonempty (Sigma X)) (B : Data A m)
    (hB : Exact B (HierarchicalIndexReindex.mask H e))
    (query : CSP (StandardIndexedCertificate.Rel A m) Nat → Bool)
    (hQuery : ∀ F, query F = true ↔
      F ∈ ExactCSPSAT (Domain B) StandardIndexedCertificate.arity (sem B)) :
    StandardSearchRecursion.Decides (mask H ls) (leaf (fun i => D.slot (e i)) query) := by
  intro I
  let F := I.1 ++ I.2
  by_cases hv : valid d F = true
  · change (if valid d F then query (StandardIndexedCertificate.compile m true (expandInput H ls e D F))
      else false) = true ↔ F ∈ StandardIndexedCertificate.problem (mask H ls)
    rw [hv]
    change query (StandardIndexedCertificate.compile m true (expandInput H ls e D F)) = true ↔ _
    rw [hQuery]
    exact (StandardIndexedTableReadout.compile_correct B _ hB true
      ⟨fun _ => hp, fun _ => rfl⟩ normal _).trans ((expand_correct H ls e D F hv).symm)
  · have hm : F ∉ StandardIndexedCertificate.problem (mask H ls) := fun h => hv h.2.1
    simp [leaf, StandardSearchRecursion.flat, F, hv, hm]

end NspFormalization.StandardFiniteBatchLeaf
