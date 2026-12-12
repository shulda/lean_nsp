import NspFormalization.StandardParentBatchController
import NspFormalization.StandardNativeOrientedSearchRecursion

namespace NspFormalization.StandardParentBatchRank

open StandardIndexEncoding
open StandardIndexedCertificate (Mask problem)
open StandardSearchRecursion (flat)
open StandardParentQueries (Packet)
open StandardParentBatch (Tests)
open StandardProtectedOracle (DecidesOn HardOK extendHard)
open StandardNativeOrientedSearchRecursion (DisplayGeometry display_correct_on)
open StandardNativeOrientedSearchTime (solveChild)
open StandardNativeOrientedQueries
open StandardParentBatchController

universe v p

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [DecidableEq S] (r : StandardNativeOrientedSearchTime.OrientedRank.{v,p} A)

noncomputable def answer (n : Nat) (next : Packet A → Bool) (I : Packet A) (E : Tests S) : Bool :=
  solveChild r.direction n next (StandardParentBatch.compile r.layout.scope r.layout.component I E)

noncomputable def rankStep (n : Nat) (next : Packet A → Bool) (J : Packet A) : Bool :=
  (solve r.layout.scope n (answer r n next) J).1

variable [∀ s, Nonempty (X s)]

/-- A rank can use the batched controller with the same least-witness
theorem and the display theorem on its compiled batch queries. -/
theorem rank_correct_on (n : Nat) (M : Mask A n) (Mnext : Mask A (n+1))
    (B : StandardNetwork.Rel A → Prop)
    (next : Packet A → Bool) (hn : DecidesOn (extendHard r.layout B) Mnext next)
    (hp : Nonempty (Sigma X))
    (hLeast : ∀ I : Packet A, valid (n+1) (flat I) = true →
      StandardParentQueries.relaxed r.layout.scope I ∈ problem M →
        ∃ w : StandardParentQueries.Values X, StandardParentPartitionState.Least r.layout.scope M I w)
    (hGeom : ∀ I : Packet A, HardOK B I → valid (n+1) (flat I) = true →
      ∀ E ⊆ StandardParentBatch.tests r.layout.scope I,
        DisplayGeometry r.direction n M Mnext
          (StandardParentBatch.compile r.layout.scope r.layout.component I E)
          (StandardParentBatch.query r.layout.scope I E)) :
    DecidesOn B M (rankStep r n next) := by
  intro J hJ
  apply solve_correct r.layout.scope M _ hp (allowed := HardOK B)
    (fun I q hI => (StandardProtectedOracle.hard_relabel _ I).mpr hI) _ hLeast J
    ((StandardProtectedOracle.hard_parent_initial J).mpr hJ)
  intro I hI hv E he
  have he' : StandardParentBatch.ValidTests r.layout.scope I E :=
    fun q hq => StandardParentBatch.tests_valid r.layout.scope I q (he hq)
  have hc : HardOK (extendHard r.layout B)
      (StandardParentBatch.compile r.layout.scope r.layout.component I E) := by
    apply StandardProtectedOracle.hard_compile r.layout I _ hI
    intro c hc
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hc
    exact Or.inr ⟨false,q.1.1,q.2.1,rfl⟩
  exact display_correct_on r.direction n M Mnext next hn _ _ hc (hGeom I hI hv E he)
    (StandardParentBatch.compile_valid r.layout.scope _ he' hv)

end NspFormalization.StandardParentBatchRank
