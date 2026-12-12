import NspFormalization.StandardNativeStrictBatchSearchTime
import NspFormalization.StandardFiniteDetachmentEndgame

namespace NspFormalization.StandardNativeStrictBatchDichotomy

open Cslib.Complexity BinaryExtraction StandardHierarchyPrefix
open Cslib.Encoding Turing.MultiTapeTM
open StandardNativeStrictBatchSearch (exists_leaf_time solve solve_correct)

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable [∀ s, Nonempty (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)

include hom normal in
/-- The nonhard branch uses the verified strict-row and batched parent search. -/
theorem native_mem_P
    (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hp : Nonempty (Sigma X)) :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) := by
  obtain ⟨L, hall, ho, _⟩ := exists_schedule (A := A)
  obtain ⟨leaf, ht, hl⟩ := exists_leaf_time hom normal nonhard L ho hall
  refine ⟨solve hom normal nonhard leaf L, ?_, ?_⟩
  · exact StandardNativeStrictBatchSearchTime.solve_time hom normal nonhard leaf ht L
  · intro F
    exact (solve_correct hom normal nonhard hp L ho hall leaf hl F).symm

include hom normal in
/-- Reattach finite sorts to the new polynomial solver for the infinite sorts. -/
theorem dichotomy :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) ∨
      NPComplete (StandardNetwork.encoding A) (StandardNetwork.problem A) := by
  apply StandardFiniteDetachmentEndgame.dichotomy_of_infinite normal hom
  intro hne _ normal' hom' nonhard'
  obtain ⟨s⟩ := hne
  exact native_mem_P hom' normal' nonhard' ⟨⟨s, Classical.choice (inferInstance : Nonempty (X s.val))⟩⟩

end NspFormalization.StandardNativeStrictBatchDichotomy
