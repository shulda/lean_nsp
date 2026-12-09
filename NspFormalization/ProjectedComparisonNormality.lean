import NspFormalization.HierarchicalMixedFineTriangle
import NspFormalization.ProjectedComparisonMasks

set_option maxHeartbeats 2000000

namespace NspFormalization.ProjectedComparisonNormality
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge ProjectedComparisonMasks
open HierarchicalMixedFineTriangle
open SafeBandCorrespondence
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels converseLabel)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n) {c e : Copy P} (p : Site H P c e)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable {V : Copy P → Type v} (l : Labels M.palette V)

/-- The comparison tests are imposed on the entire finite diagram, not
    just the pairs mentioned by a network's original constraints. -/
def ComparisonLabels : Prop := ∀ i j x y,
  (i = c ∨ i = e) ∧ (j = c ∨ j = e) ∧ Mask H P p i j (l i j x y)

/-- Local triangle legality in the original projection suffices to test
    mixed visibility for every label satisfying the comparison masks. -/
theorem selfOnly (ha : ExactAge H P M) (hl : Admissible M.palette l)
    (hm : ComparisonLabels H P p M l) : SelfOnly H P M l := by
  intro i j hne x y
  obtain ⟨hi,hj,_⟩ := hm i j x y
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> subst i <;> subst j
  · exact (hne rfl).elim
  · obtain ⟨a,b,_,hab,_,_⟩ := hl.triangles c e e x y y
    have hb := (hm c e x y).2.2
    rw [← hab] at hb
    obtain ⟨q,hq⟩ := actual_mixed_visible H P p M ha hne a b hb
    exact ⟨q,hab.symm.trans hq⟩
  · obtain ⟨a,b,_,hab,_,_⟩ := hl.triangles c e e y x x
    have hb := (hm c e y x).2.2
    rw [← hab] at hb
    obtain ⟨q,hq⟩ := actual_mixed_visible H P p M ha (Ne.symm hne) a b hb
    refine ⟨A.converse c.1 e.1 q,?_⟩
    have he := hl.converse c e y x
    rw [hab.symm.trans hq] at he
    exact he
  · exact (hne rfl).elim

/-- Triangle completeness for the actual comparison age. All mask tests
    survive the simultaneous fine lift and the realization in the limit. -/
theorem comparison_normal (ha : ExactAge H P M) (hV : FiniteFamily V)
    (hl : Admissible M.palette l) (hm : ComparisonLabels H P p M l) :
    ∃ g : Assignment V M.Point, Admitted H P p M g ∧
      ∀ i j x y, M.colour i j (g i x) (g j y) = l i j x y := by
  obtain ⟨g,hg⟩ := visible_diagram_normal H P M l ha hV hl (selfOnly H P p M l ha hl hm)
  exact ⟨g,fun i j x y => by rw [hg i j x y]; exact hm i j x y,hg⟩

/-- Exact finite-diagram characterization, in the unexpanded original
    projected label type. No amalgamation or homogeneous comparison limit
    is assumed. -/
theorem comparison_realizable_iff (ha : ExactAge H P M) (hV : FiniteFamily V) :
    (∃ g : Assignment V M.Point, Admitted H P p M g ∧
      ∀ i j x y, M.colour i j (g i x) (g j y) = l i j x y) ↔
    Admissible M.palette l ∧ ComparisonLabels H P p M l := by
  constructor
  · rintro ⟨g,hg,hcol⟩
    have eq : l = fun i j x y => M.colour i j (g i x) (g j y) := by
      funext i j x y
      exact (hcol i j x y).symm
    refine ⟨?_,fun i j x y => ?_⟩
    · rw [eq]
      exact actual_admissible M.palette g
    · rw [← hcol i j x y]
      exact hg i j x y
  · rintro ⟨hl,hm⟩
    exact comparison_normal H P p M l ha hV hl hm

end NspFormalization.ProjectedComparisonNormality
