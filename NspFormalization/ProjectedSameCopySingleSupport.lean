import NspFormalization.ProjectedSupportClosure

set_option maxHeartbeats 1500000

namespace NspFormalization.ProjectedSameCopySingleSupport
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge ProjectedOwnerReadout ProjectedMixedAlgebraicity
open ProjectedSupportComparisonWitness ProjectedSupportDescent ProjectedSupportProduct
open ProjectedSupportOwnerAncestry ProjectedSupportEffectiveOwners ProjectedSupportClosure
open ProjectedSupportCutRepresentatives ProjectedSupportFreshParent
open ProjectedSelfCutExhaustion

open SafeBandCorrespondence SiteCyclicDiagram NativeSiteRecurrence
open CutGeometry TopCuts CoordinateForest OrbitAvoidance OrbitalRecurrenceTransfer
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels)

universe v z
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J}
variable {normal : ∀ J : S → Type v, TriangleNormal A J}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)

section Unary
variable (d : Copy P)

/-- Every invariant unary cut of the actual projected sort is literally
    equality of one read, without any auxiliary comparison model. -/
theorem unary_slot (E : Setoid (M.Point d)) (hE : ColourInvariant (M.colour d d) E) :
    ∃ r : Slot H P d, ∀ x y, E.r x y ↔ agrees H P M ha r x y := by
  classical
  let D : Cut (A := A) d.1 := ⟨ProjectedSelfCutExhaustion.pullSetoid H P M d ha E hE,
    ProjectedSelfCutExhaustion.pull_invariant H P M d ha E hE⟩
  have cut_read {a b : X d.1} {x y : M.Point d}
      (he : pairProject H (copyLabels P d) (copyLabels P d) a b = M.colour d d x y) :
      E.r x y ↔ D.val.r a b :=
    (ProjectedSelfCutExhaustion.pull_read H P M d ha E hE x y).symm.trans
      (HierarchicalSelfCuts.read_iff H P M d (M.colour d d) D.property he)
  by_cases heq : ∀ x y, D.val.r x y ↔ x = y
  · refine ⟨.real,fun x y => ?_⟩
    obtain ⟨a,b,_,_,he⟩ := ProjectedComparisonMasks.actual_pair H P M ha x y
    exact (cut_read he).trans ((heq a b).trans (slotCut_ambient H P M ha .real he).symm)
  by_cases hp : Proper D.val
  · have hn : ∃ x y, D.val.r x y ∧ x ≠ y := by
      by_contra hn
      apply heq
      intro x y
      exact ⟨fun h => by by_contra hne; exact hn ⟨x,y,h,hne⟩,fun h => h ▸ D.val.refl x⟩
    have hf : AboveFloor A d.1 D.val := fun F hF hm =>
      CutChain.matching_least (StandardNonhard.obstructionFree nonhard hom) F D.val hF D.property
        (BinarySections.pointAlign_of_homogeneous hom d.1) hm hn
    let k := selfIndex H P d D hf hp
    let hi := self_participates H P d D hf hp
    refine ⟨.owner k hi,fun x y => ?_⟩
    obtain ⟨a,b,_,_,he⟩ := ProjectedComparisonMasks.actual_pair H P M ha x y
    apply (cut_read he).trans
    symm
    change copyOwner H P M ha k d hi x = copyOwner H P M ha k d hi y ↔ _
    exact (owner_eq H P M ha k ⟨⟨d,x⟩,hi⟩ ⟨⟨d,y⟩,hi⟩).trans
      ((ProjectedOwnerReadout.read_iff H P M k (p := ⟨d,x⟩) (q := ⟨d,y⟩) he).trans
        (self_parent_iff H P d D hf a b))
  · have hall (x y : X d.1) : D.val.r x y := by
      by_contra h; exact hp ⟨x,y,h⟩
    refine ⟨.omitted,fun x y => ?_⟩
    obtain ⟨a,b,_,_,he⟩ := ProjectedComparisonMasks.actual_pair H P M ha x y
    exact ⟨fun _ => trivial,fun _ => (cut_read he).mpr (hall a b)⟩

variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)

include homM in
/-- Ambient automorphism invariance is exactly colour invariance for the
    purposes of the unary cut exhaustion theorem. -/
theorem unary_colour_invariant (E : Setoid (M.Point d))
    (hE : ∀ g : Relabelling M.palette, ∀ x y, E.r x y → E.r (g.forward d x) (g.forward d y)) :
    ColourInvariant (M.colour d d) E := by
  have transfer (x y a b : M.Point d) (he : M.colour d d x y = M.colour d d a b) : E.r x y → E.r a b := by
    obtain ⟨g,_,hg⟩ := full_edge_transitive homM d d (x,y) (a,b) he
    have hx : g.forward d x = a := congrArg Prod.fst hg
    have hy : g.forward d y = b := congrArg Prod.snd hg
    intro h
    simpa only [hx,hy] using hE g x y h
  intro x y a b he
  exact ⟨transfer x y a b he,transfer a b x y he.symm⟩

end Unary
end NspFormalization.ProjectedSameCopySingleSupport
