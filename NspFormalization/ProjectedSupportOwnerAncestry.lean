import NspFormalization.ProjectedSupportDescent
import NspFormalization.ProjectedComparisonBottomRead

set_option maxHeartbeats 3500000

namespace NspFormalization.ProjectedSupportOwnerAncestry
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge
open ProjectedOwnerReadout ProjectedMixedAlgebraicity CoordinateForest OrbitAvoidance CutGeometry
open ProjectedSupportDescent ProjectedSupportFreshParent ProjectedSupportCutRepresentatives
open ProjectedComparisonBottomRead
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels)

universe v z
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)

include hom nonhard in
omit [∀ s, Countable (X s)] in
/-- A participating real sort for a proper owner is infinite. -/
theorem participating_infinite (d : CutIndex A) {s : S} (f : SafeParentChart.ParentMap d.invariant s)
    (x : X s) : Infinite (X s) := by
  let : Infinite d.Point := ProjectedComparisonAmalgamation.cut_infinite (hom := hom) (nonhard := nonhard) d
  exact Infinite.of_surjective f (f.surjective (d.transitive (full_edge_transitive hom)) x)

include normal in
/-- Every proper owner map on a nonempty infinite real sort factors through
    the actual selected bottom, not through an independently chosen cut. -/
theorem parent_bottom_factor (d : CutIndex A) {s : S} (hi : Infinite (X s))
    (f : SafeParentChart.ParentMap d.invariant s) (x : X s) :
    ∃ k : CutIndex.Map ((NativeBottomFamily.chooseData s hom nonhard).index hi) d,
      k.comp (TopCuts.toCut (NativeBottomFamily.chooseData s hom nonhard).cut
        (NativeBottomFamily.chooseData s hom nonhard).invariant) = f := by
  let D := NativeBottomFamily.chooseData s hom nonhard
  let b := Quotient.mk D.cut x
  let G := (D.index hi).action.stabilizer b
  have hfin : Finite ((D.index hi).action.Orbit G b) := by
    apply Finite.of_injective (fun _ : (D.index hi).action.Orbit G b => ())
    intro u v _
    have he (z : (D.index hi).action.Orbit G b) : z.val = b := by
      obtain ⟨a,ha,hz⟩ := z.property
      exact hz.symm.trans ha
    exact Subtype.ext ((he u).trans (he v).symm)
  have hf := (HierarchicalBottomAlgebraicity.bottom_orbit_iff D hi G x).mpr hfin
  have hd := HierarchicalBottomAlgebraicity.finite_image f G x hf
  let : Infinite d.Point := ProjectedComparisonAmalgamation.cut_infinite (hom := hom) (nonhard := nonhard) d
  let : Infinite (X d.sort) := Infinite.of_surjective (Quotient.mk d.cut)
    (Quotient.mk_surjective : Function.Surjective (Quotient.mk d.cut))
  obtain ⟨k,hk⟩ := (OwnerFrameAlgebraicity.unary_owner_iff_map normal hom nonhard
    D.cut D.invariant d.cut d.invariant d.floor b (f x)).mp hd
  refine ⟨k,?_⟩
  apply Hom.ext
  intro y
  obtain ⟨a,ha⟩ := sort_transitive (full_edge_transitive hom) s x y
  change a.forward s x = y at ha
  rw [← ha]
  change k ((RootedMaps.cutAction D.cut D.invariant).act a b) = f ((sortAction A s).act a x)
  rw [k.equivariant,f.equivariant,hk]


section Projected
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)

include ha in
/-- Even in a split copied palette, a point carrying an actual proper
    coordinate cannot come from a finite original sort. -/
theorem projected_participating_infinite (d : CutIndex A) (c : Copy P)
    (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1)) (x : M.Point c) : Infinite (X c.1) := by
  obtain ⟨f,_,_,_⟩ := lift_frame H P M ha [⟨c,x⟩]
  exact participating_infinite (hom := hom) (nonhard := nonhard) d hc.some (f c ⟨x,by simp⟩)

/-- The factor map acts on the actual projected owner values, with the
    same copied representative on both sides. -/
theorem projected_bottom_ancestor (d : CutIndex A) (c : Copy P)
    (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1)) (x : M.Point c)
    (hi : Infinite (X c.1)) :
    ∃ k : CutIndex.Map ((NativeBottomFamily.chooseData c.1 hom nonhard).index hi) d,
      ownerAncestor H P M ha k (bottomOwner H P M ha c (NativeBottomFamily.chooseData c.1 hom nonhard) hi x) =
        copyOwner H P M ha d c hc x := by
  obtain ⟨f,_,_,_⟩ := lift_frame H P M ha [⟨c,x⟩]
  obtain ⟨k,_⟩ := parent_bottom_factor (hom := hom) (normal := normal) (nonhard := nonhard)
    d hi hc.some (f c ⟨x,by simp⟩)
  exact ⟨k,rfl⟩

/-- An owner determined by a real frame entry is already determined by
    that entry's actual bottom owner, including a nontrivial packet. -/
theorem real_determination_bottom (c : Copy P) (x : M.Point c)
    (d : CutIndex A) (y : Owner H P M ha d)
    (hr : Determines H P M ha (.inl ⟨c,x⟩) (.inr ⟨d,y⟩)) :
    ∃ hi : Infinite (X c.1),
      Determines H P M ha
        (.inr ⟨(NativeBottomFamily.chooseData c.1 hom nonhard).index hi,
          bottomOwner H P M ha c (NativeBottomFamily.chooseData c.1 hom nonhard) hi x⟩)
        (.inr ⟨d,y⟩) := by
  obtain ⟨p,hp,hy⟩ := hr ⟨c,x⟩ rfl
  have hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1) := by
    rw [← show p.val.1 = c from congrArg Sigma.fst hp]
    exact p.property
  have hcy : copyOwner H P M ha d c hc x = y := by
    have he : p = (⟨⟨c,x⟩,hc⟩ : Part H P M d) := Subtype.ext hp
    subst p
    exact hy
  let hi := projected_participating_infinite H P M ha d c hc x
  obtain ⟨k,hk⟩ := projected_bottom_ancestor H P M ha d c hc x hi
  refine ⟨hi,?_⟩
  rw [← hcy,← hk]
  exact ancestor_determines H P M ha k _

/-- Determination is the containment of entire representative fibres. -/
theorem determines_trans {a b d : Entry H P M ha}
    (hab : Determines H P M ha a b) (hbd : Determines H P M ha b d) :
    Determines H P M ha a d := fun z hz => hbd z (hab z hz)

/-- Finite real sorts cannot determine an infinite proper owner. -/
theorem finite_real_no_owner (c : Copy P) (x : M.Point c) (hf : Finite (X c.1))
    (d : CutIndex A) (y : Owner H P M ha d) :
    ¬ Determines H P M ha (.inl ⟨c,x⟩) (.inr ⟨d,y⟩) := by
  intro h
  obtain ⟨hi,_⟩ := real_determination_bottom H P M ha c x d y h
  exact hi.not_finite hf

end Projected

end NspFormalization.ProjectedSupportOwnerAncestry
