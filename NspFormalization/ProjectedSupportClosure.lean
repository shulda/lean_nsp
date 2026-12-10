import NspFormalization.ProjectedCommonBottomLift

set_option maxHeartbeats 3500000

namespace NspFormalization.ProjectedSupportClosure
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge ProjectedOwnerReadout ProjectedMixedAlgebraicity
open ProjectedComparisonMasks ProjectedComparisonLimit ProjectedComparisonCuts
open ProjectedSupportPlacement ProjectedSupportComparisonWitness ProjectedSupportDescent
open ProjectedSupportCutRepresentatives ProjectedSupportFreshParent ProjectedSupportProduct
open ProjectedSupportRoleCuts ProjectedSupportInitialReads ProjectedSupportOwnerTerminal
open ProjectedSupportOwnerAncestry ProjectedSupportEffectiveOwners ProjectedSupportSingleRead
open ProjectedCommonBottomLift NativeBottomFamily
open SafeBandCorrespondence SiteCyclicDiagram NativeSiteRecurrence
open CutGeometry TopCuts RankTransversal CoordinateForest OrbitAvoidance OrbitalRecurrenceTransfer
open SafeBandProjectedAge (Scheme Copy copyLanguage copy_finite projected_finite)

universe v z
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)

section Product
variable {I : Type z} {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles H P (c i) (e i)))
variable (i : I) (r : Reads H P (roles H P (c i) (e i)))
local notation "σ" => roles H P (c i) (e i)

/-- The nonempty generator of a real slot is its actual infinite bottom. -/
theorem real_generator_infinite (x : Sites H P M ref i) (j : Bool)
    (hr : r j = .real) (a : Entry H P M ha) (hm : a ∈ generatorEntries H P M ha ref i r x j) :
    Infinite (X (σ j).1) := by
  classical
  by_contra hn
  simp [generatorEntries,hr,generatorSlot,bottomSlot,hn,entries] at hm

/-- Read the unique generator of an infinite real slot literally. -/
theorem real_generator_entry (x : Sites H P M ref i) (j : Bool)
    (hr : r j = .real) (hi : Infinite (X (σ j).1)) :
    generatorEntries H P M ha ref i r x j =
      [.inr ⟨(chooseData (σ j).1 hom nonhard).index hi,
        bottomOwner H P M ha (σ j) (chooseData (σ j).1 hom nonhard) hi (x.val j)⟩] := by
  classical
  simp [generatorEntries,hr,generatorSlot,bottomSlot,hi,entries,bottomOwner]

/-- The actual bundle bottom agrees with the literal bottom slot when
    its data were obtained from the selected native bottom. -/
theorem bundle_bottom_agrees (B : Bundle H P σ)
    (hB : ∀ j, B.data j = chooseData (σ j).1 hom nonhard)
    (j : Bool) (x y : M.Point (σ j)) :
    agrees H P M ha (bottomSlot H P (σ j)) x y ↔
    sharedOwner H P M ha B j x = sharedOwner H P M ha B j y := by
  rw [shared_eq_iff H P M ha B j x y]
  have hi := B.infinite j
  simp only [bottomSlot,dite_eq_left hi,agrees]
  unfold bottomOwner
  rw [hB j]

/-- An uncovered mutual pair in two real slots produces a common bundle
    with distinct owners in the two actual witnesses. -/
theorem uncovered_bundle (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (x y : Sites H P M ref i) (hr : ∀ j, r j = .real)
    (a b : Entry H P M ha)
    (ha' : a ∈ generatorEntries H P M ha ref i r y false)
    (hb : b ∈ generatorEntries H P M ha ref i r y true)
    (hab : Determines H P M ha a b) (hba : Determines H P M ha b a)
    (hna : ¬ Covered H P M ha (generatorFrame H P M ha ref i r x) a) :
    ∃ B : Bundle H P σ,
      (∀ j, B.data j = chooseData (σ j).1 hom nonhard) ∧
      (∀ z : Sites H P M ref i, CommonSite H P M ha B z) ∧
      sharedOwner H P M ha B false (y.val false) ≠ sharedOwner H P M ha B false (x.val false) := by
  have hi (j : Bool) : Infinite (X (σ j).1) := by
    cases j
    · exact real_generator_infinite H P M ha ref i r y false (hr false) a ha'
    · exact real_generator_infinite H P M ha ref i r y true (hr true) b hb
  let D (j : Bool) := chooseData (σ j).1 hom nonhard
  rw [real_generator_entry H P M ha ref i r y false (hr false) (hi false)] at ha'
  rw [real_generator_entry H P M ha ref i r y true (hr true) (hi true)] at hb
  have ha'' := List.mem_singleton.mp ha'
  have hb' := List.mem_singleton.mp hb
  rw [ha'',hb'] at hab hba
  rw [ha''] at hna
  obtain ⟨B,hB,hall⟩ := mutual_bundle H P M ha homM D hi y hab hba
  refine ⟨B,hB,hall,?_⟩
  intro he
  have hh := (bundle_bottom_agrees H P M ha i B hB false (y.val false) (x.val false)).mpr he
  have hh' : bottomOwner H P M ha (σ false) (D false) (hi false) (y.val false) =
      bottomOwner H P M ha (σ false) (D false) (hi false) (x.val false) := by
    simpa [bottomSlot,hi false,agrees,bottomOwner,D] using hh
  apply hna
  refine ⟨.inr ⟨(D false).index (hi false),bottomOwner H P M ha (σ false) (D false) (hi false) (x.val false)⟩,
    generator_mem_frame H P M ha ref i r x false _ ?_,?_⟩
  · rw [real_generator_entry H P M ha ref i r x false (hr false) (hi false)]
    simp [D]
  · rw [← hh']
    exact fun _ h => h

end Product

end NspFormalization.ProjectedSupportClosure
