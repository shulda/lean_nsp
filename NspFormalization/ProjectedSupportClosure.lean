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


section Reduction
variable {I : Type z} [DecidableEq I] {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles H P (c i) (e i)))
variable (E : Setoid ((i : I) → Sites H P M ref i))
variable (i : I) (p : ProjectedComparisonMasks.Site H P (c i) (e i))
variable (N : Model.{0,v,0} (copyLanguage P A)) (haN : ExactComparisonAge H P p N)
variable (D : FirstChoice H P M ref E i p)
variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
variable (hE : ∀ g x y, E.r x y → E.r (piAct (siteAct H P M ref) g x) (piAct (siteAct H P M ref) g y))
variable (hp : Read M.palette (ref i) (ref i) false true = p.label) (hne : c i ≠ e i)
variable {w : Site N.Point (roles H P (c i) (e i))}
variable (hw : ∀ a b, Read N.palette w w a b = Read M.palette (ref i) (ref i) a b)
variable (hroot : Finite H.RootType) (hproper : ∀ b, Finite (H.ProperType b))
variable (cmpHom : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette J)
local notation "σ" => roles H P (c i) (e i)

include homM hE hp hne haN hw hroot hproper cmpHom in
/-- An uncovered mutual pair in real slots permits retaining just a single
    common owner. Reclassify its saturated kernel by actual comparison descent. -/
theorem mutual_real_exact (hcount : Countable (Sigma N.Point)) (hre : RecurrentRanks N.palette)
    (r : Reads H P σ) (hr : ∀ j, r j = .real)
    (hfloor : ∀ l, Refines (initialFloor H P M ref E i p D l).val (slotCut H P (r l)).val)
    (x y : (j : I) → Sites H P M ref j) (hxy : E.r x y)
    (a b : Entry H P M ha)
    (ha' : a ∈ generatorEntries H P M ha ref i r (y i) false)
    (hb : b ∈ generatorEntries H P M ha ref i r (y i) true)
    (hab : Determines H P M ha a b) (hba : Determines H P M ha b a)
    (hna : ¬ Covered H P M ha (generatorFrame H P M ha ref i r (x i)) a) :
    ∃ s : Reads H P σ, s true = .omitted ∧
      (∀ b' (u v : Sites H P M ref i), (slice E i b').r u v ↔ same H P M ha s u.val v.val) := by
  obtain ⟨B,hB,hall,hsep⟩ := uncovered_bundle H P M ha ref i r homM (x i) (y i) hr a b ha' hb hab hba hna
  let r' : Reads H P σ := fun j => if j = false then bottomSlot H P (σ j) else .omitted
  have hrf : r' false = bottomSlot H P (σ false) := by simp [r']
  have hrt : r' true = .omitted := by simp [r']
  have hf (l : Bool) : Refines (initialFloor H P M ref E i p D l).val (slotCut H P (r' l)).val := by
    intro u v huv
    have he := hfloor l u v huv
    rw [hr l] at he
    exact bottom_refines H P (σ l) (slotCut H P (r' l)) u v he
  have hs (b' : (j : I) → Sites H P M ref j) (u v : Sites H P M ref i)
      (he : same H P M ha r' u.val v.val) : (slice E i b').r u v := by
    have h := he false
    rw [hrf] at h
    apply bundle_saturation H P M ha ref E i B homM hE x y hxy (hall (x i)) hsep b' u v
    exact (bundle_bottom_agrees H P M ha i B hB false (u.val false) (v.val false)).mp h
  obtain ⟨s,hso,_,hex⟩ := single_product_exact H P M ha ref E i p N haN D homM hE hp hne hw hroot hproper cmpHom
    hcount hre r' false true (by decide) hrt hf hs x
  exact ⟨s,hso,hex⟩

end Reduction

section ExactSingle
variable {I : Type z} [DecidableEq I] {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles H P (c i) (e i)))
variable (E : Setoid ((i : I) → Sites H P M ref i))
variable (i : I)
variable (hroot : Finite H.RootType) (hproper : ∀ b, Finite (H.ProperType b))
variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
variable (hE : ∀ g x y, E.r x y → E.r (piAct (siteAct H P M ref) g x) (piAct (siteAct H P M ref) g y))

include hroot hproper homM hE in
/-- Exact single-slot reads already have global ancestry closure, not just
    agreement under motions of one factor. -/
theorem exact_single_closure (s : Reads H P (roles H P (c i) (e i))) (j : Bool) (hj : s j = .omitted)
    (he : ∀ b (u v : Sites H P M ref i), (slice E i b).r u v ↔ same H P M ha s u.val v.val) :
    (∀ b u v, same H P M ha s u.val v.val → (slice E i b).r u v) ∧
      ∀ x y, E.r x y → ∀ t, Covered H P M ha (generatorFrame H P M ha ref i s (y i)) t →
        Covered H P M ha (generatorFrame H P M ha ref i s (x i)) t := by
  have sat : ∀ b u v, same H P M ha s u.val v.val → (slice E i b).r u v := fun b u v => (he b u v).mpr
  have term : EffectiveTerminal H P M ha ref E i s := by
    intro b l m _ u v huv _
    exact literal_effective H P M ha (s l) _ _ ((he b u v).mp huv l)
  refine ⟨sat,fun x y hxy => ?_⟩
  apply closure_of_no_mutual H P M ha ref E i s hroot hproper homM hE sat term x y hxy
  intro a ha' b hb _
  cases j
  · simp [generatorEntries,hj,generatorSlot,entries] at ha'
  · simp [generatorEntries,hj,generatorSlot,entries] at hb

end ExactSingle



section Full
open HierarchicalRankCoverage
variable {n' : (allHierarchy hom normal nonhard).Rank → Nat} (P' : Scheme S n')
variable (M' : Model.{0,v,0} (copyLanguage P' A))
variable (ha' : ExactAge (allHierarchy hom normal nonhard) P' M')
variable {I : Type z} [DecidableEq I] {c e : I → Copy P'}
variable (ref' : (i : I) → Site M'.Point (roles (allHierarchy hom normal nonhard) P' (c i) (e i)))
variable (E' : Setoid ((i : I) → Sites (allHierarchy hom normal nonhard) P' M' ref' i))
local notation "H'" => allHierarchy hom normal nonhard

/-- Every distinct-copy factor admits saturated reads whose actual owner
    generator closures are invariant on the entire product equivalence.
    The potentially uncovered pair of mutually determining real bottom
    generators has been eliminated by genuine bundle motion and descent. -/
theorem full_generator_closure
    (homM : ∀ J : Copy P' → Type v, ExtendsFiniteIsomorphisms M'.palette J)
    (hE : ∀ g x y, E'.r x y → E'.r (piAct (siteAct H' P' M' ref') g x) (piAct (siteAct H' P' M' ref') g y))
    (i : I) (p : ProjectedComparisonMasks.Site H' P' (c i) (e i))
    (hp : SiteCyclicDiagram.Read M'.palette (ref' i) (ref' i) false true = p.label) (hne : c i ≠ e i) :
    ∃ r : Reads H' P' (roles H' P' (c i) (e i)),
      (∀ b x y, same H' P' M' ha' r x.val y.val → (slice E' i b).r x y) ∧
      (∀ x y, E'.r x y → ∀ t, Covered H' P' M' ha' (generatorFrame H' P' M' ha' ref' i r (y i)) t →
        Covered H' P' M' ha' (generatorFrame H' P' M' ha' ref' i r (x i)) t) := by
  classical
  let : Finite (Copy P') := copy_finite P'
  obtain ⟨N,hcount,_,cmpHom,haN,_,_,_,hre⟩ := native_comparison_limit P' p M' ha'
  obtain ⟨w,hw⟩ := comparison_reference H' P' M' ha' ref' i p N haN hp
  let D := Classical.choice (choice_exists H' P' M' ref' E' i p)
  let b₀ (l : I) : Sites H' P' M' ref' l := ⟨ref' l,fun _ _ => rfl⟩
  let hr := all_root_finite hom normal nonhard
  let hpr := all_proper_finite hom normal nonhard
  have hre' := recurrentRanks_of_self hre
  obtain ⟨r,hfloor,hs,ht⟩ := exists_terminal_readouts H' P' M' ha' ref' E' i p N haN D homM hE hp hr hpr hne hw cmpHom hcount hre' b₀
  by_cases halias : HasOwnerAlias H' P' M' ha' ref' i r
  · obtain ⟨x,j,k,hjk,d,hc,hj,a,hm,hd⟩ := halias
    obtain ⟨s,hso,he⟩ := owner_alias_exact H' P' M' ha' ref' E' i p N haN D homM hE hp hne hw hr hpr cmpHom
      hcount hre' r x j k hjk d hc hj a hm hd hfloor hs b₀
    exact ⟨s,exact_single_closure H' P' M' ha' ref' E' i hr hpr homM hE s j hso he⟩
  · by_cases hm : ∃ x y, E'.r x y ∧
        ∃ a ∈ generatorEntries H' P' M' ha' ref' i r (y i) false,
        ∃ b ∈ generatorEntries H' P' M' ha' ref' i r (y i) true,
        Determines H' P' M' ha' a b ∧ Determines H' P' M' ha' b a ∧
        ¬ Covered H' P' M' ha' (generatorFrame H' P' M' ha' ref' i r (x i)) a ∧
        ¬ Covered H' P' M' ha' (generatorFrame H' P' M' ha' ref' i r (x i)) b
    · obtain ⟨x,y,hxy,a,ha,b,hb,hab,hba,hna,hnb⟩ := hm
      have hf := (alias_or_real H' P' M' ha' ref' i r (y i) false true (by decide) a b ha hb hba).resolve_left halias
      have ht' := (alias_or_real H' P' M' ha' ref' i r (y i) true false (by decide) b a hb ha hab).resolve_left halias
      have hreal (j : Bool) : r j = .real := by cases j <;> assumption
      obtain ⟨s,hso,he⟩ := mutual_real_exact H' P' M' ha' ref' E' i p N haN D homM hE hp hne hw hr hpr cmpHom
        hcount hre' r hreal hfloor x y hxy a b ha hb hab hba hna
      exact ⟨s,exact_single_closure H' P' M' ha' ref' E' i hr hpr homM hE s true hso he⟩
    · refine ⟨r,hs,fun x y hxy => ?_⟩
      apply closure_of_no_mutual H' P' M' ha' ref' E' i r hr hpr homM hE hs
        (terminal_effective H' P' M' ha' ref' E' i r p N haN ht) x y hxy
      intro a ha b hb hab
      exact hm ⟨x,y,hxy,a,ha,b,hb,hab⟩

end Full

end NspFormalization.ProjectedSupportClosure
