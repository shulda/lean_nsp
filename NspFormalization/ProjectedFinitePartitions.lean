import NspFormalization.ProjectedCanonicalStabilizer

set_option maxHeartbeats 600000

namespace NspFormalization.ProjectedFinitePartitions
open OrbitAvoidance FineOrbitIndex FineEdgeAlgebraicSupport
noncomputable section
universe g u v z

section Abstract
variable {G : Type g} [Group G] {Y : Type u}

/-- The orbit of an equivalence class injects into the actual quotient.
    No transitivity assumption is necessary for this index bound. -/
theorem class_index_ne_zero (T : Action G Y) (D : Setoid Y)
    (hD : FineTableAffineFibres.Invariant T.act D) (x : Y)
    (hf : Finite (Quotient D)) : (classSubgroup T D hD x).relIndex (⊤ : Subgroup G) ≠ 0 := by
  let K := classSubgroup T D hD x
  let f : G ⧸ K → Quotient D := Quotient.lift (fun g => Quotient.mk _ (T.act g x)) (by
    intro a b hab
    exact Quotient.sound ((related_iff T D hD x a b).mpr (QuotientGroup.leftRel_apply.mp hab)))
  have hinj : Function.Injective f := by
    intro a b hab
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective b
    apply QuotientGroup.eq.mpr
    apply (related_iff T D hD x g h).mp
    exact Quotient.exact (s := D) hab
  let := hf
  let : Finite (G ⧸ K) := Finite.of_injective f hinj
  change K.relIndex ⊤ ≠ 0
  rw [Subgroup.relIndex_top_right]
  exact Nat.ne_of_gt Nat.card_pos

end Abstract

open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge ProjectedOwnerReadout ProjectedMixedAlgebraicity
open ProjectedSupportComparisonWitness ProjectedSupportDescent ProjectedSupportProduct ProjectedSupportOwnerAncestry
open ProjectedSupportEffectiveOwners ProjectedSupportClosure ProjectedProductFixer ProjectedCanonicalStabilizer
open SafeBandCorrespondence SiteCyclicDiagram NativeSiteRecurrence
open CutGeometry TopCuts CoordinateForest OrbitalRecurrenceTransfer
open SafeBandProjectedAge (Scheme Copy copyLanguage)

section Actual
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J}
variable {normal : ∀ J : S → Type v, TriangleNormal A J}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)
variable {I : Type z} {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles H P (c i) (e i)))
variable (D : Setoid (ProductSites H P M ref))
variable (hD : FineTableAffineFibres.Invariant (productSiteAction H P M ref).act D)
variable (hf : Finite (Quotient D))
variable (hroot : Finite H.RootType) (hproper : ∀ b, Finite (H.ProperType b))
variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)

include hf hroot hproper homM in
/-- A finite invariant quotient cannot make any proper owner algebraic:
    its class stabilizer has finite index in the full product group,
    and the empty actual mixed frame has no algebraic proper owner. -/
theorem no_algebraic_owner (x : ProductSites H P M ref) (i : I) (d : CutIndex A)
    (y : Owner H P M ha d) :
    ¬ Finite ((factorOwnerAction H P M ha (I := I) i d).Orbit
      (asData (imaginarySubgroup H P M ref D hD x)) y) := by
  intro h
  let K := imaginarySubgroup H P M ref D hD x
  let T := factorOwnerAction H P M ha (I := I) i d
  let V := ownerAction H P M ha d
  let F := fixMixed H P M ha []
  let U : Subgroup (I → Relabelling M.palette) := ⊤
  have hk : K.relIndex U ≠ 0 := class_index_ne_zero (productSiteAction H P M ref) D hD x hf
  let : Finite (T.Orbit (asData U) y) := (alg_iff_finite_index T (show K ≤ U from le_top) hk y).mp h
  let lift (u : V.Orbit F y) : T.Orbit (asData U) y := ⟨u.val,by
    obtain ⟨a,_,hay⟩ := u.property
    exact ⟨fun _ => a, Subgroup.mem_top _, hay⟩⟩
  have hfin : Finite (V.Orbit F y) := Finite.of_injective lift
    (fun a b he => Subtype.ext (congrArg (fun q : T.Orbit (asData U) y => q.val) he))
  obtain ⟨a,ha',_⟩ := (mixed_frame_iff H P M ha hroot hproper homM d
    (ProjectedComparisonAmalgamation.cut_infinite (hom := hom) (nonhard := nonhard) d) [] y).mp hfin
  exact List.not_mem_nil ha'

variable (i : I) (r : Reads H P (roles H P (c i) (e i)))
variable (hc : ∀ a b : ProductSites H P M ref, D.r a b → ∀ t,
  Covered H P M ha (generatorFrame H P M ha ref i r (b i)) t →
  Covered H P M ha (generatorFrame H P M ha ref i r (a i)) t)

include hD hf hroot hproper homM hc in
/-- No retained owner generator can occur in an ancestry-closed read
    for a finite invariant partition. -/
theorem generator_not_owner (x : ProductSites H P M ref) (j : Bool) (d : CutIndex A)
    (hd : Nonempty (SafeParentChart.ParentMap d.invariant (roles H P (c i) (e i) j).1)) :
    generatorSlot H P (r j) ≠ .owner d hd := by
  intro he
  let y := copyOwner H P M ha d _ hd ((x i).val j)
  have hy : Covered H P M ha (generatorFrame H P M ha ref i r (x i)) (.inr ⟨d,y⟩) := by
    refine ⟨.inr ⟨d,y⟩,generator_mem_frame H P M ha ref i r (x i) j _ ?_,fun _ h => h⟩
    unfold generatorEntries
    rw [he]
    simp [entries,y]
  exact no_algebraic_owner H P M ha ref D hD hf hroot hproper homM x i d y
    (covered_algebraic H P M ha ref D hD i r hc x d y hy)

include hD hf hroot hproper homM hc in
/-- On an infinite original endpoint even the literal real read has a
    proper bottom generator. Hence every surviving read is omitted. -/
theorem infinite_slot_omitted (x : ProductSites H P M ref) (j : Bool)
    (hi : Infinite (X (roles H P (c i) (e i) j).1)) : r j = .omitted := by
  classical
  cases hr : r j with
  | omitted => rfl
  | owner d hd =>
    exact (generator_not_owner H P M ha ref D hD hf hroot hproper homM i r hc x j d hd
      (by simp [generatorSlot,hr])).elim
  | real =>
    let c' := roles H P (c i) (e i) j
    let B := NativeBottomFamily.chooseData c'.1 hom nonhard
    exact (generator_not_owner H P M ha ref D hD hf hroot hproper homM i r hc x j
      (B.index hi) (bottomPart H P c' B hi) (by simp [generatorSlot,hr,bottomSlot,hi,B,c'])).elim

include hD hf hroot hproper homM hc in
/-- More generally, a finite partition can depend only on literal finite
    original endpoint values; retained proper owner slots are impossible. -/
theorem finite_read_agrees (x : ProductSites H P M ref) (u w : Sites H P M ref i)
    (h : ∀ j, Finite (X (roles H P (c i) (e i) j).1) → u.val j = w.val j) :
    same H P M ha r u.val w.val := by
  classical
  intro j
  cases hr : r j with
  | omitted => trivial
  | owner d hd =>
    exact (generator_not_owner H P M ha ref D hD hf hroot hproper homM i r hc x j d hd
      (by simp [generatorSlot,hr])).elim
  | real =>
    by_cases hi : Infinite (X (roles H P (c i) (e i) j).1)
    · have hbad := infinite_slot_omitted H P M ha ref D hD hf hroot hproper homM i r hc x j hi
      rw [hr] at hbad
      cases hbad
    · exact h j (not_infinite_iff_finite.mp hi)

end Actual
end
end NspFormalization.ProjectedFinitePartitions
