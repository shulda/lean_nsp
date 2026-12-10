import NspFormalization.ProjectedPacketRefinement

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
set_option maxHeartbeats 1200000

section Full
open HierarchicalRankCoverage
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J}
variable {normal : ∀ J : S → Type v, TriangleNormal A J}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable {n : (allHierarchy hom normal nonhard).Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge (allHierarchy hom normal nonhard) P M)
variable {I : Type z} {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles (allHierarchy hom normal nonhard) P (c i) (e i)))
local notation "H'" => allHierarchy hom normal nonhard
variable [Finite I] [DecidableEq I]

include ha in
/-- On an actual finite product of visible sites, finite partitions can
    depend only on the representatives in finite original endpoint sorts. -/
theorem full_finite_partition_readouts
    (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (p : (i : I) → ProjectedComparisonMasks.Site H' P (c i) (e i))
    (hp : ∀ i, SiteCyclicDiagram.Read M.palette (ref i) (ref i) false true = (p i).label)
    (hne : ∀ i, c i ≠ e i)
    (D : Setoid (ProductSites H' P M ref))
    (hD : FineTableAffineFibres.Invariant (productSiteAction H' P M ref).act D)
    (hf : Finite (Quotient D)) (x y : ProductSites H' P M ref)
    (he : ∀ i j, Finite (X (roles H' P (c i) (e i) j).1) → (x i).val j = (y i).val j) : D.r x y := by
  let K (i : I) : Setoid (Sites H' P M ref i) :=
    ⟨fun a b => ∀ j, Finite (X (roles H' P (c i) (e i) j).1) → a.val j = b.val j,
      ⟨fun _ _ _ => rfl,fun h j hj => (h j hj).symm,fun h k j hj => (h j hj).trans (k j hj)⟩⟩
  apply kernel_product D K _ x y he
  intro i b u w h
  obtain ⟨r,hs,hc⟩ := full_generator_closure P M ha ref D homM hD i (p i) (hp i) (hne i)
  exact hs b u w (finite_read_agrees H' P M ha ref D hD hf
    (all_root_finite hom normal nonhard) (all_proper_finite hom normal nonhard) homM i r hc x u w h)

include ha in
/-- This is exactly the no-finite-partition input to finite table promotion,
    on visible distinct-copy sites whose original endpoint sorts are infinite. -/
theorem full_no_finite_partition
    (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (p : (i : I) → ProjectedComparisonMasks.Site H' P (c i) (e i))
    (hp : ∀ i, SiteCyclicDiagram.Read M.palette (ref i) (ref i) false true = (p i).label)
    (hne : ∀ i, c i ≠ e i)
    (hi : ∀ i j, Infinite (X (roles H' P (c i) (e i) j).1)) :
    FineTableAffineFibres.NoFinitePartition (productSiteAction H' P M ref).act := by
  intro D hD hf x y
  apply full_finite_partition_readouts P M ha ref homM p hp hne D hD hf x y
  intro i j hj
  exact ((hi i j).not_finite hj).elim

end Full

open FineTableRowAggregation FineTableMinorityGlobal

section Quotients
variable {Z : Type u} {Y : Type v}

/-- Pullback along a bijective readout preserves the actual quotient. -/
def quotientComapEquiv (e : Z ≃ Y) (D : Setoid Y) : Quotient (Setoid.comap e D) ≃ Quotient D where
  toFun := Quotient.map e (fun _ _ h => h)
  invFun := Quotient.map e.symm (fun a b h => by
    change D.r (e (e.symm a)) (e (e.symm b))
    simpa only [e.apply_symm_apply] using h)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ a =>
      change Quotient.mk _ (e.symm (e a)) = Quotient.mk _ a
      rw [e.symm_apply_apply]
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ a =>
      change Quotient.mk _ (e (e.symm a)) = Quotient.mk _ a
      rw [e.apply_symm_apply]

/-- The bijection on a specified class uses the same literal point readout. -/
def classComapEquiv (e : Z ≃ Y) (E : Setoid Y) (x : Z) :
    Class (Setoid.comap e E) x ≃ Class E (e x) where
  toFun y := ⟨e y.val,y.property⟩
  invFun y := ⟨e.symm y.val,by
    change E.r (e x) (e (e.symm y.val))
    simpa only [e.apply_symm_apply] using y.property⟩
  left_inv y := Subtype.ext (e.symm_apply_apply y.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

/-- Exact quotient equivalence inside a specified coarser class. -/
def refinementComapEquiv (e : Z ≃ Y) (D E : Setoid Y) (x : Z) :
    Quotient (refinement (Setoid.comap e D) (Setoid.comap e E) x) ≃
      Quotient (refinementClass E D (e x)) := by
  let q := classComapEquiv e E x
  let R := refinementClass E D (e x)
  exact quotientComapEquiv q R

end Quotients

section Word
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J}
variable {normal : ∀ J : S → Type v, TriangleNormal A J}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable {m : Nat}
variable (W : FineWord M.palette m)
variable (seed : Row W)

/-- The site associated with an ordered edge retains its literal endpoints. -/
def edgeSite (a : Edge M.Point W.s W.t) : Site M.Point (roles H P W.s W.t)
  | false => a.1
  | true => a.2

def wordRef (i : Fin m) : Site M.Point (roles H P W.s W.t) := edgeSite H P M W (seed.val i)

/-- Actual fine word rows are precisely products of the chosen two-role
    site orbits. This includes diagonal and reversed within-site reads. -/
def rowSiteEquiv : Row W ≃ ProductSites H P M (wordRef H P M W seed) where
  toFun r i := ⟨edgeSite H P M W (r.val i),by
    have he := (r.property i).trans (seed.property i).symm
    intro a b
    cases a <;> cases b
    · exact ((M.identity_iff _ _ _).mpr rfl).trans ((M.identity_iff _ _ _).mpr rfl).symm
    · exact he
    · exact (M.palette.colour_converse _ _ _ _).trans
        ((congrArg (M.palette.converse _ _) he).trans (M.palette.colour_converse _ _ _ _).symm)
    · exact ((M.identity_iff _ _ _).mpr rfl).trans ((M.identity_iff _ _ _).mpr rfl).symm⟩
  invFun x := ⟨fun i => ((x i).val false,(x i).val true),fun i =>
    ((x i).property false true).trans (seed.property i)⟩
  left_inv r := Subtype.ext (funext fun i => Prod.ext rfl rfl)
  right_inv x := by
    funext i
    apply Subtype.ext
    funext j
    cases j <;> rfl

/-- This correspondence is equivariant for the exact independent moves
    used in the fine-table promotion modules. -/
theorem rowSite_move (a : Fin m → Relabelling M.palette) (r : Row W) :
    rowSiteEquiv H P M W seed (move W a r) =
      (productSiteAction H P M (wordRef H P M W seed)).act a (rowSiteEquiv H P M W seed r) := by
  funext i
  apply Subtype.ext
  funext j
  cases j <;> rfl

theorem rowSite_move_symm (a : Fin m → Relabelling M.palette)
    (x : ProductSites H P M (wordRef H P M W seed)) :
    (rowSiteEquiv H P M W seed).symm ((productSiteAction H P M (wordRef H P M W seed)).act a x) =
      move W a ((rowSiteEquiv H P M W seed).symm x) := by
  apply (rowSiteEquiv H P M W seed).injective
  rw [rowSite_move,(rowSiteEquiv H P M W seed).apply_symm_apply,(rowSiteEquiv H P M W seed).apply_symm_apply]

theorem rowSite_invariant (D : Setoid (Row W)) (hD : FineTableAffineFibres.Invariant (move W) D) :
    FineTableAffineFibres.Invariant (productSiteAction H P M (wordRef H P M W seed)).act
      (Setoid.comap (rowSiteEquiv H P M W seed).symm D) := by
  intro a x y h
  change D.r ((rowSiteEquiv H P M W seed).symm _) ((rowSiteEquiv H P M W seed).symm _)
  rw [rowSite_move_symm,rowSite_move_symm]
  exact hD a _ _ h

end Word

section FullWord
open HierarchicalRankCoverage
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J}
variable {normal : ∀ J : S → Type v, TriangleNormal A J}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable {n : (allHierarchy hom normal nonhard).Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge (allHierarchy hom normal nonhard) P M)
local notation "H'" => allHierarchy hom normal nonhard
variable {m : Nat} (W : FineWord M.palette m) (seed : Row W)

/-- The selected reference's mixed colour is exactly the word letter. -/
theorem wordRef_label (i : Fin m) : SiteCyclicDiagram.Read M.palette (wordRef H' P M W seed i)
    (wordRef H' P M W seed i) false true = W.letters i := seed.property i

include ha seed in
/-- The no-finite-partition conclusion directly on the actual fine-word
    move space used by the row-space proof. -/
theorem word_no_finite_partition
    (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (p : Fin m → ProjectedComparisonMasks.Site H' P W.s W.t)
    (hp : ∀ i, W.letters i = (p i).label) (hne : W.s ≠ W.t)
    (hs : Infinite (X W.s.1)) (ht : Infinite (X W.t.1)) :
    FineTableAffineFibres.NoFinitePartition (move W) := by
  intro D hD hf x y
  let e := rowSiteEquiv H' P M W seed
  let D' := Setoid.comap e.symm D
  let := hf
  let q := quotientComapEquiv e.symm D
  have hfin : Finite (Quotient D') := Finite.of_injective q q.injective
  have hp' (i : Fin m) : SiteCyclicDiagram.Read M.palette (wordRef H' P M W seed i)
      (wordRef H' P M W seed i) false true = (p i).label :=
    (wordRef_label P M W seed i).trans (hp i)
  have hi (i : Fin m) (j : Bool) : Infinite (X (roles H' P W.s W.t j).1) := by
    cases j
    · exact hs
    · exact ht
  have h := full_no_finite_partition P M ha (wordRef H' P M W seed) homM p hp'
    (fun _ => hne) hi D' (rowSite_invariant H' P M W seed D hD) hfin (e x) (e y)
  change D.r (e.symm (e x)) (e.symm (e y)) at h
  simpa only [e.symm_apply_apply] using h

include ha seed in
/-- The other finite-geometry premise directly on actual fine-word rows:
    the number of finer classes in a specified class is a power of two. -/
theorem word_finite_refinement
    (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (p : Fin m → ProjectedComparisonMasks.Site H' P W.s W.t)
    (hp : ∀ i, W.letters i = (p i).label) (hne : W.s ≠ W.t)
    (E D : Setoid (Row W)) (hE : FineTableAffineFibres.Invariant (move W) E)
    (hD : FineTableAffineFibres.Invariant (move W) D)
    (href : ∀ a b, D.r a b → E.r a b) (x : Row W)
    (hf : Finite (Quotient (refinementClass E D x))) :
    ∃ k : Nat, Nat.card (Quotient (refinementClass E D x)) = 2 ^ k := by
  let e := rowSiteEquiv H' P M W seed
  let D' := Setoid.comap e.symm D
  let E' := Setoid.comap e.symm E
  let x' := e x
  let q : Quotient (refinement D' E' x') ≃ Quotient (refinementClass E D x) :=
    (refinementComapEquiv e.symm D E x').trans
      (Equiv.cast (congrArg (fun y : Row W => Quotient (refinementClass E D y)) (e.symm_apply_apply x)))
  let := hf
  have hfin : Finite (Quotient (refinement D' E' x')) := Finite.of_injective q q.injective
  have hp' (i : Fin m) : SiteCyclicDiagram.Read M.palette (wordRef H' P M W seed i)
      (wordRef H' P M W seed i) false true = (p i).label :=
    (wordRef_label P M W seed i).trans (hp i)
  obtain ⟨k,hk⟩ := ProjectedPacketRefinement.full_finite_refinement P M ha
    (wordRef H' P M W seed) D' E' (rowSite_invariant H' P M W seed D hD)
    (rowSite_invariant H' P M W seed E hE) (fun _ _ h => href _ _ h) homM p hp'
    (fun _ => hne) x' hfin
  exact ⟨k,(Nat.card_congr q).symm.trans hk⟩

end FullWord

end
end NspFormalization.ProjectedFinitePartitions
