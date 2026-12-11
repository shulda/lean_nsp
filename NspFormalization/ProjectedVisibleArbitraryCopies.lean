import NspFormalization.ProjectedDuplicatedOwners
import NspFormalization.ProjectedFinitePartitions

set_option maxHeartbeats 1600000

namespace NspFormalization.ProjectedVisibleArbitraryCopies
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge HierarchicalRankCoverage
open ProjectedSupportComparisonWitness ProjectedSupportProduct ProjectedProductFixer
open ProjectedDuplicatedCopies ProjectedDuplicatedOwners ProjectedFinitePartitions
open SiteCyclicDiagram NativeSiteRecurrence FineOrbitIndex
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels)

noncomputable section
universe v z
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J}
variable {normal : ∀ J : S → Type v, TriangleNormal A J}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable {n : (allHierarchy hom normal nonhard).Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
section Products
variable {I : Type z} {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles (allHierarchy hom normal nonhard) P (c i) (e i)))

private theorem forget_roles (i : I) (b : Bool) :
    forget P (fold P) (roles (allHierarchy hom normal nonhard) (doubled P) (left P (c i)) (right P (e i)) b) = roles (allHierarchy hom normal nonhard) P (c i) (e i) b := by
  cases b <;> simp [roles]

private theorem separated (a b : Copy P) : left P a ≠ right P b := by
  intro h
  have he := congrArg (forget P (fold P)) h
  rw [forget_left,forget_right] at he
  exact left_ne_right P a (he.symm ▸ h)

private def newRef (i : I) : Site (ProjectedDuplicatedCopies.model P (fold P) M).Point (roles (allHierarchy hom normal nonhard) (doubled P) (left P (c i)) (right P (e i))) :=
  siteUp (allHierarchy hom normal nonhard) P (fold P) M (forget_roles (hom := hom) (normal := normal) (nonhard := nonhard) (c := c) (e := e) P i) (ref i)

private def productEquiv : ProductSites (allHierarchy hom normal nonhard) P M ref ≃ ProductSites (allHierarchy hom normal nonhard) (doubled P) (ProjectedDuplicatedCopies.model P (fold P) M) (newRef P M ref) :=
  Equiv.piCongrRight (fun i => siteEquiv (allHierarchy hom normal nonhard) P (fold P) M
    (forget_roles (hom := hom) (normal := normal) (nonhard := nonhard) (c := c) (e := e) P i) (ref i))

private def restricted (g : I → Relabelling (ProjectedDuplicatedCopies.model P (fold P) M).palette) (i : I) : Relabelling M.palette :=
  restrictAction P (fold P) M (g i) (left P) (forget_left P)

private theorem product_move (g : I → Relabelling (ProjectedDuplicatedCopies.model P (fold P) M).palette) (x : ProductSites (allHierarchy hom normal nonhard) P M ref) :
    productEquiv P M ref ((productSiteAction (allHierarchy hom normal nonhard) P M ref).act (restricted P M g) x) =
      (productSiteAction (allHierarchy hom normal nonhard) (doubled P) (ProjectedDuplicatedCopies.model P (fold P) M) (newRef P M ref)).act g (productEquiv P M ref x) := by
  funext i
  exact siteEquiv_restrict_move (allHierarchy hom normal nonhard) P (fold P) M (left P) (forget_left P)
    (forget_roles (hom := hom) (normal := normal) (nonhard := nonhard) (c := c) (e := e) P i) (ref i) (g i) (x i)

private theorem product_invariant (D : Setoid (ProductSites (allHierarchy hom normal nonhard) P M ref))
    (hD : FineTableAffineFibres.Invariant (productSiteAction (allHierarchy hom normal nonhard) P M ref).act D) :
    FineTableAffineFibres.Invariant (productSiteAction (allHierarchy hom normal nonhard) (doubled P) (ProjectedDuplicatedCopies.model P (fold P) M) (newRef P M ref)).act
      (Setoid.comap (productEquiv P M ref).symm D) := by
  intro g x y h
  change D.r ((productEquiv P M ref).symm _) ((productEquiv P M ref).symm _)
  have he (z : ProductSites (allHierarchy hom normal nonhard) (doubled P) (ProjectedDuplicatedCopies.model P (fold P) M) (newRef P M ref)) :
      (productEquiv P M ref).symm ((productSiteAction (allHierarchy hom normal nonhard) (doubled P) (ProjectedDuplicatedCopies.model P (fold P) M) (newRef P M ref)).act g z) =
        (productSiteAction (allHierarchy hom normal nonhard) P M ref).act (restricted P M g) ((productEquiv P M ref).symm z) := by
    apply (productEquiv P M ref).injective
    rw [Equiv.apply_symm_apply,product_move,Equiv.apply_symm_apply]
  rw [he,he]
  exact hD (restricted P M g) _ _ h

private theorem labels_left (a : Copy P) : copyLabels (doubled P) (left P a) = copyLabels P a := by
  funext k
  rcases a with ⟨s,j⟩
  change (P.tag k s (Fin.addCases id id (Fin.castAdd (P.count s) j))).val = _
  rw [Fin.addCases_left]
  rfl

private theorem labels_right (a : Copy P) : copyLabels (doubled P) (right P a) = copyLabels P a := by
  funext k
  rcases a with ⟨s,j⟩
  change (P.tag k s (Fin.addCases id id (Fin.natAdd (P.count s) j))).val = _
  rw [Fin.addCases_right]
  rfl

private def newSite (i : I) (p : ProjectedComparisonMasks.Site (allHierarchy hom normal nonhard) P (c i) (e i)) :
    ProjectedComparisonMasks.Site (allHierarchy hom normal nonhard) (doubled P) (left P (c i)) (right P (e i)) where
  left := p.left
  right := p.right
  good := by rw [labels_left,labels_right]; exact p.good
  goodRev := by rw [labels_left,labels_right]; exact p.goodRev
  visible := by rw [labels_left,labels_right]; exact p.visible

private theorem colour_cast {a b d k : Copy P} (ha : a = d) (hb : b = k)
    (x : M.Point a) (y : M.Point b) :
    HEq (M.colour d k (cast (congrArg M.Point ha) x) (cast (congrArg M.Point hb) y))
      (M.colour a b x y) := by
  subst d
  subst k
  rfl

private theorem newRef_label (i : I) (p : ProjectedComparisonMasks.Site (allHierarchy hom normal nonhard) P (c i) (e i))
    (hp : Read M.palette (ref i) (ref i) false true = p.label) :
    Read (ProjectedDuplicatedCopies.model P (fold P) M).palette (newRef P M ref i) (newRef P M ref i) false true = (newSite P i p).label := by
  have h := colour_cast P M (forget_left P (c i)).symm (forget_right P (e i)).symm (ref i false) (ref i true)
  have h' := eq_of_heq h
  change M.colour (c i) (e i) (ref i false) (ref i true) = p.label at hp
  change M.colour (forget P (fold P) (left P (c i))) (forget P (fold P) (right P (e i)))
    (cast (congrArg M.Point (forget_left P (c i)).symm) (ref i false))
    (cast (congrArg M.Point (forget_right P (e i)).symm) (ref i true)) = p.label
  exact h'.trans hp

variable [Finite I] [DecidableEq I]
variable (ha : ExactAge (allHierarchy hom normal nonhard) P M)
variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
variable (p : (i : I) → ProjectedComparisonMasks.Site (allHierarchy hom normal nonhard) P (c i) (e i))
variable (hp : ∀ i, Read M.palette (ref i) (ref i) false true = (p i).label)

include ha homM hp in
/-- Finite partitions of actual visible-site products depend only on finite
    original endpoint values, without a restriction on equality of copies. -/
theorem finite_partition_readouts
    (D : Setoid (ProductSites (allHierarchy hom normal nonhard) P M ref))
    (hD : FineTableAffineFibres.Invariant (productSiteAction (allHierarchy hom normal nonhard) P M ref).act D)
    (hf : Finite (Quotient D)) (x y : ProductSites (allHierarchy hom normal nonhard) P M ref)
    (he : ∀ i j, Finite (X (roles (allHierarchy hom normal nonhard) P (c i) (e i) j).1) → (x i).val j = (y i).val j) : D.r x y := by
  let E := productEquiv P M ref
  let D' := Setoid.comap E.symm D
  let q := quotientComapEquiv E.symm D
  let := hf
  have hfin : Finite (Quotient D') := Finite.of_injective q q.injective
  have hv := full_finite_partition_readouts (doubled P) (ProjectedDuplicatedCopies.model P (fold P) M) (exact_age (allHierarchy hom normal nonhard) P (fold P) M ha) (newRef P M ref)
    (homogeneous P (fold P) M homM) (fun i => newSite P i (p i)) (fun i => newRef_label P M ref i (p i) (hp i))
    (fun i => separated P (c i) (e i)) D' (product_invariant P M ref D hD) hfin (E x) (E y) (by
      intro i j hj
      have hj' : Finite (X (roles (allHierarchy hom normal nonhard) P (c i) (e i) j).1) := by cases j <;> exact hj
      exact congrArg (fun z => cast (congrArg M.Point (forget_roles (hom := hom) (normal := normal) (nonhard := nonhard) (c := c) (e := e) P i j).symm) z) (he i j hj'))
  change D.r (E.symm (E x)) (E.symm (E y)) at hv
  simpa only [Equiv.symm_apply_apply] using hv

include ha homM hp in
/-- The no-finite-partition premise on all actual visible-site products
    of infinite endpoint sorts, including same-copy edges. -/
theorem no_finite_partition
    (hi : ∀ i j, Infinite (X (roles (allHierarchy hom normal nonhard) P (c i) (e i) j).1)) :
    FineTableAffineFibres.NoFinitePartition (productSiteAction (allHierarchy hom normal nonhard) P M ref).act := by
  intro D hD hf x y
  apply finite_partition_readouts P M ref ha homM p hp D hD hf x y
  intro i j hj
  exact ((hi i j).not_finite hj).elim

include ha homM hp in
/-- Finite invariant refinements on arbitrary visible-site products have
    index a power of two, including genuine same-copy pairs. -/
theorem finite_refinement
    (D E : Setoid (ProductSites (allHierarchy hom normal nonhard) P M ref))
    (hD : FineTableAffineFibres.Invariant (productSiteAction (allHierarchy hom normal nonhard) P M ref).act D)
    (hE : FineTableAffineFibres.Invariant (productSiteAction (allHierarchy hom normal nonhard) P M ref).act E)
    (href : ∀ a b, D.r a b → E.r a b) (x : ProductSites (allHierarchy hom normal nonhard) P M ref)
    (hf : Finite (Quotient (refinement D E x))) :
    ∃ k : Nat, Nat.card (Quotient (refinement D E x)) = 2 ^ k := by
  let F := productEquiv P M ref
  let D' := Setoid.comap F.symm D
  let E' := Setoid.comap F.symm E
  let q : Quotient (refinement D' E' (F x)) ≃ Quotient (refinement D E x) :=
    (refinementComapEquiv F.symm D E (F x)).trans
      (Equiv.cast (congrArg (fun y : ProductSites (allHierarchy hom normal nonhard) P M ref => Quotient (refinement D E y)) (F.symm_apply_apply x)))
  let := hf
  have hfin : Finite (Quotient (refinement D' E' (F x))) := Finite.of_injective q q.injective
  obtain ⟨k,hk⟩ := ProjectedPacketRefinement.full_finite_refinement (doubled P) (ProjectedDuplicatedCopies.model P (fold P) M) (exact_age (allHierarchy hom normal nonhard) P (fold P) M ha)
    (newRef P M ref) D' E' (product_invariant P M ref D hD) (product_invariant P M ref E hE)
    (fun _ _ h => href _ _ h) (homogeneous P (fold P) M homM)
    (fun i => newSite P i (p i)) (fun i => newRef_label P M ref i (p i) (hp i))
    (fun i => separated P (c i) (e i)) (F x) hfin
  exact ⟨k,(Nat.card_congr q).symm.trans hk⟩

end Products

section Word
open FineTableRowAggregation FineTableMinorityGlobal
variable {m : Nat} (W : FineWord M.palette m)
variable (ha : ExactAge (allHierarchy hom normal nonhard) P M)

include ha in
private theorem word_sites (seed : Row W)
    (hv : ∀ i, ∃ a : A.Colour W.s.1 W.t.1, W.letters i = Sum.inl a) :
    ∃ p : Fin m → ProjectedComparisonMasks.Site (allHierarchy hom normal nonhard) P W.s W.t,
      ∀ i, W.letters i = (p i).label := by
  have h (i : Fin m) : ∃ q : ProjectedComparisonMasks.Site (allHierarchy hom normal nonhard) P W.s W.t,
      W.letters i = q.label := by
    obtain ⟨a,ha'⟩ := hv i
    obtain ⟨q,hq⟩ := ProjectedComparisonMasks.site_of_label (allHierarchy hom normal nonhard) P M ha
      (seed.val i).1 (seed.val i).2 ((seed.property i).trans ha')
    exact ⟨q,ha'.trans hq.symm⟩
  exact ⟨fun i => Classical.choose (h i),fun i => Classical.choose_spec (h i)⟩

include ha in
/-- The no-finite-partition conclusion directly on the actual fine-word
    move space used by the row-space proof. -/
theorem visible_word_no_finite_partition
    (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (hv : ∀ i, ∃ a : A.Colour W.s.1 W.t.1, W.letters i = Sum.inl a)
    (hs : Infinite (X W.s.1)) (ht : Infinite (X W.t.1)) :
    FineTableAffineFibres.NoFinitePartition (move W) := by
  intro D hD hf x y
  let seed := x
  obtain ⟨p,hp⟩ := word_sites P M W ha seed hv
  let e := rowSiteEquiv (allHierarchy hom normal nonhard) P M W seed
  let D' := Setoid.comap e.symm D
  let := hf
  let q := quotientComapEquiv e.symm D
  have hfin : Finite (Quotient D') := Finite.of_injective q q.injective
  have hp' (i : Fin m) : SiteCyclicDiagram.Read M.palette (wordRef (allHierarchy hom normal nonhard) P M W seed i)
      (wordRef (allHierarchy hom normal nonhard) P M W seed i) false true = (p i).label :=
    (wordRef_label P M W seed i).trans (hp i)
  have hi (i : Fin m) (j : Bool) : Infinite (X (roles (allHierarchy hom normal nonhard) P W.s W.t j).1) := by
    cases j
    · exact hs
    · exact ht
  have h := no_finite_partition P M (wordRef (allHierarchy hom normal nonhard) P M W seed) ha homM p hp' hi D' (rowSite_invariant (allHierarchy hom normal nonhard) P M W seed D hD) hfin (e x) (e y)
  change D.r (e.symm (e x)) (e.symm (e y)) at h
  simpa only [e.symm_apply_apply] using h

include ha in
/-- The other finite-geometry premise directly on actual fine-word rows:
    the number of finer classes in a specified class is a power of two. -/
theorem visible_word_finite_refinement
    (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (hv : ∀ i, ∃ a : A.Colour W.s.1 W.t.1, W.letters i = Sum.inl a)
    (E D : Setoid (Row W)) (hE : FineTableAffineFibres.Invariant (move W) E)
    (hD : FineTableAffineFibres.Invariant (move W) D)
    (href : ∀ a b, D.r a b → E.r a b) (x : Row W)
    (hf : Finite (Quotient (refinementClass E D x))) :
    ∃ k : Nat, Nat.card (Quotient (refinementClass E D x)) = 2 ^ k := by
  let seed := x
  obtain ⟨p,hp⟩ := word_sites P M W ha seed hv
  let e := rowSiteEquiv (allHierarchy hom normal nonhard) P M W seed
  let D' := Setoid.comap e.symm D
  let E' := Setoid.comap e.symm E
  let x' := e x
  let q : Quotient (refinement D' E' x') ≃ Quotient (refinementClass E D x) :=
    (refinementComapEquiv e.symm D E x').trans
      (Equiv.cast (congrArg (fun y : Row W => Quotient (refinementClass E D y)) (e.symm_apply_apply x)))
  let := hf
  have hfin : Finite (Quotient (refinement D' E' x')) := Finite.of_injective q q.injective
  have hp' (i : Fin m) : SiteCyclicDiagram.Read M.palette (wordRef (allHierarchy hom normal nonhard) P M W seed i)
      (wordRef (allHierarchy hom normal nonhard) P M W seed i) false true = (p i).label :=
    (wordRef_label P M W seed i).trans (hp i)
  obtain ⟨k,hk⟩ := finite_refinement P M (wordRef (allHierarchy hom normal nonhard) P M W seed) ha homM p hp'
    D' E' (rowSite_invariant (allHierarchy hom normal nonhard) P M W seed D hD)
    (rowSite_invariant (allHierarchy hom normal nonhard) P M W seed E hE) (fun _ _ h => href _ _ h) x' hfin
  exact ⟨k,(Nat.card_congr q).symm.trans hk⟩

end Word

end
end NspFormalization.ProjectedVisibleArbitraryCopies
