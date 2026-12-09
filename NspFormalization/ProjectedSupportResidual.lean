import NspFormalization.ProjectedSupportProduct

set_option maxHeartbeats 3000000

namespace NspFormalization.ProjectedSupportResidual
open OrbitalRecurrenceTransfer SiteReturnRamsey
open AgeExtensionSchedule SiteCyclicDiagram NativeSiteRecurrence
open TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open OrbitAvoidance CoordinateForest
open HierarchicalProjectionReadout HierarchicalCopiedAge HierarchicalNormalization
open SafeBandCorrespondence SafeBandProjectedAP SafeBandProfiles ExteriorProfiles
open SafeBandCharts SafeBandUniform SafeBandGeometry
open ProjectedComparisonMasks ProjectedComparisonLimit ProjectedSiteReturnComparison ProjectedSiteReturnTied
open ProjectedSupportFirst ProjectedSupportProduct ProjectedOwnerReadout
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels copy_finite projected_finite converseLabel)

universe v' u'
variable {S : Type} {X : S → Type v'} {A : Palette.{0,v',0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v', ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v', TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v',0} (copyLanguage P A))
variable {I : Type u'} [DecidableEq I] {σ : I → Bool → Copy P}
variable (ref : (i : I) → Site M.Point (σ i))
variable (E : Setoid ((i : I) → Sites H P M ref i))
variable (ha : ExactAge H P M)

/-- The descended proper parent uses the actual projected owner action. -/
noncomputable def parentAct (k : H.Rank) (g : Relabelling M.palette) :
    ParentTarget H P M ha k → ParentTarget H P M ha k := match k with
  | .inl _ => id
  | .inr ⟨d,_⟩ => (ownerAction H P M ha (H.rep d)).act g

omit [DecidableEq I] in
theorem parentProjection_equivariant (i : I)
    (p : ProjectedComparisonMasks.Site H P (σ i false) (σ i true))
    (k : H.Rank) (hk : Tied H P p k) (g : Relabelling M.palette)
    (x : Sites H P M ref i) :
    parentProjection H P M ref ha i p k hk (siteAct H P M ref i g x) =
      parentAct H P M ha k g (parentProjection H P M ref ha i p k hk x) := by
  cases k with
  | inl k => rfl
  | inr k =>
    obtain ⟨d,k⟩ := k
    exact (copyOwner H P M ha (H.rep d) (σ i false) (relevant_maps H P hk.1).1).equivariant g (x.val false)

/-- On each factor, retain the actual site action or the actual parent action. -/
noncomputable def choiceAct (i : I)
    (p : ProjectedComparisonMasks.Site H P (σ i false) (σ i true))
    (D : FirstChoice H P M ref E i p) (g : Relabelling M.palette) :
    ChoiceTarget H P M ref E ha i p D → ChoiceTarget H P M ref E ha i p D := match D with
  | .keep _ => siteAct H P M ref i g
  | .parent k _ _ => parentAct H P M ha k g

omit [DecidableEq I] in
theorem choiceProjection_equivariant (i : I)
    (p : ProjectedComparisonMasks.Site H P (σ i false) (σ i true))
    (D : FirstChoice H P M ref E i p) (g : Relabelling M.palette)
    (x : Sites H P M ref i) :
    choiceProjection H P M ref E ha i p D (siteAct H P M ref i g x) =
      choiceAct H P M ref E ha i p D g (choiceProjection H P M ref E ha i p D x) := by
  cases D with
  | keep _ => rfl
  | parent k hw _ => exact parentProjection_equivariant H P M ref ha i p k hw.1 g x

omit [DecidableEq I] in
theorem choiceAct_one (i : I)
    (p : ProjectedComparisonMasks.Site H P (σ i false) (σ i true))
    (D : FirstChoice H P M ref E i p) (z : ChoiceTarget H P M ref E ha i p D) :
    choiceAct H P M ref E ha i p D 1 z = z := by
  cases D with
  | keep _ => exact siteAct_id H P M ref i z
  | parent k _ _ =>
    cases k with
    | inl k => rfl
    | inr k =>
      obtain ⟨d,k⟩ := k
      exact (ownerAction H P M ha (H.rep d)).one_act z

omit [DecidableEq I] in
theorem choiceAct_mul (i : I)
    (p : ProjectedComparisonMasks.Site H P (σ i false) (σ i true))
    (D : FirstChoice H P M ref E i p) (g h : Relabelling M.palette)
    (z : ChoiceTarget H P M ref E ha i p D) :
    choiceAct H P M ref E ha i p D (g*h) z =
      choiceAct H P M ref E ha i p D g (choiceAct H P M ref E ha i p D h z) := by
  cases D with
  | keep _ => apply Subtype.ext; rfl
  | parent k _ _ =>
    cases k with
    | inl k => rfl
    | inr k =>
      obtain ⟨d,k⟩ := k
      exact (ownerAction H P M ha (H.rep d)).mul_act g h z

variable (p : ∀ i, ProjectedComparisonMasks.Site H P (σ i false) (σ i true))
variable (D : ∀ i, FirstChoice H P M ref E i (p i))

noncomputable abbrev Residual (i : I) := Set.range (residualProjection H P M ref E ha p D i)

/-- Restrict the action to the actual range, with a transformed site witnessing
    membership in the range. -/
noncomputable def residualAct (i : I) (g : Relabelling M.palette)
    (z : Residual H P M ref E ha p D i) : Residual H P M ref E ha p D i :=
  ⟨choiceAct H P M ref E ha i (p i) (D i) g z.val,by
    obtain ⟨x,hx⟩ := z.property
    exact ⟨siteAct H P M ref i g x,
      (choiceProjection_equivariant H P M ref E ha i (p i) (D i) g x).trans
        (congrArg (choiceAct H P M ref E ha i (p i) (D i) g) hx)⟩⟩

/-- The restriction really is a group action on each residual image. -/
noncomputable def residualAction (i : I) : Action (Relabelling M.palette)
    (Residual H P M ref E ha p D i) where
  act := residualAct H P M ref E ha p D i
  one_act z := Subtype.ext (choiceAct_one H P M ref E ha i (p i) (D i) z.val)
  mul_act g h z := Subtype.ext (choiceAct_mul H P M ref E ha i (p i) (D i) g h z.val)

omit [DecidableEq I] in
/-- The product projection is equivariant for the independent product actions. -/
theorem residualMap_equivariant (g : I → Relabelling M.palette)
    (x : (j : I) → Sites H P M ref j) :
    residualMap H P M ref E ha p D (piAct (siteAct H P M ref) g x) =
      piAct (residualAct H P M ref E ha p D) g (residualMap H P M ref E ha p D x) := by
  funext i
  apply Subtype.ext
  exact choiceProjection_equivariant H P M ref E ha i (p i) (D i) (g i) (x i)

omit [DecidableEq I] in
/-- No additional action witnesses are needed to obtain transitivity after descent. -/
theorem residualAct_transitive
    (hh : ∀ J : Copy P → Type v', ExtendsFiniteIsomorphisms M.palette J)
    (i : I) (a b : Residual H P M ref E ha p D i) :
    ∃ g, residualAct H P M ref E ha p D i g a = b := by
  obtain ⟨x,hx⟩ := a.property
  obtain ⟨y,hy⟩ := b.property
  obtain ⟨g,hg⟩ := (pair_data hh (ref i)).transitive x y
  refine ⟨g,Subtype.ext ?_⟩
  change choiceAct H P M ref E ha i (p i) (D i) g a.val = b.val
  rw [← hx,← choiceProjection_equivariant,show siteAct H P M ref i g x = y from hg]
  exact hy

include ha in
omit [DecidableEq I] in
/-- A conflict between two tied sites forces equality of the actual parent
    readout at the conflicting level. -/
theorem conflict_parent (i : I)
    (hp : Read M.palette (ref i) (ref i) false true = (p i).label)
    {k : H.Rank} (hk : Tied H P (p i) k)
    (x y : Sites H P M ref i) (hc : Conflict H P M k x y) :
    CommonParent H P M k x y := by
  obtain ⟨w,_,hw⟩ := good_fine_display H P M ha (pairSites H P M x y)
  have wlabel (j : Fin 2) : pairProject H (copyLabels P (σ i false)) (copyLabels P (σ i true))
      (w j false) (w j true) = (p i).label := by
    rw [hw]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact (x.property false true).trans hp
    · exact (y.property false true).trans hp
  obtain ⟨a,b,c,d,he,hs⟩ := hc
  have h : H.Strict k (w 0 a) (w 1 b) :=
    ((pairProject_status H ((hw 0 1 a b).trans he.symm) k).2).mpr hs
  have hall := all_strict H P (w 0) (w 1)
    (tied_of_visible H P (p i) hk (w 0) (wlabel 0))
    (tied_of_visible H P (p i) hk (w 1) (wlabel 1)) h
  exact ⟨w 0 false,w 1 false,hw 0 1 false false,strict_together_rank H (hall false false)⟩

omit [DecidableEq I] in
/-- Equality at a finer relevant parent implies equality of the chosen
    coarser actual owner readout. -/
theorem parentProjection_coarsens (i : I) {l k : H.Rank}
    (hl : Tied H P (p i) l) (hk : Tied H P (p i) k) (hle : ParentLE H l k)
    (x y : Sites H P M ref i) (hc : CommonParent H P M l x y) :
    parentProjection H P M ref ha i (p i) k hk x =
      parentProjection H P M ref ha i (p i) k hk y := by
  cases k with
  | inl k => rfl
  | inr k =>
    obtain ⟨d,k⟩ := k
    cases l with
    | inl l => exact False.elim hle
    | inr l =>
      obtain ⟨f,l⟩ := l
      let c := σ i false
      let hf := (relevant_maps H P hl.1).1
      let hd := (relevant_maps H P hk.1).1
      have hm : CutIndex.Ancestor (H.rep f) (H.rep d) := by
        change (H.rep f).kind ≤ (H.rep d).kind
        rw [H.repKind,H.repKind]
        exact hle
      obtain ⟨u,v,he,ht⟩ := hc
      have heq := (same_parent_iff H P (H.rep f) hf hf u v).mp
        ((relevant_parent H P hl.1 (i := c) (j := c) (Or.inl rfl) (Or.inl rfl) u v).mp ht)
      have heq' := HierarchicalCoordinateStatus.agrees_up (full_edge_transitive hom) (StandardNonhard.obstructionFree nonhard hom)
        (H.rep f) (H.rep d) hm.some hf.some hf.some hd.some hd.some heq
      apply (parentProjection_eq H P M ref ha i (p i) hk x y).mpr
      exact ⟨u,v,he,(relevant_parent H P hk.1 (i := c) (j := c) (Or.inl rfl) (Or.inl rfl) u v).mpr
        ((same_parent_iff H P (H.rep d) hd hd u v).mpr heq')⟩

omit [DecidableEq I] in
/-- Distinct related residual factor values cannot have any tied-rank
    conflict, including at or below a selected first descent. -/
theorem distinct_residual_no_conflict (i : I)
    (hp : Read M.palette (ref i) (ref i) false true = (p i).label)
    (x y : (j : I) → Sites H P M ref j) (hxy : E.r x y)
    (hne : residualProjection H P M ref E ha p D i (x i) ≠
      residualProjection H P M ref E ha p D i (y i))
    {l : H.Rank} (hl : Tied H P (p i) l) : ¬ Conflict H P M l (x i) (y i) := by
  intro hc
  have hw : Witnessed H P M ref E i (p i) l := ⟨hl,x,y,hxy,hc⟩
  unfold residualProjection at hne
  cases hD : D i with
  | keep hn => exact hn l hw
  | parent k hk hm =>
    rw [hD] at hne
    exact hne (parentProjection_coarsens H P M ref ha p i hl hk.1 (hm l hw) (x i) (y i)
      (conflict_parent H P M ref ha p i hp hl (x i) (y i) hc))

/-- The product projection commutes with replacing just one factor. -/
theorem residualMap_update (b : (j : I) → Sites H P M ref j) (i : I)
    (x : Sites H P M ref i) :
    residualMap H P M ref E ha p D (Function.update b i x) =
      Function.update (residualMap H P M ref E ha p D b) i
        ⟨residualProjection H P M ref E ha p D i x,x,rfl⟩ := by
  funext j
  by_cases hj : j = i
  · subst j; simp [residualMap]
  · simp [residualMap,Function.update_of_ne hj]

variable [Finite I]
variable (hh : ∀ J : Copy P → Type v', ExtendsFiniteIsomorphisms M.palette J)
variable (hp : ∀ i, Read M.palette (ref i) (ref i) false true = (p i).label)
variable (hE : ∀ g x y, E.r x y → E.r (piAct (siteAct H P M ref) g x) (piAct (siteAct H P M ref) g y))

/-- The residual equivalence is the exact image of the original equivalence.
    Well-definedness uses the checked simultaneous first descents. -/
noncomputable def residualSetoid : Setoid ((i : I) → Residual H P M ref E ha p D i) :=
  imageSetoid E (residualMap H P M ref E ha p D)
    (residualMap_surjective H P M ref E ha p D)
    (residual_kernel H P M ref E ha p D hh hp hE)

theorem residualSetoid_iff (x y : (i : I) → Sites H P M ref i) :
    (residualSetoid H P M ref E ha p D hh hp hE).r
      (residualMap H P M ref E ha p D x) (residualMap H P M ref E ha p D y) ↔ E.r x y :=
  imageSetoid_iff E _ _ _ x y

theorem residualSetoid_invariant (g : I → Relabelling M.palette)
    (a b : (i : I) → Residual H P M ref E ha p D i)
    (h : (residualSetoid H P M ref E ha p D hh hp hE).r a b) :
    (residualSetoid H P M ref E ha p D hh hp hE).r
      (piAct (residualAct H P M ref E ha p D) g a)
      (piAct (residualAct H P M ref E ha p D) g b) :=
  imageSetoid_invariant E _ _ _ _ _ (residualMap_equivariant H P M ref E ha p D) hE g a b h

/-- Related residual tuples have related representatives for every choice
    of representatives, not just for the witnesses of the image relation. -/
theorem representatives_related
    (a b : (i : I) → Residual H P M ref E ha p D i)
    (h : (residualSetoid H P M ref E ha p D hh hp hE).r a b)
    (x y : (i : I) → Sites H P M ref i)
    (hx : residualMap H P M ref E ha p D x = a)
    (hy : residualMap H P M ref E ha p D y = b) : E.r x y := by
  apply (residualSetoid_iff H P M ref E ha p D hh hp hE x y).mp
  simpa only [hx,hy] using h

/-- The slice relation on the descended product is exactly the original
    slice relation on any chosen representatives. -/
theorem residual_slice_iff (b : (j : I) → Sites H P M ref j) (i : I)
    (x y : Sites H P M ref i) :
    (slice (residualSetoid H P M ref E ha p D hh hp hE) i
      (residualMap H P M ref E ha p D b)).r
      ⟨residualProjection H P M ref E ha p D i x,x,rfl⟩
      ⟨residualProjection H P M ref E ha p D i y,y,rfl⟩ ↔ (slice E i b).r x y := by
  change (residualSetoid H P M ref E ha p D hh hp hE).r
    (Function.update (residualMap H P M ref E ha p D b) i ⟨_,x,rfl⟩)
    (Function.update (residualMap H P M ref E ha p D b) i ⟨_,y,rfl⟩) ↔
    E.r (Function.update b i x) (Function.update b i y)
  rw [← residualMap_update H P M ref E ha p D b i x,
    ← residualMap_update H P M ref E ha p D b i y]
  exact residualSetoid_iff H P M ref E ha p D hh hp hE _ _

/-- The absence of tied conflicts in distinct related factors is independent
    of the representatives used to lift a residual pair. -/
theorem related_residual_no_conflict
    (a b : (i : I) → Residual H P M ref E ha p D i)
    (h : (residualSetoid H P M ref E ha p D hh hp hE).r a b)
    (x y : (i : I) → Sites H P M ref i)
    (hx : residualMap H P M ref E ha p D x = a)
    (hy : residualMap H P M ref E ha p D y = b)
    (i : I) (hne : a i ≠ b i) {l : H.Rank} (hl : Tied H P (p i) l) :
    ¬ Conflict H P M l (x i) (y i) := by
  have hxy := representatives_related H P M ref E ha p D hh hp hE a b h x y hx hy
  apply distinct_residual_no_conflict H P M ref E ha p D i (hp i) x y hxy _ hl
  intro he
  exact hne ((congrFun hx i).symm.trans ((Subtype.ext he).trans (congrFun hy i)))

end NspFormalization.ProjectedSupportResidual
