import NspFormalization.ProjectedSupportFirst
import NspFormalization.OrbitalRecurrenceTransfer

set_option maxHeartbeats 3000000

namespace NspFormalization.ProjectedSupportProduct
open OrbitalRecurrenceTransfer SiteReturnRamsey
universe u v w t

section Independent
variable {I : Type u} [DecidableEq I] {D : I → Type v} {G : I → Type w}
variable (act : (i : I) → G i → D i → D i)
variable (E : Setoid ((i : I) → D i))

/-- The actual single-factor slice with all other factors held fixed. -/
def slice (i : I) (b : (j : I) → D j) : Setoid (D i) where
  r x y := E.r (Function.update b i x) (Function.update b i y)
  iseqv := ⟨fun _ => E.refl _,E.symm,E.trans⟩

/-- A slice is invariant under the action on the changed factor. -/
theorem slice_invariant (idG : (j : I) → G j)
    (hid : ∀ j x, act j (idG j) x = x)
    (hE : ∀ g x y, E.r x y → E.r (piAct act g x) (piAct act g y))
    (i : I) (b : (j : I) → D j) (g : G i) (x y : D i)
    (h : (slice E i b).r x y) : (slice E i b).r (act i g x) (act i g y) := by
  have move (z : D i) : piAct act (Function.update idG i g) (Function.update b i z) =
      Function.update b i (act i g z) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [piAct]
    · simp [piAct,Function.update_of_ne hj,hid]
  change E.r (Function.update b i x) (Function.update b i y) at h
  have h' := hE (Function.update idG i g) _ _ h
  rw [move x,move y] at h'
  exact h'

/-- A shared witness for two copies of a factor pair yields a related
    pair in every actual slice. Other factors of the original related
    tuples need not agree. -/
theorem star_slice (trans : ∀ j (a b : D j), ∃ g, act j g a = b)
    (hE : ∀ g x y, E.r x y → E.r (piAct act g x) (piAct act g y))
    (i : I) (b x y : (j : I) → D j) (he : E.r x y) (a c z : D i)
    (h₁ : ∃ g, act i g (x i) = a ∧ act i g (y i) = z)
    (h₂ : ∃ g, act i g (x i) = c ∧ act i g (y i) = z) :
    (slice E i b).r a c := by
  classical
  obtain ⟨g₁,ha,hza⟩ := h₁
  obtain ⟨g₂,hc,hzc⟩ := h₂
  let g (j : I) : G j := Classical.choose (trans j (x j) (b j))
  have hg (j : I) : act j (g j) (x j) = b j := Classical.choose_spec (trans j (x j) (b j))
  have left (h : G i) (d : D i) (hd : act i h (x i) = d) :
      piAct act (Function.update g i h) x = Function.update b i d := by
    funext j
    by_cases hj : j = i
    · subst j; simpa [piAct] using hd
    · simp [piAct,Function.update_of_ne hj,hg]
  have right (h : G i) (hd : act i h (y i) = z) :
      piAct act (Function.update g i h) y = Function.update (piAct act g y) i z := by
    funext j
    by_cases hj : j = i
    · subst j; simpa [piAct] using hd
    · simp [piAct,Function.update_of_ne hj]
  have e₁ := hE (Function.update g i g₁) x y he
  have e₂ := hE (Function.update g i g₂) x y he
  rw [left g₁ a ha,right g₁ hza] at e₁
  rw [left g₂ c hc,right g₂ hzc] at e₂
  exact E.trans e₁ (E.symm e₂)

/-- If the factor kernels are contained in every slice, their product
    is contained in the original equivalence. -/
theorem kernel_product [Finite I] (K : (i : I) → Setoid (D i))
    (hs : ∀ i b a c, (K i).r a c → (slice E i b).r a c)
    (x y : (i : I) → D i) (h : ∀ i, (K i).r (x i) (y i)) : E.r x y := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let z (J : Finset I) (i : I) : D i := if i ∈ J then y i else x i
  have hz (J : Finset I) : E.r x (z J) := by
    induction J using Finset.induction_on with
    | empty =>
      have eq : z ∅ = x := by funext i; simp [z]
      rw [eq]
    | @insert i J hi ih =>
      have eq₁ : Function.update (z J) i (x i) = z J := by
        funext j
        by_cases hj : j = i
        · subst j; simp [z,hi]
        · simp [Function.update_of_ne hj]
      have eq₂ : Function.update (z J) i (y i) = z (insert i J) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [z]
        · simp [z,hj]
      have he := hs i (z J) (x i) (y i) (h i)
      change E.r (Function.update (z J) i (x i)) (Function.update (z J) i (y i)) at he
      rw [eq₁,eq₂] at he
      exact E.trans ih he
  have eq : z Finset.univ = y := by funext i; simp [z]
  simpa only [eq] using hz Finset.univ

end Independent

open AgeExtensionSchedule SiteCyclicDiagram NativeSiteRecurrence
open TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open OrbitAvoidance CoordinateForest
open HierarchicalProjectionReadout HierarchicalCopiedAge HierarchicalNormalization
open SafeBandCorrespondence SafeBandProjectedAP SafeBandProfiles ExteriorProfiles
open SafeBandCharts SafeBandUniform SafeBandGeometry
open ProjectedComparisonMasks ProjectedComparisonLimit ProjectedSiteReturnComparison ProjectedSiteReturnTied
open ProjectedSupportFirst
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

abbrev Sites (i : I) := FixedSite M.palette (ref i)

def siteAct (i : I) (g : Relabelling M.palette) (x : Sites H P M ref i) : Sites H P M ref i :=
  NativeSiteRecurrence.act g x

omit [DecidableEq I] in
theorem siteAct_id (i : I) (x : Sites H P M ref i) : siteAct H P M ref i (Relabelling.id M.palette) x = x := by
  apply Subtype.ext
  rfl

variable (E : Setoid ((i : I) → Sites H P M ref i))

/-- A conflicting related pair in an independent product forces the
    parent descent in the selected factor, uniformly over all other factors. -/
theorem product_descent (ha : ExactAge H P M)
    (hh : ∀ J : Copy P → Type v', ExtendsFiniteIsomorphisms M.palette J)
    (hE : ∀ g x y, E.r x y → E.r (piAct (siteAct H P M ref) g x) (piAct (siteAct H P M ref) g y))
    (i : I) (p : ProjectedComparisonMasks.Site H P (σ i false) (σ i true))
    (hp : Read M.palette (ref i) (ref i) false true = p.label)
    {k : H.Rank} (hk : Tied H P p k)
    {x y : (i : I) → Sites H P M ref i} (he : E.r x y) (hd : Conflict H P M k (x i) (y i))
    (b : (i : I) → Sites H P M ref i) (a c : Sites H P M ref i)
    (hc : CommonParent H P M k a c) : (slice E i b).r a c := by
  obtain ⟨z,hxz,hyz⟩ := common_witness H P M ha hh p hp hk (x i) (y i) (x i) (y i) hd hd
  have hxy : (slice E i b).r (x i) (y i) := by
    apply star_slice (siteAct H P M ref) E (fun j => (pair_data hh (ref j)).transitive) hE i b x y he (x i) (y i) z
    · exact pair_align hh _ _ _ _ hxz.symm
    · exact pair_align hh _ _ _ _ hyz.symm
  exact descent_parent H P M ha hh p hp hk (slice E i b)
    (slice_invariant (siteAct H P M ref) E (fun _ => Relabelling.id M.palette) (siteAct_id H P M ref) hE i b)
    hxy hd a c hc


section Greatest

/-- The order on parent levels forgets the rank within the parent. The
    common root is greater than every proper parent. -/
def ParentLE (k l : H.Rank) : Prop := match k,l with
  | _,.inl _ => True
  | .inl _,.inr _ => False
  | .inr ⟨d,_⟩,.inr ⟨e,_⟩ => d ≤ e

/-- A thinning conflict is witnessed by an actual related pair, not by
    a pair in a relaxed language. -/
def Witnessed (i : I) (p : ProjectedComparisonMasks.Site H P (σ i false) (σ i true))
    (k : H.Rank) : Prop := Tied H P p k ∧
  ∃ x y : (j : I) → Sites H P M ref j, E.r x y ∧ Conflict H P M k (x i) (y i)

omit [DecidableEq I] in
/-- All witnessed proper parent kinds form a finite chain, so a maximal
    witnessed level can be chosen even for an arbitrary selected hierarchy. -/
theorem greatest_witnessed (i : I) (p : ProjectedComparisonMasks.Site H P (σ i false) (σ i true))
    (h : ∃ k, Witnessed H P M ref E i p k) :
    ∃ k, Witnessed H P M ref E i p k ∧
      ∀ l, Witnessed H P M ref E i p l → ParentLE H l k := by
  classical
  by_cases hr : ∃ k : H.RootType, Witnessed H P M ref E i p (.inl k)
  · obtain ⟨k,hk⟩ := hr
    exact ⟨.inl k,hk,fun l _ => by cases l <;> trivial⟩
  let : Finite (CutIndex.Kind A) := CutIndex.kind_finite
  let : Fintype (CutIndex.Kind A) := Fintype.ofFinite _
  let U := (Finset.univ : Finset (CutIndex.Kind A)).filter
    (fun d => ∃ k : H.ProperType d, Witnessed H P M ref E i p (.inr ⟨d,k⟩))
  have hu : U.Nonempty := by
    obtain ⟨r,hw⟩ := h
    cases r with
    | inl r => exact (hr ⟨r,hw⟩).elim
    | inr r =>
      obtain ⟨d,k⟩ := r
      exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,hw⟩⟩
  obtain ⟨d,hd⟩ := U.exists_maximal hu
  obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hd.1).2
  refine ⟨.inr ⟨d,k⟩,hk,?_⟩
  intro l hl
  cases l with
  | inl l => exact (hr ⟨l,hl⟩).elim
  | inr l =>
    obtain ⟨f,l⟩ := l
    change f ≤ d
    rcases relevant_chain H P hk.1.1 hl.1.1 with h | h
    · exact hd.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,hl⟩) h
    · exact h

end Greatest

section Readout
open ProjectedOwnerReadout
variable (ha : ExactAge H P M)

/-- The actual target is the existing projected owner carrier, not a
    new unconstrained quotient. At the root it is a singleton. -/
def ParentTarget (k : H.Rank) : Type v' := match k with
  | .inl _ => ULift.{v'} Unit
  | .inr ⟨d,_⟩ => Owner H P M ha (H.rep d)

noncomputable def parentProjection (i : I) (p : ProjectedComparisonMasks.Site H P (σ i false) (σ i true))
    (k : H.Rank) (hk : Tied H P p k) (x : Sites H P M ref i) : ParentTarget H P M ha k := by
  cases k with
  | inl k => exact ⟨()⟩
  | inr k =>
    obtain ⟨d,k⟩ := k
    exact copyOwner H P M ha (H.rep d) (σ i false) (relevant_maps H P hk.1).1 (x.val false)

omit [DecidableEq I] in
/-- Equality of the actual owner readout is exactly the projected
    CommonParent test, including the root case. -/
theorem parentProjection_eq (i : I) (p : ProjectedComparisonMasks.Site H P (σ i false) (σ i true))
    {k : H.Rank} (hk : Tied H P p k) (x y : Sites H P M ref i) :
    parentProjection H P M ref ha i p k hk x = parentProjection H P M ref ha i p k hk y ↔
      CommonParent H P M k x y := by
  cases k with
  | inl k =>
    refine ⟨fun _ => ?_,fun _ => rfl⟩
    obtain ⟨w,_,hw⟩ := good_fine_display H P M ha (pairSites H P M x y)
    have ht : H.Together (.inl k) (w 0 false) (w 1 false) := by
      obtain ⟨a,b,_,_,hh⟩ := hk.1
      obtain ⟨q,hq,_,_,_⟩ := hh.1
      obtain ⟨r,_,hx⟩ := H.rootAtlas.domain_of_sort (full_edge_transitive hom) hq (w 0 false)
      obtain ⟨s,_,hy⟩ := H.rootAtlas.domain_of_sort (full_edge_transitive hom) hq (w 1 false)
      have eq : r = s := Subsingleton.elim _ _
      subst s
      exact ⟨r,hx,hy⟩
    exact ⟨w 0 false,w 1 false,hw 0 1 false false,ht⟩
  | inr k =>
    obtain ⟨d,k⟩ := k
    let hpart := (relevant_maps H P hk.1).1
    let a : Part H P M (H.rep d) := ⟨⟨σ i false,x.val false⟩,hpart⟩
    let b : Part H P M (H.rep d) := ⟨⟨σ i false,y.val false⟩,hpart⟩
    change owner H P M ha (H.rep d) a = owner H P M ha (H.rep d) b ↔ _
    rw [owner_eq H P M ha (H.rep d) a b]
    constructor
    · rintro ⟨u,v,he,ht⟩
      exact ⟨u,v,he,(relevant_parent H P hk.1 (Or.inl rfl) (Or.inl rfl) u v).mpr ht⟩
    · rintro ⟨u,v,he,ht⟩
      exact ⟨u,v,he,(relevant_parent H P hk.1 (Or.inl rfl) (Or.inl rfl) u v).mp ht⟩

end Readout

section Factoring

/-- The factor choices depend only on actual witnessed conflicts. -/
inductive FirstChoice (i : I) (p : ProjectedComparisonMasks.Site H P (σ i false) (σ i true)) where
  | keep (hw : ∀ k, ¬ Witnessed H P M ref E i p k)
  | parent (k : H.Rank) (hw : Witnessed H P M ref E i p k)
      (hmax : ∀ l, Witnessed H P M ref E i p l → ParentLE H l k)

omit [DecidableEq I] in
theorem choice_exists (i : I) (p : ProjectedComparisonMasks.Site H P (σ i false) (σ i true)) :
    Nonempty (FirstChoice H P M ref E i p) := by
  classical
  by_cases h : ∃ k, Witnessed H P M ref E i p k
  · obtain ⟨k,hk,hmax⟩ := greatest_witnessed H P M ref E i p h
    exact ⟨.parent k hk hmax⟩
  · exact ⟨.keep (fun k hk => h ⟨k,hk⟩)⟩

variable (ha : ExactAge H P M)

/-- The residual factors are real sites, proper owner values, or a
    singleton root. This type carries no fictitious owner values. -/
def ChoiceTarget (i : I) (p : ProjectedComparisonMasks.Site H P (σ i false) (σ i true))
    (D : FirstChoice H P M ref E i p) : Type v' := match D with
  | .keep _ => Sites H P M ref i
  | .parent k _ _ => ParentTarget H P M ha k

noncomputable def choiceProjection (i : I) (p : ProjectedComparisonMasks.Site H P (σ i false) (σ i true))
    (D : FirstChoice H P M ref E i p) (x : Sites H P M ref i) :
    ChoiceTarget H P M ref E ha i p D := match D with
  | .keep _ => x
  | .parent k hw _ => parentProjection H P M ref ha i p k hw.1 x

/-- Equality in each residual factor is contained in every slice of the
    given invariant equivalence. -/
theorem choice_slice (hh : ∀ J : Copy P → Type v', ExtendsFiniteIsomorphisms M.palette J)
    (hE : ∀ g x y, E.r x y → E.r (piAct (siteAct H P M ref) g x) (piAct (siteAct H P M ref) g y))
    (i : I) (p : ProjectedComparisonMasks.Site H P (σ i false) (σ i true))
    (hp : Read M.palette (ref i) (ref i) false true = p.label)
    (D : FirstChoice H P M ref E i p)
    (b : (j : I) → Sites H P M ref j) (a c : Sites H P M ref i)
    (he : choiceProjection H P M ref E ha i p D a = choiceProjection H P M ref E ha i p D c) :
    (slice E i b).r a c := by
  cases D with
  | keep hw =>
    have eq : a = c := he
    rw [eq]
  | parent k hw hmax =>
    have eq : parentProjection H P M ref ha i p k hw.1 a =
        parentProjection H P M ref ha i p k hw.1 c := he
    obtain ⟨x,y,hxy,hc⟩ := hw.2
    exact product_descent H P M ref E ha hh hE i p hp hw.1 hxy hc b a c
      ((parentProjection_eq H P M ref ha i p hw.1 a c).mp eq)

variable (p : ∀ i, ProjectedComparisonMasks.Site H P (σ i false) (σ i true))
variable (D : ∀ i, FirstChoice H P M ref E i (p i))

abbrev ResidualTarget (i : I) := ChoiceTarget H P M ref E ha i (p i) (D i)
noncomputable abbrev residualProjection (i : I) := choiceProjection H P M ref E ha i (p i) (D i)

/-- The product map uses the actual image of each residual coordinate. -/
noncomputable def residualMap (x : (j : I) → Sites H P M ref j) :
    (j : I) → Set.range (residualProjection H P M ref E ha p D j) :=
  fun j => ⟨residualProjection H P M ref E ha p D j (x j),x j,rfl⟩

omit [DecidableEq I] in
theorem residualMap_surjective : Function.Surjective (residualMap H P M ref E ha p D) := by
  classical
  intro z
  let x (i : I) := Classical.choose (z i).property
  exact ⟨x,funext fun i => Subtype.ext (Classical.choose_spec (z i).property)⟩

/-- Simultaneous descent in all factors is sound, including an empty
    independent product. -/
theorem residual_kernel [Finite I]
    (hh : ∀ J : Copy P → Type v', ExtendsFiniteIsomorphisms M.palette J)
    (hp : ∀ i, Read M.palette (ref i) (ref i) false true = (p i).label)
    (hE : ∀ g x y, E.r x y → E.r (piAct (siteAct H P M ref) g x) (piAct (siteAct H P M ref) g y))
    (x y : (j : I) → Sites H P M ref j)
    (he : residualMap H P M ref E ha p D x = residualMap H P M ref E ha p D y) : E.r x y := by
  apply kernel_product E (fun j => Setoid.ker (residualProjection H P M ref E ha p D j))
  · exact fun i b a c h => choice_slice H P M ref E ha hh hE i (p i) (hp i) (D i) b a c h
  · intro j
    exact congrArg Subtype.val (congrFun he j)

omit [DecidableEq I] in
/-- The maximal first choices remove every further conflict strictly
    above the reduced factor; unreduced factors have no conflict. -/
theorem residual_no_higher (i : I) (x y : (j : I) → Sites H P M ref j)
    (hxy : E.r x y) {l : H.Rank} (hl : Tied H P (p i) l)
    (hc : Conflict H P M l (x i) (y i)) :
    match D i with
    | .keep _ => False
    | .parent k _ _ => ParentLE H l k := by
  have hw : Witnessed H P M ref E i (p i) l := ⟨hl,x,y,hxy,hc⟩
  cases h : D i with
  | keep hn => exact hn l hw
  | parent k _ hm => exact hm l hw

end Factoring

section Image
variable {L : Type u} {R : Type v} (E : Setoid L) (f : L → R)
variable (hf : Function.Surjective f) (hker : ∀ x y, f x = f y → E.r x y)

/-- The actual image equivalence of a surjective descent. -/
def imageSetoid : Setoid R where
  r a b := ∃ x y, f x = a ∧ f y = b ∧ E.r x y
  iseqv := by
    constructor
    · intro a
      obtain ⟨x,rfl⟩ := hf a
      exact ⟨x,x,rfl,rfl,E.refl x⟩
    · rintro a b ⟨x,y,hx,hy,hxy⟩
      exact ⟨y,x,hy,hx,E.symm hxy⟩
    · rintro a b c ⟨x,y,hx,hy,hxy⟩ ⟨z,w,hz,hw,hzw⟩
      exact ⟨x,w,hx,hw,E.trans (E.trans hxy (hker y z (hy.trans hz.symm))) hzw⟩

theorem imageSetoid_iff (x y : L) :
    (imageSetoid E f hf hker).r (f x) (f y) ↔ E.r x y := by
  constructor
  · rintro ⟨a,b,ha,hb,hab⟩
    exact E.trans (E.trans (hker x a ha.symm) hab) (hker b y hb)
  · exact fun h => ⟨x,y,rfl,rfl,h⟩

/-- Invariance transfers to the image under any actual equivariant action. -/
theorem imageSetoid_invariant {G : Type w} (act : G → L → L) (act' : G → R → R)
    (he : ∀ g x, f (act g x) = act' g (f x))
    (hE : ∀ g x y, E.r x y → E.r (act g x) (act g y))
    (g : G) (a b : R) (h : (imageSetoid E f hf hker).r a b) :
    (imageSetoid E f hf hker).r (act' g a) (act' g b) := by
  obtain ⟨x,y,hx,hy,hxy⟩ := h
  exact ⟨act g x,act g y,(he g x).trans (congrArg (act' g) hx),
    (he g y).trans (congrArg (act' g) hy),hE g x y hxy⟩

end Image

end NspFormalization.ProjectedSupportProduct
