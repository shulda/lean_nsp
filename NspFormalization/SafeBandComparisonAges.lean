import NspFormalization.SafeBandRecurrence
import NspFormalization.UnaryRealAlgebraicity

set_option maxHeartbeats 1500000

namespace NspFormalization.SafeBandComparisonAges
open AgeExtensionSchedule SafeBandCorrespondence SafeBandProjectedAP SafeBandProjectedAge
open SafeBandListReduction SafeBandRecurrence TopSlice BinaryExtraction
open OrderPlacement OrderPlacement.LocalOrder RealAlgebraicity

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y T : Type v} {C : Chart A Y} {n : T → Nat}
variable (P : Scheme S n) (H : Atlas C T)
variable (M : Model.{0,v,0} (copyLanguage P A))
attribute [local instance] Atlas.order

section LocalWitness

/-- A triangle in the exact projected age has a jointly valid maximal real lift.
    Repeated vertices and repeated sorts do not require distinct representatives. -/
theorem lift_triangle (ha : ExactAge P H M) {c d e : Copy P}
    {p : M.palette.Colour c d} {q : M.palette.Colour d e} {r : M.palette.Colour c e}
    (ht : Triangle M.palette c d e p q r) :
    ∃ (x : X c.1) (y : X d.1) (z : X e.1),
      H.project (copyLabels P c) (copyLabels P d) x y = p ∧
      H.project (copyLabels P d) (copyLabels P e) y z = q ∧
      H.project (copyLabels P c) (copyLabels P e) x z = r ∧
      PairGood H (copyLabels P c) (copyLabels P d) x y ∧
      PairGood H (copyLabels P d) (copyLabels P e) y z ∧
      PairGood H (copyLabels P c) (copyLabels P e) x z := by
  classical
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := ht
  let F : RealAlgebraicity.Frame M.Point := {⟨c,x⟩,⟨d,y⟩,⟨e,z⟩}
  let i : RealAlgebraicity.Family F c := ⟨x,by simp [F]⟩
  let j : RealAlgebraicity.Family F d := ⟨y,by simp [F]⟩
  let k : RealAlgebraicity.Family F e := ⟨z,by simp [F]⟩
  obtain ⟨f,hv,hm,hf⟩ := lift_assignment P H M ha (family_finite F) (assignment F)
  have hg := (good_iff P H f).mp ⟨hv,hm⟩
  exact ⟨f c i,f d j,f e k,(hf c d i j).trans hxy,(hf d e j k).trans hyz,
    (hf c e i k).trans hxz,hg c d i j,hg d e j k,hg c e i k⟩

end LocalWitness

section Visible
variable {V : Copy P → Type v}
variable (l : Labels M.palette V)

/-- An everywhere visible diagram has a unique proposed fine label on each pair. -/
def AllVisible : Prop := ∀ (c d : Copy P) (x : V c) (y : V d), ∃ p : A.Colour c.1 d.1, l c d x y = (Sum.inl p : Atlas.ProjectedColour (A := A) c.1 d.1)

noncomputable def fineLabels (hv : AllVisible P M l) : Labels A (Grouped P V) :=
  fun s t x y => Classical.choose (hv ⟨s,x.1⟩ ⟨t,y.1⟩ x.2 y.2)

theorem fineLabels_read (hv : AllVisible P M l) (c d : Copy P) (x : V c) (y : V d) :
    l c d x y = Sum.inl (fineLabels P M l hv c.1 d.1 ⟨c.2,x⟩ ⟨d.2,y⟩) := by
  exact Classical.choose_spec (hv c d x y)

/-- On visible diagrams, the projected local triangle test implies the fine
    triangle test.  Cross-copy equalities are permitted and will be collapsed
    by the original normality theorem, not artificially forbidden. -/
theorem fine_admissible (ha : ExactAge P H M) (hl : Admissible M.palette l)
    (hv : AllVisible P M l) : Admissible A (fineLabels P M l hv) := by
  let D := fineLabels P M l hv
  constructor
  · rintro s ⟨b,x⟩
    have he := (fineLabels_read P M l hv ⟨s,b⟩ ⟨s,b⟩ x x).symm.trans (hl.diagonal ⟨s,b⟩ x)
    exact Sum.inl.inj he
  · rintro s t ⟨b,x⟩ ⟨c,y⟩
    have he := hl.converse ⟨s,b⟩ ⟨t,c⟩ x y
    rw [fineLabels_read P M l hv ⟨s,b⟩ ⟨t,c⟩ x y,
        fineLabels_read P M l hv ⟨t,c⟩ ⟨s,b⟩ y x] at he
    exact Sum.inl.inj he
  · rintro s t u ⟨b,x⟩ ⟨c,y⟩ ⟨e,z⟩
    have ht := hl.triangles ⟨s,b⟩ ⟨t,c⟩ ⟨u,e⟩ x y z
    rw [fineLabels_read P M l hv ⟨s,b⟩ ⟨t,c⟩ x y,
        fineLabels_read P M l hv ⟨t,c⟩ ⟨u,e⟩ y z,
        fineLabels_read P M l hv ⟨s,b⟩ ⟨u,e⟩ x z] at ht
    obtain ⟨a,b',c',hab,hbc,hac,_,_,_⟩ := lift_triangle P H M ha ht
    exact ⟨a,b',c',(visible_read H hab).2,(visible_read H hbc).2,(visible_read H hac).2⟩

/-- Actual fine realization of every visible diagram that passes the
    projected local tests, preserving band validity and all visible colours. -/
theorem visible_lift (ha : ExactAge P H M) (hc : OrderCoherent H)
    (normal : ∀ F : S → Type v, TriangleNormal A F)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (hV : FiniteFamily V) (hl : Admissible M.palette l) (hv : AllVisible P M l) :
    ∃ f : Lift (X := X) P V, Valid P H f ∧ Maximal P H f ∧
      (∀ c d x y, H.project (copyLabels P c) (copyLabels P d) (f c x) (f d y) = l c d x y) ∧
      ∀ c d x y, A.colour c.1 d.1 (f c x) (f d y) = fineLabels P M l hv c.1 d.1 ⟨c.2,x⟩ ⟨d.2,y⟩ := by
  have hd := fine_admissible P H M l ha hl hv
  obtain ⟨z,hz⟩ := hd.realize (grouped_finite P hV) (normal _)
  let f : Lift (X := X) P V := fun c x => z c.1 ⟨c.2,x⟩
  have hf (c d : Copy P) (x : V c) (y : V d) :
      A.colour c.1 d.1 (f c x) (f d y) = fineLabels P M l hv c.1 d.1 ⟨c.2,x⟩ ⟨d.2,y⟩ := hz _ _ _ _
  have hg (c d : Copy P) (x : V c) (y : V d) :
      PairGood H (copyLabels P c) (copyLabels P d) (f c x) (f d y) ∧
        H.project (copyLabels P c) (copyLabels P d) (f c x) (f d y) = l c d x y := by
    have ht := hl.triangles c d d x y y
    obtain ⟨a,b,_,hab,_,_,hgood,_,_⟩ := lift_triangle P H M ha ht
    have hfine := (visible_read H (hab.trans (fineLabels_read P M l hv c d x y))).2
    apply (fineMask_iff H hc hom (copyLabels P c) (copyLabels P d) (fun k => k = l c d x y) (f c x) (f d y)).mp
    exact ⟨a,b,hfine.trans (hf c d x y).symm,hgood,hab⟩
  exact ⟨f,((good_iff P H f).mpr (fun c d x y => (hg c d x y).1)).1,
    ((good_iff P H f).mpr (fun c d x y => (hg c d x y).1)).2,
    fun c d x y => (hg c d x y).2,hf⟩

theorem visible_realize (ha : ExactAge P H M) (hc : OrderCoherent H)
    (normal : ∀ F : S → Type v, TriangleNormal A F)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (hV : FiniteFamily V) (hl : Admissible M.palette l) (hv : AllVisible P M l) :
    ∃ f : Assignment V M.Point, Realizes M.palette l f := by
  obtain ⟨f,hf,hm,he,_⟩ := visible_lift P H M l ha hc normal hom hV hl hv
  obtain ⟨g,hg⟩ := realize_assignment P H M ha hV f hf hm
  exact ⟨g,fun c d x y => (hg c d x y).trans (he c d x y)⟩

end Visible
section Avoidance
open OrbitAvoidance CoordinateForest ActualCutForest Cslib.Complexity

/-- The actual pointwise stabilizer of a finite real frame. -/
def frameStab (L : RealAlgebraicity.Frame X) : SubgroupData (Relabelling A) :=
  (realAction A).fixing (fun p => p ∈ L)

theorem frameStab_iff (L : RealAlgebraicity.Frame X) (a : Relabelling A) :
    (frameStab (A := A) L).mem a ↔ RealAlgebraicity.Fixes L a := by
  constructor
  · intro h p hp
    exact eq_of_heq (Sigma.mk.inj (h p hp)).2
  · intro h p hp
    exact congrArg (Sigma.mk p.1) (h p hp)

/-- A parent not named by the actual finite base has infinite orbit over it.
    Here the parent is a genuine infinite above-floor cut, not an arbitrary
    extra coordinate.  Unary algebraicity plus singleton fixedness produces
    a real parent map on the sort of any indispensable base point. -/
theorem native_parent_infinite_orbit [Finite S] [DecidableEq S]
    [∀ s u, Finite (A.Colour s u)] [∀ s, Countable (X s)]
    (normal : ∀ F : S → Type v, TriangleNormal A F)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (c : CutIndex A) [Infinite c.Point] (L : RealAlgebraicity.Frame X) (q : c.Point)
    (habs : ∀ b ∈ L, (SafeParentChart.chart c.invariant).value b.1 b.2 ≠ some q) :
    Infinite (c.action.Orbit (frameStab (A := A) L) q) := by
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
  let : Infinite (X c.sort) := Infinite.of_surjective (Quotient.mk c.cut) Quotient.mk_surjective
  apply not_finite_iff_infinite.mp
  intro hfin
  have ha : Alg A L c.cut x := by
    let f : Orbit A L c.cut x → c.action.Orbit (frameStab (A := A) L) (Quotient.mk c.cut x) := fun z =>
      ⟨z.val,by
        obtain ⟨a,ha,hz⟩ := z.property
        exact ⟨a,(frameStab_iff L a).mpr ha,hz⟩⟩
    exact @Finite.of_injective _ _ hfin f (fun u v he => Subtype.ext (congrArg (fun z : c.action.Orbit (frameStab (A := A) L) (Quotient.mk c.cut x) => z.val) he))
  rcases UnaryRealAlgebraicity.unary_algebraicity A normal hom nonhard L c.sort c.cut c.invariant x ha with h | ⟨b,hb,hbAlg⟩
  · exact not_alg_empty (full_edge_transitive hom) c.cut x h
  · have hf := fixed_of_alg normal hom nonhard {b} c.cut c.invariant c.floor x hbAlg
    have hbfix : Hom.Fixed (sortAction A b.1) c.action b.2 (Quotient.mk c.cut x) := by
      intro a he
      have hg : RealAlgebraicity.Fixes {b} a := by
        intro p hp
        have hp' : p = b := Finset.mem_singleton.mp hp
        subst p
        exact he
      exact (Quotient.sound (c.cut.iseqv.symm (hf a hg)))
    obtain ⟨f,he⟩ := (Hom.exists_map_iff_fixed (CoordinateForest.sort_transitive (full_edge_transitive hom) b.1) b.2 (Quotient.mk c.cut x)).mpr hbfix
    exact habs b hb ((SafeParentChart.chart_value c.invariant (full_edge_transitive hom)
      (StandardNonhard.obstructionFree nonhard hom) c.floor f b.2).trans (congrArg some he))

/-- Simultaneously avoid all finitely many unwanted parent collisions over
    a finite real base, using actual ambient automorphisms. -/
theorem native_avoid_parents [Finite S] [DecidableEq S]
    [∀ s u, Finite (A.Colour s u)] [∀ s, Countable (X s)]
    (normal : ∀ F : S → Type v, TriangleNormal A F)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (c : CutIndex A) [Infinite c.Point] (L : RealAlgebraicity.Frame X)
    (bad : List (c.Point × c.Point))
    (habs : ∀ p ∈ bad, ∀ b ∈ L, (SafeParentChart.chart c.invariant).value b.1 b.2 ≠ some p.1) :
    ∃ a : Relabelling A, RealAlgebraicity.Fixes L a ∧ ∀ p ∈ bad, c.action.act a p.1 ≠ p.2 := by
  obtain ⟨a,ha,hbad⟩ := c.action.avoid (frameStab (A := A) L) bad
    (fun p hp => native_parent_infinite_orbit normal hom nonhard c L p.1 (habs p hp))
  exact ⟨a,(frameStab_iff L a).mp ha,hbad⟩

end Avoidance
section OneBand
open SafeBandCorrespondence.Atlas

/-- The selected copies all belong to a common component type and band.
    Other copied sorts will have empty displayed carriers. -/
structure OneBand where
  typ : T
  band : Nat
  active : Copy P → Prop
  participates : ∀ c, active c → Participates H c.1 typ
  label_eq : ∀ c, active c → copyLabels P c typ = band

variable (B : OneBand P H)

def Supported {V : Copy P → Type v} : Prop := ∀ c, Nonempty (V c) → B.active c

def Visible {V : Copy P → Type v} (f : Lift (X := X) P V) : Prop :=
  ∀ c d x y, ¬ ∃ k, H.HiddenAt k (copyLabels P c) (copyLabels P d) (f c x) (f d y)

theorem domain_at (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {c : Copy P} (hc : B.active c) (x : X c.1) (q : Y) (hx : C.value c.1 x = some q) :
    (H.chart B.typ q).Domain c.1 x := by
  obtain ⟨r,z,hz⟩ := B.participates c hc
  exact H.domain_at_parent (full_edge_transitive hom) hz hx

theorem chart_type (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {c : Copy P} (hc : B.active c) {t : T} {q : Y} {x : X c.1}
    (hx : (H.chart t q).Domain c.1 x) : t = B.typ := by
  obtain ⟨r,z,hz⟩ := B.participates c hc
  exact H.type_of_sort (full_edge_transitive hom) hx hz

/-- All band inequalities are vacuous for a family contained in one band. -/
theorem supported_pair_valid (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {c d : Copy P} (hc : B.active c) (hd : B.active d) (x : X c.1) (y : X d.1) :
    PairValid H (copyLabels P c) (copyLabels P d) x y := by
  rintro ⟨t,q⟩ hx _ hlt
  have he := chart_type P H B hom hc hx
  change t = B.typ at he
  subst t
  rw [B.label_eq c hc,B.label_eq d hd] at hlt
  exact (lt_irrefl _ hlt).elim

/-- With all points in the same component type and band, being visible
    means exactly that any shared parent contains only one displayed child. -/
theorem visible_iff_tied (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {c d : Copy P} (hc : B.active c) (hd : B.active d) (x : X c.1) (y : X d.1) :
    (¬ ∃ k, H.HiddenAt k (copyLabels P c) (copyLabels P d) x y) ↔
    ∀ q, C.value c.1 x = some q → C.value d.1 y = some q →
      (H.chart B.typ q).value c.1 x = (H.chart B.typ q).value d.1 y := by
  constructor
  · intro hn q hx hy
    by_contra he
    exact hn ⟨(B.typ,q),domain_at P H B hom hc x q hx,domain_at P H B hom hd y q hy,
      he,(B.label_eq c hc).trans (B.label_eq d hd).symm⟩
  · intro he
    rintro ⟨⟨t,q⟩,hx,hy,hne,_⟩
    have ht := chart_type P H B hom hc hx
    change t = B.typ at ht
    subst t
    exact hne (he q (H.parent _ _ _ _ hx) (H.parent _ _ _ _ hy))

variable {V : Copy P → Type v}

theorem visible_good (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (hf : Supported P H B (V := V)) (f : Lift (X := X) P V) (hv : Visible P H f) :
    Valid P H f ∧ Maximal P H f := by
  apply (good_iff P H f).mpr
  intro c d x y
  exact ⟨supported_pair_valid P H B hom (hf c ⟨x⟩) (hf d ⟨y⟩) (f c x) (f d y),
    fun k hk => (hv c d x y ⟨k,hk⟩).elim⟩

/-- Visibility is invariant under an actual fine relabelling. -/
theorem visible_move (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (f : Lift (X := X) P V) (a : Relabelling A) (hf : Visible P H f) :
    Visible P H (fun c x => a.forward c.1 (f c x)) := by
  intro c d x y
  have he := project_move H a hom (copyLabels P c) (copyLabels P d) (f c x) (f d y)
  rw [H.project_visible (hf c d x y)] at he
  exact (visible_read H he).1

/-- A visible finite diagram on active copies is precisely a one-child-per-parent
    finite chart.  This establishes its normality at the level of finite charts. -/
theorem oneChild_lift (ha : ExactAge P H M) (hc : OrderCoherent H)
    (normal : ∀ F : S → Type v, TriangleNormal A F)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (hV : FiniteFamily V) (hs : Supported P H B (V := V)) (l : Labels M.palette V)
    (hl : Admissible M.palette l) (hv : AllVisible P M l) :
    ∃ f : Lift (X := X) P V, Valid P H f ∧ Maximal P H f ∧
      (∀ c d x y, H.project (copyLabels P c) (copyLabels P d) (f c x) (f d y) = l c d x y) ∧
      ∀ c d x y q, C.value c.1 (f c x) = some q → C.value d.1 (f d y) = some q →
        (H.chart B.typ q).value c.1 (f c x) = (H.chart B.typ q).value d.1 (f d y) := by
  obtain ⟨f,hv',hm,he,_⟩ := visible_lift P H M l ha hc normal hom hV hl hv
  refine ⟨f,hv',hm,he,?_⟩
  intro c d x y
  obtain ⟨p,hp⟩ := hv c d x y
  exact (visible_iff_tied P H B hom (hs c ⟨x⟩) (hs d ⟨y⟩) (f c x) (f d y)).mp
    (visible_read H ((he c d x y).trans hp)).1

end OneBand
section Separation
open OrbitAvoidance CoordinateForest ActualCutForest Cslib.Complexity

/-- The finite-avoidance input for the parent action, proved natively below
    for canonical infinite cuts. -/
def ParentAvoidance (C : Chart A Y) : Prop :=
  ∀ (L : RealAlgebraicity.Frame X) (bad : List (Y × Y)),
    (∀ p ∈ bad, ∀ b ∈ L, C.value b.1 b.2 ≠ some p.1) →
    ∃ a : Relabelling A, RealAlgebraicity.Fixes L a ∧ ∀ p ∈ bad, C.action.act a p.1 ≠ p.2

theorem native_avoidance [Finite S] [DecidableEq S]
    [∀ s u, Finite (A.Colour s u)] [∀ s, Countable (X s)]
    (normal : ∀ F : S → Type v, TriangleNormal A F)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (c : CutIndex A) [Infinite c.Point] : ParentAvoidance (SafeParentChart.chart c.invariant) :=
  native_avoid_parents normal hom nonhard c

variable {V : Copy P → Type v}

noncomputable def realFrame (hV : FiniteFamily V) (f : Lift (X := X) P V) : RealAlgebraicity.Frame X := by
  classical
  exact ((Classical.choose hV).map (fun i : Sigma V => (⟨i.1.1,f i.1 i.2⟩ : Sigma X))).toFinset

theorem mem_realFrame (hV : FiniteFamily V) (f : Lift (X := X) P V) (b : Sigma X) :
    b ∈ realFrame P hV f ↔ ∃ (i : Sigma V), (⟨i.1.1,f i.1 i.2⟩ : Sigma X) = b := by
  classical
  simp only [realFrame,List.mem_toFinset,List.mem_map]
  exact ⟨fun ⟨i,_,he⟩ => ⟨i,he⟩,fun ⟨i,he⟩ => ⟨i,Classical.choose_spec hV i,he⟩⟩

noncomputable def parentFrame (C : Chart A Y) (hV : FiniteFamily V) (f : Lift (X := X) P V) : Finset Y := by
  classical
  exact ((Classical.choose hV).filterMap (fun i : Sigma V => C.value i.1.1 (f i.1 i.2))).toFinset

theorem mem_parentFrame (C : Chart A Y) (hV : FiniteFamily V) (f : Lift (X := X) P V) (q : Y) :
    q ∈ parentFrame P C hV f ↔ ∃ i : Sigma V, C.value i.1.1 (f i.1 i.2) = some q := by
  classical
  simp only [parentFrame,List.mem_toFinset,List.mem_filterMap]
  exact ⟨fun ⟨i,_,he⟩ => ⟨i,he⟩,fun ⟨i,he⟩ => ⟨i,Classical.choose_spec hV i,he⟩⟩

variable {I U : Copy P → Type v}

/-- Once a real base is common to two finite charts, all newly shared
    parents can be removed by one actual motion fixing that base.  This
    statement also applies to the disjoint-parent comparison. -/
theorem separate_parents (avoid : ParentAvoidance C)
    (hI : FiniteFamily I) (hV : FiniteFamily V) (hU : FiniteFamily U)
    (base : Lift (X := X) P I) (f : Lift (X := X) P V) (g : Lift (X := X) P U) :
    ∃ a : Relabelling A, (∀ c x, a.forward c.1 (base c x) = base c x) ∧
      ∀ c d x y q, C.value c.1 (f c x) = some q →
        C.value d.1 (a.forward d.1 (g d y)) = some q →
        ∃ i : Sigma I, C.value i.1.1 (base i.1 i.2) = some q := by
  classical
  let L := realFrame P hI base
  let P0 := parentFrame P C hI base
  let P1 := parentFrame P C hV f
  let P2 := parentFrame P C hU g
  let bad := ((P2.filter (fun q => q ∉ P0)).product P1).toList
  have habs : ∀ p ∈ bad, ∀ b ∈ L, C.value b.1 b.2 ≠ some p.1 := by
    intro p hp b hb he
    have hb' := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_toList.mp hp)).1).2
    apply hb'
    obtain ⟨i,hi⟩ := (mem_realFrame P hI base b).mp hb
    subst b
    exact (mem_parentFrame P C hI base p.1).mpr ⟨i,he⟩
  obtain ⟨a,ha,hbad⟩ := avoid L bad habs
  have hfix (c : Copy P) (x : I c) : a.forward c.1 (base c x) = base c x :=
    ha ⟨c.1,base c x⟩ ((mem_realFrame P hI base _).mpr ⟨⟨c,x⟩,rfl⟩)
  refine ⟨a,hfix,?_⟩
  intro c d x y q hx hy
  have hq : q ∈ P1 := (mem_parentFrame P C hV f q).mpr ⟨⟨c,x⟩,hx⟩
  let r := C.action.act a⁻¹ q
  have hr : C.value d.1 (g d y) = some r := by
    have h := C.backward_value a hy
    rw [a.backward_forward] at h
    exact h
  have hrq : C.action.act a r = q := C.action.act_inv a q
  have hr2 : r ∈ P2 := (mem_parentFrame P C hU g r).mpr ⟨⟨d,y⟩,hr⟩
  have hr0 : r ∈ P0 := by
    by_contra hn
    have hb : (r,q) ∈ bad := Finset.mem_toList.mpr
      (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hr2,hn⟩,hq⟩)
    exact hbad (r,q) hb hrq
  obtain ⟨i,hi⟩ := (mem_parentFrame P C hI base r).mp hr0
  have hread := C.forward_value a hi
  rw [hfix,hi,hrq] at hread
  exact ⟨i,hi.trans (congrArg some (Option.some.inj hread))⟩

end Separation
section OneChildAP
variable (B : OneBand P H)
variable {I V U : Copy P → Type v}
variable (f : Lift (X := X) P V) (g : Lift (X := X) P U)
variable (left : ∀ c, I c → V c) (right : ∀ c, I c → U c)

/-- Agreement of visible base labels is actual fine agreement, so full
    homogeneity aligns the real bases, including their cross-copy equalities. -/
theorem align_visible_base (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (hI : FiniteFamily I) (hf : Visible P H f) (hg : Visible P H g)
    (he : ∀ c d x y, H.project (copyLabels P c) (copyLabels P d) (f c (left c x)) (f d (left d y)) =
      H.project (copyLabels P c) (copyLabels P d) (g c (right c x)) (g d (right d y))) :
    ∃ a : Relabelling A, ∀ c x, a.forward c.1 (g c (right c x)) = f c (left c x) := by
  let lf : Lift (X := X) P I := fun c x => f c (left c x)
  let rg : Lift (X := X) P I := fun c x => g c (right c x)
  have he' : ∀ s t (x : Grouped P I s) (y : Grouped P I t),
      A.colour s t (groupAssign P rg s x) (groupAssign P rg t y) =
      A.colour s t (groupAssign P lf s x) (groupAssign P lf t y) := by
    rintro s t ⟨b,x⟩ ⟨c,y⟩
    have h := he ⟨s,b⟩ ⟨t,c⟩ x y
    rw [H.project_visible (hf _ _ _ _),H.project_visible (hg _ _ _ _)] at h
    exact (Sum.inl.inj h).symm
  obtain ⟨a,ha⟩ := (relocates_of_homogeneous hom : Relocates A (Grouped P I))
    (grouped_finite P hI) (groupAssign P rg) (groupAssign P lf) he'
  exact ⟨a,fun c x => ha c.1 ⟨c.2,x⟩⟩

/-- The union of two one-child diagrams can be made one-child again by a
    single ambient automorphism of the second diagram.  Every common parent
    after motion was represented in the shared base. -/
theorem amalgam_visible (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (avoid : ParentAvoidance C) (hI : FiniteFamily I) (hV : FiniteFamily V) (hU : FiniteFamily U)
    (hs : Supported P H B (V := V)) (ht : Supported P H B (V := U))
    (hf : Visible P H f) (hg : Visible P H g)
    (he : ∀ c d x y, H.project (copyLabels P c) (copyLabels P d) (f c (left c x)) (f d (left d y)) =
      H.project (copyLabels P c) (copyLabels P d) (g c (right c x)) (g d (right d y))) :
    ∃ a : Relabelling A, (∀ c x, a.forward c.1 (g c (right c x)) = f c (left c x)) ∧
      ∀ c d x y, ¬ ∃ k, H.HiddenAt k (copyLabels P c) (copyLabels P d) (f c x) (a.forward d.1 (g d y)) := by
  obtain ⟨a,ha⟩ := align_visible_base P H f g left right hom hI hf hg he
  let w : Lift (X := X) P U := fun c x => a.forward c.1 (g c x)
  let base : Lift (X := X) P I := fun c x => f c (left c x)
  obtain ⟨b,hb,hcross⟩ := separate_parents P avoid hI hV hU base f w
  let m := a.thenMove b
  have hm (c : Copy P) (x : I c) : m.forward c.1 (g c (right c x)) = base c x := by
    change b.forward c.1 (a.forward c.1 (g c (right c x))) = base c x
    rw [ha]
    exact hb c x
  have hv := visible_move P H hom g m hg
  refine ⟨m,hm,?_⟩
  intro c d x y
  apply (visible_iff_tied P H B hom (hs c ⟨x⟩) (ht d ⟨y⟩) _ _).mpr
  intro q hx hy
  obtain ⟨i,hi⟩ := hcross c d x y q hx hy
  let e := i.1
  let z := i.2
  have hi' : C.value e.1 (f e (left e z)) = some q := hi
  have hleft := (visible_iff_tied P H B hom (hs c ⟨x⟩) (hs e ⟨left e z⟩) _ _).mp
    (hf c e x (left e z)) q hx hi'
  have hright := (visible_iff_tied P H B hom (ht e ⟨right e z⟩) (ht d ⟨y⟩) _ _).mp
    (hv e d (right e z) y) q (by
      change C.value e.1 (m.forward e.1 (g e (right e z))) = some q
      rw [hm]
      exact hi) hy
  change (H.chart B.typ q).value e.1 (m.forward e.1 (g e (right e z))) = _ at hright
  rw [hm] at hright
  exact hleft.trans hright

end OneChildAP
section RestrictedAge
variable (B : OneBand P H)

abbrev VisibleIndex := {F : Index P H // Supported P H B (V := Point P F.val) ∧ Visible P H (read P F.val)}

noncomputable def visibleModel (F : VisibleIndex P H B) : Model.{0,v,0} (copyLanguage P A) := model P H F.val

def visibleEmpty : VisibleIndex P H B := ⟨empty P H,by
  constructor
  · intro c ⟨x⟩
    exact (Finset.notMem_empty _ x.property).elim
  · intro c d x _
    exact (Finset.notMem_empty _ x.property).elim⟩

variable {V : Copy P → Type v} (hV : FiniteFamily V) (f : Lift (X := X) P V)

/-- The actual finite image of a visible assignment still obeys the restriction. -/
noncomputable def visibleImage (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (hs : Supported P H B (V := V)) (hv : Visible P H f) : VisibleIndex P H B :=
  let hg := visible_good P H B hom hs f hv
  ⟨imageIndex P H f hV hg.1 hg.2,by
    constructor
    · intro c ⟨x⟩
      obtain ⟨i,_⟩ := image_surj P f hV c x
      exact hs c ⟨i⟩
    · intro c d x y
      obtain ⟨i,hi⟩ := image_surj P f hV c x
      obtain ⟨j,hj⟩ := image_surj P f hV d y
      change ¬ ∃ k, H.HiddenAt k _ _ x.val y.val
      rw [← hi,← hj]
      exact hv c d i j⟩

theorem visible_amalgam (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (avoid : ParentAvoidance C) (a b c : VisibleIndex P H B)
    (e : Emb (visibleModel P H B a) (visibleModel P H B b))
    (j : Emb (visibleModel P H B a) (visibleModel P H B c)) :
    ∃ d : VisibleIndex P H B, ∃ i : Emb (visibleModel P H B b) (visibleModel P H B d),
      ∃ k : Emb (visibleModel P H B c) (visibleModel P H B d), e.trans i = j.trans k := by
  let lf := read P b.val.val
  let rg := read P c.val.val
  have hI := model_finite P H a.val
  have hV := model_finite P H b.val
  have hU := model_finite P H c.val
  have he (r s : Copy P) (x : Point P a.val.val r) (y : Point P a.val.val s) :
      H.project (copyLabels P r) (copyLabels P s) (lf r (e.map r x)) (lf s (e.map s y)) =
        H.project (copyLabels P r) (copyLabels P s) (rg r (j.map r x)) (rg s (j.map s y)) :=
    (e.preserves r s x y).trans (j.preserves r s x y).symm
  obtain ⟨m,hm,hcross⟩ := amalgam_visible P H B lf rg e.map j.map hom avoid hI hV hU
    b.property.1 c.property.1 b.property.2 c.property.2 he
  let W := FrameAnd (Point P b.val.val) (Point P c.val.val)
  let z : Lift (X := X) P W := fun r x => match x with
    | .inl x => lf r x
    | .inr y => m.forward r.1 (rg r y)
  have hs : Supported P H B (V := W) := by
    rintro r ⟨x|y⟩
    · exact b.property.1 r ⟨x⟩
    · exact c.property.1 r ⟨y⟩
  have hv : Visible P H z := by
    intro r s x y
    rcases x with x|x <;> rcases y with y|y
    · exact b.property.2 r s x y
    · exact hcross r s x y
    · rintro ⟨k,hk⟩
      exact hcross s r y x ⟨k,(hidden_swap H).mp hk⟩
    · exact visible_move P H hom rg m c.property.2 r s x y
  let hw := hV.sum hU
  let D := visibleImage P H B hw z hom hs hv
  let i : Emb (visibleModel P H B b) (visibleModel P H B D) :=
    embOfColours P (fun r x => imagePoint P z hw r (.inl x)) (fun _ _ _ _ => rfl)
  let k : Emb (visibleModel P H B c) (visibleModel P H B D) :=
    embOfColours P (fun r x => imagePoint P z hw r (.inr x))
      (fun r s x y => project_move H m hom (copyLabels P r) (copyLabels P s) (rg r x) (rg s y))
  exact ⟨D,i,k,Emb.ext (fun r x => Subtype.ext (hm r x).symm)⟩

noncomputable def oneChildAge (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (avoid : ParentAvoidance C) : Age.{0,v,0,v} (copyLanguage P A) (VisibleIndex P H B) where
  model := visibleModel P H B
  finite a := model_finite P H a.val
  inhabited := ⟨visibleEmpty P H B⟩
  joint b c := by
    obtain ⟨d,i,j,_⟩ := visible_amalgam P H B hom avoid (visibleEmpty P H B) b c
      (emptyEmb P H b.val) (emptyEmb P H c.val)
    exact ⟨d,⟨i,j⟩⟩
  amalgam := visible_amalgam P H B hom avoid

theorem oneChildHereditary (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (avoid : ParentAvoidance C) : (oneChildAge P H B hom avoid).Hereditary := by
  rintro M' hM ⟨F,⟨e⟩⟩
  let g : Lift (X := X) P M'.Point := fun c x => (e.map c x).val
  have hs : Supported P H B (V := M'.Point) := by
    intro c ⟨x⟩
    exact F.property.1 c ⟨e.map c x⟩
  have hv : Visible P H g := fun c d x y => F.property.2 c d (e.map c x) (e.map d y)
  let G := visibleImage P H B hM g hom hs hv
  let i : Emb M' (visibleModel P H B G) :=
    embOfColours P (imagePoint P g hM) (fun c d x y => e.preserves c d x y)
  exact ⟨G,⟨⟨i,imagePoint_surj P g hM⟩⟩⟩

abbrev ExactVisibleAge (N : Model.{0,v,0} (copyLanguage P A)) : Prop :=
  ∀ D : Model.{0,v,0} (copyLanguage P A), FiniteFamily D.Point →
    (Nonempty (Emb D N) ↔ ∃ a : VisibleIndex P H B, Nonempty (Iso D (visibleModel P H B a)))

/-- The one-child comparison has its own countable homogeneous limit,
    not an assumed homogeneous subset of the original projected model. -/
theorem oneChildLimit [Finite S] [∀ s, Countable (X s)]
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (avoid : ParentAvoidance C) :
    ∃ N : Model.{0,v,0} (copyLanguage P A), Countable (Sigma N.Point) ∧ N.FiniteExtension ∧
      (∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette J) ∧ ExactVisibleAge P H B N := by
  let : Countable (Index P H) := index_countable P H
  exact HomogeneousLimit.exists_homogeneous_limit (oneChildAge P H B hom avoid) (oneChildHereditary P H B hom avoid)

end RestrictedAge

section RestrictedNormal
variable (B : OneBand P H)
variable (N : Model.{0,v,0} (copyLanguage P A))
variable {V : Copy P → Type v}

/-- The exact comparison age lifts every finite assignment, including
    repetitions, to a genuinely one-child fine chart. -/
theorem comparison_lift (ha : ExactVisibleAge P H B N) (hV : FiniteFamily V)
    (g : Assignment V N.Point) :
    ∃ f : Lift (X := X) P V, Supported P H B (V := V) ∧ Visible P H f ∧
      ∀ c d x y, H.project (copyLabels P c) (copyLabels P d) (f c x) (f d y) =
        N.colour c d (g c x) (g d y) := by
  let R (c : Copy P) := {y : N.Point c // ∃ x : V c, g c x = y}
  let into (c : Copy P) (x : V c) : R c := ⟨g c x,⟨x,rfl⟩⟩
  have hR : FiniteFamily R := by
    let : Finite (Sigma V) := hV.to_finite
    let : Finite (Sigma R) := Finite.of_surjective (fun i : Sigma V => (⟨i.1,into i.1 i.2⟩ : Sigma R)) (by
      rintro ⟨c,⟨y,⟨x,hx⟩⟩⟩
      exact ⟨⟨c,x⟩,Sigma.ext rfl (heq_of_eq (Subtype.ext hx))⟩)
    exact FiniteFamily.of_finite
  let D := N.induced R (fun _ x => x.val) (fun _ _ _ h => Subtype.ext h)
  obtain ⟨F,⟨e⟩⟩ := (ha D hR).mp ⟨N.inducedEmb R _ _⟩
  let f : Lift (X := X) P V := fun c x => (e.emb.map c (into c x)).val
  refine ⟨f,?_,?_,?_⟩
  · intro c ⟨x⟩
    exact F.property.1 c ⟨e.emb.map c (into c x)⟩
  · intro c d x y
    exact F.property.2 c d (e.emb.map c (into c x)) (e.emb.map d (into d y))
  · exact fun c d x y => e.emb.preserves c d (into c x) (into d y)

theorem comparison_realize (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (ha : ExactVisibleAge P H B N) (hV : FiniteFamily V)
    (f : Lift (X := X) P V) (hs : Supported P H B (V := V)) (hv : Visible P H f) :
    ∃ g : Assignment V N.Point, ∀ c d x y,
      N.colour c d (g c x) (g d y) = H.project (copyLabels P c) (copyLabels P d) (f c x) (f d y) := by
  let F := visibleImage P H B hV f hom hs hv
  obtain ⟨e⟩ := (ha (visibleModel P H B F) (model_finite P H F.val)).mpr
    ⟨F,⟨⟨Emb.id _,fun _ => Function.surjective_id⟩⟩⟩
  exact ⟨fun c x => e.map c (imagePoint P f hV c x),fun c d x y => e.preserves c d _ _⟩

/-- Every actual comparison triangle is a triangle of the original
    projected limit, and all its labels are visible. -/
theorem comparison_triangle (ha : ExactVisibleAge P H B N) (haM : ExactAge P H M)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {c d e : Copy P} {p : N.palette.Colour c d} {q : N.palette.Colour d e} {r : N.palette.Colour c e}
    (ht : Triangle N.palette c d e p q r) :
    Triangle M.palette c d e p q r ∧ B.active c ∧ B.active d ∧ B.active e ∧
      ∃ a : A.Colour c.1 d.1, p = Sum.inl a := by
  classical
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := ht
  let F : RealAlgebraicity.Frame N.Point := {⟨c,x⟩,⟨d,y⟩,⟨e,z⟩}
  let i : RealAlgebraicity.Family F c := ⟨x,by simp [F]⟩
  let j : RealAlgebraicity.Family F d := ⟨y,by simp [F]⟩
  let k : RealAlgebraicity.Family F e := ⟨z,by simp [F]⟩
  obtain ⟨f,hs,hv,hf⟩ := comparison_lift P H B N ha (family_finite F) (assignment F)
  have hg := visible_good P H B hom hs f hv
  obtain ⟨g,hg'⟩ := realize_assignment P H M haM (family_finite F) f hg.1 hg.2
  refine ⟨⟨g c i,g d j,g e k,(hg' c d i j).trans ((hf c d i j).trans hxy),
    (hg' d e j k).trans ((hf d e j k).trans hyz),(hg' c e i k).trans ((hf c e i k).trans hxz)⟩,
    hs c ⟨i⟩,hs d ⟨j⟩,hs e ⟨k⟩,?_⟩
  exact ⟨A.colour c.1 d.1 (f c i) (f d j),((hf c d i j).trans hxy).symm.trans
    (H.project_visible (hv c d i j))⟩

/-- The local triangle test is sufficient in the actual one-child
    homogeneous comparison, not in the entire projected structure. -/
theorem oneChildNormal (ha : ExactVisibleAge P H B N) (haM : ExactAge P H M)
    (hc : OrderCoherent H) (normal : ∀ F : S → Type v, TriangleNormal A F)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F) : TriangleNormal N.palette V := by
  intro l hV hl _
  have ht (c d e : Copy P) (x : V c) (y : V d) (z : V e) :=
    comparison_triangle P H M B N ha haM hom (hl.triangles c d e x y z)
  have hs : Supported P H B (V := V) := by
    intro c ⟨x⟩
    exact (ht c c c x x x).2.1
  have hv : AllVisible P M l := fun c d x y => (ht c d d x y y).2.2.2.2
  have hm : Admissible M.palette l := ⟨hl.diagonal,hl.converse,fun c d e x y z => (ht c d e x y z).1⟩
  obtain ⟨f,_,_,he,_⟩ := visible_lift P H M l haM hc normal hom hV hm hv
  have hf : Visible P H f := by
    intro c d x y
    obtain ⟨p,hp⟩ := hv c d x y
    exact (visible_read H ((he c d x y).trans hp)).1
  obtain ⟨g,hg⟩ := comparison_realize P H B N hom ha hV f hs hf
  exact ⟨g,fun c d x y => (hg c d x y).trans (he c d x y)⟩

end RestrictedNormal

section NativeLimit
open ActualCutForest Cslib.Complexity
variable [Finite S] [DecidableEq S] [∀ s u, Finite (A.Colour s u)] [∀ s, Countable (X s)]
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include normal hom nonhard
/-- At a canonical infinite parent the comparison limit is actually normal
    and homogeneous; the parent avoidance used for AP is discharged. -/
theorem native_oneChildLimit (c : CutIndex A) [Infinite c.Point]
    (H' : Atlas (SafeParentChart.chart c.invariant) T) (B : OneBand P H')
    (M : Model.{0,v,0} (copyLanguage P A)) (haM : ExactAge P H' M) (hc : OrderCoherent H') :
    ∃ N : Model.{0,v,0} (copyLanguage P A), Countable (Sigma N.Point) ∧ N.FiniteExtension ∧
      (∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette J) ∧
      (∀ J : Copy P → Type v, TriangleNormal N.palette J) ∧ ExactVisibleAge P H' B N := by
  obtain ⟨N,hn,hE,hh,ha⟩ := oneChildLimit P H' B hom (native_avoidance normal hom nonhard c)
  exact ⟨N,hn,hE,hh,fun _ => oneChildNormal P H' M B N ha haM hc normal hom,ha⟩

end NativeLimit
end NspFormalization.SafeBandComparisonAges
