import NspFormalization.HierarchicalAgeLimit
import NspFormalization.ProjectedOwnerReadout
import NspFormalization.HierarchicalRankCoverage
import NspFormalization.HierarchicalPlacementMotion

namespace NspFormalization.PrefixProjectedAge

open ActualCutForest SafeBandCharts SafeBandCorrespondence HierarchicalProjectionReadout
open HierarchicalCopiedAge HierarchicalNormalization HierarchicalSelfRecurrence
open AgeExtensionSchedule Cslib.Complexity
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Grouped Lift groupAssign grouped_finite copy_finite projected_finite)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)

/-- Retain all components at the selected parent kinds and no other
    components. The actual representative parents and charts are unchanged. -/
def restrict (keep : Option (CutIndex.Kind A) → Prop) : Hierarchy hom normal nonhard where
  RootType := {_r : H.RootType // keep none}
  rootBase := H.rootBase
  rootRanks r := H.rootRanks r.val
  rootDistinct := by
    intro r t hne
    exact H.rootDistinct r.val t.val (fun he => hne (Subtype.ext he))
  rep := H.rep
  repKind := H.repKind
  ProperType p := {_r : H.ProperType p // keep (some p)}
  properBase := H.properBase
  properRanks p r := H.properRanks p r.val
  properDistinct := by
    intro p r t hne
    exact H.properDistinct p r.val t.val (fun he => hne (Subtype.ext he))

variable (keep : Option (CutIndex.Kind A) → Prop)

def rankParent : H.Rank → Option (CutIndex.Kind A)
  | .inl _ => none
  | .inr p => some p.1

def rankIn : (restrict H keep).Rank → H.Rank
  | .inl r => .inl r.val
  | .inr p => .inr ⟨p.1,p.2.val⟩

theorem rankIn_kept (k : (restrict H keep).Rank) : keep (rankParent H (rankIn H keep k)) := by
  cases k with
  | inl r => exact r.property
  | inr p => exact p.2.property

def rankOut (k : H.Rank) (hk : keep (rankParent H k)) : (restrict H keep).Rank :=
  match k with
  | .inl r => .inl ⟨r,hk⟩
  | .inr p => .inr ⟨p.1,⟨p.2,hk⟩⟩

@[simp] theorem rankIn_out (k : H.Rank) (hk : keep (rankParent H k)) :
    rankIn H keep (rankOut H keep k hk) = k := by cases k <;> rfl

@[simp] theorem rankOut_in (k : (restrict H keep).Rank) :
    rankOut H keep (rankIn H keep k) (rankIn_kept H keep k) = k := by
  cases k with
  | inl r => cases r; rfl
  | inr p => obtain ⟨p,⟨r,hr⟩⟩ := p; rfl

theorem rankIn_injective : Function.Injective (rankIn H keep) := by
  intro k j he
  -- Using the inverse on the selected subtype avoids dependent equality.
  cases k with
  | inl r =>
    cases j with
    | inl t => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj he))
    | inr t => cases he
  | inr r =>
    cases j with
    | inl t => cases he
    | inr t =>
      obtain ⟨p,r⟩ := r
      obtain ⟨q,t⟩ := t
      have e := Sum.inr.inj he
      have ep := congrArg Sigma.fst e
      change p = q at ep
      subst q
      exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp e).2))))

/-- Strictness, common chart membership and signed readouts literally
    refer to the same actual chart after restricting the rank family. -/
@[simp] theorem strict_in (k : (restrict H keep).Rank) {s t : S} (x : X s) (y : X t) :
    (restrict H keep).Strict k x y ↔ H.Strict (rankIn H keep k) x y := by cases k <;> rfl

@[simp] theorem together_in (k : (restrict H keep).Rank) {s t : S} (x : X s) (y : X t) :
    (restrict H keep).Together k x y ↔ H.Together (rankIn H keep k) x y := by cases k <;> rfl

@[simp] theorem oriented_in (k : (restrict H keep).Rank) {s t : S} (x : X s) (y : X t) :
    (restrict H keep).Oriented k x y ↔ H.Oriented (rankIn H keep k) x y := by cases k <;> rfl

theorem eligible_in (l m : H.Rank → Nat) {s t : S} (x : X s) (y : X t) :
    (restrict H keep).EligiblePair (l ∘ rankIn H keep) (m ∘ rankIn H keep) x y ↔
    ∀ k : H.Rank, keep (rankParent H k) → H.Together k x y → l k < m k → H.Oriented k x y := by
  constructor
  · intro h k hk ht hl
    have he := h (rankOut H keep k hk)
    have ht' := (together_in H keep (rankOut H keep k hk) x y).mpr (by rwa [rankIn_out])
    have hl' : (l ∘ rankIn H keep) (rankOut H keep k hk) < (m ∘ rankIn H keep) (rankOut H keep k hk) := by simpa only [Function.comp_apply,rankIn_out] using hl
    simpa only [oriented_in,rankIn_out] using he ht' hl'
  · intro h k ht hl
    exact (oriented_in H keep k x y).mpr (h _ (rankIn_kept H keep k) ((together_in H keep k x y).mp ht) hl)

theorem hidden_in (l m : H.Rank → Nat) {s t : S} (x : X s) (y : X t) :
    (∃ k, (restrict H keep).Hidden k (l ∘ rankIn H keep) (m ∘ rankIn H keep) x y) ↔
    ∃ k : H.Rank, keep (rankParent H k) ∧ H.Hidden k l m x y := by
  constructor
  · rintro ⟨k,hs,he⟩
    exact ⟨_,rankIn_kept H keep k,(strict_in H keep k x y).mp hs,he⟩
  · rintro ⟨k,hk,hs,he⟩
    refine ⟨rankOut H keep k hk,?_⟩
    simpa only [Hierarchy.Hidden,strict_in,Function.comp_apply,rankIn_out] using And.intro hs he

section Limit
variable [Finite H.RootType] [∀ p, Finite (H.ProperType p)]

instance rootFinite : Finite (restrict H keep).RootType := inferInstanceAs (Finite {_r : H.RootType // keep none})

instance properFinite (p : CutIndex.Kind A) : Finite ((restrict H keep).ProperType p) :=
  inferInstanceAs (Finite {_r : H.ProperType p // keep (some p)})

/-- The selected prefix has an actual homogeneous copied-sort limit.
    No projected normality assumption or new AP hypothesis is required. -/
theorem exists_limit {n : (restrict H keep).Rank → Nat} (P : Scheme S n) :
    ∃ M : Model.{0,v,0} (copyLanguage P A),
      Countable (Sigma M.Point) ∧ M.FiniteExtension ∧
      (∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J) ∧ ExactAge (restrict H keep) P M :=
  HierarchicalAgeLimit.exists_limit (restrict H keep) P inferInstance (fun _ => inferInstance)


local instance copySortFinite {K : Type v} {m : K → Nat} (P : Scheme S m) : Finite (Copy P) := copy_finite P
local instance copyColourFinite {K : Type v} {m : K → Nat} (P : Scheme S m)
    (M : Model.{0,v,0} (copyLanguage P A)) (c d : Copy P) : Finite (M.palette.Colour c d) :=
  projected_finite c.1 d.1

/-- The selected projection inherits nonhardness through the actual native
    polynomial-time reduction, not a complexity premise about the limit. -/
theorem exists_limit_reducible {n : (restrict H keep).Rank → Nat} (P : Scheme S n) :
    ∃ M : Model.{0,v,0} (copyLanguage P A),
      Countable (Sigma M.Point) ∧ M.FiniteExtension ∧
      (∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J) ∧ ExactAge (restrict H keep) P M ∧
      PolyTimeReducible (StandardNetwork.encoding M.palette) (StandardNetwork.encoding A)
        (StandardNetwork.problem M.palette) (StandardNetwork.problem A) ∧
      ¬ NPHard (StandardNetwork.encoding M.palette) (StandardNetwork.problem M.palette) :=
  HierarchicalListReduction.limit_reducible (restrict H keep) P inferInstance (fun _ => inferInstance)

end Limit

section VisibleNetwork

variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable {V : Copy P → Type v}

/-- The selected projection is used only with visible labels. Hidden
    profiles never count as a satisfaction of an original fine list. -/
def VisibleAllowed {s t : S} (L : A.Colour s t → Prop) : Atlas.ProjectedColour (A := A) s t → Prop
  | .inl p => L p
  | .inr _ => False

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
@[simp] theorem visibleAllowed_fine {s t : S} (L : A.Colour s t → Prop) (p : A.Colour s t) :
    VisibleAllowed L (.inl p) ↔ L p := Iff.rfl

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem visibleAllowed_exists {s t : S} (L : A.Colour s t → Prop)
    (q : Atlas.ProjectedColour (A := A) s t) :
    VisibleAllowed L q ↔ ∃ p, q = .inl p ∧ L p := by
  cases q <;> simp [VisibleAllowed]

/-- A fine constraint on the grouped real variables becomes a list on
    their designated copied sorts, with exactly its original fine palette. -/
def projectedConstraint (c : BinaryConstraint A (Grouped P V)) : BinaryConstraint M.palette V where
  s := ⟨c.s,c.left.1⟩
  t := ⟨c.t,c.right.1⟩
  left := c.left.2
  right := c.right.2
  allowed := VisibleAllowed c.allowed

/-- Visibility is required on every pair, not just on pairs carrying an
    input list. In particular this retains the annotations on all pairs. -/
def visibleConstraint (i j : Sigma V) : BinaryConstraint M.palette V where
  s := i.1
  t := j.1
  left := i.2
  right := j.2
  allowed := VisibleAllowed (fun _ => True)

variable (E : List (Sigma V)) (cover : ∀ i, i ∈ E)
variable (cs : List (BinaryConstraint A (Grouped P V)))

def visibleNetwork : FiniteListNetwork M.palette where
  Var := V
  varEnum := E
  covers := cover
  constraints := cs.map (projectedConstraint H P M) ++
    E.flatMap (fun i => E.map (visibleConstraint H P M i))

/-- A real fine witness satisfies the processed index conditions and all
    original fine lists. It is not required to normalize any unprocessed
    ordered rank. -/
def FineWitness (f : Lift (X := X) P V) : Prop :=
  (∀ c d x y, H.EligiblePair (copyLabels P c) (copyLabels P d) (f c x) (f d y)) ∧
  (∀ c d x y, ¬ ∃ k, H.Hidden k (copyLabels P c) (copyLabels P d) (f c x) (f d y)) ∧
  ∀ c ∈ cs, c.Holds (groupAssign P f)

/-- The exact equality of EVERY fine edge to its visible projected label. -/
def VisibleMatch (f : Lift (X := X) P V) (g : Assignment V M.Point) : Prop :=
  ∀ c d x y, M.colour c d (g c x) (g d y) = .inl (A.colour c.1 d.1 (f c x) (f d y))

/-- A completely visible eligible witness is already normalized in the
    selected projection. No alteration of a fine edge is necessary. -/
theorem witness_good {f : Lift (X := X) P V} (hf : FineWitness H P cs f) :
    Valid H P f ∧ Maximal H P f := by
  apply (good_iff H P f).mpr
  intro c d x y
  exact ⟨hf.1 c d x y,fun k hk => (hf.2.1 c d x y ⟨k,hk⟩).elim⟩

/-- An eligible, fully visible real assignment maps into the actual exact
    age preserving every fine pair, including parent equality tests. -/
theorem project_witness (ha : ExactAge H P M) (f : Lift (X := X) P V)
    (hf : FineWitness H P cs f) :
    ∃ g : (visibleNetwork H P M E cover cs).Solution, VisibleMatch H P M f g.val := by
  obtain ⟨hv,hm⟩ := witness_good H P cs hf
  obtain ⟨g,hg⟩ := realize_assignment H P M ha ⟨E,cover⟩ f hv hm
  have hmatch : VisibleMatch H P M f g := by
    intro c d x y
    exact (hg c d x y).trans (pairProject_visible H (hf.2.1 c d x y))
  refine ⟨⟨g,?_⟩,hmatch⟩
  intro c hc
  change c ∈ cs.map (projectedConstraint H P M) ++
    E.flatMap (fun i => E.map (visibleConstraint H P M i)) at hc
  rcases List.mem_append.mp hc with he | he
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    change VisibleAllowed b.allowed (M.colour _ _ (g _ b.left.2) (g _ b.right.2))
    rw [hmatch]
    exact hf.2.2 b hb
  · obtain ⟨i,_,he⟩ := List.mem_flatMap.mp he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    change VisibleAllowed (fun _ => True) (M.colour i.1 j.1 (g i.1 i.2) (g j.1 j.2))
    rw [hmatch]
    trivial

/-- The all-pairs visibility tests prohibit every hidden edge in a lift
    of any projected solution. Thus all original lists are read exactly. -/
theorem lift_witness (ha : ExactAge H P M) (g : (visibleNetwork H P M E cover cs).Solution) :
    ∃ f : Lift (X := X) P V, FineWitness H P cs f ∧ VisibleMatch H P M f g.val := by
  obtain ⟨f,hv,hm,hf⟩ := lift_assignment H P M ha ⟨E,cover⟩ g.val
  have hgood := (good_iff H P f).mp ⟨hv,hm⟩
  have hvis (c d : Copy P) (x : V c) (y : V d) :
      ∃ p, M.colour c d (g.val c x) (g.val d y) = .inl p := by
    have he := g.property (visibleConstraint H P M ⟨c,x⟩ ⟨d,y⟩)
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨c,x⟩,cover _,List.mem_map_of_mem (cover ⟨d,y⟩)⟩))
    change VisibleAllowed (fun _ => True) (M.colour c d (g.val c x) (g.val d y)) at he
    obtain ⟨p,hp,_⟩ := (visibleAllowed_exists _ _).mp he
    exact ⟨p,hp⟩
  have hno (c d : Copy P) (x : V c) (y : V d) :
      ¬ ∃ k, H.Hidden k (copyLabels P c) (copyLabels P d) (f c x) (f d y) := by
    obtain ⟨p,hp⟩ := hvis c d x y
    exact (visible_read H ((hf c d x y).trans hp)).1
  have hmatch : VisibleMatch H P M f g.val := by
    intro c d x y
    exact (hf c d x y).symm.trans (pairProject_visible H (hno c d x y))
  refine ⟨f,⟨fun c d x y => (hgood c d x y).1,hno,?_⟩,hmatch⟩
  intro c hc
  have he := g.property (projectedConstraint H P M c) (List.mem_append_left _ (List.mem_map_of_mem hc))
  change VisibleAllowed c.allowed (M.colour _ _ (g.val _ c.left.2) (g.val _ c.right.2)) at he
  rw [hmatch] at he
  exact he

theorem visible_sat_iff (ha : ExactAge H P M) : (visibleNetwork H P M E cover cs).Sat ↔
    ∃ f : Lift (X := X) P V, FineWitness H P cs f := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨f,hf,_⟩ := lift_witness H P M E cover cs ha ⟨g,hg⟩
    exact ⟨f,hf⟩
  · rintro ⟨f,hf⟩
    obtain ⟨g,_⟩ := project_witness H P M E cover cs ha f hf
    exact ⟨g.val,g.property⟩

/-- The actual proper parent equality pattern of the witness is read
    exactly from the projected solution. This applies to every actual cut,
    including those not retained as ordered ranks in this projection. -/
theorem match_parent {f : Lift (X := X) P V} {g : Assignment V M.Point}
    (hf : FineWitness H P cs f) (hg : VisibleMatch H P M f g) (p : CutIndex A)
    (c d : Copy P) (x : V c) (y : V d) :
    ProjectedOwnerReadout.Read H P M p ⟨c,g c x⟩ ⟨d,g d y⟩ ↔
      SameParent (SafeParentChart.chart p.invariant) (f c x) (f d y) := by
  apply ProjectedOwnerReadout.read_iff H P M p
  exact (pairProject_visible H (hf.2.1 c d x y)).trans (hg c d x y).symm

end VisibleNetwork
section Crossing
open BinaryExtraction HierarchicalCoordinateStatus HierarchicalPlacementMotion
open DirectedWalks TransversalRecurrence ExteriorProfiles
open SafeBandRecurrence (Single slot display single_finite)
attribute [local instance] Atlas.order

/-- When processing a proper coordinate, the root and all strictly coarser
    parent kinds are among the selected levels. No finer level is required. -/
def KeepsAncestors (d : CutIndex A) : Prop :=
  keep none ∧ ∀ p : CutIndex.Kind A, CutIndex.Ancestor d (H.rep p) →
    ¬ CutIndex.Ancestor (H.rep p) d → keep (some p)

/-- A strict edge crossing a current proper coordinate can only belong to
    an already processed rank. This uses the actual coordinate readout. -/
theorem crossing_rank_kept (d : CutIndex A) (hk : KeepsAncestors H keep d)
    {s : S} (x y : X s) (f : SafeParentChart.ParentMap d.invariant s)
    (hne : f x ≠ f y) (k : H.Rank) (hs : H.Strict k x y) :
    keep (rankParent H k) := by
  cases k with
  | inl r => exact hk.1
  | inr k =>
    obtain ⟨p,r⟩ := k
    obtain ⟨q,hx,hy,hneq,_⟩ := hs
    have hnot : ¬ CutIndex.Ancestor (H.rep p) d := fun he =>
      hne ((canonical_status hom normal nonhard (H.rep p) (H.properRanks p r) q s s x y hx hy hneq d f f).mpr he)
    let g := (HierarchicalRankReadout.parent_map_exists (H.rep p) s x q
      ((H.properAtlas p).parent r q s x hx)).some
    have hc := common_maps (full_edge_transitive hom) (StandardNonhard.obstructionFree nonhard hom)
      (H.rep p) d s x g f
    exact hk.2 p (hc.resolve_left hnot) hnot

variable {n : (restrict H keep).Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))

/-- Visible crossing edges recur: an acyclic one would have to be strict
    at a retained rank, contradicting visibility within one copy. -/
theorem crossing_visible_return (ha : ExactAge (restrict H keep) P M)
    (d : CutIndex A) (hk : KeepsAncestors H keep d)
    (coverage : ∀ s (x y : X s), ¬ Returns (fun a b : X s => A.colour s s a b = A.colour s s x y) →
      ∃ k, H.Strict k x y)
    (c : Copy P) (x y : X c.1) (f : SafeParentChart.ParentMap d.invariant c.1)
    (hne : f x ≠ f y) (p : A.Colour c.1 c.1)
    (he : pairProject (restrict H keep) (copyLabels P c) (copyLabels P c) x y = .inl p) :
    Returns (fun a b : M.Point c => M.colour c c a b = Sum.inl p) := by
  apply (visible_return_iff (restrict H keep) P M ha c p ⟨x,y,he⟩).mpr
  by_contra hn
  have hn' : ¬ Returns (fun a b : X c.1 => A.colour c.1 c.1 a b = A.colour c.1 c.1 x y) := by
    rw [(visible_read (restrict H keep) he).2]
    exact hn
  obtain ⟨k,hs⟩ := coverage c.1 x y hn'
  have hs' := crossing_rank_kept H keep d hk x y f hne k hs
  exact (visible_read (restrict H keep) he).1 ⟨rankOut H keep k hs',
    (strict_in H keep (rankOut H keep k hs') x y).mpr (by rwa [rankIn_out]),rfl⟩

/-- Every realized projected self label crossing the current coordinate
    has a positive return. This is weaker than recurrence of all labels,
    which need not hold before all levels have been processed. -/
theorem projected_crossing_returns (ha : ExactAge (restrict H keep) P M)
    (d : CutIndex A) (hk : KeepsAncestors H keep d)
    (coverage : ∀ s (x y : X s), ¬ Returns (fun a b : X s => A.colour s s a b = A.colour s s x y) →
      ∃ k, H.Strict k x y)
    (c : Copy P) (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1))
    (a b : M.Point c) (hne : ¬ ProjectedOwnerReadout.Read (restrict H keep) P M d ⟨c,a⟩ ⟨c,b⟩) :
    Returns (fun x y : M.Point c => M.colour c c x y = M.colour c c a b) := by
  cases he : M.colour c c a b with
  | inr e => exact hidden_return (restrict H keep) P M ha c e ⟨a,b,he⟩
  | inl p =>
    let I := ULift.{v} Bool
    let g : Assignment (Single c I) M.Point := display (fun i : I => if i.down then a else b)
    obtain ⟨z,_,_,hz⟩ := lift_assignment (restrict H keep) P M ha (single_finite c I) g
    let i := slot c (⟨true⟩ : I)
    let j := slot c (⟨false⟩ : I)
    have hp : pairProject (restrict H keep) (copyLabels P c) (copyLabels P c) (z c i) (z c j) = M.colour c c a b := by
      rw [hz]
      rfl
    have hne' : hc.some (z c i) ≠ hc.some (z c j) := by
      intro eq
      apply hne
      apply (ProjectedOwnerReadout.read_iff (restrict H keep) P M d hp).mpr
      exact (ProjectedOwnerReadout.same_parent_iff (restrict H keep) P d hc hc (z c i) (z c j)).mpr eq
    exact crossing_visible_return H keep P M ha d hk coverage c (z c i) (z c j) hc.some hne' p (hp.trans he)

/-- For the actual full hierarchy the acyclic-colour coverage premise is
    already a theorem; only selection of the strict ancestors is needed. -/
theorem actual_crossing_returns
    (keep' : Option (CutIndex.Kind A) → Prop)
    {n' : (restrict (HierarchicalRankCoverage.allHierarchy hom normal nonhard) keep').Rank → Nat}
    (P' : Scheme S n') (M' : Model.{0,v,0} (copyLanguage P' A))
    (ha : ExactAge (restrict (HierarchicalRankCoverage.allHierarchy hom normal nonhard) keep') P' M')
    (d : CutIndex A) (hk : KeepsAncestors (HierarchicalRankCoverage.allHierarchy hom normal nonhard) keep' d)
    (c : Copy P') (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1))
    (a b : M'.Point c)
    (hne : ¬ ProjectedOwnerReadout.Read (restrict (HierarchicalRankCoverage.allHierarchy hom normal nonhard) keep') P' M' d ⟨c,a⟩ ⟨c,b⟩) :
    Returns (fun x y : M'.Point c => M'.colour c c x y = M'.colour c c a b) :=
  projected_crossing_returns (HierarchicalRankCoverage.allHierarchy hom normal nonhard) keep' P' M' ha d hk
    (HierarchicalRankCoverage.all_coverage hom normal nonhard) c hc a b hne

end Crossing
end NspFormalization.PrefixProjectedAge
