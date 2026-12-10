import NspFormalization.PrefixProjectedAge
import NspFormalization.ProjectedParentInjection

namespace NspFormalization.PrefixVisibleLeast

open ActualCutForest HierarchicalProjectionReadout HierarchicalCopiedAge
open AgeExtensionSchedule PrefixProjectedAge DirectedWalks TransversalRecurrence
open SafeBandCorrespondence
open Cslib.Complexity
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Grouped Lift groupAssign)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (keep : Option (CutIndex.Kind A) → Prop)
variable [Finite H.RootType] [∀ p, Finite (H.ProperType p)]
variable {n : (restrict H keep).Rank → Nat} (P : Scheme S n)
variable {V : Copy P → Type v} (E : List (Sigma V)) (cover : ∀ i, i ∈ E)
variable (cs : List (BinaryConstraint A (Grouped P V)))
variable (d : CutIndex A)

include E cover in
/-- The selected projection is used only as a certificate of attainment.
    The conclusion is about original fine witnesses and original parent values. -/
theorem least_partition
    (hk : KeepsAncestors H keep d)
    (coverage : ∀ s (x y : X s), ¬ Returns (fun a b : X s => A.colour s s a b = A.colour s s x y) →
      ∃ k, H.Strict k x y)
    {I : Type v} (pick : I → Copy P) (node : ∀ i, V (pick i))
    (maps : ∀ i, Nonempty (SafeParentChart.ParentMap d.invariant (pick i).1))
    (is : List I) (hall : ∀ i, i ∈ is)
    (base : Lift (X := X) P V) (hb : FineWitness (restrict H keep) P cs base) :
    ∃ f : Lift (X := X) P V, FineWitness (restrict H keep) P cs f ∧
      ∀ j l, SameParent (SafeParentChart.chart d.invariant) (f (pick j) (node j)) (f (pick l) (node l)) ↔
        ∀ g : Lift (X := X) P V, FineWitness (restrict H keep) P cs g →
          SameParent (SafeParentChart.chart d.invariant) (g (pick j) (node j)) (g (pick l) (node l)) := by
  obtain ⟨M,hcount,_,homM,ha,_,hnoM⟩ := exists_limit_reducible H keep P
  let K := restrict H keep
  let N := visibleNetwork K P M E cover cs
  obtain ⟨g₀,hg₀⟩ := project_witness K P M E cover cs ha base hb
  let part (i : I) : ProjectedParentInjection.Participating K P M d :=
    ⟨pick i, maps i, ⟨g₀.val (pick i) (node i)⟩⟩
  let : Countable (Sigma M.Point) := hcount
  let : ∀ c, Countable (M.Point c) := fun c =>
    Function.Injective.countable (f := fun x => (⟨c,x⟩ : Sigma M.Point)) (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  have hret (c : ProjectedParentInjection.Participating K P M d) (a b : M.Point c.val)
      (hne : ¬ ProjectedOwnerReadout.Read K P M d ⟨c.val,a⟩ ⟨c.val,b⟩) :
      Returns (fun x y : M.Point c.val => M.colour c.val c.val x y = M.colour c.val c.val a b) :=
    projected_crossing_returns H keep P M ha d hk coverage c.val c.property.1 a b hne
  obtain ⟨g,hg⟩ := ProjectedParentInjection.least_partition K P M ha d homM
    (rootFinite H keep) (properFinite H keep) hnoM hret N part node is hall g₀
  obtain ⟨f,hf,hmatch⟩ := lift_witness K P M E cover cs ha g
  refine ⟨f,hf,fun j l => ?_⟩
  constructor
  · intro he z hz
    obtain ⟨b,hb'⟩ := project_witness K P M E cover cs ha z hz
    exact (match_parent K P M cs hz hb' d (pick j) (pick l) (node j) (node l)).mp
      ((hg j l).mp ((match_parent K P M cs hf hmatch d (pick j) (pick l) (node j) (node l)).mpr he) b)
  · intro he
    apply (match_parent K P M cs hf hmatch d (pick j) (pick l) (node j) (node l)).mp
    apply (hg j l).mpr
    intro b
    obtain ⟨z,hz,hb'⟩ := lift_witness K P M E cover cs ha b
    exact (match_parent K P M cs hz hb' d (pick j) (pick l) (node j) (node l)).mpr (he z hz)

include E cover in
/-- The participating variables are obtained from the finite input itself.
    A variable in a sort without a parent map has no common-parent pair. -/
theorem least_all_occurring
    (hk : KeepsAncestors H keep d)
    (coverage : ∀ s (x y : X s), ¬ Returns (fun a b : X s => A.colour s s a b = A.colour s s x y) →
      ∃ k, H.Strict k x y)
    (base : Lift (X := X) P V) (hb : FineWitness (restrict H keep) P cs base) :
    ∃ f : Lift (X := X) P V, FineWitness (restrict H keep) P cs f ∧
      ∀ j l : Sigma V, SameParent (SafeParentChart.chart d.invariant) (f j.1 j.2) (f l.1 l.2) ↔
        ∀ g : Lift (X := X) P V, FineWitness (restrict H keep) P cs g →
          SameParent (SafeParentChart.chart d.invariant) (g j.1 j.2) (g l.1 l.2) := by
  classical
  let I := {j : Sigma V // Nonempty (SafeParentChart.ParentMap d.invariant j.1.1)}
  let is : List I := E.filterMap (fun j => if h : Nonempty (SafeParentChart.ParentMap d.invariant j.1.1)
    then some ⟨j,h⟩ else none)
  have hall (j : I) : j ∈ is := by
    apply List.mem_filterMap.mpr
    exact ⟨j.val,cover j.val,by simp [j.property]⟩
  obtain ⟨f,hf,hleast⟩ := least_partition H keep P E cover cs d hk coverage
    (fun j : I => j.val.1) (fun j => j.val.2) (fun j => j.property) is hall base hb
  refine ⟨f,hf,fun j l => ?_⟩
  by_cases hj : Nonempty (SafeParentChart.ParentMap d.invariant j.1.1)
  · by_cases hl : Nonempty (SafeParentChart.ParentMap d.invariant l.1.1)
    · exact hleast ⟨j,hj⟩ ⟨l,hl⟩
    · have hnone (g : Lift (X := X) P V) : ¬ SameParent (SafeParentChart.chart d.invariant) (g j.1 j.2) (g l.1 l.2) := by
        rintro ⟨q,_,h⟩
        rw [SafeParentChart.chart_absent d.invariant hl] at h
        cases h
      exact ⟨fun h => (hnone f h).elim,fun h => (hnone base (h base hb)).elim⟩
  · have hnone (g : Lift (X := X) P V) : ¬ SameParent (SafeParentChart.chart d.invariant) (g j.1 j.2) (g l.1 l.2) := by
      rintro ⟨q,h,_⟩
      rw [SafeParentChart.chart_absent d.invariant hj] at h
      cases h
    exact ⟨fun h => (hnone f h).elim,fun h => (hnone base (h base hb)).elim⟩

section Actual

open HierarchicalRankCoverage

variable (hom' : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (normal' : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard' : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (selected : Option (CutIndex.Kind A) → Prop)
variable {bands : (restrict (allHierarchy hom' normal' nonhard') selected).Rank → Nat}
variable (scheme : Scheme S bands)
variable {W : Copy scheme → Type v} (enum : List (Sigma W)) (hcover : ∀ i, i ∈ enum)
variable (lists : List (BinaryConstraint A (Grouped scheme W))) (p : CutIndex A)

include enum hcover in
/-- The actual hierarchy supplies acyclic-colour coverage and all finite
    rank data. Only the selected ancestors and the real input data remain. -/
theorem actual_least_partition
    (hk : KeepsAncestors (allHierarchy hom' normal' nonhard') selected p)
    {I : Type v} (pick : I → Copy scheme) (node : ∀ i, W (pick i))
    (maps : ∀ i, Nonempty (SafeParentChart.ParentMap p.invariant (pick i).1))
    (is : List I) (hall : ∀ i, i ∈ is)
    (base : Lift (X := X) scheme W)
    (hb : FineWitness (restrict (allHierarchy hom' normal' nonhard') selected) scheme lists base) :
    ∃ f : Lift (X := X) scheme W,
      FineWitness (restrict (allHierarchy hom' normal' nonhard') selected) scheme lists f ∧
      ∀ j l, SameParent (SafeParentChart.chart p.invariant) (f (pick j) (node j)) (f (pick l) (node l)) ↔
        ∀ g : Lift (X := X) scheme W,
          FineWitness (restrict (allHierarchy hom' normal' nonhard') selected) scheme lists g →
          SameParent (SafeParentChart.chart p.invariant) (g (pick j) (node j)) (g (pick l) (node l)) := by
  let : Finite (allHierarchy hom' normal' nonhard').RootType := all_root_finite hom' normal' nonhard'
  let : ∀ k, Finite ((allHierarchy hom' normal' nonhard').ProperType k) := all_proper_finite hom' normal' nonhard'
  exact least_partition (allHierarchy hom' normal' nonhard') selected scheme enum hcover lists p hk
    (all_coverage hom' normal' nonhard') pick node maps is hall base hb

include enum hcover in
/-- The actual hierarchy and the finite occurrence family suffice for all
    original common-parent tests at once. -/
theorem actual_least_all_occurring
    (hk : KeepsAncestors (allHierarchy hom' normal' nonhard') selected p)
    (base : Lift (X := X) scheme W)
    (hb : FineWitness (restrict (allHierarchy hom' normal' nonhard') selected) scheme lists base) :
    ∃ f : Lift (X := X) scheme W,
      FineWitness (restrict (allHierarchy hom' normal' nonhard') selected) scheme lists f ∧
      ∀ j l : Sigma W, SameParent (SafeParentChart.chart p.invariant) (f j.1 j.2) (f l.1 l.2) ↔
        ∀ g : Lift (X := X) scheme W,
          FineWitness (restrict (allHierarchy hom' normal' nonhard') selected) scheme lists g →
          SameParent (SafeParentChart.chart p.invariant) (g j.1 j.2) (g l.1 l.2) := by
  let : Finite (allHierarchy hom' normal' nonhard').RootType := all_root_finite hom' normal' nonhard'
  let : ∀ k, Finite ((allHierarchy hom' normal' nonhard').ProperType k) := all_proper_finite hom' normal' nonhard'
  exact least_all_occurring (allHierarchy hom' normal' nonhard') selected scheme enum hcover lists p hk
    (all_coverage hom' normal' nonhard') base hb

end Actual

end NspFormalization.PrefixVisibleLeast
