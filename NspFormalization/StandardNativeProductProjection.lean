import NspFormalization.StandardNativeProductCorner
import NspFormalization.StandardOccurrenceLists

namespace NspFormalization.StandardNativeProductProjection

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowSemantics StandardNativeRowFamily
open StandardNativeProductCorner
open StandardParentQueries (Values)
open StandardIndexedCertificate (var_finite varOf)
open StandardRowStateSize (ChildState)
open HierarchicalProjectionReadout BinaryExtraction Cslib.Complexity AgeExtensionSchedule
open HierarchicalCopiedAge
open SafeBandProjectedAge (Copy copyLabels Grouped Lift groupAssign copyLanguage copy_finite projected_finite)
open Cslib.Logic.PL (Constraint)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)
variable (hv : valid (n+2) (I.1 ++ I.2) = true)

def oldInput : Input A := (I.1 ++ I.2).map (Constraint.relabel fun a => (a.1,old a))

noncomputable abbrev Scheme := StandardPrefixCopyScheme.scheme H ls (oldInput I)

omit [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
include hv in
theorem old_mem (i : Sigma (RowVar I)) :
    (i.1,((tag I i).2.1,old (tag I i).2)) ∈ tags (oldInput I) := by
  rw [oldInput,StandardParentPartitionState.tags_relabel _ _ ((valid_iff _ _).mp hv).1]
  exact List.mem_map.mpr ⟨tag I i,tag_mem I i,rfl⟩

noncomputable def copyOf (i : Sigma (RowVar I)) : Copy (Scheme H ls I) :=
  StandardPrefixCopyScheme.copied H ls _ _ _ (old_mem I hv i)

@[simp] theorem copyOf_label (i : Sigma (RowVar I)) (k : (StandardPrefixCopyScheme.Selected H ls).Rank) :
    copyLabels (Scheme H ls I) (copyOf H ls I hv i) k =
      (old (tag I i).2).getD (StandardPrefixCopyScheme.slot H ls k).val 0 := by
  exact StandardPrefixCopyScheme.copied_label H ls _ _ _ _ k

/-- Child names are retained as variables. Only their old coordinates
    determine the copied sort. -/
abbrev Var (c : Copy (Scheme H ls I)) :=
  {i : RowVar I c.1 // (copyOf H ls I hv ⟨c.1,i⟩).2 = c.2}

noncomputable def grouping (s : S) : RowVar I s ≃ Grouped (Scheme H ls I) (Var H ls I hv) s := by
  change RowVar I s ≃ (b : Fin ((Scheme H ls I).count s)) × {i : RowVar I s // (copyOf H ls I hv ⟨s,i⟩).2 = b}
  exact (Equiv.sigmaFiberEquiv (β := Fin ((Scheme H ls I).count s)) (fun i : RowVar I s => (copyOf H ls I hv ⟨s,i⟩).2)).symm

theorem finite_vars : FiniteFamily (Var H ls I hv) := by
  obtain ⟨E,hE⟩ := var_finite (I.1 ++ I.2)
  let f (i : Sigma (RowVar I)) : Sigma (Var H ls I hv) :=
    let j := grouping H ls I hv i.1 i.2
    ⟨⟨i.1,j.1⟩,j.2⟩
  refine ⟨E.map f,?_⟩
  rintro ⟨c,i⟩
  let y : Grouped (Scheme H ls I) (Var H ls I hv) c.1 := ⟨c.2,i⟩
  refine List.mem_map.mpr ⟨⟨c.1,(grouping H ls I hv c.1).symm y⟩,hE _,?_⟩
  exact congrArg (fun j : Grouped (Scheme H ls I) (Var H ls I hv) c.1 =>
    (⟨⟨c.1,j.1⟩,j.2⟩ : Sigma (Var H ls I hv))) ((grouping H ls I hv c.1).apply_symm_apply y)

noncomputable def fineLists (F : List (BinaryConstraint A (RowVar I))) :
    List (BinaryConstraint A (Grouped (Scheme H ls I) (Var H ls I hv))) :=
  F.map (StandardOccurrenceLists.reindex (I.1 ++ I.2) (grouping H ls I hv))

variable (F : List (BinaryConstraint A (RowVar I)))
local notation "R" => StandardPrefixCopyScheme.Selected H ls
local notation "Q" => Scheme H ls I
local notation "Wcopy" => Var H ls I hv
local notation "cs" => fineLists H ls I hv F

theorem lift_exact (hinj : Function.Injective ls) (f : Lift (X := X) Q Wcopy) :
    PrefixProjectedAge.FineWitness R Q cs f ↔
      let g := StandardOccurrenceLists.pull (I.1 ++ I.2) (grouping H ls I hv) (groupAssign Q f)
      (∀ i j : Sigma (RowVar I), mask H ls i.1 j.1
        (compareIndices n (old (tag I i).2) (old (tag I j).2))
        (A.colour i.1 j.1 (g i.1 i.2) (g j.1 j.2))) ∧ (∀ b ∈ F, b.Holds g) := by
  dsimp only
  have pair (c e : Copy Q) (i : Wcopy c) (j : Wcopy e) :
      mask H ls c.1 e.1 (compareIndices n (old (tag I ⟨c.1,i.val⟩).2) (old (tag I ⟨e.1,j.val⟩).2))
        (A.colour c.1 e.1 (f c i) (f e j)) ↔
      (R).EligiblePair (copyLabels Q c) (copyLabels Q e) (f c i) (f e j) ∧
        (R).EligiblePair (copyLabels Q e) (copyLabels Q c) (f e j) (f c i) ∧
        ¬ ∃ k, (R).Hidden k (copyLabels Q c) (copyLabels Q e) (f c i) (f e j) := by
    have hc : copyOf H ls I hv ⟨c.1,i.val⟩ = c := Sigma.ext rfl (heq_of_eq i.property)
    have he : copyOf H ls I hv ⟨e.1,j.val⟩ = e := Sigma.ext rfl (heq_of_eq j.property)
    have lc : copyLabels Q c = fun k => (old (tag I ⟨c.1,i.val⟩).2).getD
        (StandardPrefixCopyScheme.slot H ls k).val 0 := by
      funext k
      exact (congrArg (fun x => copyLabels Q x k) hc.symm).trans (copyOf_label H ls I hv _ k)
    have le : copyLabels Q e = fun k => (old (tag I ⟨e.1,j.val⟩).2).getD
        (StandardPrefixCopyScheme.slot H ls k).val 0 := by
      funext k
      exact (congrArg (fun x => copyLabels Q x k) he.symm).trans (copyOf_label H ls I hv _ k)
    rw [mask_iff,lc,le]
    exact StandardPrefixCopyScheme.fits_iff H ls hinj _ _ _ _
  constructor
  · rintro ⟨hel,hvis,hlist⟩
    refine ⟨?_,fun b hb => hlist _ (List.mem_map_of_mem hb)⟩
    rintro ⟨s,i⟩ ⟨t,j⟩
    exact (pair (copyOf H ls I hv ⟨s,i⟩) (copyOf H ls I hv ⟨t,j⟩) ⟨i,rfl⟩ ⟨j,rfl⟩).mpr
      ⟨hel _ _ _ _,hel _ _ _ _,hvis _ _ _ _⟩
  · rintro ⟨hm,hlist⟩
    have hp (c e : Copy Q) (i : Wcopy c) (j : Wcopy e) :
        (R).EligiblePair (copyLabels Q c) (copyLabels Q e) (f c i) (f e j) ∧
        (R).EligiblePair (copyLabels Q e) (copyLabels Q c) (f e j) (f c i) ∧
        ¬ ∃ k, (R).Hidden k (copyLabels Q c) (copyLabels Q e) (f c i) (f e j) := by
      apply (pair c e i j).mp
      have hh := hm ⟨c.1,i.val⟩ ⟨e.1,j.val⟩
      have hc : grouping H ls I hv c.1 i.val = ⟨c.2,i⟩ := (grouping H ls I hv c.1).apply_symm_apply ⟨c.2,i⟩
      have he : grouping H ls I hv e.1 j.val = ⟨e.2,j⟩ := (grouping H ls I hv e.1).apply_symm_apply ⟨e.2,j⟩
      simp only [StandardOccurrenceLists.pull,hc,he] at hh
      exact hh
    refine ⟨fun c e i j => (hp c e i j).1,fun c e i j => (hp c e i j).2.2,?_⟩
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact hlist a ha

attribute [local irreducible] StandardPrefixCopyScheme.scheme PrefixProjectedAge.restrict

variable (M : Model.{0,v,0} (copyLanguage (Scheme H ls I) A))
variable (p : Level (A := A))

noncomputable def projectedNetwork : FiniteListNetwork.{0,v,0} M.palette :=
  PrefixProjectedAge.visibleNetwork (A := A) (hom := hom) (normal := normal) (nonhard := nonhard)
    R (n := StandardPrefixCopyScheme.bands H ls (oldInput I)) Q M (V := Wcopy)
    (Classical.choose (finite_vars H ls I hv)) (Classical.choose_spec (finite_vars H ls I hv)) cs

noncomputable def projectedComparison (c : Comparison I) : BinaryConstraint M.palette Wcopy :=
  PrefixProjectedAge.projectedConstraint (A := A) (hom := hom) (normal := normal) (nonhard := nonhard)
    R (n := StandardPrefixCopyScheme.bands H ls (oldInput I)) Q M (V := Wcopy)
    (StandardOccurrenceLists.reindex (I.1 ++ I.2) (grouping H ls I hv) (comparisonList H p I c))

variable [∀ s, Nonempty (X s)]

/-- The selected prefix model solves exactly the original list network with
    its processed comparisons, with all child variables kept distinct. -/
theorem sat_exact (hinj : Function.Injective ls) (ha : ExactAge R Q M) :
    (projectedNetwork H ls I hv F M).Sat ↔
      ∃ g : Values X, OldMask I (mask H ls) g ∧ ∀ b ∈ F, b.Holds (values I g) := by
  classical
  refine (PrefixProjectedAge.visible_sat_iff (A := A) (hom := hom) (normal := normal)
    (nonhard := nonhard) R (n := StandardPrefixCopyScheme.bands H ls (oldInput I)) Q M
    (V := Wcopy) (Classical.choose (finite_vars H ls I hv))
    (Classical.choose_spec (finite_vars H ls I hv)) cs ha).trans ?_
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨hm,hlist⟩ := (lift_exact H ls I hv F hinj f).mp hf
    let a := StandardOccurrenceLists.pull (I.1 ++ I.2) (grouping H ls I hv) (groupAssign Q f)
    let w : Values X := fun s _ => Classical.choice (inferInstance : Nonempty (X s))
    let g := StandardNativeRowCompleteness.reassemble I w a
    have hg : values I g = a := StandardNativeRowOrderPlacement.reassemble_values I w a
    refine ⟨g,?_,by rw [hg]; exact hlist⟩
    intro x hx y hy
    let i := varOf (I.1 ++ I.2) x.1 x.2 hx
    let j := varOf (I.1 ++ I.2) y.1 y.2 hy
    change mask H ls x.1 y.1 _ (A.colour x.1 y.1 (values I g x.1 i) (values I g y.1 j))
    rw [hg]
    exact hm ⟨x.1,i⟩ ⟨y.1,j⟩
  · rintro ⟨g,hm,hl⟩
    let f : Lift (X := X) Q Wcopy := fun c i => values I g c.1 i.val
    refine ⟨f,(lift_exact H ls I hv F hinj f).mpr ?_⟩
    change (∀ i j : Sigma (RowVar I), mask H ls i.1 j.1
      (compareIndices n (old (tag I i).2) (old (tag I j).2))
      (A.colour i.1 j.1 (values I g i.1 i.2) (values I g j.1 j.2))) ∧ _
    exact ⟨fun i j => hm (tag I i) (tag_mem I i) (tag I j) (tag_mem I j),hl⟩

omit [∀ s, Nonempty (X s)] in
/-- Adding native comparisons changes only the corresponding lists on the
    projected child variables. The visibility lists and all copy sorts agree. -/
theorem sat_extend (ds : List (Comparison I)) :
    (projectedNetwork H ls I hv (F ++ ds.map (comparisonList H p I)) M).Sat ↔
      ∃ g : (projectedNetwork H ls I hv F M).Solution,
        ∀ d ∈ ds, (projectedComparison H ls I hv M p d).Holds g.val := by
  let E := Classical.choose (finite_vars H ls I hv)
  let project : BinaryConstraint A (RowVar I) → BinaryConstraint M.palette Wcopy :=
    fun c => PrefixProjectedAge.projectedConstraint (A := A) (hom := hom) (normal := normal)
      (nonhard := nonhard) R (n := StandardPrefixCopyScheme.bands H ls (oldInput I)) Q M
      (V := Wcopy) (StandardOccurrenceLists.reindex (I.1 ++ I.2) (grouping H ls I hv) c)
  let visibility := E.flatMap (fun i => E.map (PrefixProjectedAge.visibleConstraint (A := A)
    (hom := hom) (normal := normal) (nonhard := nonhard) R
    (n := StandardPrefixCopyScheme.bands H ls (oldInput I)) Q M (V := Wcopy) i))
  have constraints (G : List (BinaryConstraint A (RowVar I))) :
      (projectedNetwork H ls I hv G M).constraints = G.map project ++ visibility := by
    change (G.map _).map _ ++ _ = _
    rw [List.map_map]
    rfl
  constructor
  · rintro ⟨g,hg⟩
    rw [constraints,List.map_append,List.map_map] at hg
    refine ⟨⟨g,?_⟩,?_⟩
    · intro b hb
      rw [constraints] at hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hg b (List.mem_append_left _ (List.mem_append_left _ hb))
      · exact hg b (List.mem_append_right _ hb)
    · intro d hd
      exact hg _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hd)))
  · rintro ⟨g,hg⟩
    refine ⟨g.val,?_⟩
    intro b hb
    rw [constraints,List.map_append,List.map_map] at hb
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · exact g.property b (by rw [constraints]; exact List.mem_append_left _ hb)
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
        exact hg d hd
    · exact g.property b (by rw [constraints]; exact List.mem_append_right _ hb)

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (P : Packet A) (hp : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)

include hp hc he hs in
/-- A failed native product in the actual prefix model gives two separately
    satisfiable comparison lists in distinct displays, with no joint solution
    of the same projected network. -/
theorem failure_projected (hinj : Function.Injective ls) (ha : ExactAge R Q M)
    (o : Nat → List Nat) (ho : (assembly H p ls I).Valid o)
    (hbase : ∃ g, (assembly H p ls I).base g) (hbad : ¬ (assembly H p ls I).ProductRule o) :
    ∃ pre : List (Comparison I), ∃ c ∈ demands I o, ∃ d ∈ demands I o,
      pre ⊆ demands I o ∧ factor c ≠ factor d ∧
      let G := StandardNativeAssemblyJ.constraints H p ls I o ++ pre.map (comparisonList H p I)
      let N := projectedNetwork H ls I hv G M
      (∃ g : N.Solution, (projectedComparison H ls I hv M p c).Holds g.val) ∧
      (∃ g : N.Solution, (projectedComparison H ls I hv M p d).Holds g.val) ∧
      ¬ ∃ g : N.Solution, (projectedComparison H ls I hv M p c).Holds g.val ∧
        (projectedComparison H ls I hv M p d).Holds g.val := by
  obtain ⟨pre,c,hcm,d,hdm,hpre,hne,hleft,hright,hno⟩ :=
    failure H p ls I P hp extra hc he hs o ho hv hbase hbad
  let G := StandardNativeAssemblyJ.constraints H p ls I o ++ pre.map (comparisonList H p I)
  let N := projectedNetwork H ls I hv G M
  have base (g : Values X) (hg : ∀ b ∈ G, b.Holds (values I g)) : Base H p ls I g :=
    ((augmented_network_exact H p ls I P hp extra hc he hs o ho hv pre hpre g).mp hg).1.1
  have exact_add (ds : List (Comparison I)) (hds : ds ⊆ demands I o) :
      (∃ g : N.Solution, ∀ e ∈ ds, (projectedComparison H ls I hv M p e).Holds g.val) ↔
      ∃ g : Values X, (∀ b ∈ G, b.Holds (values I g)) ∧ ∀ e ∈ ds, holds H p I g e := by
    refine (sat_extend H ls I hv G M p ds).symm.trans
      ((sat_exact H ls I hv (G ++ ds.map (comparisonList H p I)) M hinj ha).trans ?_)
    constructor
    · rintro ⟨g,_,hg⟩
      have hG : ∀ b ∈ G, b.Holds (values I g) := fun b hb => hg b (List.mem_append_left _ hb)
      refine ⟨g,hG,fun e he' => ?_⟩
      exact (comparisonList_exact H p ls I P hp extra hc he hs o ho g (base g hG) e (hds he')).mp
        (hg _ (List.mem_append_right _ (List.mem_map_of_mem he')))
    · rintro ⟨g,hG,hd⟩
      have hb := base g hG
      refine ⟨g,hb.2.1,fun b hb' => ?_⟩
      rcases List.mem_append.mp hb' with hb' | hb'
      · exact hG b hb'
      · obtain ⟨e,he',rfl⟩ := List.mem_map.mp hb'
        exact (comparisonList_exact H p ls I P hp extra hc he hs o ho g hb e (hds he')).mpr (hd e he')
  refine ⟨pre,c,hcm,d,hdm,hpre,hne,?_,?_,?_⟩
  · have hs' : [c] ⊆ demands I o := by simpa using hcm
    obtain ⟨z,hG,hz⟩ := hleft
    obtain ⟨g,hg⟩ := (exact_add [c] hs').mpr ⟨z,hG,fun e he' => by
      rw [List.mem_singleton.mp he']
      exact hz⟩
    exact ⟨g,hg c (by simp)⟩
  · have hs' : [d] ⊆ demands I o := by simpa using hdm
    obtain ⟨z,hG,hz⟩ := hright
    obtain ⟨g,hg⟩ := (exact_add [d] hs').mpr ⟨z,hG,fun e he' => by
      rw [List.mem_singleton.mp he']
      exact hz⟩
    exact ⟨g,hg d (by simp)⟩
  · rintro ⟨g,hg,hd⟩
    have hs' : [c,d] ⊆ demands I o := by simpa using And.intro hcm hdm
    obtain ⟨z,hG,hz⟩ := (exact_add [c,d] hs').mp ⟨g,by simp [hg,hd]⟩
    exact hno ⟨z,hG,hz c (by simp),hz d (by simp)⟩

end NspFormalization.StandardNativeProductProjection
