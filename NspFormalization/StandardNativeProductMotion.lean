import NspFormalization.StandardNativeProductProjection

namespace NspFormalization.StandardNativeProductMotion

open Cslib.Complexity BinaryExtraction AgeExtensionSchedule
open HierarchicalProjectionReadout SafeBandCorrespondence HierarchicalCopiedAge
open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowReadout StandardNativeRowSemantics StandardNativeRowFamily
open StandardNativeProductCorner StandardNativeProductProjection
open StandardNativeDisplayWindows
open StandardNativeRowSignWindow (displayLabel)
open StandardParentQueries (Values)
open StandardRowStateSize (ChildState)
open StandardProtectedLevelMotion (config)
open StandardWindowAudit (Protected ProtectedRel)
open SafeBandProjectedAge (Copy copyLabels Grouped Lift groupAssign copyLanguage)
open Cslib.Logic.PL (Constraint)
attribute [local instance] Atlas.order

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)
variable (hv : valid (n+2) (I.1 ++ I.2) = true)
local notation "R" => StandardPrefixCopyScheme.Selected H ls
local notation "Q" => Scheme H ls I
local notation "PV" => Var H ls I hv
local notation "B" => orderedAtlas H p
local notation "pull" => StandardOccurrenceLists.pull (Prod.fst I ++ Prod.snd I) (grouping H ls I hv)

/-- Put each copied occurrence in its original native display. -/
noncomputable def groupedLabel (x : Sigma (Grouped Q PV)) :=
  displayLabel I ⟨x.1,(grouping H ls I hv x.1).symm x.2⟩

/-- The native move keeps exactly the information kept by the move on the
    copied occurrence assignment. -/
theorem pull_move (w z : Assignment (Grouped Q PV) X)
    (hm : LevelMove B (groupedLabel H ls I hv) w z) :
    LevelMove B (displayLabel I) (pull w) (pull z) := by
  refine ⟨fun k q s i => hm.domain k q s (grouping H ls I hv s i),
    fun s i => hm.parent s (grouping H ls I hv s i),
    fun s i => hm.absent s (grouping H ls I hv s i),?_⟩
  intro i j h
  refine hm.colour ⟨i.1,grouping H ls I hv i.1 i.2⟩ ⟨j.1,grouping H ls I hv j.1 j.2⟩ (h.imp_left ?_)
  intro he
  cases i; cases j
  simpa only [groupedLabel,Equiv.symm_apply_apply] using he

variable (M : Model.{0,v,0} (copyLanguage (Scheme H ls I) A))
variable (F : List (BinaryConstraint A (RowVar I)))
local notation "N" => projectedNetwork H ls I hv F M
local notation "cs" => fineLists H ls I hv F

attribute [local irreducible] StandardPrefixCopyScheme.scheme PrefixProjectedAge.restrict

/-- An exact valid maximal lift of an actual projected solution satisfies
    every retained real list, including the processed visibility conditions. -/
theorem fine_of_solution (ha : ExactAge R Q M) (g : (N).Solution) (f : Lift (X := X) Q PV)
    (hf : Valid R Q f ∧ Maximal R Q f)
    (hmatch : ∀ c e x y, pairProject R (copyLabels Q c) (copyLabels Q e) (f c x) (f e y) =
      M.colour c e (g.val c x) (g.val e y)) : PrefixProjectedAge.FineWitness R Q cs f := by
  obtain ⟨w,hw,hcol⟩ := PrefixProjectedAge.lift_witness (A := A) (hom := hom) (normal := normal)
    (nonhard := nonhard) R (n := StandardPrefixCopyScheme.bands H ls (oldInput I)) Q M (V := PV)
    (Classical.choose (finite_vars H ls I hv)) (Classical.choose_spec (finite_vars H ls I hv)) cs ha g
  have read (c e : Copy Q) (x : PV c) (y : PV e) :=
    HierarchicalSelfRecurrence.visible_read R ((hmatch c e x y).trans (hcol c e x y))
  refine ⟨fun c e x y => ((good_iff R Q f).mp hf c e x y).1,fun c e x y => (read c e x y).1,?_⟩
  intro b hb
  have h := hw.2.2 b hb
  change b.allowed (A.colour b.s b.t (f ⟨b.s,b.left.1⟩ b.left.2) (f ⟨b.t,b.right.1⟩ b.right.2))
  rw [(read ⟨b.s,b.left.1⟩ ⟨b.t,b.right.1⟩ b.left.2 b.right.2).2]
  exact h

/-- Any given projected assignment with the exact edge labels of a fine
    witness solves the projected network. -/
theorem solution_of_fine (ha : ExactAge R Q M) (f : Lift (X := X) Q PV)
    (hf : PrefixProjectedAge.FineWitness R Q cs f) (g : Assignment PV M.Point)
    (hmatch : ∀ c e x y, M.colour c e (g c x) (g e y) =
      pairProject R (copyLabels Q c) (copyLabels Q e) (f c x) (f e y)) :
    ∀ b ∈ (N).constraints, b.Holds g := by
  obtain ⟨w,hw⟩ := PrefixProjectedAge.project_witness (A := A) (hom := hom) (normal := normal)
    (nonhard := nonhard) R (n := StandardPrefixCopyScheme.bands H ls (oldInput I)) Q M (V := PV)
    (Classical.choose (finite_vars H ls I hv)) (Classical.choose_spec (finite_vars H ls I hv)) cs ha f hf
  intro b hb
  have he := (hmatch b.s b.t b.left b.right).trans
    ((pairProject_visible R (hf.2.1 b.s b.t b.left b.right)).trans (hw b.s b.t b.left b.right).symm)
  exact (congrArg b.allowed he).mpr (w.property b hb)

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)] [∀ s, Nonempty (X s)]
variable (P : Packet A) (hp : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)

include hp hc he hs in
/-- The given reprojection of a guarded native window move still satisfies
    the same intermediate network and its retained comparison lists. -/
theorem keep_after_copied_move (hinj : Function.Injective ls) (ha : ExactAge R Q M)
    (o : Nat → List Nat) (ho : (assembly H p ls I).Valid o)
    (done : List (Level (A := A))) (hb : ∀ q ∈ done, Before q p) (hprefix : ∀ i, ls i ∈ done)
    (hP : Protected (done.map (config H)) P)
    (hE : ∀ b ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) b)
    (pre : List (Comparison I)) (hpre : pre ⊆ demands I o)
    (g : (projectedNetwork H ls I hv (StandardNativeAssemblyJ.constraints H p ls I o ++
        pre.map (comparisonList H p I)) M).Solution)
    (f : Lift (X := X) Q PV) (hf : Valid R Q f ∧ Maximal R Q f)
    (hmatch : ∀ c e x y, pairProject R (copyLabels Q c) (copyLabels Q e) (f c x) (f e y) =
      M.colour c e (g.val c x) (g.val e y))
    (z : Assignment (Grouped Q PV) X)
    (hm : LevelMove B (groupedLabel H ls I hv) (groupAssign Q f) z)
    (g' : Assignment PV M.Point)
    (hcol : ∀ c e x y, M.colour c e (g' c x) (g' e y) =
      pairProject R (copyLabels Q c) (copyLabels Q e) (z c.1 ⟨c.2,x⟩) (z e.1 ⟨e.2,y⟩)) :
    let F' := StandardNativeAssemblyJ.constraints H p ls I o ++ pre.map (comparisonList H p I)
    ∀ b ∈ (projectedNetwork H ls I hv F' M).constraints, b.Holds g' := by
  let F' := StandardNativeAssemblyJ.constraints H p ls I o ++ pre.map (comparisonList H p I)
  have hFine := fine_of_solution H ls I hv M F' ha g f hf hmatch
  let w := pull (groupAssign Q f)
  let base : Values X := fun s _ => Classical.choice (inferInstance : Nonempty (X s))
  let g0 := StandardNativeRowCompleteness.reassemble I base w
  have hg0 : values I g0 = w := StandardNativeRowOrderPlacement.reassemble_values I base w
  let eqv := augmented_network_exact H p ls I P hp extra hc he hs o ho hv pre hpre
  have h0 := (eqv g0).mp (fun b hb' => by rw [hg0]; exact ((lift_exact H ls I hv F' hinj f).mp hFine).2 b hb')
  let z0 := pull z
  have hmove : LevelMove B (displayLabel I) (values I g0) z0 := by
    rw [hg0]
    exact pull_move H p ls I hv (groupAssign Q f) z hm
  let g1 := StandardNativeRowCompleteness.reassemble I g0 z0
  have hg1 : values I g1 = z0 := StandardNativeRowOrderPlacement.reassemble_values I g0 z0
  obtain ⟨hJ,hstrict⟩ := StandardNativeAssemblyJ.kept_by_native_window_motion H p ls I P hp extra hc he hs
    o ho done hb hprefix hP hE g0 h0.1 z0 hmove
  have h1 := (eqv g1).mpr ⟨hJ,fun c hcm => by
    obtain ⟨hd,_,hbefore⟩ := (mem_demands c).mp (hpre hcm)
    exact (hstrict (factor c) _ (((ho _ hd).2 _).mp hbefore.members.1)
      _ (((ho _ hd).2 _).mp hbefore.members.2)).mpr (h0.2 c hcm)⟩
  let f' : Lift (X := X) Q PV := fun c i => z c.1 ⟨c.2,i⟩
  have pull_eq : pull (groupAssign Q f') = values I g1 := by
    rw [hg1]
    funext s i
    let j := grouping H ls I hv s i
    change z s ⟨j.1,j.2⟩ = z s j
    cases j
    rfl
  have hf' : PrefixProjectedAge.FineWitness R Q (fineLists H ls I hv F') f' := by
    apply (lift_exact H ls I hv F' hinj f').mpr
    dsimp only
    rw [pull_eq]
    exact ⟨fun i j => hJ.1.2.1 (tag I i) (tag_mem I i) (tag I j) (tag_mem I j),h1⟩
  exact solution_of_fine H ls I hv M F' ha f' hf' g' hcol

end NspFormalization.StandardNativeProductMotion
