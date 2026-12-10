import NspFormalization.ProjectedOwnerOnlySupport
import NspFormalization.ProjectedParentInjection

set_option maxHeartbeats 1500000

namespace NspFormalization.ProjectedOrderedOwnerSupport

open ActualCutForest CoordinateForest OrbitAvoidance BinaryExtraction CutGeometry
open AgeExtensionSchedule HierarchicalProjectionReadout HierarchicalCopiedAge
open ProjectedOwnerReadout ProjectedMixedAlgebraicity ProjectedSupportDescent
open ProjectedSupportOwnerAncestry ProjectedCanonicalSupport ProjectedOwnerOnlySupport
open ProjectedProductFixer ProjectedSupportProduct ProjectedPacketRefinement
open SiteCyclicDiagram DirectedWalks TransversalRecurrence Cslib.Complexity
open SafeBandProjectedAge (Scheme Copy copyLanguage copy_finite projected_finite)
open CoordinateCharts

universe v z
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)

/-- A single actual coordinate family across all original cut indices and
    participating copied sorts. -/
abbrev AllCoordinates := Sigma fun d : CutIndex A => ProjectedParentInjection.Participating H P M d

variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)
variable (hroot : Finite H.RootType) (hproper : ∀ p, Finite (H.ProperType p))

noncomputable def allFamily : CoordinateCharts.Family M.palette (AllCoordinates H P M) where
  sort j := (ProjectedParentInjection.family H P M ha j.1 homM hroot hproper).sort j.2
  carrier j := (ProjectedParentInjection.family H P M ha j.1 homM hroot hproper).carrier j.2
  palette j := (ProjectedParentInjection.family H P M ha j.1 homM hroot hproper).palette j.2
  coord j := (ProjectedParentInjection.family H P M ha j.1 homM hroot hproper).coord j.2

section Injection
open CanonicalCutOperations
local instance copiedSortFinite : Finite (Copy P) := copy_finite P
local instance copiedColourFinite (c e : Copy P) : Finite (M.palette.Colour c e) :=
  projected_finite c.1 e.1

variable [∀ e, Countable (M.Point e)]
variable (hnoM : ¬ NPHard (StandardNetwork.encoding M.palette) (StandardNetwork.problem M.palette))

include hnoM in
/-- The operation is shared across different original owner indices, not
    merely across copies of one fixed index. -/
theorem all_common_injection
    (hret : ∀ c (p : M.palette.Colour c c), (∃ x y : M.Point c, M.colour c c x y = p) →
      Returns (fun x y : M.Point c => M.colour c c x y = p)) :
    ∃ f : Operation M.Point 2, ListPreserving M.palette f ∧ Canonical M.palette f ∧
      ∀ j : AllCoordinates H P M, Function.Injective (((allFamily H P M ha homM hroot hproper).coord j).induced f ()) := by
  classical
  let ht := full_edge_transitive homM
  let F := allFamily H P M ha homM hroot hproper
  let : Finite (CutIndex A) := CutIndex.finite
  let : ∀ d : CutIndex A, Finite (ProjectedParentInjection.Participating H P M d) :=
    fun _ => Finite.of_injective Subtype.val Subtype.val_injective
  let : Finite (AllCoordinates H P M) := inferInstance
  let : Fintype (AllCoordinates H P M) := Fintype.ofFinite _
  let : ∀ j, Finite ((F.palette j).Colour () ()) := fun j =>
    finite_colours (ProjectedParentInjection.cut H P M ha j.1 j.2 homM hroot hproper) ht
  have hn (j : AllCoordinates H P M) : ∃ a b : F.carrier j, a ≠ b := by
    obtain ⟨a,b,hab⟩ := (ProjectedParentInjection.cut H P M ha j.1 j.2 homM hroot hproper).proper
    exact ⟨Quotient.mk _ a,Quotient.mk _ b,fun h => hab (Quotient.exact h)⟩
  let hfree := StandardNonhard.obstructionFree hnoM homM
  have hs (j : AllCoordinates H P M) : Coordinate.NoFiniteSections (F.palette j) :=
    noFiniteSections (ProjectedParentInjection.cut H P M ha j.1 j.2 homM hroot hproper) ht hfree
      (BinarySections.pointAlign_of_homogeneous homM j.2.val)
  rcases F.recurrent_common_or_obstruction homM (Finset.univ.toList)
      (fun j _ => hn j) (fun j _ => hs j)
      (fun j _ => ProjectedParentInjection.recurrent H P M ha j.1 j.2 homM hroot hproper
        (fun a b _ => hret _ _ ⟨a,b,rfl⟩)) with h | h
  · obtain ⟨f,hf,hcan,hi⟩ := h
    exact ⟨f,hf,hcan,fun j => hi j (by simp)⟩
  · exact (hfree.noNAE h).elim

end Injection

/-- Injection read on the actual owner images of each copied sort. -/
def OwnerInjective (f : Operation M.Point 2) : Prop :=
  ∀ (d : CutIndex A) (c : Copy P) (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1))
    (x y u v : M.Point c),
    copyOwner H P M ha d c hc (f c (two x y)) = copyOwner H P M ha d c hc (f c (two u v)) →
    copyOwner H P M ha d c hc x = copyOwner H P M ha d c hc u ∧
    copyOwner H P M ha d c hc y = copyOwner H P M ha d c hc v

theorem ownerInjective_of_all {f : Operation M.Point 2} (hf : ListPreserving M.palette f)
    (hi : ∀ j : AllCoordinates H P M, Function.Injective (((allFamily H P M ha homM hroot hproper).coord j).induced f ())) :
    OwnerInjective H P M ha f := by
  intro d c hc x y u v he
  let j : AllCoordinates H P M := ⟨d,⟨c,hc,⟨x⟩⟩⟩
  let Q := (allFamily H P M ha homM hroot hproper).coord j
  let E := ProjectedParentInjection.embed H P M ha d j.2 homM hroot hproper
  have hE (a : M.Point c) : E (Q.value a) = copyOwner H P M ha d c hc a := rfl
  have hinj := ProjectedParentInjection.embed_injective H P M ha d j.2 homM hroot hproper
  have he' : Q.value (f c (two x y)) = Q.value (f c (two u v)) :=
    hinj ((hE _).trans (he.trans (hE _).symm))
  have hq : Q.induced f () (two (Q.value x) (Q.value y)) = Q.induced f () (two (Q.value u) (Q.value v)) :=
    (Q.induced_two hf x y).trans (he'.trans (Q.induced_two hf u v).symm)
  have h := hi j hq
  have h0 : Q.value x = Q.value u := by simpa using congrFun h 0
  have h1 : Q.value y = Q.value v := by simpa using congrFun h 1
  exact ⟨(hE x).symm.trans ((congrArg E h0).trans (hE u)),
    (hE y).symm.trans ((congrArg E h1).trans (hE v))⟩


end NspFormalization.ProjectedOrderedOwnerSupport
