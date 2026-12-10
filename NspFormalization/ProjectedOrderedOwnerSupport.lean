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


section ReadOperations
variable (f : Operation M.Point 2)
variable {d e : CutIndex A}

/-- Cross-copy equality of actual owner values is preserved by the same
    ambient list polymorphism. -/
theorem copyOwner_preserved (hf : ListPreserving M.palette f)
    (d : CutIndex A) (c e : Copy P)
    (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1))
    (he : Nonempty (SafeParentChart.ParentMap d.invariant e.1))
    (x y : M.Point c) (u v : M.Point e)
    (h0 : copyOwner H P M ha d c hc x = copyOwner H P M ha d e he u)
    (h1 : copyOwner H P M ha d c hc y = copyOwner H P M ha d e he v) :
    copyOwner H P M ha d c hc (f c (two x y)) = copyOwner H P M ha d e he (f e (two u v)) := by
  apply (owner_eq H P M ha d _ _).mpr
  have h0' := (owner_eq H P M ha d (⟨⟨c,x⟩,hc⟩ : Part H P M d) ⟨⟨e,u⟩,he⟩).mp h0
  have h1' := (owner_eq H P M ha d (⟨⟨c,y⟩,hc⟩ : Part H P M d) ⟨⟨e,v⟩,he⟩).mp h1
  obtain ⟨i,hi⟩ := hf (⟨c,two x y⟩,⟨e,two u v⟩)
  change M.colour c e (f c (two x y)) (f e (two u v)) = M.colour c e (two x y i) (two u v i) at hi
  unfold ProjectedOwnerReadout.Read at *
  rw [hi]
  rcases fin2_cases i with rfl | rfl
  · simpa using h0'
  · simpa using h1'

/-- The descended binary operation is partial only in its domain: its two
    arguments must admit representatives in a common copied sort. -/
def Combines (d : CutIndex A) (a b z : Owner H P M ha d) : Prop :=
  ∃ (c : Copy P) (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1))
    (x y : M.Point c),
    copyOwner H P M ha d c hc x = a ∧
    copyOwner H P M ha d c hc y = b ∧
    copyOwner H P M ha d c hc (f c (two x y)) = z

theorem combines_unique (hf : ListPreserving M.palette f)
    {a b z w : Owner H P M ha d}
    (h : Combines H P M ha f d a b z) (h' : Combines H P M ha f d a b w) : z = w := by
  obtain ⟨c,hc,x,y,hx,hy,hz⟩ := h
  obtain ⟨e,he,u,v,hu,hv,hw⟩ := h'
  exact hz.symm.trans ((copyOwner_preserved H P M ha f hf d c e hc he x y u v
    (hx.trans hu.symm) (hy.trans hv.symm)).trans hw)

include homM in
theorem combines_cancel (hf : ListPreserving M.palette f) (hi : OwnerInjective H P M ha f)
    {a b a' b' z : Owner H P M ha d}
    (h : Combines H P M ha f d a b z) (h' : Combines H P M ha f d a' b' z) :
    a = a' ∧ b = b' := by
  obtain ⟨c,hc,x,y,hx,hy,hz⟩ := h
  obtain ⟨e,he,u,v,hu,hv,hw⟩ := h'
  have hr := copy_images H P M ha d c e hc he homM _ _ (hz.trans hw.symm)
  obtain ⟨u',hu'⟩ : copyOwner H P M ha d e he u ∈ Set.range (copyOwner H P M ha d c hc) := by
    rw [hr]; exact ⟨u,rfl⟩
  obtain ⟨v',hv'⟩ : copyOwner H P M ha d e he v ∈ Set.range (copyOwner H P M ha d c hc) := by
    rw [hr]; exact ⟨v,rfl⟩
  have hout := copyOwner_preserved H P M ha f hf d c e hc he u' v' u v hu' hv'
  have heq := hi d c hc x y u' v' (hz.trans (hw.symm.trans hout.symm))
  exact ⟨hx.symm.trans (heq.1.trans (hu'.trans hu)),hy.symm.trans (heq.2.trans (hv'.trans hv))⟩

/-- Descending to an ancestor and performing the operation commute on
    every genuinely represented pair. -/
theorem combines_ancestor (k : CutIndex.Map d e) {a b z : Owner H P M ha d}
    (h : Combines H P M ha f d a b z) :
    Combines H P M ha f e (ownerAncestor H P M ha k a)
      (ownerAncestor H P M ha k b) (ownerAncestor H P M ha k z) := by
  obtain ⟨c,hc,x,y,rfl,rfl,rfl⟩ := h
  let he : Nonempty (SafeParentChart.ParentMap e.invariant c.1) := ⟨k.comp hc.some⟩
  exact ⟨c,he,x,y,rfl,rfl,rfl⟩

include homM in
/-- Matching mutually determining outputs matches the inputs up to the
    same actual ancestor maps. -/
theorem combines_determines (hf : ListPreserving M.palette f) (hi : OwnerInjective H P M ha f)
    {a b z : Owner H P M ha d} {a' b' z' : Owner H P M ha e}
    (h : Combines H P M ha f d a b z) (h' : Combines H P M ha f e a' b' z')
    (hd : Determines H P M ha (.inr ⟨d,z⟩) (.inr ⟨e,z'⟩)) :
    Determines H P M ha (.inr ⟨d,a⟩) (.inr ⟨e,a'⟩) ∧
    Determines H P M ha (.inr ⟨d,b⟩) (.inr ⟨e,b'⟩) := by
  obtain ⟨k,hk⟩ := determines_ancestor H P M ha homM hd
  have hh := combines_ancestor H P M ha f k h
  rw [hk] at hh
  have he := combines_cancel H P M ha homM f hf hi hh h'
  exact ⟨he.1 ▸ ancestor_determines H P M ha k a,he.2 ▸ ancestor_determines H P M ha k b⟩

end ReadOperations

end NspFormalization.ProjectedOrderedOwnerSupport
