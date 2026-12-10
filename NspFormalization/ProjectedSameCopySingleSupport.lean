import NspFormalization.ProjectedBottomSites
import NspFormalization.ProjectedFinitePartitions

set_option maxHeartbeats 1500000

namespace NspFormalization.ProjectedSameCopySingleSupport
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge ProjectedOwnerReadout ProjectedMixedAlgebraicity
open ProjectedSupportComparisonWitness ProjectedSupportDescent ProjectedSupportProduct
open ProjectedSupportOwnerAncestry ProjectedSupportEffectiveOwners ProjectedSupportClosure
open ProjectedSupportCutRepresentatives ProjectedSupportFreshParent ProjectedCanonicalSupport
open ProjectedProductFixer ProjectedPacketRefinement
open ProjectedSelfCutExhaustion ProjectedOwnerOnlySupport ProjectedOrderedOwnerSupport ProjectedBottomSites

open SafeBandCorrespondence SiteCyclicDiagram NativeSiteRecurrence
open CutGeometry TopCuts CoordinateForest OrbitAvoidance OrbitalRecurrenceTransfer
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels)

universe v z
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J}
variable {normal : ∀ J : S → Type v, TriangleNormal A J}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)

section Unary
variable (d : Copy P)

/-- Every invariant unary cut of the actual projected sort is literally
    equality of one read, without any auxiliary comparison model. -/
theorem unary_slot (E : Setoid (M.Point d)) (hE : ColourInvariant (M.colour d d) E) :
    ∃ r : Slot H P d, ∀ x y, E.r x y ↔ agrees H P M ha r x y := by
  classical
  let D : Cut (A := A) d.1 := ⟨ProjectedSelfCutExhaustion.pullSetoid H P M d ha E hE,
    ProjectedSelfCutExhaustion.pull_invariant H P M d ha E hE⟩
  have cut_read {a b : X d.1} {x y : M.Point d}
      (he : pairProject H (copyLabels P d) (copyLabels P d) a b = M.colour d d x y) :
      E.r x y ↔ D.val.r a b :=
    (ProjectedSelfCutExhaustion.pull_read H P M d ha E hE x y).symm.trans
      (HierarchicalSelfCuts.read_iff H P M d (M.colour d d) D.property he)
  by_cases heq : ∀ x y, D.val.r x y ↔ x = y
  · refine ⟨.real,fun x y => ?_⟩
    obtain ⟨a,b,_,_,he⟩ := ProjectedComparisonMasks.actual_pair H P M ha x y
    exact (cut_read he).trans ((heq a b).trans (slotCut_ambient H P M ha .real he).symm)
  by_cases hp : Proper D.val
  · have hn : ∃ x y, D.val.r x y ∧ x ≠ y := by
      by_contra hn
      apply heq
      intro x y
      exact ⟨fun h => by by_contra hne; exact hn ⟨x,y,h,hne⟩,fun h => h ▸ D.val.refl x⟩
    have hf : AboveFloor A d.1 D.val := fun F hF hm =>
      CutChain.matching_least (StandardNonhard.obstructionFree nonhard hom) F D.val hF D.property
        (BinarySections.pointAlign_of_homogeneous hom d.1) hm hn
    let k := selfIndex H P d D hf hp
    let hi := self_participates H P d D hf hp
    refine ⟨.owner k hi,fun x y => ?_⟩
    obtain ⟨a,b,_,_,he⟩ := ProjectedComparisonMasks.actual_pair H P M ha x y
    apply (cut_read he).trans
    symm
    change copyOwner H P M ha k d hi x = copyOwner H P M ha k d hi y ↔ _
    exact (owner_eq H P M ha k ⟨⟨d,x⟩,hi⟩ ⟨⟨d,y⟩,hi⟩).trans
      ((ProjectedOwnerReadout.read_iff H P M k (p := ⟨d,x⟩) (q := ⟨d,y⟩) he).trans
        (self_parent_iff H P d D hf a b))
  · have hall (x y : X d.1) : D.val.r x y := by
      by_contra h; exact hp ⟨x,y,h⟩
    refine ⟨.omitted,fun x y => ?_⟩
    obtain ⟨a,b,_,_,he⟩ := ProjectedComparisonMasks.actual_pair H P M ha x y
    exact ⟨fun _ => trivial,fun _ => (cut_read he).mpr (hall a b)⟩

variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)

include homM in
/-- Ambient automorphism invariance is exactly colour invariance for the
    purposes of the unary cut exhaustion theorem. -/
theorem unary_colour_invariant (E : Setoid (M.Point d))
    (hE : ∀ g : Relabelling M.palette, ∀ x y, E.r x y → E.r (g.forward d x) (g.forward d y)) :
    ColourInvariant (M.colour d d) E := by
  have transfer (x y a b : M.Point d) (he : M.colour d d x y = M.colour d d a b) : E.r x y → E.r a b := by
    obtain ⟨g,_,hg⟩ := full_edge_transitive homM d d (x,y) (a,b) he
    have hx : g.forward d x = a := congrArg Prod.fst hg
    have hy : g.forward d y = b := congrArg Prod.snd hg
    intro h
    simpa only [hx,hy] using hE g x y h
  intro x y a b he
  exact ⟨transfer x y a b he,transfer a b x y he.symm⟩

end Unary
section Product
variable {I : Type z} [DecidableEq I] {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles H P (c i) (e i)))
variable (E : Setoid (ProductSites H P M ref))
variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
variable (hE : FineTableAffineFibres.Invariant (productSiteAction H P M ref).act E)
variable (i : I)
local notation "D" => Sites H P M ref i
local notation "σ" => roles H P (c i) (e i)

include homM in
omit [DecidableEq I] in
/-- Each real point of the first role occurs in an actual site. -/
theorem first_surjective : Function.Surjective (fun x : D => x.val false) := by
  intro a
  let x : D := ⟨ref i,fun _ _ => rfl⟩
  let d := c i
  obtain ⟨g,_,hg⟩ := full_edge_transitive homM d d (x.val false,x.val false) (a,a)
    (((M.identity_iff d _ _).mpr rfl).trans ((M.identity_iff d _ _).mpr rfl).symm)
  exact ⟨siteAct H P M ref i g x,congrArg Prod.fst hg⟩

include homM hE in
/-- All slices at one independent factor coincide, including when the
    other factors have different actual base sites. -/
theorem slice_base_iff (b b' : ProductSites H P M ref) (u w : D) :
    (slice E i b).r u w ↔ (slice E i b').r u w := by
  have transfer (a a' : ProductSites H P M ref) : (slice E i a).r u w → (slice E i a').r u w := by
    classical
    let g (j : I) : Relabelling M.palette := Classical.choose ((pair_data homM (ref j)).transitive (a j) (a' j))
    have hg (j : I) : siteAct H P M ref j (g j) (a j) = a' j :=
      Classical.choose_spec ((pair_data homM (ref j)).transitive (a j) (a' j))
    let gs := Function.update g i (Relabelling.id M.palette)
    have move (t : D) : (productSiteAction H P M ref).act gs (Function.update a i t) = Function.update a' i t := by
      funext j
      by_cases hj : j = i
      · subst j; simp [gs,productSiteAction,piAct,siteAct_id]
      · simp [gs,productSiteAction,piAct,Function.update_of_ne hj,hg]
    intro h
    change E.r (Function.update a i u) (Function.update a i w) at h
    have hh := hE gs _ _ h
    rw [move,move] at hh
    exact hh
  exact ⟨transfer b b',transfer b' b⟩

include homM hE in
/-- A slice whose first-point kernel is contained in it admits an exact
    single literal read. No disjointness of the two role sorts is needed. -/
theorem first_slice_exact
    (hker : ∀ b (x y : D), x.val false = y.val false → (slice E i b).r x y) :
    ∃ r : Slot H P (c i), ∀ b (x y : D), (slice E i b).r x y ↔
      agrees H P M ha r (x.val false) (y.val false) := by
  let b₀ : ProductSites H P M ref := fun j => ⟨ref j,fun _ _ => rfl⟩
  let f : D → M.Point (c i) := fun x => x.val false
  let Q := imageSetoid (slice E i b₀) f (first_surjective H P M ref homM i) (hker b₀)
  have inv : ∀ g : Relabelling M.palette, ∀ x y, Q.r x y → Q.r (g.forward (c i) x) (g.forward (c i) y) :=
    imageSetoid_invariant (slice E i b₀) f (first_surjective H P M ref homM i) (hker b₀)
      (siteAct H P M ref i) (fun g => g.forward (c i)) (fun _ _ => rfl)
      (slice_invariant (siteAct H P M ref) E (fun _ => Relabelling.id M.palette)
        (siteAct_id H P M ref) hE i b₀)
  obtain ⟨r,hr⟩ := unary_slot H P M ha (c i) Q (unary_colour_invariant H P M (c i) homM Q inv)
  refine ⟨r,fun b x y => ?_⟩
  exact (slice_base_iff H P M ref E homM hE i b b₀ x y).trans
    ((imageSetoid_iff (slice E i b₀) f (first_surjective H P M ref homM i) (hker b₀) x y).symm.trans (hr _ _))

/-- Retain only the first literal slot. -/
def firstReads (r : Slot H P (c i)) : Reads H P σ := fun j => by
  cases j
  · exact r
  · exact .omitted

omit [DecidableEq I] in
@[simp] theorem firstReads_false (r : Slot H P (c i)) : firstReads H P (e := e) i r false = r := rfl

omit [DecidableEq I] in
@[simp] theorem firstReads_true (r : Slot H P (c i)) : firstReads H P (e := e) i r true = .omitted := rfl

omit [DecidableEq I] in
theorem firstReads_agrees (r : Slot H P (c i)) (x y : D) :
    same H P M ha (firstReads H P (e := e) i r) x.val y.val ↔
      agrees H P M ha r (x.val false) (y.val false) := by
  constructor
  · exact fun h => h false
  · intro h j
    cases j
    · exact h
    · trivial

end Product

section Shared
variable {d e₀ : Copy P}
variable (u : Site M.Point (roles H P d e₀))

/-- The diagonal of one actual copied sort, including the equality of
    the two formal role sorts. -/
def Diagonal : Prop := ∃ h : e₀ = d, u false = cast (congrArg M.Point h) (u true)

/-- Both roles use the same actual bottom owner in one copied sort. -/
def CommonBottom : Prop := ∃ h : e₀ = d,
  agrees H P M ha (bottomSlot H P d) (u false) (cast (congrArg M.Point h) (u true))

theorem diagonal_common_bottom (hd : Diagonal H P M u) : CommonBottom H P M ha u := by
  obtain ⟨he,h⟩ := hd
  refine ⟨he,?_⟩
  rw [← h]
  exact (value_eq H P M ha _ _ _).mp rfl

variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)

include homM in
/-- A diagonal site is determined by its actual first point. -/
theorem diagonal_first_injective (hd : Diagonal H P M u) :
    Function.Injective (fun x : FixedSite M.palette u => x.val false) := by
  obtain ⟨he,hu⟩ := hd
  subst e₀
  have equal (x : FixedSite M.palette u) : x.val false = x.val true := by
    obtain ⟨g,hg⟩ := (pair_data homM u).transitive ⟨u,fun _ _ => rfl⟩ x
    rw [← hg]
    exact congrArg (g.forward d) hu
  intro x y heq
  apply Subtype.ext
  funext j
  cases j
  · exact heq
  · exact (equal x).symm.trans (heq.trans (equal y))

include homM in
/-- On a genuine common-bottom site, the equality of the first bottom
    value is exactly the joint bottom kernel. -/
theorem common_bottom_kernel (hd : CommonBottom H P M ha u)
    (x y : FixedSite M.palette u)
    (h : agrees H P M ha (bottomSlot H P d) (x.val false) (y.val false)) :
    same H P M ha (bottomReads H P (roles H P d e₀)) x.val y.val := by
  obtain ⟨he,hu⟩ := hd
  subst e₀
  have equal (x : FixedSite M.palette u) : agrees H P M ha (bottomSlot H P d) (x.val false) (x.val true) := by
    obtain ⟨g,hg⟩ := (pair_data homM u).transitive ⟨u,fun _ _ => rfl⟩ x
    rw [← hg]
    exact read_move H P M ha (bottomSlot H P d) g hu
  intro j
  cases j
  · exact h
  · apply (value_eq H P M ha (bottomSlot H P d) _ _).mp
    exact ((value_eq H P M ha _ _ _).mpr (equal x)).symm.trans
      (((value_eq H P M ha _ _ _).mpr h).trans ((value_eq H P M ha _ _ _).mpr (equal y)))

include homM in
/-- A common-bottom site has at most one possible second point over its
    first point. Distinct roles in the same packet force the other phase. -/
theorem common_bottom_first_injective (hd : CommonBottom H P M ha u) :
    Function.Injective (fun x : FixedSite M.palette u => x.val false) := by
  obtain ⟨he,hu⟩ := hd
  subst e₀
  by_cases hdiag : u false = u true
  · exact diagonal_first_injective H P M u homM ⟨rfl,hdiag⟩
  have distinct (x : FixedSite M.palette u) : x.val false ≠ x.val true := by
    obtain ⟨g,hg⟩ := (pair_data homM u).transitive ⟨u,fun _ _ => rfl⟩ x
    rw [← hg]
    intro h
    apply hdiag
    exact (congrArg (g.backward d) h |> fun hh => (g.backward_forward d (u false)).symm.trans
      (hh.trans (g.backward_forward d (u true))))
  have equal (x : FixedSite M.palette u) : agrees H P M ha (bottomSlot H P d) (x.val false) (x.val true) := by
    obtain ⟨g,hg⟩ := (pair_data homM u).transitive ⟨u,fun _ _ => rfl⟩ x
    rw [← hg]
    exact read_move H P M ha (bottomSlot H P d) g hu
  intro x y heq
  have hy : agrees H P M ha (bottomSlot H P d) (x.val false) (y.val true) := by
    exact (congrArg (fun q : M.Point d => agrees H P M ha (bottomSlot H P d) q (y.val true)) heq).mpr (equal y)
  have three : x.val false = x.val true ∨ x.val false = y.val true ∨ x.val true = y.val true := by
    classical
    by_cases hi : Infinite (X d.1)
    · let B := NativeBottomFamily.chooseData d.1 hom nonhard
      apply bottom_no_three H P M ha d B hi
      · simpa [bottomSlot,hi,agrees,bottomOwner,B] using equal x
      · simpa [bottomSlot,hi,agrees,bottomOwner,B] using hy
    · exact finite_copy_no_three H P M ha d (not_infinite_iff_finite.mp hi) _ _ _
  have hsecond := (three.resolve_left (distinct x)).resolve_left (fun h => distinct y (heq.symm.trans h))
  apply Subtype.ext
  funext j
  cases j
  · exact heq
  · exact hsecond

end Shared

section Support
variable {I : Type z} [DecidableEq I] {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles H P (c i) (e i)))
variable (E : Setoid (ProductSites H P M ref))
variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
variable (hE : FineTableAffineFibres.Invariant (productSiteAction H P M ref).act E)
variable (i : I)
local notation "D" => Sites H P M ref i
local notation "σ" => roles H P (c i) (e i)
variable (hroot : Finite H.RootType) (hproper : ∀ p, Finite (H.ProperType p))

include hroot hproper homM hE in
/-- Exact first-role support for arbitrary products, whenever the slice
    is saturated under equality of the first real point. -/
theorem first_support
    (hker : ∀ b (x y : D), x.val false = y.val false → (slice E i b).r x y) :
    ∃ r : Reads H P σ, r true = .omitted ∧
      (∀ b (x y : D), (slice E i b).r x y ↔ same H P M ha r x.val y.val) ∧
      (∀ x y, E.r x y → ∀ t, Covered H P M ha (generatorFrame H P M ha ref i r (y i)) t →
        Covered H P M ha (generatorFrame H P M ha ref i r (x i)) t) := by
  obtain ⟨s,hs⟩ := first_slice_exact H P M ha ref E homM hE i hker
  let r := firstReads H P (e := e) i s
  have hex (b : ProductSites H P M ref) (x y : D) : (slice E i b).r x y ↔ same H P M ha r x.val y.val :=
    (hs b x y).trans (firstReads_agrees H P M ha ref i s x y).symm
  exact ⟨r,rfl,hex,(exact_single_closure H P M ha ref E i hroot hproper homM hE r true rfl hex).2⟩

include hroot hproper homM hE in
/-- The diagonal case requires no comparison geometry. -/
theorem diagonal_support (hd : Diagonal H P M (ref i)) :
    ∃ r : Reads H P σ, r true = .omitted ∧
      (∀ b (x y : D), (slice E i b).r x y ↔ same H P M ha r x.val y.val) ∧
      (∀ x y, E.r x y → ∀ t, Covered H P M ha (generatorFrame H P M ha ref i r (y i)) t →
        Covered H P M ha (generatorFrame H P M ha ref i r (x i)) t) :=
  first_support H P M ha ref E homM hE i hroot hproper
    (fun b x y h => by
      have he : x = y := diagonal_first_injective H P M (ref i) homM hd h
      subst y
      exact (slice E i b).refl x)

include hroot hproper homM hE in
/-- Real common-bottom factors also have exact single-slot support,
    without assuming that the equivalence forgets packet phases. -/
theorem common_bottom_real_support (hd : CommonBottom H P M ha (ref i)) :
    ∃ r : Reads H P σ, r true = .omitted ∧
      (∀ b (x y : D), (slice E i b).r x y ↔ same H P M ha r x.val y.val) ∧
      (∀ x y, E.r x y → ∀ t, Covered H P M ha (generatorFrame H P M ha ref i r (y i)) t →
        Covered H P M ha (generatorFrame H P M ha ref i r (x i)) t) :=
  first_support H P M ha ref E homM hE i hroot hproper
    (fun b x y h => by
      have he : x = y := common_bottom_first_injective H P M ha (ref i) homM hd h
      subst y
      exact (slice E i b).refl x)

include hroot hproper homM hE in
/-- A common-bottom factor of an equivalence on bottom sites has an exact
    single ancestor read, even for an active or hidden site label. -/
theorem common_bottom_support (hd : CommonBottom H P M ha (ref i))
    (hbottom : ∀ b (x y : D), same H P M ha (bottomReads H P σ) x.val y.val → (slice E i b).r x y) :
    ∃ r : Reads H P σ, (∀ j, r j ≠ .real) ∧ r true = .omitted ∧
      (∀ b (x y : D), (slice E i b).r x y ↔ same H P M ha r x.val y.val) ∧
      (∀ x y, E.r x y → ∀ t, Covered H P M ha (generatorFrame H P M ha ref i r (y i)) t →
        Covered H P M ha (generatorFrame H P M ha ref i r (x i)) t) := by
  have sat (b : ProductSites H P M ref) (x y : D)
      (h : agrees H P M ha (bottomSlot H P (c i)) (x.val false) (y.val false)) : (slice E i b).r x y :=
    hbottom b x y (common_bottom_kernel H P M ha (ref i) homM hd x y h)
  obtain ⟨s,hs⟩ := first_slice_exact H P M ha ref E homM hE i
    (fun b x y h => sat b x y ((value_eq H P M ha _ _ _).mp (congrArg (value H P M ha _) h)))
  let t := generatorSlot H P s
  have hex₀ (b : ProductSites H P M ref) (x y : D) : (slice E i b).r x y ↔
      agrees H P M ha t (x.val false) (y.val false) := by
    have hg := (generator_agrees H P M ha s (x.val false) (y.val false)).trans
      (effective_agrees H P M ha s (x.val false) (y.val false))
    exact (show (slice E i b).r x y ↔ agrees H P M ha s (x.val false) (y.val false) ∨
      agrees H P M ha (bottomSlot H P (c i)) (x.val false) (y.val false) from
      ⟨fun h => Or.inl ((hs b x y).mp h),fun h => h.elim (hs b x y).mpr (sat b x y)⟩).trans hg.symm
  let r := firstReads H P (e := e) i t
  have hex (b : ProductSites H P M ref) (x y : D) : (slice E i b).r x y ↔ same H P M ha r x.val y.val :=
    (hex₀ b x y).trans (firstReads_agrees H P M ha ref i t x y).symm
  refine ⟨r,?_,rfl,hex,(exact_single_closure H P M ha ref E i hroot hproper homM hE r true rfl hex).2⟩
  intro j
  cases j
  · exact generator_not_real H P s
  · simp [r]

end Support

end NspFormalization.ProjectedSameCopySingleSupport
