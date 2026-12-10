import NspFormalization.ProjectedPacketRefinement

set_option maxHeartbeats 600000

namespace NspFormalization.ProjectedOwnerOnlySupport
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge ProjectedOwnerReadout ProjectedMixedAlgebraicity
open ProjectedSupportComparisonWitness ProjectedSupportDescent ProjectedSupportProduct ProjectedSupportOwnerAncestry
open ProjectedSupportEffectiveOwners ProjectedSupportClosure ProjectedProductFixer ProjectedCanonicalStabilizer
open ProjectedCanonicalSupport ProjectedPacketRefinement
open SafeBandCorrespondence SiteCyclicDiagram NativeSiteRecurrence
open CutGeometry TopCuts CoordinateForest OrbitAvoidance OrbitalRecurrenceTransfer
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels)
open NativeBottomFamily NativeInactiveSites

universe v z
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J}
variable {normal : ∀ J : S → Type v, TriangleNormal A J}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)

/-- A visible projected label reads its original fine colour exactly. -/
theorem fine_of_visible {c e : Copy P} {a : X c.1} {b : X e.1}
    {l : A.Colour c.1 e.1}
    (h : pairProject H (copyLabels P c) (copyLabels P e) a b = .inl l) :
    A.colour c.1 e.1 a b = l := by
  by_cases hh : ∃ k, H.Hidden k (copyLabels P c) (copyLabels P e) a b
  · obtain ⟨k,hk⟩ := hh
    rw [pairProject_hidden H hk] at h
    cases h
  · rw [pairProject_visible H hh] at h
    exact Sum.inl.inj h

/-- Read a bottom equality in any simultaneous original fine lift. -/
theorem bottom_agrees_lift {c : Copy P} {x y : M.Point c} {a b : X c.1}
    (hf : pairProject H (copyLabels P c) (copyLabels P c) a b = M.colour c c x y)
    (he : agrees H P M ha (bottomSlot H P c) x y) :
    (chooseData c.1 hom nonhard).cut.r a b := by
  classical
  by_cases hi : Infinite (X c.1)
  · apply (ProjectedCommonBottomLift.bottom_read H P M ha (chooseData c.1 hom nonhard) hi hf).mp
    simpa [bottomSlot,hi,agrees,bottomOwner] using he
  · let : Subsingleton (chooseData c.1 hom nonhard).carrier :=
      (chooseData c.1 hom nonhard).small (not_infinite_iff_finite.mp hi)
    exact ((chooseData c.1 hom nonhard).kernel a b).mpr (Subsingleton.elim _ _)

/-- Inactivity of an original visible colour implies actual left endpoint
    replacement in the projected palette, by one simultaneous fine lift. -/
theorem projected_left_inactive {c e : Copy P} (l : A.Colour c.1 e.1)
    (hl : LeftInactive (fun s => chooseData s hom nonhard) l)
    (x x' : M.Point c) (y : M.Point e)
    (hx : agrees H P M ha (bottomSlot H P c) x x')
    (he : M.colour c e x y = .inl l) : M.colour c e x' y = .inl l := by
  let L : List (Sigma M.Point) := [⟨c,x⟩,⟨c,x'⟩,⟨e,y⟩]
  obtain ⟨f,_,_,hf⟩ := lift_frame H P M ha L
  let i : Frame H P M L c := ⟨x,by simp [L]⟩
  let j : Frame H P M L c := ⟨x',by simp [L]⟩
  let k : Frame H P M L e := ⟨y,by simp [L]⟩
  have hb := bottom_agrees_lift H P M ha (hf c c i j) hx
  have hcol := fine_of_visible H P ((hf c e i k).trans he)
  have hcol' := hl (f c i) (f c j) (f e k) hb hcol
  exact (hf c e j k).symm.trans ((pairProject_fine H _ _ (hcol'.trans hcol.symm)).trans ((hf c e i k).trans he))

/-- Both endpoint replacements preserve the same actual visible colour.
    No independent automorphisms of a packet are required. -/
theorem projected_inactive {c e : Copy P} (l : A.Colour c.1 e.1)
    (hl : Inactive (fun s => chooseData s hom nonhard) l)
    (x x' : M.Point c) (y y' : M.Point e)
    (hx : agrees H P M ha (bottomSlot H P c) x x')
    (hy : agrees H P M ha (bottomSlot H P e) y y')
    (he : M.colour c e x y = .inl l) : M.colour c e x' y' = .inl l := by
  let L : List (Sigma M.Point) := [⟨c,x⟩,⟨c,x'⟩,⟨e,y⟩,⟨e,y'⟩]
  obtain ⟨f,_,_,hf⟩ := lift_frame H P M ha L
  let i : Frame H P M L c := ⟨x,by simp [L]⟩
  let j : Frame H P M L c := ⟨x',by simp [L]⟩
  let k : Frame H P M L e := ⟨y,by simp [L]⟩
  let q : Frame H P M L e := ⟨y',by simp [L]⟩
  have hb := bottom_agrees_lift H P M ha (hf c c i j) hx
  have hb' := bottom_agrees_lift H P M ha (hf e e k q) hy
  have hcol := fine_of_visible H P ((hf c e i k).trans he)
  have hcol' := right_inactive (fun s => chooseData s hom nonhard) hl.2 (f c j) (f e k) (f e q) hb'
    (hl.1 (f c i) (f c j) (f e k) hb hcol)
  exact (hf c e j q).symm.trans ((pairProject_fine H _ _ (hcol'.trans hcol.symm)).trans ((hf c e i k).trans he))

section Sites
variable {I : Type z} {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles H P (c i) (e i)))
variable (i : I)
local notation "σ" => roles H P (c i) (e i)
local notation "D" => Sites H P M ref i

/-- The actual bottom-site kernel. -/
noncomputable def bottomReads (τ : Bool → Copy P) : Reads H P τ := fun j => bottomSlot H P (τ j)

/-- Any representatives of the same two bottom owners of an inactive site
    again form an actual site of its original visible orbit. -/
theorem site_of_bottom (l : A.Colour (c i).1 (e i).1)
    (hl : Inactive (fun s => chooseData s hom nonhard) l)
    (hlabel : SiteCyclicDiagram.Read M.palette (ref i) (ref i) false true = .inl l)
    (x : D) (y : Site M.Point σ)
    (hb : same H P M ha (bottomReads H P σ) x.val y) :
    ∀ a b, SiteCyclicDiagram.Read M.palette y y a b = SiteCyclicDiagram.Read M.palette (ref i) (ref i) a b := by
  have hxy : M.colour (c i) (e i) (y false) (y true) = .inl l :=
    projected_inactive H P M ha l hl (x.val false) (y false) (x.val true) (y true)
      (hb false) (hb true) ((x.property false true).trans hlabel)
  intro a b
  cases a <;> cases b
  · exact (M.palette.identity_iff _ _ _).mpr rfl |>.trans ((M.palette.identity_iff _ _ _).mpr rfl).symm
  · exact hxy.trans hlabel.symm
  · change M.colour (e i) (c i) (y true) (y false) = M.colour (e i) (c i) (ref i true) (ref i false)
    exact (M.palette.colour_converse (c i) (e i) (y false) (y true)).trans
      ((congrArg (M.palette.converse (c i) (e i)) (hxy.trans hlabel.symm)).trans
        (M.palette.colour_converse (c i) (e i) (ref i false) (ref i true)).symm)
  · exact (M.palette.identity_iff _ _ _).mpr rfl |>.trans ((M.palette.identity_iff _ _ _).mpr rfl).symm

/-- Replace a real retained slot with its actual bottom; retain all other
    owner reads and omissions literally. -/
noncomputable def ownerReads {τ : Bool → Copy P} (r : Reads H P τ) : Reads H P τ := fun j => generatorSlot H P (r j)

theorem ownerReads_no_real (r : Reads H P σ) (j : Bool) : ownerReads H P r j ≠ .real :=
  generator_not_real H P (r j)

theorem generator_idempotent {d : Copy P} (r : Slot H P d) :
    generatorSlot H P (generatorSlot H P r) = generatorSlot H P r := by
  generalize he : generatorSlot H P r = s
  cases s with
  | omitted => rfl
  | real => exact (generator_not_real H P r he).elim
  | owner d hd => rfl

/-- Match every retained literal real read by taking its representative
    from the first site; keep all other representatives of the second site. -/
noncomputable def patch (r : Reads H P σ) (x y : D) : Site M.Point σ := by
  classical
  exact fun j => if r j = .real then x.val j else y.val j

theorem patch_bottom (r : Reads H P σ) (x y : D)
    (h : same H P M ha (ownerReads H P r) x.val y.val) :
    same H P M ha (bottomReads H P σ) y.val (patch H P M ref i r x y) := by
  classical
  intro j
  by_cases hj : r j = .real
  · have hh := h j
    change agrees H P M ha (generatorSlot H P (r j)) (x.val j) (y.val j) at hh
    rw [hj] at hh
    simpa [patch,hj,bottomReads,generatorSlot] using
      agrees_symm H P M ha (bottomSlot H P (σ j)) _ _ hh
  · simp only [patch,hj,ite_false,bottomReads]
    cases bottomSlot H P (σ j) <;> trivial

theorem patch_literal (r : Reads H P σ) (x y : D)
    (h : same H P M ha (ownerReads H P r) x.val y.val) :
    same H P M ha r x.val (patch H P M ref i r x y) := by
  classical
  intro j
  have hh := h j
  change agrees H P M ha (generatorSlot H P (r j)) (x.val j) (y.val j) at hh
  cases hj : r j with
  | omitted => simp [agrees]
  | real => simp [patch,hj,agrees]
  | owner d hd => simpa [patch,hj,generatorSlot] using hh

variable [DecidableEq I]
variable (E : Setoid (ProductSites H P M ref))

/-- A pullback from actual bottom sites has no dependence on packet phases.
    On an inactive colour, every saturated read can therefore be replaced
    by its genuine owner generator, using an actual patched site. -/
theorem ownerReads_saturated (l : A.Colour (c i).1 (e i).1)
    (hl : Inactive (fun s => chooseData s hom nonhard) l)
    (hlabel : SiteCyclicDiagram.Read M.palette (ref i) (ref i) false true = .inl l)
    (r : Reads H P σ)
    (hbottom : ∀ b x y, same H P M ha (bottomReads H P σ) x.val y.val → (slice E i b).r x y)
    (hs : ∀ b x y, same H P M ha r x.val y.val → (slice E i b).r x y)
    (b : ProductSites H P M ref) (x y : D)
    (h : same H P M ha (ownerReads H P r) x.val y.val) : (slice E i b).r x y := by
  let w := patch H P M ref i r x y
  have hw := patch_bottom H P M ha ref i r x y h
  let z : D := ⟨w,site_of_bottom H P M ha ref i l hl hlabel y w hw⟩
  exact (slice E i b).trans (hs b x z (patch_literal H P M ha ref i r x y h))
    ((slice E i b).symm (hbottom b y z hw))

end Sites
end NspFormalization.ProjectedOwnerOnlySupport
