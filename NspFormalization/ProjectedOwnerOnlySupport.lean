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
section Closure
variable {I : Type z} {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles H P (c i) (e i)))
variable (i : I)
local notation "σ" => roles H P (c i) (e i)
local notation "D" => Sites H P M ref i

/-- The replacement leaves the entire generator frame, not just its
    cardinality, unchanged. -/
theorem ownerReads_frame (r : Reads H P σ) (x : D) :
    generatorFrame H P M ha ref i (ownerReads H P r) x = generatorFrame H P M ha ref i r x := by
  simp only [generatorFrame,generatorEntries,ownerReads,generator_idempotent]

/-- A read that already uses only owner values needs no further replacement. -/
theorem generator_eq_of_no_real {d : Copy P} (r : Slot H P d) (hr : r ≠ .real) : generatorSlot H P r = r := by
  cases r with
  | omitted => rfl
  | real => exact (hr rfl).elim
  | owner d hd => rfl

/-- A generator occurs in the frame exactly at one of the two read slots. -/
theorem mem_generatorFrame (r : Reads H P σ) (x : D) (a : Entry H P M ha) :
    a ∈ generatorFrame H P M ha ref i r x ↔ ∃ j, a ∈ generatorEntries H P M ha ref i r x j := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro ⟨j,h⟩
    exact generator_mem_frame H P M ha ref i r x j a h

/-- Omitting one read retains exactly the generators from the other slot. -/
theorem mem_omitted_frame (r : Reads H P σ) (x : D) (j k : Bool) (hne : j ≠ k)
    (a : Entry H P M ha) :
    a ∈ generatorFrame H P M ha ref i (Function.update r j .omitted) x ↔
      a ∈ generatorEntries H P M ha ref i r x k := by
  rw [mem_generatorFrame]
  constructor
  · rintro ⟨l,hl⟩
    by_cases hj : l = j
    · subst l
      simp [generatorEntries,generatorSlot,entries] at hl
    · have he : l = k := by cases l <;> cases j <;> cases k <;> simp_all
      subst l
      simpa only [generatorEntries,Function.update_of_ne hj] using hl
  · intro h
    exact ⟨k,by simpa only [generatorEntries,Function.update_of_ne hne.symm] using h⟩

variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)

include homM in
/-- If one genuine generator determines the other at a base site, the
    redundancy holds on the entire actual site orbit. -/
theorem redundancy_moves (r : Reads H P σ) (x y : D) (j k : Bool)
    (a b : Entry H P M ha)
    (ha' : a ∈ generatorEntries H P M ha ref i r x k)
    (hb : b ∈ generatorEntries H P M ha ref i r x j)
    (hd : Determines H P M ha a b) :
    ∃ a' ∈ generatorEntries H P M ha ref i r y k,
      ∃ b' ∈ generatorEntries H P M ha ref i r y j, Determines H P M ha a' b' := by
  obtain ⟨g,hg⟩ := (pair_data homM (ref i)).transitive x y
  have move (l : Bool) : generatorEntries H P M ha ref i r y l =
      (generatorEntries H P M ha ref i r x l).map ((entryAction H P M ha).act g) := by
    rw [← hg]
    change entries H P M ha (generatorSlot H P (r l)) (g.forward _ (x.val l)) = _
    exact entries_move H P M ha (generatorSlot H P (r l)) (x.val l) g
  refine ⟨_,?_,_,?_,determines_move H P M ha g a b hd⟩
  · rw [move]; exact List.mem_map.mpr ⟨a,ha',rfl⟩
  · rw [move]; exact List.mem_map.mpr ⟨b,hb,rfl⟩

include homM in
/-- Erasing a determined owner preserves the entire ancestor closure at
    every actual site, not only the original representative. -/
theorem redundant_omit_covered (r : Reads H P σ) (x y : D) (j k : Bool) (hne : j ≠ k)
    (a b : Entry H P M ha)
    (ha' : a ∈ generatorEntries H P M ha ref i r x k)
    (hb : b ∈ generatorEntries H P M ha ref i r x j)
    (hd : Determines H P M ha a b) (t : Entry H P M ha) :
    Covered H P M ha (generatorFrame H P M ha ref i (Function.update r j .omitted) y) t ↔
      Covered H P M ha (generatorFrame H P M ha ref i r y) t := by
  obtain ⟨a',ha'',b',hb',hd'⟩ := redundancy_moves H P M ha ref i homM r x y j k a b ha' hb hd
  constructor
  · rintro ⟨u,hu,hut⟩
    exact ⟨u,generator_mem_frame H P M ha ref i r y k u ((mem_omitted_frame H P M ha ref i r y j k hne u).mp hu),hut⟩
  · rintro ⟨u,hu,hut⟩
    obtain ⟨l,hl⟩ := (mem_generatorFrame H P M ha ref i r y u).mp hu
    by_cases hj : l = j
    · subst l
      have he := generator_unique H P M ha ref i r y j u b' hl hb'
      subst u
      exact ⟨a',(mem_omitted_frame H P M ha ref i r y j k hne a').mpr ha'',determines_trans H P M ha hd' hut⟩
    · have he : l = k := by cases l <;> cases j <;> cases k <;> simp_all
      subst l
      exact ⟨u,(mem_omitted_frame H P M ha ref i r y j k hne u).mpr hl,hut⟩

/-- No generator at one slot is determined by the opposite generator. -/
def Irredundant (r : Reads H P σ) (x : D) : Prop :=
  ∀ j k, j ≠ k → ∀ a ∈ generatorEntries H P M ha ref i r x k,
    ∀ b ∈ generatorEntries H P M ha ref i r x j, ¬ Determines H P M ha a b

/-- The erased frame has at most one generator slot, hence is irredundant. -/
theorem omitted_irredundant (r : Reads H P σ) (x : D) (j : Bool) :
    Irredundant H P M ha ref i (Function.update r j .omitted) x := by
  intro l k hne a ha' b hb
  have he : l = j ∨ k = j := by cases l <;> cases k <;> cases j <;> simp_all
  rcases he with rfl | rfl
  · simp [generatorEntries,generatorSlot,entries] at hb
  · simp [generatorEntries,generatorSlot,entries] at ha'

include homM in
/-- Two owner reads can be made irredundant without changing either their
    literal kernel or the actual ancestor closure at any site. -/
theorem irredundant_reads (r : Reads H P σ) (hr : ∀ j, r j ≠ .real) (x : D) :
    ∃ s : Reads H P σ, (∀ j, s j ≠ .real) ∧
      Irredundant H P M ha ref i s x ∧
      (∀ u v : D, same H P M ha s u.val v.val ↔ same H P M ha r u.val v.val) ∧
      (∀ y : D, ∀ t, Covered H P M ha (generatorFrame H P M ha ref i s y) t ↔
        Covered H P M ha (generatorFrame H P M ha ref i r y) t) := by
  classical
  by_cases h : Irredundant H P M ha ref i r x
  · exact ⟨r,hr,h,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  · unfold Irredundant at h
    push Not at h
    obtain ⟨j,k,hjk,a,ha',b,hb,hd⟩ := h
    obtain ⟨d,hc,hgen,hb'⟩ := generator_entry_owner H P M ha (r j) (x.val j) b hb
    have he : r j = .owner d hc := (generator_eq_of_no_real H P (r j) (hr j)).symm.trans hgen
    refine ⟨Function.update r j .omitted,?_,omitted_irredundant H P M ha ref i r x j,?_,?_⟩
    · intro l
      by_cases hl : l = j
      · subst l; simp
      · simpa only [Function.update_of_ne hl] using hr l
    · intro u v
      exact owner_alias_omit H P M ha ref i r homM x j k hjk d hc he a ha' (hb' ▸ hd) u v
    · intro y t
      exact redundant_omit_covered H P M ha ref i homM r x y j k hjk a b ha' hb hd t

end Closure

section Canonical
variable {I : Type z} {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles H P (c i) (e i)))
variable (i : I)
local notation "σ" => roles H P (c i) (e i)
local notation "D" => Sites H P M ref i
variable (r : Reads H P (roles H P (c i) (e i)))

/-- Irredundancy, checked at one site, is invariant on the genuine orbit. -/
theorem irredundant_moves (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (x y : D) (hx : Irredundant H P M ha ref i r x) : Irredundant H P M ha ref i r y := by
  intro j k hne a ha' b hb hd
  obtain ⟨a',ha'',b',hb',hd'⟩ := redundancy_moves H P M ha ref i homM r y x j k a b ha' hb hd
  exact hx j k hne a' ha'' b' hb' hd'

/-- Distinct generators in an irredundant frame cannot determine one another. -/
theorem irredundant_determines_eq (x : D) (hx : Irredundant H P M ha ref i r x)
    (a b : Entry H P M ha) (ha' : a ∈ generatorFrame H P M ha ref i r x)
    (hb : b ∈ generatorFrame H P M ha ref i r x) (hd : Determines H P M ha a b) : a = b := by
  obtain ⟨j,hj⟩ := (mem_generatorFrame H P M ha ref i r x a).mp ha'
  obtain ⟨k,hk⟩ := (mem_generatorFrame H P M ha ref i r x b).mp hb
  by_cases he : j = k
  · subst k
    exact generator_unique H P M ha ref i r x j a b hj hk
  · exact (hx k j (Ne.symm he) a hj b hk hd).elim

/-- If two irredundant frames have the same ancestor closure, each
    generator of the second has a unique mutually determining generator
    of the first. The uniqueness concerns actual entries, not slot names. -/
theorem generator_match (x y : D)
    (hx : Irredundant H P M ha ref i r x) (hy : Irredundant H P M ha ref i r y)
    (hc : ∀ t, Covered H P M ha (generatorFrame H P M ha ref i r x) t ↔
      Covered H P M ha (generatorFrame H P M ha ref i r y) t)
    (b : Entry H P M ha) (hb : b ∈ generatorFrame H P M ha ref i r y) :
    ∃! a, a ∈ generatorFrame H P M ha ref i r x ∧
      Determines H P M ha a b ∧ Determines H P M ha b a := by
  obtain ⟨a,ha',hab⟩ := (hc b).mpr ⟨b,hb,fun _ h => h⟩
  obtain ⟨d,hd,hda⟩ := (hc a).mp ⟨a,ha',fun _ h => h⟩
  have he := irredundant_determines_eq H P M ha ref i r y hy d b hd hb (determines_trans H P M ha hda hab)
  subst d
  refine ⟨a,⟨ha',hab,hda⟩,?_⟩
  rintro a' ⟨ha'',hab',hba'⟩
  exact irredundant_determines_eq H P M ha ref i r x hx a' a ha'' ha'
    (determines_trans H P M ha hab' hda)

end Canonical

section Product
variable {I : Type z} [Finite I] [DecidableEq I] {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles H P (c i) (e i)))
variable (E : Setoid (ProductSites H P M ref))
variable (r : ∀ i, Reads H P (roles H P (c i) (e i)))
variable (hr : ∀ i j, r i j ≠ .real)
variable (hs : ∀ i b u w, same H P M ha (r i) u.val w.val → (slice E i b).r u w)
variable (hc : ∀ i a b, E.r a b → ∀ t,
  Covered H P M ha (generatorFrame H P M ha ref i (r i) (b i)) t →
  Covered H P M ha (generatorFrame H P M ha ref i (r i) (a i)) t)

include hs in
/-- Equality of ordered owner readouts is sufficient for the actual
    product equivalence. -/
theorem owner_kernel_subset (x y : ProductSites H P M ref)
    (he : ∀ i, same H P M ha (r i) (x i).val (y i).val) : E.r x y :=
  kernel_product E (literalReadSetoid H P M ha ref r) hs x y he

include hr hs in
/-- The pointwise fixer of the actual generator frame is contained in the
    imaginary stabilizer: no residual real phase condition is needed. -/
theorem owner_pointwise_fixer (x : ProductSites H P M ref) (g : I → Relabelling M.palette)
    (hg : ∀ i, (fixMixed H P M ha (generatorFrame H P M ha ref i (r i) (x i))).mem (g i)) :
    E.r x ((productSiteAction H P M ref).act g x) := by
  apply owner_kernel_subset H P M ha ref E r hs
  intro i j
  change agrees H P M ha (r i j) ((x i).val j) ((g i).forward _ ((x i).val j))
  apply agrees_symm H P M ha (r i j)
  apply agrees_fixed H P M ha (r i j) _ _ _ (hg i)
  intro a hm
  apply generator_mem_frame H P M ha ref i (r i) (x i) j
  unfold generatorEntries
  rwa [generator_eq_of_no_real H P (r i j) (hr i j)]

include hc in
omit [Finite I] [DecidableEq I] in
/-- The entire ancestor closure is invariant under the imaginary. -/
theorem equivalent_coverage (x y : ProductSites H P M ref) (he : E.r x y) (i : I) (t : Entry H P M ha) :
    Covered H P M ha (generatorFrame H P M ha ref i (r i) (x i)) t ↔
      Covered H P M ha (generatorFrame H P M ha ref i (r i) (y i)) t :=
  ⟨hc i y x (E.symm he) t,hc i x y he t⟩

end Product

section Full
open HierarchicalRankCoverage
variable {n' : (allHierarchy hom normal nonhard).Rank → Nat} (P' : Scheme S n')
variable (M' : Model.{0,v,0} (copyLanguage P' A))
variable (ha' : ExactAge (allHierarchy hom normal nonhard) P' M')
variable {I : Type z} [DecidableEq I] {c' e' : I → Copy P'}
variable (ref' : (i : I) → Site M'.Point (roles (allHierarchy hom normal nonhard) P' (c' i) (e' i)))
local notation "H'" => allHierarchy hom normal nonhard

/-- In the actual full hierarchy, every inactive visible distinct-copy
    factor of an equivalence on bottom-owner sites has phase-free,
    irredundant saturated reads with invariant ancestor closure. -/
theorem full_owner_only_reads
    (E' : Setoid (ProductSites H' P' M' ref'))
    (homM : ∀ J : Copy P' → Type v, ExtendsFiniteIsomorphisms M'.palette J)
    (hE' : FineTableAffineFibres.Invariant (productSiteAction H' P' M' ref').act E')
    (i : I) (p : ProjectedComparisonMasks.Site H' P' (c' i) (e' i))
    (hp : SiteCyclicDiagram.Read M'.palette (ref' i) (ref' i) false true = p.label) (hne : c' i ≠ e' i)
    (hinactive : Inactive (fun s => chooseData s hom nonhard) (A.colour (c' i).1 (e' i).1 p.left p.right))
    (hbottom : ∀ b u w, same H' P' M' ha' (bottomReads H' P' (roles H' P' (c' i) (e' i))) u.val w.val → (slice E' i b).r u w) :
    ∃ r : Reads H' P' (roles H' P' (c' i) (e' i)),
      (∀ j, r j ≠ .real) ∧
      (∀ x : Sites H' P' M' ref' i, Irredundant H' P' M' ha' ref' i r x) ∧
      (∀ b u w, same H' P' M' ha' r u.val w.val → (slice E' i b).r u w) ∧
      (∀ x y, E'.r x y → ∀ t, Covered H' P' M' ha' (generatorFrame H' P' M' ha' ref' i r (y i)) t →
        Covered H' P' M' ha' (generatorFrame H' P' M' ha' ref' i r (x i)) t) := by
  obtain ⟨r,hs,hc⟩ := full_generator_closure P' M' ha' ref' E' homM hE' i p hp hne
  let r' := ownerReads H' P' r
  let x : Sites H' P' M' ref' i := ⟨ref' i,fun _ _ => rfl⟩
  have hn : ∀ j, r' j ≠ .real := fun j => generator_not_real H' P' (r j)
  obtain ⟨s,hso,hir,hker,hcov⟩ := irredundant_reads H' P' M' ha' ref' i homM r' hn x
  refine ⟨s,hso,fun y => irredundant_moves H' P' M' ha' ref' i s homM x y hir,?_,?_⟩
  · intro b u w h
    exact ownerReads_saturated H' P' M' ha' ref' i E' _ hinactive hp r hbottom hs b u w ((hker u w).mp h)
  · intro a b hab t ht
    apply (hcov (a i) t).mpr
    rw [show generatorFrame H' P' M' ha' ref' i r' (a i) = generatorFrame H' P' M' ha' ref' i r (a i) from
      ownerReads_frame H' P' M' ha' ref' i r (a i)]
    apply hc a b hab t
    rw [← ownerReads_frame H' P' M' ha' ref' i r (b i)]
    exact (hcov (b i) t).mp ht

end Full

end NspFormalization.ProjectedOwnerOnlySupport
