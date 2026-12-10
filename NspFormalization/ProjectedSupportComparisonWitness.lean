import NspFormalization.ProjectedSupportPinning
import NspFormalization.ProjectedComparisonLimit
import NspFormalization.SafeBandRetainedTransfer

set_option maxHeartbeats 3000000

namespace NspFormalization.ProjectedSupportComparisonWitness
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge
open ProjectedComparisonMasks ProjectedComparisonLimit ProjectedSupportPlacement ProjectedSupportPinning
open ProjectedOwnerReadout ProjectedMixedAlgebraicity OrbitAvoidance CoordinateForest
open SafeBandCorrespondence
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels converseLabel)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n) {c e : Copy P} (p : Site H P c e)
variable (M N : Model.{0,v,0} (copyLanguage P A))
variable (haM : ExactAge H P M) (haN : ExactComparisonAge H P p N)

section Display
open SiteCyclicDiagram (slot slots_finite)

/-- The two formal roles retain their actual copied sorts. -/
def roles (c e : Copy P) : Bool → Copy P := fun b => if b then e else c

/-- The two sites retain separate formal occurrences, even if some real
    points are identical. -/
def twoSites (x₀ : M.Point c) (x₁ : M.Point e) (y₀ : M.Point c) (y₁ : M.Point e) :
    Fin 2 → SiteCyclicDiagram.Site M.Point (roles H P c e) := by
  intro i b
  cases b
  · exact if i = 0 then x₀ else y₀
  · exact if i = 0 then x₁ else y₁

@[simp] theorem twoSites_00 (x₀ : M.Point c) (x₁ : M.Point e) (y₀ : M.Point c) (y₁ : M.Point e) :
    twoSites H P M x₀ x₁ y₀ y₁ 0 false = x₀ := rfl
@[simp] theorem twoSites_01 (x₀ : M.Point c) (x₁ : M.Point e) (y₀ : M.Point c) (y₁ : M.Point e) :
    twoSites H P M x₀ x₁ y₀ y₁ 0 true = x₁ := rfl
@[simp] theorem twoSites_10 (x₀ : M.Point c) (x₁ : M.Point e) (y₀ : M.Point c) (y₁ : M.Point e) :
    twoSites H P M x₀ x₁ y₀ y₁ 1 false = y₀ := rfl
@[simp] theorem twoSites_11 (x₀ : M.Point c) (x₁ : M.Point e) (y₀ : M.Point c) (y₁ : M.Point e) :
    twoSites H P M x₀ x₁ y₀ y₁ 1 true = y₁ := rfl

/-- Complete record equality, between models with the same copied language. -/
def RecordMatch {m : Nat} {σ : Bool → Copy P}
    (z : Fin m → SiteCyclicDiagram.Site M.Point σ) (w : Fin m → SiteCyclicDiagram.Site N.Point σ) : Prop :=
  ∀ i j a b, SiteCyclicDiagram.Read N.palette (w i) (w j) a b =
    SiteCyclicDiagram.Read M.palette (z i) (z j) a b

include haM in
/-- No-separated-parent case: there is no remaining mixed mask beyond the tied tests. -/
theorem no_separation_mask (hsep : ¬ ∃ k, Separated H P p k)
    {i j : Copy P} (x : M.Point i) (y : M.Point j)
    (hs : ∀ k, Tied H P p k → ¬ StrictRead H P M k x y) :
    Mask H P p i j (M.colour i j x y) := by
  obtain ⟨a,b,_,_,he⟩ := actual_pair H P M haM x y
  apply (mask_iff H P p he).mpr
  exact ⟨fun k hk ht => hs k hk ((strictRead_iff H P M he).mpr ht),
    fun _ k hk => (hsep ⟨k,hk⟩).elim⟩

/-- Symmetry of an actual mask follows from the actual converse colour. -/
theorem mask_reverse {i j : Copy P} {x : M.Point i} {y : M.Point j}
    (h : Mask H P p i j (M.colour i j x y)) : Mask H P p j i (M.colour j i y x) := by
  have he : M.colour j i y x = converseLabel i.1 j.1 (M.colour i j x y) :=
    M.palette.colour_converse i j x y
  exact he.symm ▸ mask_converse H P p h

include haM in
theorem self_mask (i : Copy P) (x : M.Point i) : Mask H P p i i (M.colour i i x x) := by
  obtain ⟨a,b,_,_,he⟩ := actual_pair H P M haM x x
  have h : a = b := (pairProject_identity H _ _ _ _).mp
    (he.trans ((M.identity_iff i x x).mpr rfl))
  subst b
  exact (mask_iff H P p he).mpr (fineAllowed_diag H P p a)

include haM in
/-- The four cross masks and the two internal labels imply every mask of the
    entire two-site diagram, including reversed edges and diagonals. -/
theorem twoSites_allowed (x₀ : M.Point c) (x₁ : M.Point e) (y₀ : M.Point c) (y₁ : M.Point e)
    (hx : M.colour c e x₀ x₁ = p.label) (hy : M.colour c e y₀ y₁ = p.label)
    (h00 : Mask H P p c c (M.colour c c y₀ x₀))
    (h01 : Mask H P p c e (M.colour c e y₀ x₁))
    (h10 : Mask H P p c e (M.colour c e x₀ y₁))
    (h11 : Mask H P p e e (M.colour e e y₁ x₁)) :
    SafeBandRetainedTransfer.SiteAllowed M (comparisonMask H P p) (twoSites H P M x₀ x₁ y₀ y₁) := by
  have hm₀ : Mask H P p c e (M.colour c e x₀ x₁) := hx.symm ▸ mask_site H P p
  have hm₁ : Mask H P p c e (M.colour c e y₀ y₁) := hy.symm ▸ mask_site H P p
  have hr (b : Bool) : roles H P c e b = c ∨ roles H P c e b = e := by cases b <;> simp [roles]
  intro i j a b
  refine ⟨hr a,hr b,?_⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> cases a <;> cases b
  all_goals first | exact self_mask H P p M haM _ _ | exact hm₀ | exact hm₁ | exact h00 | exact h01 | exact h10 | exact h11 |
    exact mask_reverse H P p M hm₀ | exact mask_reverse H P p M hm₁ | exact mask_reverse H P p M h00 |
    exact mask_reverse H P p M h01 | exact mask_reverse H P p M h10 | exact mask_reverse H P p M h11

include haM haN in
/-- The entire repaired diagram, not just its individual pairs, realizes in
    the actual comparison limit. -/
theorem realize_twoSites (x₀ : M.Point c) (x₁ : M.Point e) (y₀ : M.Point c) (y₁ : M.Point e)
    (hx : M.colour c e x₀ x₁ = p.label) (hy : M.colour c e y₀ y₁ = p.label)
    (h00 : Mask H P p c c (M.colour c c y₀ x₀))
    (h01 : Mask H P p c e (M.colour c e y₀ x₁))
    (h10 : Mask H P p c e (M.colour c e x₀ y₁))
    (h11 : Mask H P p e e (M.colour e e y₁ x₁)) :
    ∃ w : Fin 2 → SiteCyclicDiagram.Site N.Point (roles H P c e),
      RecordMatch H P M N (twoSites H P M x₀ x₁ y₀ y₁) w :=
  SafeBandRetainedTransfer.transfer_to M N (comparisonMask H P p)
    (exact_restriction H P p M N haM haN) _
    (twoSites_allowed H P p M haM x₀ x₁ y₀ y₁ hx hy h00 h01 h10 h11)

variable (hroot : Finite H.RootType) (hproper : ∀ d, Finite (H.ProperType d))
variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)

include haM haN hroot hproper homM in
/-- The no-thinning-conflict branch of comparison placement: use the greatest
    separated parent if one exists, otherwise the original diagram already
    meets the masks. Each site keeps its own entire retained frame. -/
theorem repair_and_realize (hne : c ≠ e)
    (x₀ : M.Point c) (x₁ : M.Point e) (y₀ : M.Point c) (y₁ : M.Point e)
    (hx : M.colour c e x₀ x₁ = p.label) (hy : M.colour c e y₀ y₁ = p.label)
    (L : RoleFrame H P M haM x₀ x₁) (K : RoleFrame H P M haM y₀ y₁)
    (hshare : LeftShared H P M haM L K ∨ RightShared H P M haM L K)
    (hsafe : ∀ k, Tied H P p k →
      ¬ StrictRead H P M k y₀ x₀ ∧ ¬ StrictRead H P M k y₀ x₁ ∧
      ¬ StrictRead H P M k y₁ x₀ ∧ ¬ StrictRead H P M k y₁ x₁) :
    ∃ g h : Relabelling M.palette, (fixMixed H P M haM L.entries).mem g ∧
      (fixMixed H P M haM K.entries).mem h ∧
      ∃ w : Fin 2 → SiteCyclicDiagram.Site N.Point (roles H P c e),
        RecordMatch H P M N (twoSites H P M (g.forward c x₀) (g.forward e x₁)
          (h.forward c y₀) (h.forward e y₁)) w := by
  classical
  by_cases hs : ∃ k, Separated H P p k
  · obtain ⟨d,l,hl,hmax⟩ := greatest_separated H P p hs
    obtain ⟨g,h,hg,hh,hm⟩ := repair_two_frames H P M haM p hl hroot hproper homM hne hmax
      x₀ x₁ y₀ y₁ hx hy L K hshare hsafe
    exact ⟨g,h,hg,hh,realize_twoSites H P p M N haM haN _ _ _ _
      ((g.preserves c e x₀ x₁).trans hx) ((h.preserves c e y₀ y₁).trans hy)
      hm.1 hm.2.1 hm.2.2.1 hm.2.2.2⟩
  · have hm₀ := no_separation_mask H P p M haM hs y₀ x₀ (fun k hk => (hsafe k hk).1)
    have hm₁ := no_separation_mask H P p M haM hs y₀ x₁ (fun k hk => (hsafe k hk).2.1)
    have hm₂ := mask_reverse H P p M (no_separation_mask H P p M haM hs y₁ x₀ (fun k hk => (hsafe k hk).2.2.1))
    have hm₃ := no_separation_mask H P p M haM hs y₁ x₁ (fun k hk => (hsafe k hk).2.2.2)
    exact ⟨Relabelling.id _,Relabelling.id _,(fixMixed H P M haM L.entries).one_mem,
      (fixMixed H P M haM K.entries).one_mem,
      realize_twoSites H P p M N haM haN _ _ _ _ hx hy hm₀ hm₁ hm₂ hm₃⟩

end Display

section Owners

include haN in
/-- The comparison has simultaneous fine lifts for arbitrary finite frames,
    including frames of several copied sorts. -/
theorem comparison_lift_frame (L : List (Sigma N.Point)) :
    ∃ f : SafeBandProjectedAge.Lift (X := X) P (Frame H P N L), Valid H P f ∧ Maximal H P f ∧
      ∀ i j x y, pairProject H (copyLabels P i) (copyLabels P j) (f i x) (f j y) =
        N.colour i j x.val y.val := by
  obtain ⟨f,hv,hm,_,he⟩ := lift_comparison H P p N haN (frame_finite H P N L)
    (fun i (x : Frame H P N L i) => x.val)
  exact ⟨f,hv,hm,he⟩

include haN in
/-- The actual mixed owner readout on the comparison is an equivalence;
    it is not assumed that the comparison has the whole projected age. -/
theorem comparison_read_equivalence (d : CutIndex A) :
    Equivalence (fun u z : Part H P N d => ProjectedOwnerReadout.Read H P N d u.val z.val) := by
  constructor
  · intro u
    obtain ⟨f,_,_,hf⟩ := comparison_lift_frame H P p N haN [u.val]
    exact (read_frame_iff H P N d hf u u (by simp) (by simp)).mpr rfl
  · intro u z h
    obtain ⟨f,_,_,hf⟩ := comparison_lift_frame H P p N haN [u.val,z.val]
    exact (read_frame_iff H P N d hf z u (by simp) (by simp)).mpr
      ((read_frame_iff H P N d hf u z (by simp) (by simp)).mp h).symm
  · intro u z r hu hz
    obtain ⟨f,_,_,hf⟩ := comparison_lift_frame H P p N haN [u.val,z.val,r.val]
    exact (read_frame_iff H P N d hf u r (by simp) (by simp)).mpr
      (((read_frame_iff H P N d hf u z (by simp) (by simp)).mp hu).trans
        ((read_frame_iff H P N d hf z r (by simp) (by simp)).mp hz))

/-- Actual owner values in the comparison. Two copy images need not be
    identified if the comparison's masks separate them. -/
def comparisonOwnerSetoid (d : CutIndex A) : Setoid (Part H P N d) :=
  ⟨fun u z => ProjectedOwnerReadout.Read H P N d u.val z.val,
    comparison_read_equivalence H P p N haN d⟩

abbrev ComparisonOwner (d : CutIndex A) := Quotient (comparisonOwnerSetoid H P p N haN d)

def comparisonOwner (d : CutIndex A) (u : Part H P N d) : ComparisonOwner H P p N haN d := Quotient.mk _ u

theorem comparisonOwner_eq (d : CutIndex A) (u z : Part H P N d) :
    comparisonOwner H P p N haN d u = comparisonOwner H P p N haN d z ↔
      ProjectedOwnerReadout.Read H P N d u.val z.val :=
  ⟨fun h => Quotient.exact h,fun h => @Quotient.sound _ (comparisonOwnerSetoid H P p N haN d) u z h⟩

noncomputable def comparisonOwnerAction (d : CutIndex A) :
    Action (Relabelling N.palette) (ComparisonOwner H P p N haN d) where
  act a := Quotient.map ((partAction H P N d).act a) (fun u z h =>
    (read_move H P N d a u.val z.val).mpr h)
  one_act q := Quotient.inductionOn q (fun u => congrArg (comparisonOwner H P p N haN d)
    ((partAction H P N d).one_act u))
  mul_act a b q := Quotient.inductionOn q (fun u => congrArg (comparisonOwner H P p N haN d)
    ((partAction H P N d).mul_act a b u))

/-- A participating copied sort has its actual quotient map in the comparison. -/
noncomputable def comparisonCopyOwner (d : CutIndex A) (i : Copy P)
    (hi : Nonempty (SafeParentChart.ParentMap d.invariant i.1)) :
    Hom (sortAction N.palette i) (comparisonOwnerAction H P p N haN d) where
  toFun x := comparisonOwner H P p N haN d ⟨⟨i,x⟩,hi⟩
  equivariant _ _ := rfl

/-- Equal labels read exactly the same owner equality, in either direction,
    even when the two copies are different. -/
theorem read_transfer (d : CutIndex A) {i j : Copy P}
    {x : M.Point i} {y : M.Point j} {u : N.Point i} {z : N.Point j}
    (he : N.colour i j u z = M.colour i j x y) :
    ProjectedOwnerReadout.Read H P N d ⟨i,u⟩ ⟨j,z⟩ ↔
      ProjectedOwnerReadout.Read H P M d ⟨i,x⟩ ⟨j,y⟩ := by
  change (∃ a : X i.1, ∃ b : X j.1,
    pairProject H (copyLabels P i) (copyLabels P j) a b = N.colour i j u z ∧ _) ↔ _
  rw [he]
  rfl

theorem comparisonCopyOwner_iff (d : CutIndex A) {i j : Copy P}
    (hi : Nonempty (SafeParentChart.ParentMap d.invariant i.1))
    (hj : Nonempty (SafeParentChart.ParentMap d.invariant j.1))
    {x : M.Point i} {y : M.Point j} {u : N.Point i} {z : N.Point j}
    (he : N.colour i j u z = M.colour i j x y) :
    comparisonCopyOwner H P p N haN d i hi u = comparisonCopyOwner H P p N haN d j hj z ↔
      copyOwner H P M haM d i hi x = copyOwner H P M haM d j hj y := by
  exact (comparisonOwner_eq H P p N haN d ⟨⟨i,u⟩,hi⟩ ⟨⟨j,z⟩,hj⟩).trans
    ((read_transfer H P M N d he).trans (owner_eq H P M haM d ⟨⟨i,x⟩,hi⟩ ⟨⟨j,y⟩,hj⟩).symm)

/-- Real equality is also preserved and reflected by a matching colour. -/
theorem real_eq_transfer {i : Copy P} {x y : M.Point i} {u z : N.Point i}
    (he : N.colour i i u z = M.colour i i x y) : u = z ↔ x = y := by
  constructor
  · intro eq
    exact (M.identity_iff i x y).mp (he.symm.trans ((N.identity_iff i u z).mpr eq))
  · intro eq
    exact (N.identity_iff i u z).mp (he.trans ((M.identity_iff i x y).mpr eq))

/-- The action fixing a retained frame fixes each actual readout listed in it. -/
theorem retained_owner_fixed (d : CutIndex A) {i : Copy P}
    (hi : Nonempty (SafeParentChart.ParentMap d.invariant i.1))
    (x : M.Point i) (L : List (Entry H P M haM)) (g : Relabelling M.palette)
    (hg : (fixMixed H P M haM L).mem g)
    (hx : (.inr ⟨d,copyOwner H P M haM d i hi x⟩ : Entry H P M haM) ∈ L) :
    copyOwner H P M haM d i hi (g.forward i x) = copyOwner H P M haM d i hi x :=
  ((copyOwner H P M haM d i hi).equivariant g x).trans
    (fixed_owner_entry H P M haM L g hg d _ hx)

theorem retained_real_fixed {i : Copy P} (x : M.Point i) (L : List (Entry H P M haM))
    (g : Relabelling M.palette) (hg : (fixMixed H P M haM L).mem g)
    (hx : (.inl ⟨i,x⟩ : Entry H P M haM) ∈ L) : g.forward i x = x := by
  have h := hg (.inl ⟨i,x⟩) hx
  change (Sum.inl ⟨i,g.forward i x⟩ : Entry H P M haM) = .inl ⟨i,x⟩ at h
  exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2

/-- Independent repairs preserve and reflect equality of any two retained
    owner coordinates in the actual comparison witness. -/
theorem retained_owner_transfer (d : CutIndex A) {i j : Copy P}
    (hi : Nonempty (SafeParentChart.ParentMap d.invariant i.1))
    (hj : Nonempty (SafeParentChart.ParentMap d.invariant j.1))
    (x : M.Point i) (y : M.Point j) (u : N.Point i) (z : N.Point j)
    (L K : List (Entry H P M haM)) (g h : Relabelling M.palette)
    (hg : (fixMixed H P M haM L).mem g) (hh : (fixMixed H P M haM K).mem h)
    (hx : (.inr ⟨d,copyOwner H P M haM d i hi x⟩ : Entry H P M haM) ∈ L)
    (hy : (.inr ⟨d,copyOwner H P M haM d j hj y⟩ : Entry H P M haM) ∈ K)
    (he : N.colour i j u z = M.colour i j (g.forward i x) (h.forward j y)) :
    comparisonCopyOwner H P p N haN d i hi u = comparisonCopyOwner H P p N haN d j hj z ↔
      copyOwner H P M haM d i hi x = copyOwner H P M haM d j hj y := by
  rw [comparisonCopyOwner_iff H P p M N haM haN d hi hj he,
    retained_owner_fixed H P M haM d hi x L g hg hx,
    retained_owner_fixed H P M haM d hj y K h hh hy]

theorem retained_real_transfer {i : Copy P} (x y : M.Point i) (u z : N.Point i)
    (L K : List (Entry H P M haM)) (g h : Relabelling M.palette)
    (hg : (fixMixed H P M haM L).mem g) (hh : (fixMixed H P M haM K).mem h)
    (hx : (.inl ⟨i,x⟩ : Entry H P M haM) ∈ L)
    (hy : (.inl ⟨i,y⟩ : Entry H P M haM) ∈ K)
    (he : N.colour i i u z = M.colour i i (g.forward i x) (h.forward i y)) : u = z ↔ x = y := by
  rw [real_eq_transfer H P M N he,retained_real_fixed H P M haM x L g hg hx,
    retained_real_fixed H P M haM y K h hh hy]

end Owners
section Equivalence
open NativeSiteRecurrence (FixedSite record act pair_align)
open SiteCyclicDiagram (slot slots_finite)
variable {σ : Bool → Copy P}
variable {u : SiteCyclicDiagram.Site M.Point σ} {w : SiteCyclicDiagram.Site N.Point σ}
variable (E : Setoid (FixedSite M.palette u))

/-- Read a relation on the actual comparison sites via their complete
    two-site record, not by choosing a global embedding of the comparison. -/
def comparisonRel (a b : FixedSite N.palette w) : Prop :=
  ∃ x y : FixedSite M.palette u, record x y = record a b ∧ E.r x y

variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)
variable (hE : ∀ g : Relabelling M.palette, ∀ x y, E.r x y → E.r (act g x) (act g y))

include homM hE in
/-- Any matching ambient pair gives the same answer for the invariant relation. -/
theorem comparisonRel_iff {a b : FixedSite N.palette w} {x y : FixedSite M.palette u}
    (he : record x y = record a b) : comparisonRel H P M N E a b ↔ E.r x y := by
  constructor
  · rintro ⟨x',y',he',hh⟩
    obtain ⟨g,hx,hy⟩ := pair_align homM x' y' x y (he'.trans he.symm)
    exact hx ▸ hy ▸ hE g x' y' hh
  · exact fun h => ⟨x,y,he,h⟩

include haM haN in
/-- Simultaneous lifts of any finite family of comparison sites preserve their
    internal type and all ordered site records. -/
theorem comparison_lift_sites (hw : ∀ a b, SiteCyclicDiagram.Read N.palette w w a b =
    SiteCyclicDiagram.Read M.palette u u a b) {m : Nat} (z : Fin m → FixedSite N.palette w) :
    ∃ f : Fin m → FixedSite M.palette u, ∀ i j, record (f i) (f j) = record (z i) (z j) := by
  obtain ⟨g,_,hg⟩ := SafeBandRetainedTransfer.transfer_from M N (comparisonMask H P p)
    (exact_restriction H P p M N haM haN) (fun i => (z i).val)
  let f (i : Fin m) : FixedSite M.palette u := ⟨g i,fun a b =>
    (hg i i a b).trans (((z i).property a b).trans (hw a b))⟩
  exact ⟨f,fun i j => funext fun a => funext fun b => hg i j a b⟩

include haM haN homM hE in
/-- The comparison inherits a genuine equivalence from an invariant ambient
    equivalence. Transitivity uses a common lift of all three sites. -/
theorem comparisonRel_equivalence (hw : ∀ a b, SiteCyclicDiagram.Read N.palette w w a b =
    SiteCyclicDiagram.Read M.palette u u a b) :
    Equivalence (comparisonRel H P M N E (w := w)) := by
  constructor
  · intro a
    obtain ⟨f,hf⟩ := comparison_lift_sites H P p M N haM haN hw (fun _ : Fin 1 => a)
    exact ⟨f 0,f 0,hf 0 0,E.refl _⟩
  · intro a b hab
    let z : Fin 2 → FixedSite N.palette w := fun i => if i = 0 then a else b
    obtain ⟨f,hf⟩ := comparison_lift_sites H P p M N haM haN hw z
    have he₁ : record (f 0) (f 1) = record a b := hf 0 1
    have he₂ : record (f 1) (f 0) = record b a := hf 1 0
    exact (comparisonRel_iff H P M N E homM hE he₂).mpr
      (E.symm ((comparisonRel_iff H P M N E homM hE he₁).mp hab))
  · intro a b c hab hbc
    let z : Fin 3 → FixedSite N.palette w := fun i => if i = 0 then a else if i = 1 then b else c
    obtain ⟨f,hf⟩ := comparison_lift_sites H P p M N haM haN hw z
    have he₁ : record (f 0) (f 1) = record a b := hf 0 1
    have he₂ : record (f 1) (f 2) = record b c := hf 1 2
    have he₃ : record (f 0) (f 2) = record a c := hf 0 2
    exact (comparisonRel_iff H P M N E homM hE he₃).mpr
      (E.trans ((comparisonRel_iff H P M N E homM hE he₁).mp hab)
        ((comparisonRel_iff H P M N E homM hE he₂).mp hbc))

/-- This actual equivalence is on the full comparison site carrier. -/
def comparisonSetoid (hw : ∀ a b, SiteCyclicDiagram.Read N.palette w w a b =
    SiteCyclicDiagram.Read M.palette u u a b) : Setoid (FixedSite N.palette w) :=
  ⟨comparisonRel H P M N E,comparisonRel_equivalence H P p M N haM haN E homM hE hw⟩

theorem comparisonRel_invariant (g : Relabelling N.palette) (a b : FixedSite N.palette w)
    (h : comparisonRel H P M N E a b) : comparisonRel H P M N E (act g a) (act g b) := by
  obtain ⟨x,y,hxy,he⟩ := h
  exact ⟨x,y,hxy.trans (funext fun i => funext fun j => (g.preserves _ _ _ _).symm),he⟩

include homM hE in
/-- The exact pullback is usable for either the original or a saturated
    residual slice equivalence. -/
theorem comparisonSetoid_iff (hw : ∀ a b, SiteCyclicDiagram.Read N.palette w w a b =
    SiteCyclicDiagram.Read M.palette u u a b)
    {a b : FixedSite N.palette w} {x y : FixedSite M.palette u}
    (he : record x y = record a b) :
    (comparisonSetoid H P p M N haM haN E homM hE hw).r a b ↔ E.r x y :=
  comparisonRel_iff H P M N E homM hE he

theorem comparisonSetoid_invariant (hw : ∀ a b, SiteCyclicDiagram.Read N.palette w w a b =
    SiteCyclicDiagram.Read M.palette u u a b)
    (g : Relabelling N.palette) (a b : FixedSite N.palette w)
    (h : (comparisonSetoid H P p M N haM haN E homM hE hw).r a b) :
    (comparisonSetoid H P p M N haM haN E homM hE hw).r (act g a) (act g b) :=
  comparisonRel_invariant H P M N E g a b h

end Equivalence
end NspFormalization.ProjectedSupportComparisonWitness
