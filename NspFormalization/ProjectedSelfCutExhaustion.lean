import NspFormalization.ProjectedMixedAlgebraicity
import NspFormalization.HierarchicalSelfRankKit
import NspFormalization.HierarchicalSelfCuts

set_option maxHeartbeats 2000000

namespace NspFormalization.ProjectedSelfCutExhaustion
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalNormalization HierarchicalCopiedAge
open HierarchicalSelfRecurrence HierarchicalSelfRankKit CutGeometry
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Grouped Lift groupAssign grouped_finite)
open SafeBandRecurrence (Single slot display single_finite display_slot)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)

/-- Self pairs coincide either in their fine colour or at an erased rank. -/
def Same {s : S} (x y a b : X s) : Prop :=
  A.colour s s x y = A.colour s s a b ∨ ∃ k, H.Strict k x y ∧ H.Strict k a b

theorem same_symm {s : S} {x y a b : X s} (h : Same H x y a b) : Same H a b x y := by
  rcases h with h | ⟨k,hk,hl⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨k,hl,hk⟩

theorem same_trans {s : S} {x y a b u z : X s} (h : Same H x y a b) (h' : Same H a b u z) :
    Same H x y u z := by
  rcases h with h | ⟨k,hk,hl⟩ <;> rcases h' with h' | ⟨j,hj,hm⟩
  · exact Or.inl (h.trans h')
  · exact Or.inr ⟨j,(H.strict_fine h).mpr hj,hm⟩
  · exact Or.inr ⟨k,hk,(H.strict_fine h').mp hl⟩
  · have eq := H.strict_unique hl hj
    subst j
    exact Or.inr ⟨k,hk,hm⟩

/-- Every invariant original cut is unchanged by a self-rank edit. -/
theorem same_cut {s : S} {D : Setoid (X s)} (hD : ColourInvariant (A.colour s s) D)
    {x y a b : X s} (h : Same H x y a b) : D.r x y ↔ D.r a b := by
  rcases h with h | ⟨_,hk,hl⟩
  · exact hD _ _ _ _ h
  · exact HierarchicalSelfCuts.strict_cut_constant H hD hk hl

variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (c : Copy P)

/-- A normalized self label is independent of the chosen fine pair at its rank. -/
theorem same_good_project {x y a b : X c.1} (h : Same H x y a b)
    (hx : PairGood H (copyLabels P c) (copyLabels P c) x y)
    (ha : PairGood H (copyLabels P c) (copyLabels P c) a b) :
    pairProject H (copyLabels P c) (copyLabels P c) x y =
      pairProject H (copyLabels P c) (copyLabels P c) a b := by
  rcases h with h | ⟨k,hk,hl⟩
  · exact pairProject_fine H _ _ h
  · obtain ⟨D⟩ := safe_data H k hk
    rw [pairProject_hidden H (show H.Hidden k (copyLabels P c) (copyLabels P c) x y from ⟨hk,rfl⟩),
      pairProject_hidden H (show H.Hidden k (copyLabels P c) (copyLabels P c) a b from ⟨hl,rfl⟩)]
    exact congrArg Sum.inr ((D.profiles _ ((rank_allowed_iff H k x y).mpr hk) (hx.2 k ⟨hk,rfl⟩)).1.trans
      (D.profiles _ ((rank_allowed_iff H k a b).mpr hl) (ha.2 k ⟨hl,rfl⟩)).1.symm)

/-- The normalized projected colour of an arbitrary original self pair,
    specified by a good fine representative rather than a choice of one. -/
def Corresponds (x y : X c.1) (p : M.palette.Colour c c) : Prop :=
  ∃ a b : X c.1, Same H x y a b ∧ PairGood H (copyLabels P c) (copyLabels P c) a b ∧
    pairProject H (copyLabels P c) (copyLabels P c) a b = p

theorem corresponds_unique {x y : X c.1} {p q : M.palette.Colour c c}
    (hp : Corresponds H P M c x y p) (hq : Corresponds H P M c x y q) : p = q := by
  obtain ⟨a,b,ha,hgood,he⟩ := hp
  obtain ⟨u,z,hu,hgood',he'⟩ := hq
  exact he.symm.trans ((same_good_project H P c (same_trans H (same_symm H ha) hu) hgood hgood').trans he')

theorem corresponds_same {x y a b : X c.1} (h : Same H x y a b) {p : M.palette.Colour c c} :
    Corresponds H P M c x y p ↔ Corresponds H P M c a b p := by
  constructor
  · rintro ⟨u,z,hu,hg,he⟩
    exact ⟨u,z,same_trans H (same_symm H h) hu,hg,he⟩
  · rintro ⟨u,z,hu,hg,he⟩
    exact ⟨u,z,same_trans H h hu,hg,he⟩

variable (ha : ExactAge H P M)
include ha

/-- Normalize an entire one-copy display simultaneously. Every pair
    realizes the unique normalized label of its original fine pair. -/
theorem realize_display {I : Type v} [Finite I] (f : I → X c.1) :
    ∃ g : I → M.Point c, ∀ i j, Corresponds H P M c (f i) (f j) (M.colour c c (g i) (g j)) := by
  let w : Lift (X := X) P (Single c I) := fun d i => i.2.down.down.symm ▸ f i.1
  have hv : Valid H P w := by
    rintro ⟨s,⟨b,i,⟨⟨hi⟩⟩⟩⟩ ⟨t,⟨d,j,⟨⟨hj⟩⟩⟩⟩ k _ hlt
    cases hi
    cases hj
    exact (lt_irrefl _ hlt).elim
  obtain ⟨z,hz,hed,hm,_⟩ := normalize_retains H (groupLabel H P) (grouped_finite P (single_finite c I)) (groupAssign P w) hv
  let w' : Lift (X := X) P (Single c I) := fun d i => z d.1 ⟨d.2,i⟩
  obtain ⟨g,hg⟩ := realize_assignment H P M ha (single_finite c I) w' hz hm
  have hgood := (good_iff H P w').mp ⟨hz,hm⟩
  refine ⟨fun i => g c (slot c i),fun i j => ?_⟩
  refine ⟨w' c (slot c i),w' c (slot c j),?_,hgood c c (slot c i) (slot c j),(hg c c (slot c i) (slot c j)).symm⟩
  let ei (i : I) : Sigma (Grouped P (Single c I)) := ⟨c.1,⟨c.2,slot c i⟩⟩
  rcases hed (ei i) (ei j) with he | ⟨k,hk,hz'⟩
  · exact Or.inl he
  · exact Or.inr ⟨k,hk.1,hz'⟩

/-- Conversely each finite actual projected display has a simultaneous good
    original lift. -/
theorem lift_display {I : Type v} [Finite I] (g : I → M.Point c) :
    ∃ f : I → X c.1, ∀ i j, Corresponds H P M c (f i) (f j) (M.colour c c (g i) (g j)) := by
  obtain ⟨f,hv,hm,hf⟩ := lift_assignment H P M ha (single_finite c I) (display g)
  have hg := (good_iff H P f).mp ⟨hv,hm⟩
  refine ⟨fun i => f c (slot c i),fun i j => ?_⟩
  refine ⟨f c (slot c i),f c (slot c j),Or.inl rfl,hg c c (slot c i) (slot c j),?_⟩
  simpa only [display_slot] using hf c c (slot c i) (slot c j)

/-- Pull a projected equivalence back to original pairs. -/
def Pull (E : Setoid (M.Point c)) (x y : X c.1) : Prop :=
  ∃ a b : M.Point c, Corresponds H P M c x y (M.colour c c a b) ∧ E.r a b

omit ha in
theorem pull_iff {E : Setoid (M.Point c)} (hE : ColourInvariant (M.colour c c) E)
    {x y : X c.1} {a b : M.Point c} (he : Corresponds H P M c x y (M.colour c c a b)) :
    Pull H P M c E x y ↔ E.r a b := by
  constructor
  · rintro ⟨u,z,hu,hr⟩
    exact (hE _ _ _ _ (corresponds_unique H P M c hu he)).mp hr
  · exact fun hr => ⟨a,b,he,hr⟩

theorem pull_equivalence {E : Setoid (M.Point c)} (hE : ColourInvariant (M.colour c c) E) :
    Equivalence (Pull H P M c E) := by
  constructor
  · intro x
    let I := ULift.{v} Unit
    obtain ⟨g,hg⟩ := realize_display H P M c ha (fun _ : I => x)
    exact ⟨g ⟨()⟩,g ⟨()⟩,hg ⟨()⟩ ⟨()⟩,E.iseqv.refl _⟩
  · intro x y h
    let I := ULift.{v} Bool
    obtain ⟨g,hg⟩ := realize_display H P M c ha (fun i : I => if i.down then x else y)
    have hp : Corresponds H P M c x y (M.colour c c (g ⟨true⟩) (g ⟨false⟩)) := by simpa using hg ⟨true⟩ ⟨false⟩
    have hq : Corresponds H P M c y x (M.colour c c (g ⟨false⟩) (g ⟨true⟩)) := by simpa using hg ⟨false⟩ ⟨true⟩
    exact (pull_iff H P M c hE hq).mpr (E.iseqv.symm ((pull_iff H P M c hE hp).mp h))
  · intro x y z h h'
    let I := ULift.{v} (Fin 3)
    obtain ⟨g,hg⟩ := realize_display H P M c ha (fun i : I => if i.down = 0 then x else if i.down = 1 then y else z)
    have hp : Corresponds H P M c x y (M.colour c c (g ⟨0⟩) (g ⟨1⟩)) := by simpa using hg ⟨0⟩ ⟨1⟩
    have hq : Corresponds H P M c y z (M.colour c c (g ⟨1⟩) (g ⟨2⟩)) := by simpa using hg ⟨1⟩ ⟨2⟩
    have hr : Corresponds H P M c x z (M.colour c c (g ⟨0⟩) (g ⟨2⟩)) := by simpa using hg ⟨0⟩ ⟨2⟩
    exact (pull_iff H P M c hE hr).mpr (E.iseqv.trans ((pull_iff H P M c hE hp).mp h) ((pull_iff H P M c hE hq).mp h'))

/-- No invariant equivalence on a copied sort escapes the original cuts. -/
def pullSetoid (E : Setoid (M.Point c)) (hE : ColourInvariant (M.colour c c) E) : Setoid (X c.1) :=
  ⟨Pull H P M c E,pull_equivalence H P M c ha hE⟩

theorem pull_invariant (E : Setoid (M.Point c)) (hE : ColourInvariant (M.colour c c) E) :
    ColourInvariant (A.colour c.1 c.1) (pullSetoid H P M c ha E hE) := by
  intro x y a b he
  change Pull H P M c E x y ↔ Pull H P M c E a b
  constructor
  · rintro ⟨u,z,hu,hr⟩
    exact ⟨u,z,(corresponds_same H P M c (Or.inl he)).mp hu,hr⟩
  · rintro ⟨u,z,hu,hr⟩
    exact ⟨u,z,(corresponds_same H P M c (Or.inl he)).mpr hu,hr⟩

/-- The invariant equivalence of the projected sort is exactly the readout
    of the pulled back original invariant cut. -/
theorem pull_read (E : Setoid (M.Point c)) (hE : ColourInvariant (M.colour c c) E)
    (a b : M.Point c) :
    HierarchicalSelfCuts.Read H P M c (M.colour c c) (pullSetoid H P M c ha E hE) a b ↔ E.r a b := by
  let I := ULift.{v} Bool
  obtain ⟨f,hv,hm,hf⟩ := lift_assignment H P M ha (single_finite c I) (display (fun i : I => if i.down then a else b))
  let u := slot c (⟨true⟩ : I)
  let z := slot c (⟨false⟩ : I)
  have hgood := (good_iff H P f).mp ⟨hv,hm⟩
  have he : pairProject H (copyLabels P c) (copyLabels P c) (f c u) (f c z) = M.colour c c a b := by
    simpa only [u,z,display_slot,↓reduceIte,Bool.false_eq_true] using hf c c u z
  have hc : Corresponds H P M c (f c u) (f c z) (M.colour c c a b) :=
    ⟨f c u,f c z,Or.inl rfl,hgood c c u z,he⟩
  exact (HierarchicalSelfCuts.read_iff H P M c (M.colour c c) (pull_invariant H P M c ha E hE) he).trans
    (pull_iff H P M c hE hc)

omit ha in
/-- The original cut is readable on a normalized label even if the input
    pair has not been normalized. -/
theorem corresponds_read_iff {D : Setoid (X c.1)}
    (hD : ColourInvariant (A.colour c.1 c.1) D)
    {x y : X c.1} {a b : M.Point c} (he : Corresponds H P M c x y (M.colour c c a b)) :
    HierarchicalSelfCuts.Read H P M c (M.colour c c) D a b ↔ D.r x y := by
  obtain ⟨u,z,hu,hg,hp⟩ := he
  exact (HierarchicalSelfCuts.read_iff H P M c (M.colour c c) hD hp).trans
    (same_cut H hD hu).symm

/-- Every original invariant cut gives a genuine projected invariant cut. -/
def pushSetoid (D : Setoid (X c.1)) (hD : ColourInvariant (A.colour c.1 c.1) D) : Setoid (M.Point c) :=
  HierarchicalSelfCuts.readSetoid H P M c (M.colour c c) D hD
    (HierarchicalSelfCuts.localLifts_of_triangles H P M c (M.colour c c) ha (fun i j k => ⟨i,j,k,rfl,rfl,rfl⟩))
    (fun i => (M.identity_iff c i i).mpr rfl) (fun i j => M.palette.colour_converse c c i j)

theorem push_invariant (D : Setoid (X c.1)) (hD : ColourInvariant (A.colour c.1 c.1) D) :
    ColourInvariant (M.colour c c) (pushSetoid H P M c ha D hD) := by
  intro x y a b he
  change (∃ u z : X c.1, pairProject H (copyLabels P c) (copyLabels P c) u z = M.colour c c x y ∧ D.r u z) ↔
    (∃ u z : X c.1, pairProject H (copyLabels P c) (copyLabels P c) u z = M.colour c c a b ∧ D.r u z)
  rw [he]

/-- Reading a pulled-back equivalence recovers the original projected equivalence. -/
theorem push_pull (E : Setoid (M.Point c)) (hE : ColourInvariant (M.colour c c) E) :
    pushSetoid H P M c ha (pullSetoid H P M c ha E hE) (pull_invariant H P M c ha E hE) = E := by
  ext a b
  exact pull_read H P M c ha E hE a b

/-- Pulling a readout back recovers the original cut, including on fine
    pairs whose initial exterior profiles were not maximal. -/
theorem pull_push (D : Setoid (X c.1)) (hD : ColourInvariant (A.colour c.1 c.1) D) :
    pullSetoid H P M c ha (pushSetoid H P M c ha D hD) (push_invariant H P M c ha D hD) = D := by
  ext x y
  let I := ULift.{v} Bool
  obtain ⟨g,hg⟩ := realize_display H P M c ha (fun i : I => if i.down then x else y)
  have he : Corresponds H P M c x y (M.colour c c (g ⟨true⟩) (g ⟨false⟩)) := by simpa using hg ⟨true⟩ ⟨false⟩
  exact (pull_iff H P M c (push_invariant H P M c ha D hD) he).trans
    (corresponds_read_iff H P M c hD he)

/-- The correspondence preserves and reflects refinement; in particular no
    extra intermediate invariant cut can appear in the copied sort. -/
theorem push_refines_iff (D F : Setoid (X c.1))
    (hD : ColourInvariant (A.colour c.1 c.1) D) (hF : ColourInvariant (A.colour c.1 c.1) F) :
    Refines (pushSetoid H P M c ha D hD) (pushSetoid H P M c ha F hF) ↔ Refines D F := by
  constructor
  · intro h x y hxy
    let I := ULift.{v} Bool
    obtain ⟨g,hg⟩ := realize_display H P M c ha (fun i : I => if i.down then x else y)
    have he : Corresponds H P M c x y (M.colour c c (g ⟨true⟩) (g ⟨false⟩)) := by simpa using hg ⟨true⟩ ⟨false⟩
    exact (corresponds_read_iff H P M c hF he).mp (h _ _ ((corresponds_read_iff H P M c hD he).mpr hxy))
  · intro h a b hab
    exact HierarchicalSelfCuts.read_refines H P M c (M.colour c c) h a b hab

/-- The original and projected colour-invariant setoids are in bijection. -/
noncomputable def cutEquiv :
    {D : Setoid (X c.1) // ColourInvariant (A.colour c.1 c.1) D} ≃
    {E : Setoid (M.Point c) // ColourInvariant (M.colour c c) E} where
  toFun D := ⟨pushSetoid H P M c ha D.val D.property,push_invariant H P M c ha D.val D.property⟩
  invFun E := ⟨pullSetoid H P M c ha E.val E.property,pull_invariant H P M c ha E.val E.property⟩
  left_inv D := Subtype.ext (pull_push H P M c ha D.val D.property)
  right_inv E := Subtype.ext (push_pull H P M c ha E.val E.property)

end NspFormalization.ProjectedSelfCutExhaustion
