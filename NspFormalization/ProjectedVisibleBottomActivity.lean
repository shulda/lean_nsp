import NspFormalization.ProjectedPacketUniformMinority
import NspFormalization.ProjectedSelfCutExhaustion
import NspFormalization.ProjectedComparisonBottomRead

set_option maxHeartbeats 2000000

namespace NspFormalization.ProjectedVisibleBottomActivity
noncomputable section
open BinaryExtraction CutGeometry PacketSwaps NativeBottomFamily Cslib.Complexity
open AgeExtensionSchedule TopCuts HierarchicalProjectionReadout HierarchicalCopiedAge
open ProjectedSelfCutExhaustion HierarchicalRankCoverage
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels copy_finite projected_finite)
universe v u

/-- Two-point classes are determined by the actual two- and three-point
    diagrams and point transitivity. -/
private theorem twoPoint_transfer {U V : Type v} {K : Type u}
    {D : Setoid U} {E : Setoid V} {col : V → V → K}
    (inv : ColourInvariant col E) (align : PointAlign col)
    (forward : ∀ a b : U, ∃ x y : V, (D.r a b ↔ (E).r x y) ∧ (a = b ↔ x = y))
    (backward : ∀ x y z : V, ∃ a b c : U,
      ((E).r x y ↔ D.r a b) ∧ ((E).r x z ↔ D.r a c) ∧
      (x = y ↔ a = b) ∧ (x = z ↔ a = c) ∧ (y = z ↔ b = c))
    (hD : TwoPointClasses (X := fun _ : Unit => U) (s := ()) D) :
    TwoPointClasses (X := fun _ : Unit => V) (s := ()) E := by
  intro x
  obtain ⟨a,_,_,_,_,_,_,_⟩ := backward x x x
  obtain ⟨b,hab,hne,_⟩ := hD a
  obtain ⟨u,w,hew,heq⟩ := forward a b
  obtain ⟨g,hg,hcol⟩ := align u x
  let y := g w
  have hxy : (E).r x y := by
    rw [← hg]
    exact (inv _ _ _ _ (hcol u w)).mpr (hew.mp hab)
  have hy : y ≠ x := by
    intro h
    apply hne
    exact (heq.mpr (g.injective (hg.trans h.symm))).symm
  refine ⟨y,hxy,hy,?_⟩
  intro z hz
  obtain ⟨p,q,r,hpq,hpr,he₁,he₂,he₃⟩ := backward x y z
  obtain ⟨t,_,_,ht⟩ := hD p
  rcases ht q (hpq.mp hxy) with he | he
  · exact (hy ((he₁.mpr he.symm).symm)).elim
  · rcases ht r (hpr.mp hz) with h | h
    · exact Or.inl (he₂.mpr h.symm).symm
    · exact Or.inr (he₃.mpr (he.trans h.symm)).symm

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)
variable (c : Copy P)

/-- A normalized self-colour retains equality, not just owner equality. -/
theorem corresponds_eq {x y : X c.1} {a b : M.Point c}
    (he : Corresponds H P M c x y (M.colour c c a b)) : x = y ↔ a = b := by
  obtain ⟨u,z,hs,_,hc⟩ := he
  have hh := same_cut H (ProjectedSupportCutRepresentatives.bottom A c.1).property hs
  change (x = y ↔ u = z) at hh
  exact hh.trans ((pairProject_identity H _ _ u z).symm.trans
    (by rw [hc]; exact M.identity_iff c a b))

include ha in
/-- Normalization and lifting preserve finite cardinal bounds in both
    directions, hence infinitude as well. -/
theorem finite_iff : Finite (X c.1) ↔ Finite (M.Point c) := by
  constructor
  · exact ProjectedMixedAlgebraicity.finite_copy H P M ha c
  · intro hfin
    classical
    by_contra hn
    let : Infinite (X c.1) := not_finite_iff_infinite.mp hn
    let : Finite (M.Point c) := hfin
    let : Fintype (M.Point c) := Fintype.ofFinite _
    let I := ULift.{v} (Fin (Fintype.card (M.Point c) + 1))
    let g (i : I) := Infinite.natEmbedding (X c.1) i.down.val
    have hg : Function.Injective g := fun i j he => ULift.ext (Fin.ext ((Infinite.natEmbedding (X c.1)).injective he))
    obtain ⟨f,hf⟩ := realize_display H P M c ha g
    have hinj : Function.Injective f := fun i j he => hg ((corresponds_eq H P M c (hf i j)).mpr he)
    have le := Fintype.card_le_of_injective f hinj
    have he : Fintype.card I = Fintype.card (M.Point c) + 1 := by simp [I]
    omega

variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)
variable (D : Setoid (X c.1)) (hD : ColourInvariant (A.colour c.1 c.1) D)
local notation "E" => pushSetoid H P M c ha D hD

include ha in
theorem push_read {a b : X c.1} {x y : M.Point c}
    (he : pairProject H (copyLabels P c) (copyLabels P c) a b = M.colour c c x y) :
    (E).r x y ↔ D.r a b := HierarchicalSelfCuts.read_iff H P M c (M.colour c c) hD he

include ha homM in
/-- The selected matching property is preserved and reflected by the full
    copied palette; this uses simultaneous displays, not separate pair lifts. -/
theorem twoPoint_iff : TwoPointClasses D ↔ TwoPointClasses E := by
  classical
  have forth (a b z : X c.1) : ∃ x y w : M.Point c,
      (D.r a b ↔ (E).r x y) ∧ (D.r a z ↔ (E).r x w) ∧
      (a = b ↔ x = y) ∧ (a = z ↔ x = w) ∧ (b = z ↔ y = w) := by
    let I := ULift.{v} (Fin 3)
    let f (i : I) := if i.down = 0 then a else if i.down = 1 then b else z
    obtain ⟨g,hg⟩ := realize_display H P M c ha f
    have h01 : Corresponds H P M c a b (M.colour c c (g ⟨0⟩) (g ⟨1⟩)) := by simpa [f] using hg ⟨0⟩ ⟨1⟩
    have h02 : Corresponds H P M c a z (M.colour c c (g ⟨0⟩) (g ⟨2⟩)) := by simpa [f] using hg ⟨0⟩ ⟨2⟩
    have h12 : Corresponds H P M c b z (M.colour c c (g ⟨1⟩) (g ⟨2⟩)) := by simpa [f] using hg ⟨1⟩ ⟨2⟩
    exact ⟨g ⟨0⟩,g ⟨1⟩,g ⟨2⟩,(corresponds_read_iff H P M c hD h01).symm,
      (corresponds_read_iff H P M c hD h02).symm,corresponds_eq H P M c h01,
      corresponds_eq H P M c h02,corresponds_eq H P M c h12⟩
  have back (x y w : M.Point c) : ∃ a b z : X c.1,
      ((E).r x y ↔ D.r a b) ∧ ((E).r x w ↔ D.r a z) ∧
      (x = y ↔ a = b) ∧ (x = w ↔ a = z) ∧ (y = w ↔ b = z) := by
    let I := ULift.{v} (Fin 3)
    let f (i : I) := if i.down = 0 then x else if i.down = 1 then y else w
    obtain ⟨g,hg⟩ := lift_display H P M c ha f
    have h01 : Corresponds H P M c (g ⟨0⟩) (g ⟨1⟩) (M.colour c c x y) := by simpa [f] using hg ⟨0⟩ ⟨1⟩
    have h02 : Corresponds H P M c (g ⟨0⟩) (g ⟨2⟩) (M.colour c c x w) := by simpa [f] using hg ⟨0⟩ ⟨2⟩
    have h12 : Corresponds H P M c (g ⟨1⟩) (g ⟨2⟩) (M.colour c c y w) := by simpa [f] using hg ⟨1⟩ ⟨2⟩
    exact ⟨g ⟨0⟩,g ⟨1⟩,g ⟨2⟩,corresponds_read_iff H P M c hD h01,
      corresponds_read_iff H P M c hD h02,(corresponds_eq H P M c h01).symm,
      (corresponds_eq H P M c h02).symm,(corresponds_eq H P M c h12).symm⟩
  constructor
  · apply twoPoint_transfer (push_invariant H P M c ha D hD) (BinarySections.pointAlign_of_homogeneous homM c) _ back
    intro a b
    obtain ⟨x,y,_,he,_,heq,_,_⟩ := forth a b b
    exact ⟨x,y,he,heq⟩
  · apply twoPoint_transfer hD (BinarySections.pointAlign_of_homogeneous hom c.1) _ forth
    intro x y
    obtain ⟨a,b,_,he,_,heq,_,_⟩ := back x y y
    exact ⟨a,b,he,heq⟩

include ha in
/-- The identity cut is preserved exactly, also on an empty sort. -/
theorem push_identity (h : ∀ x y, D.r x y ↔ x = y) (x y : M.Point c) : (E).r x y ↔ x = y := by
  let I := ULift.{v} Bool
  let f (i : I) := if i.down then x else y
  obtain ⟨g,hg⟩ := lift_display H P M c ha f
  have he : Corresponds H P M c (g ⟨true⟩) (g ⟨false⟩) (M.colour c c x y) := by simpa [f] using hg ⟨true⟩ ⟨false⟩
  exact (corresponds_read_iff H P M c hD he).trans ((h _ _).trans (corresponds_eq H P M c he))

include ha in
theorem push_universal (h : ∀ x y, D.r x y) (x y : M.Point c) : (E).r x y := by
  let I := ULift.{v} Bool
  let f (i : I) := if i.down then x else y
  obtain ⟨g,hg⟩ := lift_display H P M c ha f
  have he : Corresponds H P M c (g ⟨true⟩) (g ⟨false⟩) (M.colour c c x y) := by simpa [f] using hg ⟨true⟩ ⟨false⟩
  exact (corresponds_read_iff H P M c hD he).mpr (h _ _)

section Selected
local instance copiedSortFinite : Finite (Copy P) := copy_finite P
local instance copiedColourFinite (d e : Copy P) : Finite (M.palette.Colour d e) := projected_finite d.1 e.1
variable (hnoM : ¬ NPHard (StandardNetwork.encoding M.palette) (StandardNetwork.problem M.palette))

include ha homM in
/-- The selected original bottom cut reads exactly as the selected copied
    bottom, including the finite, empty, identity and matching cases. -/
theorem selected_eq :
    pushSetoid H P M c ha (chooseData c.1 hom nonhard).cut (chooseData c.1 hom nonhard).invariant =
      (chooseData c homM hnoM).cut := by
  classical
  let O := chooseData c.1 hom nonhard
  let Q := chooseData c homM hnoM
  let R := pushSetoid H P M c ha O.cut O.invariant
  change R = Q.cut
  apply Setoid.ext
  intro x y
  by_cases hfin : Finite (X c.1)
  · have hfinM := (finite_iff H P M ha c).mp hfin
    have ho (a b : X c.1) : O.cut.r a b := by
      let : Subsingleton O.carrier := O.small hfin
      exact (O.kernel a b).mpr (Subsingleton.elim _ _)
    have hq : Q.cut.r x y := by
      let : Subsingleton Q.carrier := Q.small hfinM
      exact (Q.kernel x y).mpr (Subsingleton.elim _ _)
    exact ⟨fun _ => hq,fun _ => push_universal H P M ha c O.cut O.invariant ho x y⟩
  · have hi : Infinite (X c.1) := not_finite_iff_infinite.mp hfin
    have hiM : Infinite (M.Point c) := not_finite_iff_infinite.mp
      (fun h => hfin ((finite_iff H P M ha c).mpr h))
    constructor
    · intro hr
      rcases O.bottom hi with ht | ⟨he,_⟩
      · exact Q.floor R (push_invariant H P M c ha O.cut O.invariant)
          ((twoPoint_iff H P M ha c homM O.cut O.invariant).mp ht) x y hr
      · have hxy := (push_identity H P M ha c O.cut O.invariant he x y).mp hr
        subst y
        exact Q.cut.iseqv.refl x
    · intro hq
      rcases Q.bottom hiM with ht | ⟨he,_⟩
      · let F := pullSetoid H P M c ha Q.cut Q.invariant
        have hF := pull_invariant H P M c ha Q.cut Q.invariant
        have heq : pushSetoid H P M c ha F hF = Q.cut := push_pull H P M c ha Q.cut Q.invariant
        have htwo : TwoPointClasses F := (twoPoint_iff H P M ha c homM F hF).mpr (heq.symm ▸ ht)
        have hrf := O.floor F hF htwo
        apply (push_refines_iff H P M c ha F O.cut hF O.invariant).mpr hrf x y
        rwa [heq]
      · have hxy := (he x y).mp hq
        subst y
        exact R.iseqv.refl x

include ha homM in
theorem selected_read {a b : X c.1} {x y : M.Point c}
    (he : pairProject H (copyLabels P c) (copyLabels P c) a b = M.colour c c x y) :
    (chooseData c homM hnoM).cut.r x y ↔ (chooseData c.1 hom nonhard).cut.r a b := by
  rw [← selected_eq H P M ha c homM hnoM]
  exact push_read H P M ha c _ _ he

end Selected
end
end NspFormalization.ProjectedVisibleBottomActivity
