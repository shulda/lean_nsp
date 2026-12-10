import NspFormalization.ProjectedSupportInitialReads
import NspFormalization.NativeBottomFamily

set_option maxHeartbeats 3000000

namespace NspFormalization.ProjectedComparisonBottomRead
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge
open ProjectedComparisonMasks ProjectedComparisonLimit ProjectedComparisonCuts
open ProjectedSupportCutRepresentatives ProjectedSelfCutExhaustion HierarchicalSelfRankKit
open SafeBandCorrespondence CutGeometry TopCuts RankTransversal CoordinateForest
open PacketSwaps
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels copy_finite projected_finite)
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n) {c e : Copy P} (p : Site H P c e)
variable (M N : Model.{0,v,0} (copyLanguage P A)) (d : Copy P)
variable (haM : ExactAge H P M) (haN : ExactComparisonAge H P p N)

private theorem third {Y : Type v} [Infinite Y] (a b : Y) : ∃ c, c ≠ a ∧ c ≠ b := by
  classical
  by_contra hn
  have h (x : Y) : x = a ∨ x = b := by
    by_contra hx
    exact hn ⟨x,fun h => hx (Or.inl h),fun h => hx (Or.inr h)⟩
  let f (x : Y) : Bool := decide (x = a)
  have hf : Function.Injective f := by
    intro x y he
    by_cases hx : x = a
    · have hy : y = a := of_decide_eq_true (by simpa [f,hx] using he.symm)
      exact hx.trans hy.symm
    · have hy : y ≠ a := by intro hy; exact hx (of_decide_eq_true (by simpa [f,hy] using he))
      exact ((h x).resolve_left hx).trans ((h y).resolve_left hy).symm
  exact Infinite.not_finite (Finite.of_injective f hf)

omit [∀ s, Countable (X s)] in
include hom nonhard in
/-- Three distinct lower classes in an actual above-floor adjacent section. -/
theorem third_class {s : S} {D E : Setoid (X s)} (h : Adjacent (A := A) D E)
    (floor : AboveFloor A s D) {x y : X s} (hxy : E.r x y) :
    ∃ z, E.r x z ∧ ¬ D.r x z ∧ ¬ D.r y z := by
  let : Infinite (Quotient (lowerCut h.upper x D)) := quotient_infinite hom nonhard h x floor
  let a := basePoint h.upper x
  let b := ofClass h.upper x ⟨y,hxy⟩
  obtain ⟨q,hqa,hqb⟩ := third (Quotient.mk (lowerCut h.upper x D) a) (Quotient.mk (lowerCut h.upper x D) b)
  obtain ⟨z,rfl⟩ := Quotient.mk_surjective q
  exact ⟨z.val,in_class z,fun hz => hqa (Quotient.sound (D.iseqv.symm hz)),
    fun hz => hqb (Quotient.sound (D.iseqv.symm hz))⟩

/-- Normalized correspondence preserves literal equality. -/
theorem corresponds_eq {x y : X d.1} {a b : N.Point d}
    (he : Corresponds H P N d x y (N.colour d d a b)) : x = y ↔ a = b := by
  obtain ⟨u,z,hs,_,hc⟩ := he
  have hh := same_cut H (bottom A d.1).property hs
  change (x = y ↔ u = z) at hh
  exact hh.trans ((pairProject_identity H _ _ u z).symm.trans
    (by rw [hc]; exact N.identity_iff d a b))

/-- An allowed non-bottom interval contains only allowed strict pairs at
    that interval: any forbidden pair deletes the entire adjacent rank. -/
theorem allowed_interval {D E : Setoid (X d.1)} (h : Adjacent (A := A) D E)
    {x y : X d.1} (hxy : E.r x y) (hn : ¬ D.r x y) (ha : SelfAllowed H P p d x y)
    {a b : X d.1} (hab : E.r a b) (hnb : ¬ D.r a b) : SelfAllowed H P p d a b := by
  by_contra hbad
  obtain ⟨k,ht,hk⟩ := interval_deleted_of_pair H P p d h hab hnb hbad
  exact ha k ht ((hk x y).mpr ⟨hxy,hn⟩)

/-- Every surviving pair outside a chosen bottom cut belongs to an actual
    three-point permitted display, with all pairs at its adjacent rank. -/
theorem external_three_fine (B F : Cut (A := A) d.1) (floor : AboveFloor A d.1 B.val)
    {x y : X d.1} (hF : F.val.r x y) (hB : ¬ B.val.r x y) (ha : SelfAllowed H P p d x y) :
    ∃ f : Fin 3 → X d.1, (∀ i j, SelfAllowed H P p d (f i) (f j)) ∧
      (∀ i j, F.val.r (f i) (f j)) ∧ ∀ i j, i ≠ j → ¬ B.val.r (f i) (f j) := by
  classical
  obtain ⟨D,E,h,hBD,hxy,hn⟩ := ExteriorRankMenu.adjacent_of_pair
    (fun D E hD hE => StandardNonhard.comparable nonhard hom D E hD hE) B.property hB
  have floorD : AboveFloor A d.1 D := fun G hG htwo a b hab => hBD a b (floor G hG htwo a b hab)
  have hEF : Refines E F.val := by
    by_contra hnef
    have hFE := (StandardNonhard.comparable nonhard hom E F.val h.upper F.property).resolve_left hnef
    exact hn (h.maximal F.val F.property hFE hnef x y hF)
  obtain ⟨z,hxz,hnxz,hnyz⟩ := third_class (hom := hom) (nonhard := nonhard) h floorD hxy
  let f : Fin 3 → X d.1 := fun i => if i = 0 then x else if i = 1 then y else z
  have hpair (i j : Fin 3) : E.r (f i) (f j) := by
    have hi (k : Fin 3) : E.r x (f k) := by
      fin_cases k <;> simp [f,hxy,hxz]
    exact E.iseqv.trans (E.iseqv.symm (hi i)) (hi j)
  have hsep (i j : Fin 3) (hne : i ≠ j) : ¬ D.r (f i) (f j) := by
    fin_cases i <;> fin_cases j <;> simp [f] at hne ⊢
    · exact hn
    · exact hnxz
    · exact fun hz => hn (D.iseqv.symm hz)
    · exact hnyz
    · exact fun hz => hnxz (D.iseqv.symm hz)
    · exact fun hz => hnyz (D.iseqv.symm hz)
  refine ⟨f,fun i j => ?_,fun i j => hEF _ _ (hpair i j),fun i j he hb => hsep i j he (hBD _ _ hb)⟩
  by_cases he : i = j
  · subst j; exact (fineAllowed_diag H P p (i := d) (f i)).1
  · exact allowed_interval H P p d h hxy hn ha (hpair i j) (hsep i j he)

include haN in
/-- An actual comparison pair lifts to a surviving original pair. -/
theorem lift_pair (a b : N.Point d) : ∃ x y : X d.1,
    SelfAllowed H P p d x y ∧ Corresponds H P N d x y (N.colour d d a b) := by
  let f (i : ULift.{v} Bool) := if i.down then a else b
  obtain ⟨g,hg,hcol⟩ := lift_allowed H P p N d haN f
  exact ⟨g ⟨true⟩,g ⟨false⟩,hg _ _,hcol ⟨true⟩ ⟨false⟩⟩

include haM haN in
/-- An external pair in any inherited cut yields three distinct comparison
    points in the same cut. In particular thinning cannot turn an external
    adjacent section into a matching. -/
theorem external_three (hd : d = c ∨ d = e) (B F : Cut (A := A) d.1)
    (floor : AboveFloor A d.1 B.val) {a b : N.Point d}
    (hF : (read H P p M N haM haN d F).r a b)
    (hB : ¬ (read H P p M N haM haN d B).r a b) :
    ∃ g : Fin 3 → N.Point d, (∀ i j, (read H P p M N haM haN d F).r (g i) (g j)) ∧ Function.Injective g := by
  obtain ⟨x,y,ha,hcol⟩ := lift_pair H P p N d haN a b
  have hxy := (inherited_read H P p M N d haM haN F.property hcol).mp hF
  have hne := fun he => hB ((inherited_read H P p M N d haM haN B.property hcol).mpr he)
  obtain ⟨f,hf,hall,hsep⟩ := external_three_fine H P p d B F floor hxy hne ha
  obtain ⟨g,hg⟩ := realize_allowed H P p M N d haM haN hd (fun i : ULift.{v} (Fin 3) => f i.down)
    (fun i j => hf i.down j.down)
  refine ⟨fun i => g ⟨i⟩,fun i j => (inherited_read H P p M N d haM haN F.property (hg ⟨i⟩ ⟨j⟩)).mpr (hall i j),?_⟩
  intro i j he
  by_contra hn
  apply hsep i j hn
  have he' : f i = f j := (corresponds_eq H P N d (hg ⟨i⟩ ⟨j⟩)).mpr he
  rw [he']

/-- No thinning condition removes an original matching edge. -/
theorem matching_allowed (B : Cut (A := A) d.1) (two : TwoPointClasses B.val)
    {x y : X d.1} (hxy : B.val.r x y) : SelfAllowed H P p d x y := by
  intro k _ hstrict
  obtain ⟨K⟩ := cut_kit H k hstrict
  exact ((K.strict_iff x y).mp hstrict).2 (K.floor B.val B.property two x y hxy)

include haM haN in
/-- The matching itself survives, with exactly two real representatives in
    every actual comparison class. -/
theorem matching_survives (hd : d = c ∨ d = e)
    (hh : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette I)
    (B : Cut (A := A) d.1) (two : TwoPointClasses B.val) :
    TwoPointClasses (read H P p M N haM haN d B) := by
  classical
  let E := read H P p M N haM haN d B
  have hE := read_invariant H P p M N haM haN d B
  intro a
  obtain ⟨x,_,_,_⟩ := lift_pair H P p N d haN a a
  obtain ⟨y,hxy,hne,_⟩ := two x
  let f (i : ULift.{v} Bool) := if i.down then x else y
  have hf (i j : ULift.{v} Bool) : SelfAllowed H P p d (f i) (f j) := by
    apply matching_allowed H P p d B two
    rcases i with ⟨i⟩; rcases j with ⟨j⟩
    cases i <;> cases j <;> simp only [f,Bool.false_eq_true,ite_false,ite_true]
    · exact B.val.iseqv.refl _
    · exact B.val.iseqv.symm hxy
    · exact hxy
    · exact B.val.iseqv.refl _
  obtain ⟨g,hg⟩ := realize_allowed H P p M N d haM haN hd f hf
  have h₁ : E.r (g ⟨true⟩) (g ⟨false⟩) :=
    (inherited_read H P p M N d haM haN B.property (hg ⟨true⟩ ⟨false⟩)).mpr hxy
  have h₂ : g ⟨false⟩ ≠ g ⟨true⟩ := fun he => hne ((corresponds_eq H P N d (hg ⟨true⟩ ⟨false⟩)).mpr he.symm).symm
  obtain ⟨r,hr⟩ := sort_transitive (full_edge_transitive hh) d (g ⟨true⟩) a
  change r.forward d (g ⟨true⟩) = a at hr
  let b := r.forward d (g ⟨false⟩)
  have hab : E.r a b := by
    rw [← hr]
    exact (hE _ _ _ _ (r.preserves d d _ _).symm).mp h₁
  have hba : b ≠ a := by
    intro he
    apply h₂
    have he' : r.forward d (g ⟨false⟩) = r.forward d (g ⟨true⟩) := he.trans hr.symm
    simpa only [r.backward_forward] using congrArg (r.backward d) he'
  refine ⟨b,hab,hba,fun z hz => ?_⟩
  let G (i : ULift.{v} (Fin 3)) := if i.down = 0 then a else if i.down = 1 then b else z
  obtain ⟨F,_,hcol⟩ := lift_allowed H P p N d haN G
  let x := F ⟨0⟩
  let y := F ⟨1⟩
  let w := F ⟨2⟩
  have hxy : B.val.r x y := (inherited_read H P p M N d haM haN B.property (hcol ⟨0⟩ ⟨1⟩)).mp hab
  have hxw : B.val.r x w := (inherited_read H P p M N d haM haN B.property (hcol ⟨0⟩ ⟨2⟩)).mp hz
  have hyx : y ≠ x := fun he => hba ((corresponds_eq H P N d (hcol ⟨0⟩ ⟨1⟩)).mp he.symm).symm
  obtain ⟨m,_,_,cover⟩ := two x
  have hym : y = m := (cover y hxy).resolve_left hyx
  rcases cover w hxw with he | he
  · exact Or.inl ((corresponds_eq H P N d (hcol ⟨0⟩ ⟨2⟩)).mp he.symm).symm
  · exact Or.inr ((corresponds_eq H P N d (hcol ⟨1⟩ ⟨2⟩)).mp (hym.trans he.symm)).symm

include haN in
/-- An original finite sort cannot acquire infinitely many points in a
    comparison, since a simultaneous three-point lift preserves equality. -/
theorem finite_comparison [Finite (X d.1)] : Finite (N.Point d) := by
  classical
  by_contra hn
  let : Infinite (N.Point d) := not_finite_iff_infinite.mp hn
  let g (i : ULift.{v} (Fin 3)) := Infinite.natEmbedding (N.Point d) i.down.val
  obtain ⟨f,_,hcol⟩ := lift_allowed H P p N d haN g
  rcases StandardNonhard.finite_no_three nonhard hom d.1 (f ⟨0⟩) (f ⟨1⟩) (f ⟨2⟩) with he | he | he
  · exact (by decide : (0 : Nat) ≠ 1) ((Infinite.natEmbedding (N.Point d)).injective ((corresponds_eq H P N d (hcol ⟨0⟩ ⟨1⟩)).mp he))
  · exact (by decide : (0 : Nat) ≠ 2) ((Infinite.natEmbedding (N.Point d)).injective ((corresponds_eq H P N d (hcol ⟨0⟩ ⟨2⟩)).mp he))
  · exact (by decide : (1 : Nat) ≠ 2) ((Infinite.natEmbedding (N.Point d)).injective ((corresponds_eq H P N d (hcol ⟨1⟩ ⟨2⟩)).mp he))

private theorem no_three_matching {Y : Type v} {E : Setoid Y} (two : TwoPointClasses (X := fun _ : Unit => Y) (s := ()) E)
    (g : Fin 3 → Y) (hg : Function.Injective g) (he : ∀ i j, E.r (g i) (g j)) : False := by
  obtain ⟨m,_,_,cover⟩ := two (g 0)
  have h1 := (cover (g 1) (he 0 1)).resolve_left (fun h => (by decide : (1 : Fin 3) ≠ 0) (hg h))
  have h2 := (cover (g 2) (he 0 2)).resolve_left (fun h => (by decide : (2 : Fin 3) ≠ 0) (hg h))
  exact (by decide : (1 : Fin 3) ≠ 2) (hg (h1.trans h2.symm))

section Bottom
local instance : Finite (Copy P) := copy_finite P
local instance : ∀ a b : Copy P, Finite (N.palette.Colour a b) := fun a b => projected_finite a.1 b.1

variable (hh : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette I)

/-- The actual selected bottom on the original fine sort. -/
noncomputable def originalBottom : Cut (A := A) d.1 :=
  ⟨(NativeBottomFamily.chooseData d.1 hom nonhard).cut,(NativeBottomFamily.chooseData d.1 hom nonhard).invariant⟩

include haM haN in
/-- The selected comparison bottom uses its own homogeneous nonhard palette. -/
noncomputable def comparisonData : NativeBottomFamily.Data N.palette d :=
  NativeBottomFamily.chooseData d hh (comparison_nonhard H P p M N haM haN)

include haM haN in
/-- The genuine selected bottom owner cut of the comparison is exactly
    the original bottom readout, even if all external ranks disappear and
    the copied sort becomes finite. -/
theorem comparison_bottom_eq (hd : d = c ∨ d = e) :
    read H P p M N haM haN d (originalBottom H P d) =
      (comparisonData H P p M N d haM haN hh).cut := by
  classical
  let B₀ := NativeBottomFamily.chooseData d.1 hom nonhard
  let B : Cut (A := A) d.1 := ⟨B₀.cut,B₀.invariant⟩
  let D := comparisonData H P p M N d haM haN hh
  let R := read H P p M N haM haN d B
  change R = D.cut
  apply Setoid.ext
  intro a b
  constructor
  · intro hab
    by_cases hfin : Finite (N.Point d)
    · let : Subsingleton D.carrier := D.small hfin
      exact (D.kernel a b).mpr (Subsingleton.elim _ _)
    · have hInf : Infinite (N.Point d) := not_finite_iff_infinite.mp hfin
      have hOrig : Infinite (X d.1) := by
        apply not_finite_iff_infinite.mp
        intro hf
        let : Finite (X d.1) := hf
        exact hfin (finite_comparison H P p N d haN)
      rcases B₀.bottom hOrig with hTwo | ⟨he,_⟩
      · exact D.floor R (read_invariant H P p M N haM haN d B)
          (matching_survives H P p M N d haM haN hd hh B hTwo) a b hab
      · obtain ⟨x,y,_,hcol⟩ := lift_pair H P p N d haN a b
        have hxy := (he x y).mp ((inherited_read H P p M N d haM haN B.property hcol).mp hab)
        rw [(corresponds_eq H P N d hcol).mp hxy]
  · intro hab
    by_contra hne
    obtain ⟨F,hF,hread⟩ := cuts_exhausted H P p M N d haM haN hd D.cut D.invariant
    let C : Cut (A := A) d.1 := ⟨F,hF⟩
    have he : (read H P p M N haM haN d C).r a b := by
      change (inherited H P p M N d haM haN F hF).r a b
      rwa [hread]
    obtain ⟨g,hg,hi⟩ := external_three H P p M N d haM haN hd B C B₀.floor he hne
    have hc (i j : Fin 3) : D.cut.r (g i) (g j) := by
      have h := hg i j
      change (inherited H P p M N d haM haN F hF).r (g i) (g j) at h
      rwa [hread] at h
    by_cases hfin : Finite (N.Point d)
    · let : Finite (N.Point d) := hfin
      rcases StandardNonhard.finite_no_three (comparison_nonhard H P p M N haM haN) hh d (g 0) (g 1) (g 2) with h | h | h
      · exact (by decide : (0 : Fin 3) ≠ 1) (hi h)
      · exact (by decide : (0 : Fin 3) ≠ 2) (hi h)
      · exact (by decide : (1 : Fin 3) ≠ 2) (hi h)
    · rcases D.bottom (not_finite_iff_infinite.mp hfin) with hTwo | ⟨he,_⟩
      · exact no_three_matching hTwo g hi hc
      · exact (by decide : (0 : Fin 3) ≠ 1) (hi ((he _ _).mp (hc 0 1)))

end Bottom
end NspFormalization.ProjectedComparisonBottomRead
