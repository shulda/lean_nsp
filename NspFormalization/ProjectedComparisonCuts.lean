import NspFormalization.ProjectedComparisonLimit
import NspFormalization.ProjectedSelfCutExhaustion

set_option maxHeartbeats 2000000

namespace NspFormalization.ProjectedComparisonCuts
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge
open ProjectedComparisonMasks ProjectedComparisonAmalgamation ProjectedComparisonLimit
open ProjectedSelfCutExhaustion HierarchicalSelfRankKit HierarchicalRankReadout
open CutGeometry RankTransversal TopCuts
open SafeBandCorrespondence
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Lift)
open SafeBandRecurrence (Single single_finite display slot display_slot)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n) {c e : Copy P} (p : Site H P c e)
variable (M N : Model.{0,v,0} (copyLanguage P A)) (d : Copy P)

def SelfAllowed (x y : X d.1) : Prop :=
  ∀ k, Tied H P p k → ¬ H.Strict k x y

theorem self_allowed_iff (x y : X d.1) :
    FineAllowed H P p (i := d) (j := d) x y ↔ SelfAllowed H P p d x y :=
  ⟨fun h => h.1,fun h => ⟨h,fun hn => (hn rfl).elim⟩⟩

theorem same_strict {s : S} {x y u w : X s} (h : Same H x y u w) (k : H.Rank) :
    H.Strict k x y ↔ H.Strict k u w := by
  rcases h with he | ⟨r,hr,hw⟩
  · exact H.strict_fine he
  · constructor
    · intro h
      rw [H.strict_unique h hr]
      exact hw
    · intro h
      rw [H.strict_unique h hw]
      exact hr

theorem same_allowed {x y u w : X d.1} (h : Same H x y u w) :
    SelfAllowed H P p d x y ↔ SelfAllowed H P p d u w := by
  exact forall_congr' (fun k => imp_congr_right (fun _ => not_congr (same_strict H h k)))

theorem corresponds_mask {x y : X d.1} {a : M.palette.Colour d d}
    (h : Corresponds H P M d x y a) :
    Mask H P p d d a ↔ SelfAllowed H P p d x y := by
  obtain ⟨u,w,hs,_,he⟩ := h
  exact (mask_iff H P p he).trans ((self_allowed_iff H P p d u w).trans (same_allowed H P p d hs).symm)

variable (haM : ExactAge H P M) (haN : ExactComparisonAge H P p N)

include haM haN in
/-- Every permitted one-copy display realizes its simultaneous normalized labels
    in the actual comparison limit, including all of its original cut readouts. -/
theorem realize_allowed {I : Type v} [Finite I] (hd : d = c ∨ d = e)
    (f : I → X d.1) (hf : ∀ i j, SelfAllowed H P p d (f i) (f j)) :
    ∃ g : I → N.Point d, ∀ i j,
      Corresponds H P N d (f i) (f j) (N.colour d d (g i) (g j)) := by
  obtain ⟨u,hu⟩ := realize_display H P M d haM f
  let F : Assignment (Single d I) M.Point := display u
  have hm : SafeBandComparisonLists.Allowed M (comparisonMask H P p) F := by
    rintro a b ⟨i,⟨⟨hi⟩⟩⟩ ⟨j,⟨⟨hj⟩⟩⟩
    subst a; subst b
    exact ⟨hd,hd,(corresponds_mask H P p M d (hu i j)).mpr (hf i j)⟩
  obtain ⟨g,hg⟩ := (exact_restriction H P p M N haM haN _ (single_finite d I)).2 F hm
  refine ⟨fun i => g d (slot d i),fun i j => ?_⟩
  obtain ⟨a,b,hs,hgood,he⟩ := hu i j
  exact ⟨a,b,hs,hgood,he.trans (hg d d (slot d i) (slot d j)).symm⟩

include haN in
theorem lift_allowed {I : Type v} [Finite I] (g : I → N.Point d) :
    ∃ f : I → X d.1, (∀ i j, SelfAllowed H P p d (f i) (f j)) ∧
      ∀ i j, Corresponds H P N d (f i) (f j) (N.colour d d (g i) (g j)) := by
  obtain ⟨f,hv,hm,hf,hcol⟩ := lift_comparison H P p N haN (single_finite d I) (display g)
  have hg := (good_iff H P f).mp ⟨hv,hm⟩
  refine ⟨fun i => f d (slot d i),fun i j => (hf d d (slot d i) (slot d j)).2.2.1,fun i j => ?_⟩
  exact ⟨f d (slot d i),f d (slot d j),Or.inl rfl,hg d d (slot d i) (slot d j),
    hcol d d (slot d i) (slot d j)⟩

include haM haN in
/-- The inherited relation is a genuine invariant equivalence on the
    comparison, rather than a relation only on eligible fine pairs. -/
def inherited (D : Setoid (X d.1)) (hD : ColourInvariant (A.colour d.1 d.1) D) :
    Setoid (N.Point d) :=
  HierarchicalSelfCuts.readSetoid H P N d (N.colour d d) D hD
    (HierarchicalSelfCuts.localLifts_of_triangles H P M d (N.colour d d) haM
      (fun i j k => (triangle_transfer H P p M N haM haN
        (show Triangle N.palette d d d (N.colour d d i j) (N.colour d d j k)
          (N.colour d d i k) from ⟨i,j,k,rfl,rfl,rfl⟩)).1))
    (fun i => (N.identity_iff d i i).mpr rfl) (fun i j => N.palette.colour_converse d d i j)

include haM haN in
theorem inherited_invariant (D : Setoid (X d.1)) (hD : ColourInvariant (A.colour d.1 d.1) D) :
    ColourInvariant (N.colour d d) (inherited H P p M N d haM haN D hD) := by
  intro x y a b he
  change (∃ u w : X d.1, pairProject H (copyLabels P d) (copyLabels P d) u w =
    N.colour d d x y ∧ D.r u w) ↔
    (∃ u w : X d.1, pairProject H (copyLabels P d) (copyLabels P d) u w =
    N.colour d d a b ∧ D.r u w)
  rw [he]

include haM haN in
theorem inherited_read {D : Setoid (X d.1)} (hD : ColourInvariant (A.colour d.1 d.1) D)
    {x y : X d.1} {a b : N.Point d}
    (he : Corresponds H P N d x y (N.colour d d a b)) :
    (inherited H P p M N d haM haN D hD).r a b ↔ D.r x y :=
  corresponds_read_iff H P N d hD he

include haM haN in
/-- Exact refinement test on the surviving self pairs. -/
theorem inherited_refines_iff (hd : d = c ∨ d = e)
    {D E : Setoid (X d.1)} (hD : ColourInvariant (A.colour d.1 d.1) D)
    (hE : ColourInvariant (A.colour d.1 d.1) E) :
    Refines (inherited H P p M N d haM haN D hD) (inherited H P p M N d haM haN E hE) ↔
      ∀ x y, SelfAllowed H P p d x y → D.r x y → E.r x y := by
  constructor
  · intro h x y ha hx
    let I := ULift.{v} Bool
    let f (i : I) := if i.down then x else y
    have hf (i j : I) : SelfAllowed H P p d (f i) (f j) := by
      rcases i with ⟨i⟩; rcases j with ⟨j⟩
      cases i <;> cases j
      · exact (fineAllowed_diag H P p (i := d) y).1
      · exact ((fineAllowed_swap H P p (i := d) (j := d)).mp ((self_allowed_iff H P p d x y).mpr ha)).1
      · exact ha
      · exact (fineAllowed_diag H P p (i := d) x).1
    obtain ⟨g,hg⟩ := realize_allowed H P p M N d haM haN hd f hf
    have he : Corresponds H P N d x y (N.colour d d (g ⟨true⟩) (g ⟨false⟩)) := hg ⟨true⟩ ⟨false⟩
    exact (inherited_read H P p M N d haM haN hE he).mp
      (h _ _ ((inherited_read H P p M N d haM haN hD he).mpr hx))
  · intro h a b hab
    let I := ULift.{v} Bool
    obtain ⟨f,hf,hcol⟩ := lift_allowed H P p N d haN (fun i : I => if i.down then a else b)
    have he : Corresponds H P N d (f ⟨true⟩) (f ⟨false⟩) (N.colour d d a b) := hcol ⟨true⟩ ⟨false⟩
    exact (inherited_read H P p M N d haM haN hE he).mpr (h _ _ (hf ⟨true⟩ ⟨false⟩)
      ((inherited_read H P p M N d haM haN hD he).mp hab))

/-- The adjacent interval really is erased on this copy precisely if it
    is the participant interval of a tied native rank. -/
def Deleted (D E : Setoid (X d.1)) : Prop :=
  ∃ k, Tied H P p k ∧ ∀ x y : X d.1, H.Strict k x y ↔ E.r x y ∧ ¬ D.r x y

theorem interval_deleted_of_pair {D E : Setoid (X d.1)} (h : Adjacent (A := A) D E)
    {x y : X d.1} (he : E.r x y) (hn : ¬ D.r x y) (ha : ¬ SelfAllowed H P p d x y) :
    Deleted H P p d D E := by
  classical
  have hex : ∃ k, Tied H P p k ∧ H.Strict k x y := by
    rcases (show ∃ k, ∃ (_ : Tied H P p k), H.Strict k x y from by
      simpa only [SelfAllowed,not_forall,not_imp,not_not] using ha) with ⟨k,ht,hs⟩
    exact ⟨k,ht,hs⟩
  obtain ⟨k,ht,hs⟩ := hex
  obtain ⟨K⟩ := cut_kit H k hs
  obtain ⟨hD,hE⟩ := interval_unique (StandardNonhard.obstructionFree nonhard hom)
    (BinarySections.pointAlign_of_homogeneous hom d.1) h K.adjacent ⟨he,hn⟩ ((K.strict_iff x y).mp hs)
  exact ⟨k,ht,fun a b => by rw [hD,hE]; exact K.strict_iff a b⟩

include haM haN in
theorem adjacent_collapse_iff (hd : d = c ∨ d = e) {D E : Setoid (X d.1)}
    (h : Adjacent (A := A) D E) :
    inherited H P p M N d haM haN D h.lower = inherited H P p M N d haM haN E h.upper ↔
      Deleted H P p d D E := by
  classical
  constructor
  · intro eq
    obtain ⟨x,y,hxy,hn⟩ : ∃ x y, E.r x y ∧ ¬ D.r x y := by
      rcases (show ∃ x y, ∃ (_ : E.r x y), ¬ D.r x y from by
        simpa only [Refines,not_forall,not_imp] using h.strict) with ⟨x,y,he,hn⟩
      exact ⟨x,y,he,hn⟩
    have hr := (inherited_refines_iff H P p M N d haM haN hd h.upper h.lower).mp
      (show Refines (inherited H P p M N d haM haN E h.upper) (inherited H P p M N d haM haN D h.lower) by
        rw [eq]; exact fun _ _ h => h)
    exact interval_deleted_of_pair H P p d h hxy hn (fun ha => hn (hr x y ha hxy))
  · rintro ⟨k,ht,hk⟩
    apply Setoid.ext
    intro a b
    have hf := (inherited_refines_iff H P p M N d haM haN hd h.lower h.upper).mpr
      (fun x y _ => h.refines x y)
    have hr := (inherited_refines_iff H P p M N d haM haN hd h.upper h.lower).mpr (by
      intro x y ha hE
      by_contra hn
      exact ha k ht ((hk x y).mpr ⟨hE,hn⟩))
    exact ⟨hf a b,hr a b⟩


include haM haN in
/-- No additional identifications between inherited cuts are possible:
    an entire interval collapses iff every adjacent interval in it is deleted. -/
theorem interval_collapse_iff (hd : d = c ∨ d = e)
    {D E : Setoid (X d.1)} (hD : ColourInvariant (A.colour d.1 d.1) D)
    (hE : ColourInvariant (A.colour d.1 d.1) E) (hDE : Refines D E) :
    inherited H P p M N d haM haN D hD = inherited H P p M N d haM haN E hE ↔
      ∀ T R : Setoid (X d.1), Adjacent (A := A) T R → Refines D T → Refines R E →
        Deleted H P p d T R := by
  classical
  constructor
  · intro eq T R h hDT hRE
    have hr := (inherited_refines_iff H P p M N d haM haN hd hE hD).mp
      (show Refines (inherited H P p M N d haM haN E hE)
        (inherited H P p M N d haM haN D hD) from by rw [eq]; exact fun _ _ h => h)
    obtain ⟨x,y,hxy,hn⟩ : ∃ x y, R.r x y ∧ ¬ T.r x y := by
      rcases (show ∃ x y, ∃ (_ : R.r x y), ¬ T.r x y from by
        simpa only [Refines,not_forall,not_imp] using h.strict) with ⟨x,y,he,hn⟩
      exact ⟨x,y,he,hn⟩
    exact interval_deleted_of_pair H P p d h hxy hn
      (fun ha => hn (hDT x y (hr x y ha (hRE x y hxy))))
  · intro h
    apply Setoid.ext
    intro a b
    have hf := (inherited_refines_iff H P p M N d haM haN hd hD hE).mpr (fun x y _ => hDE x y)
    have hr := (inherited_refines_iff H P p M N d haM haN hd hE hD).mpr (by
      intro x y ha he
      by_contra hn
      obtain ⟨T,R,hTR,hDT,hR,hT⟩ := ExteriorRankMenu.adjacent_of_pair
        (fun F G hF hG => StandardNonhard.comparable nonhard hom F G hF hG) hD hn
      have hRE : Refines R E := by
        rcases StandardNonhard.comparable nonhard hom R E hTR.upper hE with hr | hr
        · exact hr
        · by_contra hn'
          exact hT (hTR.maximal E hE hr hn' x y he)
      obtain ⟨k,ht,hk⟩ := h T R hTR hDT hRE
      exact ha k ht ((hk x y).mpr ⟨hR,hT⟩))
    exact ⟨hf a b,hr a b⟩

section FreshPath

variable {s : S} {D : Setoid (X s)}
variable (hD : ColourInvariant (A.colour s s) D) (floor : AboveFloor A s D)
variable (proper : Proper D)

include hom normal nonhard hD floor proper in
/-- A single internal path occurrence can avoid every old owner while
    preserving both incident fine colours. The neighbours are fixed. -/
theorem fresh_internal (x z y : X s) (h₁ : ¬ D.r x z) (h₂ : ¬ D.r z y)
    (bad : List (X s)) :
    ∃ w, A.colour s s x w = A.colour s s x z ∧
      A.colour s s w y = A.colour s s z y ∧ ∀ b ∈ bad, ¬ D.r w b := by
  let d : CutIndex A := ⟨⟨s,⟨D,hD⟩⟩,floor,proper⟩
  let : Infinite (Quotient D) := cut_infinite (hom := hom) (nonhard := nonhard) d
  let : Infinite (X s) := Infinite.of_surjective (Quotient.mk D) Quotient.mk_surjective
  let f : Bool → X s := fun i => if i then x else y
  let U := bad.map (fun b => (z,Quotient.mk D b))
  have outside : ∀ q ∈ U, ∀ i, ¬ D.r (f i) q.1 := by
    intro q hq i
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hq
    cases i
    · exact fun h => h₂ (D.iseqv.symm h)
    · exact h₁
  obtain ⟨g,hg,havoid⟩ := SelfOwnerFreshness.avoid_owners normal hom nonhard D hD floor proper f U outside
  let w := g.forward s z
  have hx : g.forward s x = x := hg true
  have hy : g.forward s y = y := hg false
  refine ⟨w,?_,?_,?_⟩
  · have he := g.preserves s s x z
    rwa [hx] at he
  · have he := g.preserves s s z y
    rwa [hy] at he
  · intro b hb he
    exact havoid (z,Quotient.mk D b) (List.mem_map.mpr ⟨b,hb,rfl⟩) (Quotient.sound he)

include hom normal nonhard hD floor proper in
/-- Separating the internal occurrences of a finite path does not change
    its two endpoints or any adjacent colour. Endpoints may share owners. -/
theorem fresh_path (a : Nat → X s) (m : Nat)
    (cross : ∀ i < m, ¬ D.r (a i) (a (i+1))) :
    ∃ b : Nat → X s, b 0 = a 0 ∧ b m = a m ∧
      (∀ i < m, A.colour s s (b i) (b (i+1)) = A.colour s s (a i) (a (i+1))) ∧
      ∀ i j, 0 < i → i < m → j ≤ m → i ≠ j → ¬ D.r (b i) (b j) := by
  classical
  have step (k : Nat) (hk : k < m) :
      ∃ b : Nat → X s, b 0 = a 0 ∧ b m = a m ∧
        (∀ i < m, A.colour s s (b i) (b (i+1)) = A.colour s s (a i) (a (i+1))) ∧
        ∀ i j, 0 < i → i ≤ k → j ≤ m → i ≠ j → ¬ D.r (b i) (b j) := by
    induction k with
    | zero => exact ⟨a,rfl,rfl,fun _ _ => rfl,fun i _ hi hle _ _ => (Nat.not_lt_of_ge hle hi).elim⟩
    | succ k ih =>
      obtain ⟨b,h0,hm,he,hs⟩ := ih (by omega)
      have cross' (i : Nat) (hi : i < m) : ¬ D.r (b i) (b (i+1)) :=
        fun h => cross i hi ((hD _ _ _ _ (he i hi)).mp h)
      obtain ⟨w,hw₁,hw₂,hw⟩ := fresh_internal (hom := hom) (normal := normal) (nonhard := nonhard)
        hD floor proper (b k) (b (k+1)) (b (k+1+1)) (cross' k (by omega))
        (cross' (k+1) hk) ((List.range (m+1)).map b)
      let g (i : Nat) := if i = k+1 then w else b i
      have hg (i : Nat) (hi : i ≠ k+1) : g i = b i := ite_eq_right hi
      have hnew (i : Nat) (hi : i ≤ m) : ¬ D.r w (b i) :=
        hw (b i) (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)
      refine ⟨g,(hg 0 (by omega)).trans h0,(hg m (by omega)).trans hm,?_,?_⟩
      · intro i hi
        by_cases h : i = k+1
        · subst i
          simpa only [g,ite_eq_left rfl,ite_eq_right (show k+1+1 ≠ k+1 by omega)] using hw₂.trans (he (k+1) hi)
        · by_cases h' : i+1 = k+1
          · have eq : i = k := by omega
            subst i
            simpa only [g,ite_eq_left rfl,ite_eq_right (show k ≠ k+1 by omega)] using hw₁.trans (he k hi)
          · simpa only [g,ite_eq_right h,ite_eq_right h'] using he i hi
      · intro i j hi hik hj hne
        by_cases h : i = k+1
        · subst i
          simpa only [g,ite_eq_left rfl,ite_eq_right hne.symm] using hnew j hj
        · by_cases h' : j = k+1
          · subst j
            simpa only [g,ite_eq_right h,ite_eq_left rfl] using (fun he => hnew i (by omega) (D.iseqv.symm he))
          · simpa only [g,ite_eq_right h,ite_eq_right h'] using hs i j hi (by omega) hj hne
  by_cases h : m = 0
  · subst m
    exact ⟨a,rfl,rfl,fun _ _ => rfl,fun _ _ hi hn _ _ => (Nat.not_lt_zero _ hn).elim⟩
  · obtain ⟨b,hb,hb',he,hsep⟩ := step (m-1) (by omega)
    exact ⟨b,hb,hb',he,fun i j hi hi' hj hne => hsep i j hi (by omega) hj hne⟩

end FreshPath


section RankPaths
open DirectedWalks TransversalRecurrence

variable {s : S} {D E : Setoid (X s)}
variable (h : Adjacent (A := A) D E)

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
include hom h in
/-- An actual fine colour and its converse generate the upper cut of the
    adjacent interval crossed by that colour. No recurrence assumption. -/
theorem rank_walk {u v : X s} (hu : E.r u v) (hv : ¬ D.r u v)
    {x y : X s} (hxy : E.r x y) :
    ∃ (m : Nat) (a : Nat → X s), a 0 = x ∧ a m = y ∧
      ∀ i < m, A.colour s s (a i) (a (i+1)) = A.colour s s u v ∨
        A.colour s s (a (i+1)) (a i) = A.colour s s u v := by
  let R (a b : X s) := A.colour s s a b = A.colour s s u v ∨ A.colour s s b a = A.colour s s u v
  have hs : ∀ a b, R a b → R b a := fun _ _ he => he.symm
  let F := componentSetoid R (fun a b he => ⟨1,Directed.edge (hs a b he)⟩)
  have hF : ColourInvariant (A.colour s s) F := by
    intro a b c d he
    have ha : PairAlign (A.colour s s) :=
      ModuleFreeInjection.pair_align (StandardSortFactors.self_homogeneous (s := s) hom)
    obtain ⟨f,ha,hb,hcol⟩ := ha a b c d he
    constructor
    · rintro ⟨n,hw⟩
      have hh (a b : X s) (h : R a b) : R (f a) (f b) := by
        change _ ∨ _
        rw [hcol a b,hcol b a]
        exact h
      exact ⟨n,by simpa only [ha,hb] using hw.map f hh⟩
    · rintro ⟨n,hw⟩
      have hcol' (a b : X s) : A.colour s s (f.symm a) (f.symm b) = A.colour s s a b := by
        rw [← hcol (f.symm a) (f.symm b),f.apply_symm_apply,f.apply_symm_apply]
      have hh (a b : X s) (h : R a b) : R (f.symm a) (f.symm b) := by
        change _ ∨ _
        rw [hcol' a b,hcol' b a]
        exact h
      have ha' : f.symm c = a := by rw [← ha,f.symm_apply_apply]
      have hb' : f.symm d = b := by rw [← hb,f.symm_apply_apply]
      exact ⟨n,by simpa only [ha',hb'] using hw.map f.symm hh⟩
  have hEdge (a b : X s) (he : R a b) : E.r a b := by
    rcases he with h₁ | h₂
    · exact (h.upper _ _ _ _ h₁).mpr hu
    · exact E.iseqv.symm ((h.upper _ _ _ _ h₂).mpr hu)
  have hFE : Refines F E := by
    rintro a b ⟨n,hw⟩
    induction hw with
    | nil => exact E.iseqv.refl _
    | cons he _ ih => exact E.iseqv.trans (hEdge _ _ he) ih
  have hEF : Refines E F := by
    by_contra hn
    exact hv (h.maximal F hF hFE hn u v ⟨1,Directed.edge (Or.inl rfl)⟩)
  obtain ⟨m,hw⟩ := hEF x y hxy
  obtain ⟨a,ha,hb,he⟩ := path_of_walk hw
  exact ⟨m,a,ha,hb,he⟩

end RankPaths

/-- A forbidden rank met inside the upper cut of a surviving rank is
    necessarily strictly below that rank. Its upper cut refines the
    surviving lower cut, which is therefore above the matching floor. -/
theorem deleted_below {D E : Setoid (X d.1)} (h : Adjacent (A := A) D E)
    {u v x y : X d.1} (hu : E.r u v) (hv : ¬ D.r u v)
    (hsurv : SelfAllowed H P p d u v)
    (hxy : E.r x y) {k : H.Rank} (ht : Tied H P p k) (hs : H.Strict k x y) :
    D.r x y ∧ AboveFloor A d.1 D := by
  classical
  obtain ⟨K⟩ := cut_kit H k hs
  have hk := (K.strict_iff x y).mp hs
  have hKU : Refines K.upper E := by
    rcases StandardNonhard.comparable nonhard hom K.upper E K.adjacent.upper h.upper with he | he
    · exact he
    · by_contra hn
      exact hk.2 (K.adjacent.maximal E h.upper he hn x y hxy)
  have hn : ¬ Refines E K.upper := by
    intro he
    have eq : E = K.upper := Setoid.ext (fun a b => ⟨he a b,hKU a b⟩)
    have hlow : D = K.lower := lower_unique h (eq ▸ K.adjacent)
    have hu' : K.upper.r u v := eq ▸ hu
    have hv' : ¬ K.lower.r u v := hlow ▸ hv
    exact hsurv k ht ((K.strict_iff u v).mpr ⟨hu',hv'⟩)
  have hKD := h.maximal K.upper K.adjacent.upper hKU hn
  exact ⟨hKD x y hk.1,fun F hF hTwo a b hab =>
    hKD a b (K.adjacent.refines a b (K.floor F hF hTwo a b hab))⟩

/-- A path in the surviving rank can be chosen so that its entire display
    satisfies every thinning mask, not just its consecutive edges. -/
theorem allowed_rank_path {D E : Setoid (X d.1)} (h : Adjacent (A := A) D E)
    {u v x y : X d.1} (hu : E.r u v) (hv : ¬ D.r u v)
    (hsurv : SelfAllowed H P p d u v)
    (hxy : E.r x y) (ha : SelfAllowed H P p d x y) :
    ∃ (m : Nat) (b : Nat → X d.1), b 0 = x ∧ b m = y ∧
      (∀ i < m, A.colour d.1 d.1 (b i) (b (i+1)) = A.colour d.1 d.1 u v ∨
        A.colour d.1 d.1 (b (i+1)) (b i) = A.colour d.1 d.1 u v) ∧
      ∀ i j, i ≤ m → j ≤ m → SelfAllowed H P p d (b i) (b j) := by
  classical
  obtain ⟨m,a,h0,hm,he⟩ := rank_walk (hom := hom) h hu hv hxy
  have cross (i : Nat) (hi : i < m) : ¬ D.r (a i) (a (i+1)) := by
    intro hd
    rcases he i hi with hp | hp
    · exact hv ((h.lower _ _ _ _ hp).mp hd)
    · exact hv ((h.lower _ _ _ _ hp).mp (D.iseqv.symm hd))
  have finish (b : Nat → X d.1) (hb : b 0 = x) (hb' : b m = y)
      (hbEdge : ∀ i < m, A.colour d.1 d.1 (b i) (b (i+1)) = A.colour d.1 d.1 u v ∨
        A.colour d.1 d.1 (b (i+1)) (b i) = A.colour d.1 d.1 u v)
      (hbsep : AboveFloor A d.1 D → ∀ i j, 0 < i → i < m → j ≤ m → i ≠ j →
        ¬ D.r (b i) (b j)) :
      ∀ i j, i ≤ m → j ≤ m → SelfAllowed H P p d (b i) (b j) := by
    have hinside (i : Nat) (hi : i ≤ m) : E.r (b 0) (b i) := by
      induction i with
      | zero => exact E.iseqv.refl _
      | succ i ih =>
        have hp : E.r (b i) (b (i+1)) := by
          rcases hbEdge i (by omega) with hp | hp
          · exact (h.upper _ _ _ _ hp).mpr hu
          · exact E.iseqv.symm ((h.upper _ _ _ _ hp).mpr hu)
        exact E.iseqv.trans (ih (by omega)) hp
    intro i j hi hj k ht hs
    have hE : E.r (b i) (b j) := E.iseqv.trans (E.iseqv.symm (hinside i hi)) (hinside j hj)
    obtain ⟨hD,hfloor⟩ := deleted_below H P p d h hu hv hsurv hE ht hs
    by_cases hij : i = j
    · subst j
      exact HierarchicalProjectionMatch.no_strict_diagonal H k _ _ hs
    by_cases hI : 0 < i ∧ i < m
    · exact hbsep hfloor i j hI.1 hI.2 hj hij hD
    by_cases hJ : 0 < j ∧ j < m
    · exact hbsep hfloor j i hJ.1 hJ.2 hi (Ne.symm hij) (D.iseqv.symm hD)
    have hi' : i = 0 ∨ i = m := by omega
    have hj' : j = 0 ∨ j = m := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · exact hij rfl
    · rw [hb,hb'] at hs
      exact ha k ht hs
    · rw [hb,hb'] at hs
      exact ha k ht ((strict_swap H).mp hs)
    · exact hij rfl
  by_cases floor : AboveFloor A d.1 D
  · have proper : Proper D := ⟨u,v,hv⟩
    obtain ⟨b,hb,hb',hc,hs⟩ := fresh_path (hom := hom) (normal := normal) (nonhard := nonhard)
      h.lower floor proper a m cross
    have he' (i : Nat) (hi : i < m) :
        A.colour d.1 d.1 (b i) (b (i+1)) = A.colour d.1 d.1 u v ∨
          A.colour d.1 d.1 (b (i+1)) (b i) = A.colour d.1 d.1 u v := by
      have hp := hc i hi
      have hp' : A.colour d.1 d.1 (b (i+1)) (b i) = A.colour d.1 d.1 (a (i+1)) (a i) := by
        rw [A.colour_converse d.1 d.1 (b i) (b (i+1)),A.colour_converse d.1 d.1 (a i) (a (i+1)),hp]
      rcases he i hi with h₁ | h₂
      · exact Or.inl (hp.trans h₁)
      · exact Or.inr (hp'.trans h₂)
    exact ⟨m,b,hb.trans h0,hb'.trans hm,he',finish b (hb.trans h0) (hb'.trans hm) he' (fun _ => hs)⟩
  · exact ⟨m,a,h0,hm,he,finish a h0 hm he (fun hf => (floor hf).elim)⟩


include haM haN in
/-- In the actual comparison limit, every surviving nonidentity colour
    generates the readout of its original upper cut. -/
theorem rank_generated (hd : d = c ∨ d = e)
    {D E : Setoid (X d.1)} (h : Adjacent (A := A) D E)
    {Q : Setoid (N.Point d)} (hQ : ColourInvariant (N.colour d d) Q)
    {u v : X d.1} {a₀ b₀ : N.Point d}
    (hu : E.r u v) (hv : ¬ D.r u v) (hs : SelfAllowed H P p d u v)
    (hc : Corresponds H P N d u v (N.colour d d a₀ b₀)) (hq : Q.r a₀ b₀) :
    Refines (inherited H P p M N d haM haN E h.upper) Q := by
  intro a b hab
  let I := ULift.{v} Bool
  obtain ⟨f,hf,hcol⟩ := lift_allowed H P p N d haN (fun i : I => if i.down then a else b)
  let x := f ⟨true⟩
  let y := f ⟨false⟩
  have he : Corresponds H P N d x y (N.colour d d a b) := hcol ⟨true⟩ ⟨false⟩
  have hxy := (inherited_read H P p M N d haM haN h.upper he).mp hab
  obtain ⟨m,w,hw₀,hwₘ,hwEdge,hwAllowed⟩ :=
    allowed_rank_path H P p d h hu hv hs hxy (hf ⟨true⟩ ⟨false⟩)
  let J := ULift.{v} (Fin (m+1))
  let t (j : J) := w j.down.val
  obtain ⟨g,hg⟩ := realize_allowed H P p M N d haM haN hd t
    (fun i j => hwAllowed _ _ (by have hi := i.down.isLt; omega) (by have hj := j.down.isLt; omega))
  let idx (i : Nat) (hi : i ≤ m) : J := ⟨⟨i,by omega⟩⟩
  have step (i : Nat) (hi : i < m) :
      Q.r (g (idx i (by omega))) (g (idx (i+1) (by omega))) := by
    rcases hwEdge i hi with hh | hh
    · have hcor : Corresponds H P N d (w i) (w (i+1))
          (N.colour d d (g (idx i (by omega))) (g (idx (i+1) (by omega)))) :=
        hg (idx i (by omega)) (idx (i+1) (by omega))
      have hcor' := (corresponds_same H P N d (Or.inl hh)).mp hcor
      exact (hQ _ _ _ _ (corresponds_unique H P N d hcor' hc)).mpr hq
    · have hcor : Corresponds H P N d (w (i+1)) (w i)
          (N.colour d d (g (idx (i+1) (by omega))) (g (idx i (by omega)))) :=
        hg (idx (i+1) (by omega)) (idx i (by omega))
      have hcor' := (corresponds_same H P N d (Or.inl hh)).mp hcor
      exact Q.iseqv.symm ((hQ _ _ _ _ (corresponds_unique H P N d hcor' hc)).mpr hq)
  have connected (i : Nat) (hi : i ≤ m) : Q.r (g (idx 0 (Nat.zero_le m))) (g (idx i hi)) := by
    induction i with
    | zero => exact Q.iseqv.refl _
    | succ i ih => exact Q.iseqv.trans (ih (by omega)) (step i (by omega))
  have hcor : Corresponds H P N d (w 0) (w m)
      (N.colour d d (g (idx 0 (Nat.zero_le m))) (g (idx m (Nat.le_refl m)))) :=
    hg (idx 0 (Nat.zero_le m)) (idx m (Nat.le_refl m))
  rw [hw₀,hwₘ] at hcor
  exact (hQ _ _ _ _ (corresponds_unique H P N d hcor he)).mp (connected m (Nat.le_refl m))

include haM haN in
/-- No invariant cut lies between the surviving inherited cuts. All cuts
    of the comparison are readouts of actual original cuts. -/
theorem cuts_exhausted (hd : d = c ∨ d = e)
    (Q : Setoid (N.Point d)) (hQ : ColourInvariant (N.colour d d) Q) :
    ∃ (D : Setoid (X d.1)) (hD : ColourInvariant (A.colour d.1 d.1) D),
      inherited H P p M N d haM haN D hD = Q := by
  classical
  let K := {D : Setoid (X d.1) // ColourInvariant (A.colour d.1 d.1) D}
  let : Finite K := CutChain.finite_cuts _
  let : Fintype K := Fintype.ofFinite K
  let read (D : K) := inherited H P p M N d haM haN D.val D.property
  let Good (D : K) : Prop := Refines (read D) Q
  let B : Setoid (X d.1) := Setoid.ker id
  have hB : ColourInvariant (A.colour d.1 d.1) B := by
    intro x y z w he
    change x = y ↔ z = w
    rw [← A.identity_iff d.1 x y,← A.identity_iff d.1 z w,he]
  have hGood : Good ⟨B,hB⟩ := by
    intro a b hab
    obtain ⟨x,y,hxy,he⟩ := hab
    change x = y at he
    subst y
    have eq := (N.identity_iff d a b).mp (hxy.symm.trans
      ((pairProject_identity H _ _ x x).mpr rfl))
    exact eq ▸ Q.iseqv.refl a
  have choose (l : List K) : ∃ D : K, Good D ∧
      ∀ E ∈ l, Good E → Refines E.val D.val := by
    induction l with
    | nil => exact ⟨⟨B,hB⟩,hGood,by simp⟩
    | cons E l ih =>
      obtain ⟨D,hD,hm⟩ := ih
      by_cases he : Good E
      · rcases StandardNonhard.comparable nonhard hom D.val E.val D.property E.property with h | h
        · refine ⟨E,he,fun F hF hf => ?_⟩
          rcases List.mem_cons.mp hF with rfl | hF
          · exact fun _ _ h => h
          · exact fun x y hxy => h x y (hm F hF hf x y hxy)
        · refine ⟨D,hD,fun F hF hf => ?_⟩
          rcases List.mem_cons.mp hF with rfl | hF
          · exact h
          · exact hm F hF hf
      · refine ⟨D,hD,fun F hF hf => ?_⟩
        rcases List.mem_cons.mp hF with rfl | hF
        · exact (he hf).elim
        · exact hm F hF hf
  obtain ⟨D,hD,hm⟩ := choose (Finset.univ.toList)
  refine ⟨D.val,D.property,Setoid.ext (fun a b => ⟨hD a b,?_⟩)⟩
  intro h
  by_contra hn
  let I := ULift.{v} Bool
  obtain ⟨f,hf,hcol⟩ := lift_allowed H P p N d haN (fun i : I => if i.down then a else b)
  let x := f ⟨true⟩
  let y := f ⟨false⟩
  have hc : Corresponds H P N d x y (N.colour d d a b) := hcol ⟨true⟩ ⟨false⟩
  have hxy : ¬ D.val.r x y := fun he => hn ((inherited_read H P p M N d haM haN D.property hc).mpr he)
  obtain ⟨T,R,hTR,_,hR,hT⟩ := ExteriorRankMenu.adjacent_of_pair
    (fun F G hF hG => StandardNonhard.comparable nonhard hom F G hF hG) D.property hxy
  have hGoodR : Good ⟨R,hTR.upper⟩ :=
    rank_generated H P p M N d haM haN hd hTR hQ hR hT (hf ⟨true⟩ ⟨false⟩) hc h
  exact hxy (hm ⟨R,hTR.upper⟩ (by simp) hGoodR x y hR)

end NspFormalization.ProjectedComparisonCuts
