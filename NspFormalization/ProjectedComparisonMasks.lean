import NspFormalization.ProjectedSelfCutExhaustion

set_option maxHeartbeats 2000000

namespace NspFormalization.ProjectedComparisonMasks
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge HierarchicalProjectionMatch
open ProjectedOwnerReadout SafeBandCorrespondence CutGeometry CoordinateForest OrbitAvoidance TopCuts
open HierarchicalCoordinateStatus
open SafeBandRecurrence (Single slot display single_finite display_slot)
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Grouped Lift converseLabel)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Atlas
variable {Y T : Type v} {C : Chart A Y} (B : Atlas C T)
attribute [local instance] Atlas.order

/-- On participating sorts, the chart test is precisely equality of the
    actual parent value, not just equality of its abstract kind. -/
theorem together_iff_parent (hh : (full A).EdgeTransitive) {k : T} {s t : S}
    {a : X s} {b : X t} (hab : TogetherAt B k a b) (x : X s) (y : X t) :
    TogetherAt B k x y ↔ SameParent C x y := by
  obtain ⟨q,ha,hb⟩ := hab
  constructor
  · rintro ⟨r,hx,hy⟩
    exact ⟨r,B.parent k r s x hx,B.parent k r t y hy⟩
  · rintro ⟨r,hx,hy⟩
    exact ⟨r,B.domain_at_parent hh ha hx,B.domain_at_parent hh hb hy⟩

/-- A nonstrict pair within a participating chart has exactly the same child. -/
theorem tied_at {k : T} {s t : S} {x : X s} {y : X t} :
    TogetherAt B k x y ∧ ¬ StrictAt B k x y ↔
      ∃ q, (B.chart k q).Domain s x ∧ (B.chart k q).Domain t y ∧
        (B.chart k q).value s x = (B.chart k q).value t y := by
  constructor
  · rintro ⟨⟨q,hx,hy⟩,hn⟩
    exact ⟨q,hx,hy,by by_contra he; exact hn ⟨q,hx,hy,he,rfl⟩⟩
  · rintro ⟨q,hx,hy,he⟩
    refine ⟨⟨q,hx,hy⟩,?_⟩
    rintro ⟨r,ha,hb,hn,_⟩
    have eq := (B.same_chart hx ha).2
    change q = r at eq
    subst r
    exact hn he

end Atlas

attribute [local instance] Atlas.order

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)

/-- Every strict pair participates in its actual chart. -/
theorem strict_together_rank {k : H.Rank} {s t : S} {x : X s} {y : X t}
    (h : H.Strict k x y) : H.Together k x y := by
  cases k with
  | inl r => obtain ⟨q,hx,hy,_,_⟩ := h; exact ⟨q,hx,hy⟩
  | inr r => obtain ⟨q,hx,hy,_,_⟩ := h; exact ⟨q,hx,hy⟩

theorem together_swap {k : H.Rank} {s t : S} {x : X s} {y : X t} :
    H.Together k x y ↔ H.Together k y x := by
  cases k with
  | inl r => constructor <;> rintro ⟨q,hx,hy⟩ <;> exact ⟨q,hy,hx⟩
  | inr r => constructor <;> rintro ⟨q,hx,hy⟩ <;> exact ⟨q,hy,hx⟩

theorem strict_swap {k : H.Rank} {s t : S} {x : X s} {y : X t} :
    H.Strict k x y ↔ H.Strict k y x :=
  ⟨fun h => ((hidden_swap H k (l := fun _ => 0) (m := fun _ => 0)).mp ⟨h,rfl⟩).1,
    fun h => ((hidden_swap H k (l := fun _ => 0) (m := fun _ => 0)).mpr ⟨h,rfl⟩).1⟩

section Comparison
variable {n : H.Rank → Nat} (P : Scheme S n) (c e : Copy P)

/-- A relevant level has an actual eligible normalized hidden pair between
    these two copies. This includes the band and participation conditions. -/
def Relevant (k : H.Rank) : Prop := ∃ x : X c.1, ∃ y : X e.1,
    PairGood H (copyLabels P c) (copyLabels P e) x y ∧
    PairGood H (copyLabels P e) (copyLabels P c) y x ∧
    H.Hidden k (copyLabels P c) (copyLabels P e) x y

theorem relevant_bands {k : H.Rank} (hk : Relevant H P c e k) :
    copyLabels P c k = copyLabels P e k := by
  obtain ⟨_,_,_,_,hk⟩ := hk
  exact hk.2

/-- Use a real pair witnessing the chosen visible label. -/
structure Site where
  left : X c.1
  right : X e.1
  good : PairGood H (copyLabels P c) (copyLabels P e) left right
  goodRev : PairGood H (copyLabels P e) (copyLabels P c) right left
  visible : ¬ ∃ k, H.Hidden k (copyLabels P c) (copyLabels P e) left right

variable {H P c e}

def Site.label (p : Site H P c e) : Atlas.ProjectedColour (A := A) c.1 e.1 :=
  Sum.inl (A.colour c.1 e.1 p.left p.right)

variable (H P) (p : Site H P c e)

def Tied (k : H.Rank) : Prop := Relevant H P c e k ∧ H.Together k p.left p.right

def Separated (k : H.Rank) : Prop := Relevant H P c e k ∧ ¬ H.Together k p.left p.right

theorem relevant_cases {k : H.Rank} (hk : Relevant H P c e k) :
    Tied H P p k ∨ Separated H P p k := by
  classical
  by_cases h : H.Together k p.left p.right
  · exact Or.inl ⟨hk,h⟩
  · exact Or.inr ⟨hk,h⟩

theorem tied_not_strict {k : H.Rank} (hk : Tied H P p k) : ¬ H.Strict k p.left p.right :=
  fun hs => p.visible ⟨k,hs,relevant_bands H P c e hk.1⟩

theorem tied_root {k : H.RootType} (hk : Tied H P p (.inl k)) :
    ∃ q, (H.rootAtlas.chart k q).Domain c.1 p.left ∧ (H.rootAtlas.chart k q).Domain e.1 p.right ∧
      (H.rootAtlas.chart k q).value c.1 p.left = (H.rootAtlas.chart k q).value e.1 p.right :=
  (tied_at H.rootAtlas).mp ⟨hk.2,tied_not_strict H P p hk⟩

theorem tied_proper {d : CutIndex.Kind A} {k : H.ProperType d} (hk : Tied H P p (.inr ⟨d,k⟩)) :
    ∃ q, ((H.properAtlas d).chart k q).Domain c.1 p.left ∧
      ((H.properAtlas d).chart k q).Domain e.1 p.right ∧
      ((H.properAtlas d).chart k q).value c.1 p.left = ((H.properAtlas d).chart k q).value e.1 p.right :=
  (tied_at (H.properAtlas d)).mp ⟨hk.2,tied_not_strict H P p hk⟩

/-- The selected level participates on both entire real sorts. At a proper
    level, the together test is exactly the original parent equality. -/
theorem relevant_parent {d : CutIndex.Kind A} {k : H.ProperType d}
    (hk : Relevant H P c e (.inr ⟨d,k⟩)) {i j : Copy P}
    (hi : i = c ∨ i = e) (hj : j = c ∨ j = e) (x : X i.1) (y : X j.1) :
    H.Together (.inr ⟨d,k⟩) x y ↔ SameParent (SafeParentChart.chart (H.rep d).invariant) x y := by
  obtain ⟨a,b,_,_,hk⟩ := hk
  obtain ⟨q,ha,hb,_,_⟩ := hk.1
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact together_iff_parent (H.properAtlas d) (full_edge_transitive hom) ⟨q,ha,ha⟩ x y
  · exact together_iff_parent (H.properAtlas d) (full_edge_transitive hom) ⟨q,ha,hb⟩ x y
  · exact together_iff_parent (H.properAtlas d) (full_edge_transitive hom) ⟨q,hb,ha⟩ x y
  · exact together_iff_parent (H.properAtlas d) (full_edge_transitive hom) ⟨q,hb,hb⟩ x y

theorem relevant_root_together {k : H.RootType} (hk : Relevant H P c e (.inl k))
    (x : X c.1) (y : X e.1) : H.Together (.inl k) x y := by
  obtain ⟨a,b,_,_,hk⟩ := hk
  obtain ⟨q,ha,hb,_,_⟩ := hk.1
  obtain ⟨r,_,hx⟩ := H.rootAtlas.domain_of_sort (full_edge_transitive hom) ha x
  obtain ⟨u,_,hy⟩ := H.rootAtlas.domain_of_sort (full_edge_transitive hom) hb y
  have eq : u = r := Subsingleton.elim _ _
  subst u
  exact ⟨r,hx,hy⟩

theorem separated_not_root (k : H.RootType) : ¬ Separated H P p (.inl k) :=
  fun hk => hk.2 (relevant_root_together H P hk.1 p.left p.right)

/-- Every proper relevant parent is an actual coordinate on both real sorts. -/
theorem relevant_maps {d : CutIndex.Kind A} {k : H.ProperType d}
    (hk : Relevant H P c e (.inr ⟨d,k⟩)) :
    Nonempty (SafeParentChart.ParentMap (H.rep d).invariant c.1) ∧
    Nonempty (SafeParentChart.ParentMap (H.rep d).invariant e.1) := by
  obtain ⟨a,b,_,_,hk⟩ := hk
  obtain ⟨q,ha,hb,_,_⟩ := hk.1
  exact ⟨HierarchicalRankReadout.parent_map_exists (H.rep d) c.1 a q ((H.properAtlas d).parent k q c.1 a ha),
    HierarchicalRankReadout.parent_map_exists (H.rep d) e.1 b q ((H.properAtlas d).parent k q e.1 b hb)⟩

/-- The pairwise conditions are imposed on all represented pairs at thinned
    levels, and on mixed pairs only at separated parent types. -/
def FineAllowed {i j : Copy P} (x : X i.1) (y : X j.1) : Prop :=
    (∀ k, Tied H P p k → ¬ H.Strict k x y) ∧
    (i ≠ j → ∀ k, Separated H P p k → ¬ H.Together k x y)

theorem fineAllowed_swap {i j : Copy P} {x : X i.1} {y : X j.1} :
    FineAllowed H P p (i := i) (j := j) x y ↔ FineAllowed H P p (i := j) (j := i) y x := by
  constructor <;> intro h
  · exact ⟨fun k hk hs => h.1 k hk ((strict_swap H).mpr hs),
      fun hne k hk hs => h.2 (Ne.symm hne) k hk ((together_swap H).mpr hs)⟩
  · exact ⟨fun k hk hs => h.1 k hk ((strict_swap H).mp hs),
      fun hne k hk hs => h.2 (Ne.symm hne) k hk ((together_swap H).mp hs)⟩

theorem fineAllowed_site : FineAllowed H P p (i := c) (j := e) p.left p.right :=
  ⟨fun _ h => tied_not_strict H P p h,fun _ _ h => h.2⟩

theorem fineAllowed_diag {i : Copy P} (x : X i.1) : FineAllowed H P p (i := i) (j := i) x x :=
  ⟨fun k _ => no_strict_diagonal H k _ _,fun h => (h rfl).elim⟩

/-- A mask is a predicate on the actual finite projected label type. -/
def Mask (i j : Copy P) (a : Atlas.ProjectedColour (A := A) i.1 j.1) : Prop :=
    ∃ x : X i.1, ∃ y : X j.1,
      pairProject H (copyLabels P i) (copyLabels P j) x y = a ∧
      FineAllowed H P p (i := i) (j := j) x y

theorem mask_iff {i j : Copy P} {x : X i.1} {y : X j.1}
    {a : Atlas.ProjectedColour (A := A) i.1 j.1}
    (he : pairProject H (copyLabels P i) (copyLabels P j) x y = a) :
    Mask H P p i j a ↔ FineAllowed H P p (i := i) (j := j) x y := by
  constructor
  · rintro ⟨u,z,h,hgood⟩
    exact ⟨fun k hk hs => hgood.1 k hk ((pairProject_status H (he.trans h.symm) k).2.mp hs),
      fun hne k hk ht => hgood.2 hne k hk ((pairProject_status H (he.trans h.symm) k).1.mp ht)⟩
  · exact fun h => ⟨x,y,he,h⟩

theorem mask_site : Mask H P p c e p.label :=
  ⟨p.left,p.right,pairProject_visible H p.visible,fineAllowed_site H P p⟩

theorem mask_diag {i : Copy P} (x : X i.1) : Mask H P p i i (Sum.inl (A.identity i.1)) :=
  ⟨x,x,(pairProject_identity H _ _ _ _).mpr rfl,fineAllowed_diag H P p x⟩

theorem mask_converse {i j : Copy P} {a : Atlas.ProjectedColour (A := A) i.1 j.1}
    (h : Mask H P p i j a) : Mask H P p j i (converseLabel i.1 j.1 a) := by
  obtain ⟨x,y,he,ha⟩ := h
  exact ⟨y,x,(pairProject_converse H _ _ x y).trans (congrArg (converseLabel i.1 j.1) he),
    (fineAllowed_swap H P p).mp ha⟩

/-- On the two distinct copies, the masks exclude every hidden mixed edge. -/
theorem allowed_mixed_visible (hne : c ≠ e) {x : X c.1} {y : X e.1}
    (hg : PairGood H (copyLabels P c) (copyLabels P e) x y)
    (hr : PairGood H (copyLabels P e) (copyLabels P c) y x)
    (ha : FineAllowed H P p (i := c) (j := e) x y) :
    ¬ ∃ k, H.Hidden k (copyLabels P c) (copyLabels P e) x y := by
  rintro ⟨k,hk⟩
  rcases relevant_cases H P p (show Relevant H P c e k from ⟨x,y,hg,hr,hk⟩) with ht | hs
  · exact ha.1 k ht hk.1
  · exact ha.2 hne k hs (strict_together_rank H hk.1)

/-- The chosen visible label determines the same classification for every
    other representative. -/
theorem classification_iff (q : Site H P c e) (he : p.label = q.label) (k : H.Rank) :
    (Tied H P p k ↔ Tied H P q k) ∧ (Separated H P p k ↔ Separated H P q k) := by
  have ht := H.together_fine (Sum.inl.inj he) (k := k)
  exact ⟨and_congr_right (fun _ => ht),and_congr_right (fun _ => not_congr ht)⟩

/-- Common proper relevant parent types form a chain in the actual forest. -/
theorem relevant_chain {d f : CutIndex.Kind A} {k : H.ProperType d} {l : H.ProperType f}
    (hk : Relevant H P c e (.inr ⟨d,k⟩)) (hl : Relevant H P c e (.inr ⟨f,l⟩)) :
    d ≤ f ∨ f ≤ d := by
  let u := (relevant_maps H P hk).1.some
  let v := (relevant_maps H P hl).1.some
  let hh := full_edge_transitive hom
  let hno := StandardNonhard.obstructionFree nonhard hom
  obtain ⟨x,_,_,_⟩ := hk
  have ha := BinarySections.pointAlign_of_homogeneous hom c.1
  have hcomp := CutChain.comparable hno (Hom.kernel u) (Hom.kernel v)
    (real_kernel_invariant _ u hh) (real_kernel_invariant _ v hh) ha
  have eq (a b : CutIndex.Kind A) : CutIndex.Ancestor (H.rep a) (H.rep b) ↔ a ≤ b := by
    change (H.rep a).kind ≤ (H.rep b).kind ↔ a ≤ b
    rw [H.repKind,H.repKind]
  rcases hcomp with h | h
  · exact Or.inl ((eq d f).mp ⟨Hom.factor u v (u.surjective ((H.rep d).transitive hh) x) h⟩)
  · exact Or.inr ((eq f d).mp ⟨Hom.factor v u (v.surjective ((H.rep f).transitive hh) x) h⟩)

/-- At every relevant parent, same-parent equality is inherited by coarser
    relevant parents, even between distinct copied sorts. -/
theorem together_ancestor {d f : CutIndex.Kind A} {k : H.ProperType d} {l : H.ProperType f}
    (hk : Relevant H P c e (.inr ⟨d,k⟩)) (hl : Relevant H P c e (.inr ⟨f,l⟩))
    (hdf : d ≤ f) {x : X c.1} {y : X e.1} (ht : H.Together (.inr ⟨d,k⟩) x y) :
    H.Together (.inr ⟨f,l⟩) x y := by
  let hkc := (relevant_maps H P hk).1
  let hke := (relevant_maps H P hk).2
  let hlc := (relevant_maps H P hl).1
  let hle := (relevant_maps H P hl).2
  have hmap : CutIndex.Ancestor (H.rep d) (H.rep f) := by
    change (H.rep d).kind ≤ (H.rep f).kind
    rwa [H.repKind,H.repKind]
  have he := (same_parent_iff H P (H.rep d) hkc hke x y).mp
    ((relevant_parent H P hk (i := c) (j := e) (Or.inl rfl) (Or.inr rfl) x y).mp ht)
  have hf := agrees_up (full_edge_transitive hom) (StandardNonhard.obstructionFree nonhard hom)
    (H.rep d) (H.rep f) hmap.some hkc.some hke.some hlc.some hle.some he
  exact (relevant_parent H P hl (i := c) (j := e) (Or.inl rfl) (Or.inr rfl) x y).mpr
    ((same_parent_iff H P (H.rep f) hlc hle x y).mpr hf)

/-- All tied proper levels are strictly above all separated levels. -/
theorem separated_below_tied {d f : CutIndex.Kind A} {k : H.ProperType d} {l : H.ProperType f}
    (hk : Separated H P p (.inr ⟨d,k⟩)) (hl : Tied H P p (.inr ⟨f,l⟩)) : d < f := by
  have hn : ¬ f ≤ d := fun h => hk.2 (together_ancestor H P hl.1 hk.1 h hl.2)
  exact lt_of_le_not_ge ((relevant_chain H P hk.1 hl.1).resolve_right hn) hn

/-- The nonempty family of separated parent kinds has a greatest member.
    No finiteness of the raw rank indices is needed. -/
theorem greatest_separated (hn : ∃ k, Separated H P p k) :
    ∃ (d : CutIndex.Kind A) (k : H.ProperType d), Separated H P p (.inr ⟨d,k⟩) ∧
      ∀ (f : CutIndex.Kind A) (l : H.ProperType f), Separated H P p (.inr ⟨f,l⟩) → f ≤ d := by
  classical
  let : Finite (CutIndex.Kind A) := CutIndex.kind_finite
  let : Fintype (CutIndex.Kind A) := Fintype.ofFinite _
  let U := (Finset.univ : Finset (CutIndex.Kind A)).filter
    (fun d => ∃ k : H.ProperType d, Separated H P p (.inr ⟨d,k⟩))
  have hu : U.Nonempty := by
    obtain ⟨r,hr⟩ := hn
    cases r with
    | inl r => exact (separated_not_root H P p r hr).elim
    | inr r =>
      obtain ⟨d,k⟩ := r
      exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,hr⟩⟩
  obtain ⟨d,hd⟩ := U.exists_maximal hu
  obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hd.1).2
  refine ⟨d,k,hk,?_⟩
  intro f l hl
  rcases relevant_chain H P hk.1 hl.1 with h | h
  · exact hd.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,hl⟩) h
  · exact h

/-- For mixed pairs, separation at the largest separated parent is
    exactly the collection of all the separation tests. -/
theorem separated_mask_greatest {d : CutIndex.Kind A} {k : H.ProperType d}
    (hk : Separated H P p (.inr ⟨d,k⟩))
    (hmax : ∀ (f : CutIndex.Kind A) (l : H.ProperType f), Separated H P p (.inr ⟨f,l⟩) → f ≤ d)
    (x : X c.1) (y : X e.1) :
    (∀ r, Separated H P p r → ¬ H.Together r x y) ↔ ¬ H.Together (.inr ⟨d,k⟩) x y := by
  refine ⟨fun h => h _ hk,?_⟩
  intro h r hr ht
  cases r with
  | inl r => exact separated_not_root H P p r hr
  | inr r =>
    obtain ⟨f,l⟩ := r
    exact h (together_ancestor H P hr.1 hk.1 (hmax f l hr) ht)

/-- The absence of separated ranks really removes all mixed separation
    tests; otherwise only the greatest actual parent is needed. -/
theorem fineAllowed_greatest (hne : c ≠ e) {d : CutIndex.Kind A} {k : H.ProperType d}
    (hk : Separated H P p (.inr ⟨d,k⟩))
    (hmax : ∀ (f : CutIndex.Kind A) (l : H.ProperType f), Separated H P p (.inr ⟨f,l⟩) → f ≤ d)
    (x : X c.1) (y : X e.1) :
    FineAllowed H P p (i := c) (j := e) x y ↔
      (∀ r, Tied H P p r → ¬ H.Strict r x y) ∧
        ¬ SameParent (SafeParentChart.chart (H.rep d).invariant) x y := by
  have ht := relevant_parent H P hk.1 (i := c) (j := e) (Or.inl rfl) (Or.inr rfl) x y
  unfold FineAllowed
  exact and_congr_right (fun _ => (show (c ≠ e → _) ↔ _ from ⟨fun h => h hne,fun h _ => h⟩).trans
    ((separated_mask_greatest H P p hk hmax x y).trans (not_congr ht)))


/-- The diagonal always meets the normalized pair test. -/
theorem pairGood_diag {i : Copy P} (x : X i.1) :
    PairGood H (copyLabels P i) (copyLabels P i) x x := by
  refine ⟨fun k _ h => (lt_irrefl _ h).elim,?_⟩
  intro k hk
  exact (no_strict_diagonal H k _ _ hk.1).elim

variable (M : Model.{0,v,0} (copyLanguage P A))

/-- Read an actual pair by a simultaneous normalized finite lift. -/
theorem actual_pair (ha : ExactAge H P M) {i j : Copy P} (x : M.Point i) (y : M.Point j) :
    ∃ a : X i.1, ∃ b : X j.1,
      PairGood H (copyLabels P i) (copyLabels P j) a b ∧
      PairGood H (copyLabels P j) (copyLabels P i) b a ∧
      pairProject H (copyLabels P i) (copyLabels P j) a b = M.colour i j x y := by
  let L : List (Sigma M.Point) := [⟨i,x⟩,⟨j,y⟩]
  obtain ⟨f,hv,hm,hcol⟩ := lift_frame H P M ha L
  let a : Frame H P M L i := ⟨x,by simp [L]⟩
  let b : Frame H P M L j := ⟨y,by simp [L]⟩
  have hg := (good_iff H P f).mp ⟨hv,hm⟩
  exact ⟨f i a,f j b,hg i j a b,hg j i b a,hcol i j a b⟩

/-- Both directed pair tests are sufficient to realize a pair. -/
theorem realize_pair (ha : ExactAge H P M) (x : X c.1) (y : X e.1)
    (hg : PairGood H (copyLabels P c) (copyLabels P e) x y)
    (hr : PairGood H (copyLabels P e) (copyLabels P c) y x) :
    ∃ a : M.Point c, ∃ b : M.Point e,
      M.colour c e a b = pairProject H (copyLabels P c) (copyLabels P e) x y := by
  classical
  let L : RealAlgebraicity.Frame (fun i : Copy P => X i.1) := {⟨c,x⟩,⟨e,y⟩}
  let f : Lift (X := X) P (RealAlgebraicity.Family L) := fun _ a => a.val
  have hgood : Valid H P f ∧ Maximal H P f := by
    apply (good_iff H P f).mpr
    intro i j a b
    have h1 := a.property
    have h2 := b.property
    change (⟨i,a.val⟩ : Sigma (fun i : Copy P => X i.1)) ∈ L at h1
    change (⟨j,b.val⟩ : Sigma (fun i : Copy P => X i.1)) ∈ L at h2
    simp only [L,Finset.mem_insert,Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have hi : i = c := congrArg Sigma.fst h1
      have hj : j = c := congrArg Sigma.fst h2
      subst i; subst j
      have hx : a.val = x := eq_of_heq (Sigma.mk.inj h1).2
      have hy : b.val = x := eq_of_heq (Sigma.mk.inj h2).2
      simpa only [f,hx,hy] using pairGood_diag H P (i := c) x
    · have hi : i = c := congrArg Sigma.fst h1
      have hj : j = e := congrArg Sigma.fst h2
      subst i; subst j
      have hx : a.val = x := eq_of_heq (Sigma.mk.inj h1).2
      have hy : b.val = y := eq_of_heq (Sigma.mk.inj h2).2
      simpa only [f,hx,hy] using hg
    · have hi : i = e := congrArg Sigma.fst h1
      have hj : j = c := congrArg Sigma.fst h2
      subst i; subst j
      have hx : a.val = y := eq_of_heq (Sigma.mk.inj h1).2
      have hy : b.val = x := eq_of_heq (Sigma.mk.inj h2).2
      simpa only [f,hx,hy] using hr
    · have hi : i = e := congrArg Sigma.fst h1
      have hj : j = e := congrArg Sigma.fst h2
      subst i; subst j
      have hx : a.val = y := eq_of_heq (Sigma.mk.inj h1).2
      have hy : b.val = y := eq_of_heq (Sigma.mk.inj h2).2
      simpa only [f,hx,hy] using pairGood_diag H P (i := e) y
  obtain ⟨g,hg⟩ := realize_assignment H P M ha (RealAlgebraicity.family_finite L) f hgood.1 hgood.2
  let a : RealAlgebraicity.Family L c := ⟨x,by simp [L]⟩
  let b : RealAlgebraicity.Family L e := ⟨y,by simp [L]⟩
  exact ⟨g c a,g e b,hg c e a b⟩

/-- The selected visible label really occurs in the exact projected age. -/
theorem realize_site (ha : ExactAge H P M) :
    ∃ x : M.Point c, ∃ y : M.Point e, M.colour c e x y = p.label := by
  obtain ⟨x,y,h⟩ := realize_pair H P M ha p.left p.right p.good p.goodRev
  exact ⟨x,y,h.trans (pairProject_visible H p.visible)⟩


/-- Relevance is not a one-directional eligibility approximation: it is
    witnessed by an actual pair of the exact age with a hidden rank. -/
theorem relevant_actual (ha : ExactAge H P M) (k : H.Rank) :
    Relevant H P c e k ↔ ∃ (x : M.Point c) (y : M.Point e) (a : X c.1) (b : X e.1),
      H.Hidden k (copyLabels P c) (copyLabels P e) a b ∧
      pairProject H (copyLabels P c) (copyLabels P e) a b = M.colour c e x y := by
  constructor
  · rintro ⟨a,b,hg,hr,hk⟩
    obtain ⟨x,y,h⟩ := realize_pair H P M ha a b hg hr
    exact ⟨x,y,a,b,hk,h.symm⟩
  · rintro ⟨x,y,a,b,hk,h⟩
    obtain ⟨u,z,hg,hr,hcol⟩ := actual_pair H P M ha x y
    have hs := (pairProject_status H (h.trans hcol.symm) k).2.mp hk.1
    exact ⟨u,z,hg,hr,hs,hk.2⟩


/-- Every visible realized label supplies a site with both pair tests. -/
theorem site_of_label (ha : ExactAge H P M) (x : M.Point c) (y : M.Point e)
    {a : A.Colour c.1 e.1} (he : M.colour c e x y = Sum.inl a) :
    ∃ q : Site H P c e, q.label = Sum.inl a := by
  obtain ⟨u,z,hg,hr,hcol⟩ := actual_pair H P M ha x y
  have hv : ¬ ∃ k, H.Hidden k (copyLabels P c) (copyLabels P e) u z := by
    rintro ⟨k,hk⟩
    have h := hcol.trans he
    rw [pairProject_hidden H hk] at h
    contradiction
  exact ⟨⟨u,z,hg,hr,hv⟩,(pairProject_visible H hv).symm.trans (hcol.trans he)⟩

/-- The masks admit no hidden mixed label in the actual projected age. -/
theorem actual_mixed_visible (ha : ExactAge H P M) (hne : c ≠ e)
    (x : M.Point c) (y : M.Point e) (hm : Mask H P p c e (M.colour c e x y)) :
    ∃ a : A.Colour c.1 e.1, M.colour c e x y = Sum.inl a := by
  obtain ⟨u,z,hg,hr,hcol⟩ := actual_pair H P M ha x y
  have hv := allowed_mixed_visible H P p hne hg hr ((mask_iff H P p hcol).mp hm)
  exact ⟨A.colour c.1 e.1 u z,hcol.symm.trans (pairProject_visible H hv)⟩

/-- Restrict every pair, including the diagonal of every variable. -/
def Admitted {V : Copy P → Type v} (g : Assignment V M.Point) : Prop :=
  ∀ i j x y, (i = c ∨ i = e) ∧ (j = c ∨ j = e) ∧ Mask H P p i j (M.colour i j (g i x) (g j y))

/-- The pair tests have exactly the prescribed meaning in every fine lift. -/
theorem admitted_iff {V : Copy P → Type v} (g : Assignment V M.Point)
    (f : Lift (X := X) P V)
    (hcol : ∀ i j x y, pairProject H (copyLabels P i) (copyLabels P j) (f i x) (f j y) =
      M.colour i j (g i x) (g j y)) :
    Admitted H P p M g ↔ ∀ i j x y, (i = c ∨ i = e) ∧ (j = c ∨ j = e) ∧
      FineAllowed H P p (i := i) (j := j) (f i x) (f j y) := by
  unfold Admitted
  constructor <;> intro h i j x y
  · obtain ⟨hi,hj,hm⟩ := h i j x y
    exact ⟨hi,hj,(mask_iff H P p (hcol i j x y)).mp hm⟩
  · obtain ⟨hi,hj,hm⟩ := h i j x y
    exact ⟨hi,hj,(mask_iff H P p (hcol i j x y)).mpr hm⟩

variable (N : FiniteListNetwork M.palette)

def pairConstraint (i j : Sigma N.Var) : BinaryConstraint M.palette N.Var where
  s := i.1
  t := j.1
  left := i.2
  right := j.2
  allowed := fun a => (i.1 = c ∨ i.1 = e) ∧ (j.1 = c ∨ j.1 = e) ∧ Mask H P p i.1 j.1 a

/-- Enforce all comparison tests with a finite family of binary lists. -/
def comparisonNetwork : FiniteListNetwork M.palette where
  Var := N.Var
  varEnum := N.varEnum
  covers := N.covers
  constraints := N.constraints ++ N.varEnum.flatMap (fun i => N.varEnum.map (pairConstraint H P p M N i))

theorem comparisonNetwork_correct :
    (comparisonNetwork H P p M N).Sat ↔
    ∃ g : Assignment N.Var M.Point, (∀ b ∈ N.constraints, b.Holds g) ∧ Admitted H P p M g := by
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g,fun b hb => hg b (List.mem_append_left _ hb),?_⟩
    intro i j x y
    exact hg (pairConstraint H P p M N ⟨i,x⟩ ⟨j,y⟩) (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨⟨i,x⟩,N.covers _,List.mem_map_of_mem (N.covers ⟨j,y⟩)⟩))
  · rintro ⟨g,hg,ha⟩
    refine ⟨g,fun b hb => ?_⟩
    rcases List.mem_append.mp hb with hb | hb
    · exact hg b hb
    · obtain ⟨i,_,he⟩ := List.mem_flatMap.mp hb
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
      exact ha i.1 j.1 i.2 j.2

end Comparison
end NspFormalization.ProjectedComparisonMasks
