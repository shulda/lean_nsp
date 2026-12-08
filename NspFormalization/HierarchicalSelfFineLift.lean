import NspFormalization.HierarchicalSelfCuts
import NspFormalization.HierarchicalSelfRankKit
import NspFormalization.HierarchicalRankCoverage

set_option maxHeartbeats 3000000

namespace NspFormalization.HierarchicalSelfFineLift
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalNormalization HierarchicalProjectionMatch HierarchicalCopiedAge
open HierarchicalRankReadout HierarchicalSelfRecurrence HierarchicalSelfCuts HierarchicalSelfRankKit
open CutGeometry TopCuts RankTransversal CoordinateForest OrbitAvoidance ExteriorProfiles RankOrdered
open SafeBandProjectedAP
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels)
open SafeBandRecurrence (Single slot display single_finite display_slot)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)

/-- Only realized self ranks need an orientation kit. -/
abbrev RealRank (s : S) := {k : H.Rank // ∃ x y : X s, H.Strict k x y}
noncomputable def kit {s : S} (k : RealRank H s) : Kit H k.val s :=
  Classical.choice (by obtain ⟨x,y,h⟩ := k.property; exact exists_kit H k.val h)

section Diagram
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (c : Copy P)
variable {I : Type v} (d : I → I → M.palette.Colour c c)

local notation "l" => copyLabels P c

/-- Orders are chosen once per actual lower cut. -/
structure Orders where
  num : {D : Setoid (X c.1) // ColourInvariant (A.colour c.1 c.1) D} → I → Nat
  eq_iff : ∀ D i j, num D i = num D j ↔ Read H P M c d D.val i j

variable {H P M c d}
noncomputable def Orders.atRank (O : Orders H P M c d) (k : RealRank H c.1) : I → Nat :=
  O.num ⟨(kit H k).cuts.lower,(kit H k).cuts.adjacent.lower⟩

variable (H P M c d)
/-- The order on the lower cut determines the signs of all refined edges. -/
theorem exists_orders [Finite I] (hL : LocalLifts H P M c d)
    (hd : ∀ i, d i i = M.palette.identity c)
    (hc : ∀ i j, d j i = M.palette.converse c c (d i j)) : Nonempty (Orders H P M c d) := by
  obtain ⟨r,hr⟩ := exists_all_class_orders H P M c d hL hd hc
  exact ⟨⟨r,hr⟩⟩

variable (O : Orders H P M c d)
/-- A fine label is prescribed identically by every local witness. -/
def Compatible (i j : I) (p : A.Colour c.1 c.1) : Prop := ∀ x y : X c.1,
  pairProject H l l x y = d i j →
  ((¬ ∃ k, H.Strict k x y) → p = A.colour c.1 c.1 x y) ∧
  (∀ k : RealRank H c.1, H.Strict k.val x y →
    p = (kit H k).orientedColour (O.atRank k i) (O.atRank k j))

/-- For one copy all strict selected ranks are hidden. The profile uniquely
    recovers the rank, so the prescription is independent of the witness. -/
theorem compatible_exists (hL : LocalLifts H P M c d) (i j : I) :
    ∃ p, Compatible H P M c d O i j p := by
  obtain ⟨x,y,_,he,_,_,_,_,_⟩ := hL i j j
  by_cases hh : ∃ k, H.Strict k x y
  · obtain ⟨k,hk⟩ := hh
    let r : RealRank H c.1 := ⟨k,x,y,hk⟩
    refine ⟨(kit H r).orientedColour (O.atRank r i) (O.atRank r j),?_⟩
    intro a b hab
    have heq := hab.trans he.symm
    have hs : ∃ k', H.Strict k' a b := by
      by_contra hn
      rw [pairProject_visible H (x := a) (y := b) (fun ⟨z,hz⟩ => hn ⟨z,hz.1⟩),pairProject_hidden H ⟨hk,rfl⟩] at heq
      cases heq
    refine ⟨fun h => (h hs).elim,?_⟩
    intro u hu
    rw [pairProject_hidden H ⟨hu,rfl⟩,pairProject_hidden H ⟨hk,rfl⟩] at heq
    have hku := profile_rank H ((rank_allowed_iff H u.val a b).mpr hu)
      ((rank_allowed_iff H k x y).mpr hk) (Sum.inr.inj heq)
    have eq : u = r := Subtype.ext hku
    subst u
    rfl
  · refine ⟨A.colour c.1 c.1 x y,?_⟩
    intro a b hab
    have heq := hab.trans he.symm
    rw [pairProject_visible H (x := x) (y := y) (fun ⟨z,hz⟩ => hh ⟨z,hz.1⟩)] at heq
    constructor
    · intro ha
      rw [pairProject_visible H (x := a) (y := b) (fun ⟨z,hz⟩ => ha ⟨z,hz.1⟩)] at heq
      exact (Sum.inl.inj heq).symm
    · intro u hu
      rw [pairProject_hidden H ⟨hu,rfl⟩] at heq
      cases heq

variable {O}
/-- A refinement is a simultaneous compatible choice on the whole diagram. -/
structure Refinement where
  fine : I → I → A.Colour c.1 c.1
  compatible : ∀ i j, Compatible H P M c d O i j (fine i j)

variable {H P M c d}
variable (R : Refinement H P M c d (O := O))

/-- On visible pairs the exact fine label is retained. -/
theorem Refinement.visible {i j : I} {x y : X c.1}
    (he : pairProject H l l x y = d i j) (hv : ¬ ∃ k, H.Strict k x y) :
    R.fine i j = A.colour c.1 c.1 x y := (R.compatible i j x y he).1 hv

/-- The fine label at a hidden rank is the coherent signed colour. -/
theorem Refinement.hidden {i j : I} {x y : X c.1} (k : RealRank H c.1)
    (he : pairProject H l l x y = d i j) (hs : H.Strict k.val x y) :
    R.fine i j = (kit H k).orientedColour (O.atRank k i) (O.atRank k j) :=
  (R.compatible i j x y he).2 k hs

/-- The refinement is realized as an individual pair, with exactly the old
    projected label, maximality, and the same status in every invariant cut. -/
theorem Refinement.pair {i j : I} {x y : X c.1}
    (he : pairProject H l l x y = d i j) (hg : PairGood H l l x y) :
    ∃ a b : X c.1, A.colour c.1 c.1 a b = R.fine i j ∧
      pairProject H l l a b = d i j ∧ PairGood H l l a b := by
  by_cases hh : ∃ k, H.Strict k x y
  · obtain ⟨k,hk⟩ := hh
    let r : RealRank H c.1 := ⟨k,x,y,hk⟩
    let K := kit H r
    let p := K.orientedColour (O.atRank r i) (O.atRank r j)
    have hp : RankColour K.cuts.lower K.cuts.upper p := K.oriented_rank _ _
    obtain ⟨a,b,hab,hs⟩ := hp
    have hs' := (K.cuts.strict_iff a b).mpr hs
    have hpmax : RankMaximal H k p := K.oriented_maximal _ _
    have hprofile := K.oriented_profile ((rank_allowed_iff H k x y).mpr hk) (hg.2 k ⟨hk,rfl⟩)
      (O.atRank r i) (O.atRank r j)
    refine ⟨a,b,hab.trans (R.hidden r he hk).symm,?_,?_,?_⟩
    · rw [pairProject_hidden H ⟨hs',rfl⟩,hab,← hprofile,← pairProject_hidden H ⟨hk,rfl⟩]
      exact he
    · intro z _ hlt
      exact (lt_irrefl _ hlt).elim
    · intro z hz
      have eq := H.strict_unique hz.1 hs'
      subst z
      exact hab.symm ▸ hpmax
  · exact ⟨x,y,(R.visible he hh).symm,he,hg⟩

/-- All replacement pairs retain every original invariant cut. -/
theorem Refinement.pair_cut {i j : I} {x y a b : X c.1}
    (he : pairProject H l l x y = d i j) (hg : PairGood H l l x y)
    (hab : A.colour c.1 c.1 a b = R.fine i j) {D : Setoid (X c.1)}
    (hD : ColourInvariant (A.colour c.1 c.1) D) : D.r a b ↔ D.r x y := by
  obtain ⟨u,v,huv,hpr,_⟩ := R.pair he hg
  exact (hD _ _ _ _ (hab.trans huv.symm)).trans (pairProject_cut H hD (hpr.trans he.symm))

/-- A simultaneous choice exists; no pair-by-pair order choices occur. -/
theorem exists_refinement (O : Orders H P M c d) (hL : LocalLifts H P M c d) :
    Nonempty (Refinement H P M c d (O := O)) := by
  classical
  choose f hf using compatible_exists H P M c d O hL
  exact ⟨⟨f,hf⟩⟩

/-- Each pair of the full refinement has a good actual witness. -/
theorem Refinement.pair_at (hL : LocalLifts H P M c d) (i j : I) :
    ∃ a b : X c.1, A.colour c.1 c.1 a b = R.fine i j ∧
      pairProject H l l a b = d i j ∧ PairGood H l l a b := by
  obtain ⟨x,y,_,he,_,_,hg,_,_⟩ := hL i j j
  exact R.pair he hg

/-- The order labels are equal exactly when the original pair is tied at
    this rank's lower cut, read through any local witness. -/
theorem order_eq_iff (k : RealRank H c.1) {i j : I} {x y : X c.1}
    (he : pairProject H l l x y = d i j) :
    O.atRank k i = O.atRank k j ↔ (kit H k).cuts.lower.r x y :=
  (O.eq_iff _ _ _).trans (read_iff H P M c d (kit H k).cuts.adjacent.lower he)

/-- Reversal uses the same rank kit and the same cut order, so its fine
    colour is the actual converse, even for an originally hidden profile. -/
theorem Refinement.converse (hL : LocalLifts H P M c d)
    (hc : ∀ i j, d j i = M.palette.converse c c (d i j)) (i j : I) :
    R.fine j i = A.converse c.1 c.1 (R.fine i j) := by
  obtain ⟨x,y,_,he,_,_,_,_,_⟩ := hL i j j
  have he' : pairProject H l l y x = d j i := by
    rw [pairProject_converse H,he]
    exact (hc i j).symm
  by_cases hh : ∃ k, H.Strict k x y
  · obtain ⟨k,hk⟩ := hh
    let r : RealRank H c.1 := ⟨k,x,y,hk⟩
    have hk' := ((HierarchicalCopiedAge.hidden_swap H k).mp (show H.Hidden k l l x y from ⟨hk,rfl⟩)).1
    have hn : O.atRank r i ≠ O.atRank r j := fun h =>
      (((kit H r).cuts.strict_iff x y).mp hk).2 ((order_eq_iff (O := O) r he).mp h)
    rw [R.hidden r he hk,R.hidden r he' hk']
    exact (kit H r).oriented_flip hn
  · have hh' : ¬ ∃ k, H.Strict k y x := by
      rintro ⟨k,hk⟩
      exact hh ⟨k,((HierarchicalCopiedAge.hidden_swap H k).mpr (show H.Hidden k l l y x from ⟨hk,rfl⟩)).1⟩
    rw [R.visible he hh,R.visible he' hh']
    exact A.colour_converse _ _ _ _

/-- Identity and separation are unchanged by the replacement. -/
theorem Refinement.identity_iff (hL : LocalLifts H P M c d) (i j : I) :
    R.fine i j = A.identity c.1 ↔ d i j = M.palette.identity c := by
  obtain ⟨x,y,_,he,_,_,hg,_,_⟩ := hL i j j
  obtain ⟨a,b,hab,hpr,_⟩ := R.pair he hg
  rw [← hab,← hpr]
  exact (A.identity_iff c.1 a b).trans (pairProject_identity H l l a b).symm

/-- Comparison of upper cuts is a total preorder on realized ranks. -/
def Below (r k : RealRank H c.1) : Prop := Refines (kit H r).cuts.upper (kit H k).cuts.upper

theorem below_total (r k : RealRank H c.1) : Below r k ∨ Below k r :=
  CutChain.comparable (StandardNonhard.obstructionFree nonhard hom) _ _
    (kit H r).cuts.adjacent.upper (kit H k).cuts.adjacent.upper
    (BinarySections.pointAlign_of_homogeneous hom c.1)

/-- Every nonempty finite list in a total preorder has a largest member. -/
private theorem list_max {α : Type v} (rel : α → α → Prop)
    (refl : ∀ a, rel a a) (trans : ∀ a b c, rel a b → rel b c → rel a c)
    (total : ∀ a b, rel a b ∨ rel b a) (a : α) (xs : List α) :
    ∃ b ∈ a :: xs, ∀ c ∈ a :: xs, rel c b := by
  induction xs generalizing a with
  | nil => exact ⟨a,by simp,by simpa using refl a⟩
  | cons x xs ih =>
    obtain ⟨b,hb,hmax⟩ := ih x
    rcases total a b with hab | hba
    · refine ⟨b,List.mem_cons_of_mem _ hb,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hab
      · exact hmax _ hc
    · refine ⟨a,List.mem_cons_self,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact refl _
      · exact trans _ _ _ (hmax _ hc) hba

/-- At most one selected rank occurs on any pair. -/
private noncomputable def pairRanks (x y : X c.1) : List (RealRank H c.1) := by
  classical
  exact if h : ∃ k, H.Strict k x y then [⟨Classical.choose h,x,y,Classical.choose_spec h⟩] else []

private theorem mem_pairRanks (x y : X c.1) (r : RealRank H c.1) :
    r ∈ pairRanks (H := H) (c := c) x y ↔ H.Strict r.val x y := by
  classical
  unfold pairRanks
  split
  · rename_i h
    simp only [List.mem_singleton]
    constructor
    · rintro rfl
      exact Classical.choose_spec h
    · intro hr
      exact Subtype.ext (H.strict_unique hr (Classical.choose_spec h))
  · rename_i h
    exact ⟨fun h => False.elim (List.not_mem_nil h),fun hr => (h ⟨r.val,hr⟩).elim⟩

/-- Select the greatest hidden rank among the three edges of an actual
    triangle, without any requirement on the ranks of retained edges. -/
theorem exists_maximal_hidden (x y z : X c.1)
    (hex : ∃ r : RealRank H c.1, H.Strict r.val x y ∨ H.Strict r.val y z ∨ H.Strict r.val x z) :
    ∃ r : RealRank H c.1,
      (H.Strict r.val x y ∨ H.Strict r.val y z ∨ H.Strict r.val x z) ∧
      ∀ k : RealRank H c.1, (H.Strict k.val x y ∨ H.Strict k.val y z ∨ H.Strict k.val x z) → Below k r := by
  let rs := pairRanks (H := H) (c := c) x y ++ pairRanks (H := H) (c := c) y z ++ pairRanks (H := H) (c := c) x z
  have mem (r : RealRank H c.1) : r ∈ rs ↔ H.Strict r.val x y ∨ H.Strict r.val y z ∨ H.Strict r.val x z := by
    simp only [rs,List.mem_append,mem_pairRanks,or_assoc]
  obtain ⟨r,hr⟩ := hex
  have hn := (mem r).mpr hr
  cases hrlist : rs with
  | nil => rw [hrlist] at hn; exact (List.not_mem_nil hn).elim
  | cons a xs =>
    obtain ⟨b,hb,hmax⟩ := list_max (Below (H := H) (c := c)) (fun _ _ _ h => h)
      (fun _ _ _ h h' x y he => h' x y (h x y he)) (below_total (H := H) (c := c)) a xs
    rw [← hrlist] at hb hmax
    exact ⟨b,(mem b).mp hb,fun k hk => hmax k ((mem k).mpr hk)⟩

/-- The selected upper rank contains all hidden edges; if the third point
    lies outside it, both incident spokes have their original exact colours. -/
theorem Refinement.triangle_max (hL : LocalLifts H P M c d)
    (hc : ∀ i j, d j i = M.palette.converse c c (d i j))
    {i j t : I} {x y z : X c.1}
    (hxy : pairProject H l l x y = d i j) (hyz : pairProject H l l y z = d j t)
    (hxz : pairProject H l l x z = d i t)
    (r : RealRank H c.1) (hr : H.Strict r.val x y)
    (hmax : ∀ k : RealRank H c.1, (H.Strict k.val x y ∨ H.Strict k.val y z ∨ H.Strict k.val x z) → Below k r) :
    Triangle A c.1 c.1 c.1 (R.fine i j) (R.fine j t) (R.fine i t) := by
  let K := kit H r
  let a := O.atRank r i
  let b := O.atRank r j
  let e := O.atRank r t
  have h := (K.cuts.strict_iff x y).mp hr
  have hab : a ≠ b := fun he => h.2 ((order_eq_iff (O := O) r hxy).mp he)
  have fxy : R.fine i j = K.orientedColour a b := R.hidden r hxy hr
  by_cases hz : K.cuts.upper.r x z
  · have hyz' := K.cuts.upper.iseqv.trans (K.cuts.upper.iseqv.symm h.1) hz
    by_cases hxt : K.cuts.lower.r x z
    · have hyt : ¬ K.cuts.lower.r y z := fun ht => h.2 (K.cuts.lower.iseqv.trans hxt (K.cuts.lower.iseqv.symm ht))
      have hyr := (K.cuts.strict_iff y z).mpr ⟨hyz',hyt⟩
      have hae : a = e := (order_eq_iff (O := O) r hxz).mpr hxt
      have fyz : R.fine j t = K.orientedColour b e := R.hidden r hyz hyr
      obtain ⟨u,v,huv,hpr,_⟩ := R.pair_at hL i t
      have hlow := (pairProject_cut H K.cuts.adjacent.lower (hpr.trans hxz.symm)).mpr hxt
      have hsquare := K.oriented_square huv hlow a b
      have fzy : R.fine t j = K.orientedColour a b := by
        rw [R.converse hL hc j t,fyz,← hae,← (K.oriented_flip (Ne.symm hab))]
      have ht : Triangle A c.1 c.1 c.1 (R.fine i t) (R.fine t j) (R.fine i j) := by
        rw [fzy,fxy]
        exact hsquare
      simpa only [← R.converse hL hc t j] using ht.swap23
    · by_cases hyt : K.cuts.lower.r y z
      · have hxr := (K.cuts.strict_iff x z).mpr ⟨hz,hxt⟩
        have hbe : b = e := (order_eq_iff (O := O) r hyz).mpr hyt
        have fxz : R.fine i t = K.orientedColour a e := R.hidden r hxz hxr
        obtain ⟨u,v,huv,hpr,_⟩ := R.pair_at hL j t
        have hlow := (pairProject_cut H K.cuts.adjacent.lower (hpr.trans hyz.symm)).mpr hyt
        have hsquare := K.oriented_square huv hlow b a
        -- The square is on j,t,i. Swap 23, then 12.
        have ht : Triangle A c.1 c.1 c.1 (R.fine j t) (R.fine t i) (R.fine j i) := by
          rw [R.converse hL hc i t,R.converse hL hc i j,fxz,fxy,← hbe,← (K.oriented_flip hab)]
          exact hsquare
        have ht' := ht.swap23.swap12
        simpa only [← R.converse hL hc t i,← R.converse hL hc j i] using ht'
      · have hyr := (K.cuts.strict_iff y z).mpr ⟨hyz',hyt⟩
        have hxr := (K.cuts.strict_iff x z).mpr ⟨hz,hxt⟩
        have hbe : b ≠ e := fun he => hyt ((order_eq_iff (O := O) r hyz).mp he)
        have hae : a ≠ e := fun he => hxt ((order_eq_iff (O := O) r hxz).mp he)
        rw [fxy,R.hidden r hyz hyr,R.hidden r hxz hxr]
        exact K.oriented_transversal hab hbe hae
  · have hyz' : ¬ K.cuts.upper.r y z := fun h' => hz (K.cuts.upper.iseqv.trans h.1 h')
    have vxz : ¬ ∃ k, H.Strict k x z := by
      rintro ⟨k,hk⟩
      let q : RealRank H c.1 := ⟨k,x,z,hk⟩
      exact hz (hmax q (Or.inr (Or.inr hk)) x z (((kit H q).cuts.strict_iff x z).mp hk).1)
    have vyz : ¬ ∃ k, H.Strict k y z := by
      rintro ⟨k,hk⟩
      let q : RealRank H c.1 := ⟨k,y,z,hk⟩
      exact hyz' (hmax q (Or.inr (Or.inl hk)) y z (((kit H q).cuts.strict_iff y z).mp hk).1)
    rw [fxy,R.visible hyz vyz,R.visible hxz vxz]
    exact K.oriented_exterior h.1 hz a b


/-- Reversing a same-copy witness preserves its selected rank. -/
theorem strict_swap {k : H.Rank} {x y : X c.1} : H.Strict k x y ↔ H.Strict k y x := by
  constructor
  · intro h
    exact ((HierarchicalCopiedAge.hidden_swap H k).mp (show H.Hidden k l l x y from ⟨h,rfl⟩)).1
  · intro h
    exact ((HierarchicalCopiedAge.hidden_swap H k).mpr (show H.Hidden k l l y x from ⟨h,rfl⟩)).1

/-- Every locally legal projected triangle becomes an actual fine triangle. -/
theorem Refinement.triangle (hL : LocalLifts H P M c d)
    (hc : ∀ i j, d j i = M.palette.converse c c (d i j)) (i j t : I) :
    Triangle A c.1 c.1 c.1 (R.fine i j) (R.fine j t) (R.fine i t) := by
  obtain ⟨x,y,z,hxy,hyz,hxz,_,_,_⟩ := hL i j t
  have rev {a b : X c.1} {u w : I} (h : pairProject H l l a b = d u w) :
      pairProject H l l b a = d w u := by
    rw [pairProject_converse H,h]
    exact (hc u w).symm
  by_cases hex : ∃ r : RealRank H c.1, H.Strict r.val x y ∨ H.Strict r.val y z ∨ H.Strict r.val x z
  · obtain ⟨r,hr,hmax⟩ := exists_maximal_hidden (H := H) (c := c) x y z hex
    rcases hr with hr | hr | hr
    · exact R.triangle_max hL hc hxy hyz hxz r hr hmax
    · have h' := R.triangle_max hL hc hyz (rev hxz) (rev hxy) r hr (by
        intro k hk
        apply hmax k
        rcases hk with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ((strict_swap (H := H) (P := P) (c := c)).mp h))
        · exact Or.inl ((strict_swap (H := H) (P := P) (c := c)).mp h))
      simpa only [← R.converse hL hc t i,← R.converse hL hc j i] using h'.swap23.swap12
    · have h' := R.triangle_max hL hc hxz (rev hyz) hxy r hr (by
        intro k hk
        apply hmax k
        rcases hk with h | h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl ((strict_swap (H := H) (P := P) (c := c)).mp h))
        · exact Or.inl h)
      simpa only [← R.converse hL hc t j] using h'.swap23
  · have vxy : ¬ ∃ k, H.Strict k x y := fun ⟨k,hk⟩ => hex ⟨⟨k,x,y,hk⟩,Or.inl hk⟩
    have vyz : ¬ ∃ k, H.Strict k y z := fun ⟨k,hk⟩ => hex ⟨⟨k,y,z,hk⟩,Or.inr (Or.inl hk)⟩
    have vxz : ¬ ∃ k, H.Strict k x z := fun ⟨k,hk⟩ => hex ⟨⟨k,x,z,hk⟩,Or.inr (Or.inr hk)⟩
    rw [R.visible hxy vxy,R.visible hyz vyz,R.visible hxz vxz]
    exact ⟨x,y,z,rfl,rfl,rfl⟩

/-- The sorted fine diagram concentrated in the original real sort. -/
noncomputable def Refinement.labels : Labels A (Single c.1 I) := by
  rintro s t ⟨i,⟨⟨hi⟩⟩⟩ ⟨j,⟨⟨hj⟩⟩⟩
  subst s
  subst t
  exact R.fine i j

@[simp] theorem Refinement.labels_slot (i j : I) :
    R.labels c.1 c.1 (slot c.1 i) (slot c.1 j) = R.fine i j := rfl

/-- The entire fine diagram is admissible, including repeated indices. -/
theorem Refinement.admissible (hL : LocalLifts H P M c d)
    (hd : ∀ i, d i i = M.palette.identity c)
    (hc : ∀ i j, d j i = M.palette.converse c c (d i j)) : Admissible A R.labels := by
  constructor
  · rintro s ⟨i,⟨⟨hi⟩⟩⟩
    subst s
    exact (R.identity_iff hL i i).mpr (hd i)
  · rintro s t ⟨i,⟨⟨hi⟩⟩⟩ ⟨j,⟨⟨hj⟩⟩⟩
    subst s
    subst t
    exact R.converse hL hc i j
  · rintro s t u ⟨i,⟨⟨hi⟩⟩⟩ ⟨j,⟨⟨hj⟩⟩⟩ ⟨k,⟨⟨hk⟩⟩⟩
    subst s
    subst t
    subst u
    exact R.triangle hL hc i j k

include R in
/-- Realize the actual fine lift by original normality. All its projected
    pairs are good and have their prescribed projected labels. -/
theorem Refinement.realize [Finite I] (hL : LocalLifts H P M c d)
    (hd : ∀ i, d i i = M.palette.identity c)
    (hc : ∀ i j, d j i = M.palette.converse c c (d i j)) :
    ∃ f : I → X c.1, ∀ i j, PairGood H l l (f i) (f j) ∧
      pairProject H l l (f i) (f j) = d i j := by
  obtain ⟨g,hg⟩ := (R.admissible hL hd hc).realize (single_finite c.1 I) (normal _)
  let f (i : I) := g c.1 (slot c.1 i)
  refine ⟨f,fun i j => ?_⟩
  obtain ⟨a,b,hab,hpr,hgood⟩ := R.pair_at hL i j
  have he : A.colour c.1 c.1 (f i) (f j) = A.colour c.1 c.1 a b :=
    (hg c.1 c.1 (slot c.1 i) (slot c.1 j)).trans hab.symm
  exact ⟨(pairGood_fine H l l he).mpr hgood,(pairProject_fine H l l he).trans hpr⟩

variable (H P M c d)
/-- The one-copy restriction is triangle normal, for arbitrary hierarchy
    selection and copy scheme, not only the full recurrent projection. -/
theorem one_copy_normal [Finite I] (ha : ExactAge H P M)
    (hd : ∀ i, d i i = M.palette.identity c)
    (hc : ∀ i j, d j i = M.palette.converse c c (d i j))
    (ht : ∀ i j k, Triangle M.palette c c c (d i j) (d j k) (d i k)) :
    ∃ g : I → M.Point c, ∀ i j, M.colour c c (g i) (g j) = d i j := by
  have hL := localLifts_of_triangles H P M c d ha ht
  obtain ⟨O'⟩ := exists_orders H P M c d hL hd hc
  obtain ⟨R'⟩ := exists_refinement O' hL
  obtain ⟨f,hf⟩ := R'.realize hL hd hc
  obtain ⟨g,hg⟩ := normalize_single H P M ha c f
  exact ⟨g,fun i j => (hg i j (hf i j).1.2).trans (hf i j).2⟩

end Diagram

section Restriction
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (c : Copy P)

/-- The actual induced one-sort palette is normal, in the standard
    TriangleNormal interface used by the rest of the library. -/
theorem projected_self_normal (ha : ExactAge H P M) (J : Unit → Type v) :
    TriangleNormal (StandardSortFactors.selfPalette M.palette c) J := by
  intro d hf hd _
  let : Finite (Sigma J) := hf.to_finite
  let : Finite (J ()) := Finite.of_injective
    (fun x : J () => (⟨(),x⟩ : Sigma J)) (by intro x y he; exact eq_of_heq (Sigma.mk.inj he).2)
  obtain ⟨g,hg⟩ := one_copy_normal H P M c (d () ()) ha
    (hd.diagonal ()) (hd.converse () ()) (hd.triangles () () ())
  refine ⟨fun u => by cases u; exact g,?_⟩
  intro s t x y
  cases s
  cases t
  exact hg x y

end Restriction

section FullHierarchy
open HierarchicalRankCoverage DirectedWalks TransversalRecurrence
open SafeBandProjectedAge (copy_finite projected_finite)

/-- The full native hierarchy gives a homogeneous, nonhard, recurrent
    projection whose every induced one-sort palette is triangle normal. -/
theorem full_limit {n : (allHierarchy hom normal nonhard).Rank → Nat} (P : Scheme S n) :
    letI : Finite (Copy P) := copy_finite P
    ∃ B : Model.{0,v,0} (copyLanguage P A),
      Countable (Sigma B.Point) ∧ B.FiniteExtension ∧
      (∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms B.palette J) ∧
      ExactAge (allHierarchy hom normal nonhard) P B ∧
      (letI : ∀ c d, Finite (B.palette.Colour c d) := fun c d => projected_finite c.1 d.1
       PolyTimeReducible (StandardNetwork.encoding B.palette) (StandardNetwork.encoding A)
        (StandardNetwork.problem B.palette) (StandardNetwork.problem A) ∧
       ¬ NPHard (StandardNetwork.encoding B.palette) (StandardNetwork.problem B.palette)) ∧
      (∀ c (p : B.palette.Colour c c), (∃ x y : B.Point c, B.colour c c x y = p) →
        Returns (fun x y : B.Point c => B.colour c c x y = p)) ∧
      (∀ c (J : Unit → Type v), TriangleNormal (StandardSortFactors.selfPalette B.palette c) J) := by
  let : Finite (Copy P) := copy_finite P
  obtain ⟨B,hcount,hext,hhom,ha,hred,hrec⟩ := all_limit_reducible_recurrent hom normal nonhard P
  exact ⟨B,hcount,hext,hhom,ha,hred,hrec,fun c J =>
    projected_self_normal (allHierarchy hom normal nonhard) P B c ha J⟩

end FullHierarchy
end NspFormalization.HierarchicalSelfFineLift
