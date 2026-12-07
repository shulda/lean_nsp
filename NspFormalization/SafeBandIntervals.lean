import NspFormalization.SafeBandAlignmentFamily
import NspFormalization.MultiGapPlacement

set_option maxHeartbeats 1000000

namespace NspFormalization.SafeBandIntervals
open OrderPlacement OrderPlacement.LocalOrder RowSearch
universe v a

section FiniteIntervals
variable {Q : Type a} [LinearOrder Q]
variable {F : Type v} [Fintype F]

noncomputable def boundarySet (p : F → Prop) (x : F → Q) (fallback : Q) : Finset Q := by
  classical
  exact insert fallback ((Finset.univ.filter p).image x)

theorem mem_boundarySet (p : F → Prop) (x : F → Q) (fallback y : Q) :
    y ∈ boundarySet p x fallback ↔ y = fallback ∨ ∃ f, p f ∧ x f = y := by
  classical
  simp [boundarySet, Finset.mem_image, Finset.mem_filter]

theorem boundarySet_nonempty (p : F → Prop) (x : F → Q) (fallback : Q) :
    (boundarySet p x fallback).Nonempty :=
  ⟨fallback,(mem_boundarySet p x fallback fallback).mpr (Or.inl rfl)⟩

noncomputable def lowerBound (p : F → Prop) (x : F → Q) (fallback : Q) : Q :=
  (boundarySet p x fallback).max' (boundarySet_nonempty p x fallback)

noncomputable def upperBound (p : F → Prop) (x : F → Q) (fallback : Q) : Q :=
  (boundarySet p x fallback).min' (boundarySet_nonempty p x fallback)

theorem lower_spec (p : F → Prop) (x : F → Q) (c : Q) :
    lowerBound p x c = c ∨ ∃ f, p f ∧ x f = lowerBound p x c :=
  (mem_boundarySet p x c _).mp (Finset.max'_mem _ _)

theorem upper_spec (p : F → Prop) (x : F → Q) (c : Q) :
    upperBound p x c = c ∨ ∃ f, p f ∧ x f = upperBound p x c :=
  (mem_boundarySet p x c _).mp (Finset.min'_mem _ _)

theorem le_lower (p : F → Prop) (x : F → Q) (c y : Q)
    (h : y = c ∨ ∃ f, p f ∧ x f = y) : y ≤ lowerBound p x c :=
  Finset.le_max' _ _ ((mem_boundarySet p x c y).mpr h)

theorem upper_le (p : F → Prop) (x : F → Q) (c y : Q)
    (h : y = c ∨ ∃ f, p f ∧ x f = y) : upperBound p x c ≤ y :=
  Finset.min'_le _ _ ((mem_boundarySet p x c y).mpr h)

theorem lower_lt (p : F → Prop) (x : F → Q) (c y : Q)
    (hc : c < y) (hx : ∀ f, p f → x f < y) : lowerBound p x c < y := by
  rcases lower_spec p x c with h | ⟨f,hf,h⟩
  · rwa [h]
  · rw [← h]; exact hx f hf

theorem lt_upper (p : F → Prop) (x : F → Q) (c y : Q)
    (hc : y < c) (hx : ∀ f, p f → y < x f) : y < upperBound p x c := by
  rcases upper_spec p x c with h | ⟨f,hf,h⟩
  · rwa [h]
  · rw [← h]; exact hx f hf

theorem upper_mono (p q : F → Prop) (x : F → Q) (c : Q)
    (h : ∀ f, q f → p f) : upperBound p x c ≤ upperBound q x c := by
  rcases upper_spec q x c with he | ⟨f,hf,he⟩
  · exact upper_le p x c _ (Or.inl he)
  · exact upper_le p x c _ (Or.inr ⟨f,h f hf,he⟩)

variable [DenselyOrdered Q]

private theorem pairwise_before {B : Type v} {r : B → B → Prop} {xs : List B}
    (h : xs.Pairwise r) {i j : B} (hb : Before xs i j) : r i j := by
  induction hb with
  | here hm => exact (List.pairwise_cons.mp h).1 _ hm
  | later _ ih => exact ih (List.pairwise_cons.mp h).2

/-- Refine finite intervals in an injective prescribed order, using only
    monotonicity of the right endpoints. -/
theorem refine_by_position {B : Type v} [Finite B] (pos lo hi : B → Q)
    (hinj : Function.Injective pos) (hints : ∀ b, lo b < hi b)
    (hmono : ∀ b c, pos b < pos c → hi b ≤ hi c) :
    ∃ l r : B → Q, (∀ b, lo b < l b ∧ l b < r b ∧ r b < hi b) ∧
      ∀ b c, pos b < pos c → r b ≤ l c := by
  classical
  let : Fintype B := Fintype.ofFinite B
  let xs := (Finset.univ : Finset B).toList
  let ys := xs.mergeSort (fun i j => decide (pos i ≤ pos j))
  have perm : ys.Perm xs := List.mergeSort_perm _ _
  have cover (i : B) : i ∈ ys := perm.mem_iff.mpr (by simp [xs])
  have hn : ys.Nodup := perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hp : ys.Pairwise (fun i j => pos i ≤ pos j) := by
    have h := List.pairwise_mergeSort (le := fun i j => decide (pos i ≤ pos j))
      (fun i j k h h' => decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true h')))
      (fun i j => by simp [le_total]) xs
    simpa [ys] using h
  have hm : ys.Pairwise (fun i j => hi i ≤ hi j) := by
    apply List.Pairwise.imp _ hp
    intro i j h
    rcases lt_or_eq_of_le h with h | h
    · exact hmono i j h
    · rw [hinj h]
  obtain ⟨l,r,hbounds,hsep⟩ := refine_intervals ys hn lo hi (fun x _ => hints x) hm
  refine ⟨l,r,fun x => hbounds x (cover x),?_⟩
  intro i j hij
  rcases Before.total (cover i) (cover j) (fun h => (lt_irrefl _) (h ▸ hij)) with hb | hb
  · exact pairwise_before hsep hb
  · exact (not_lt_of_ge (pairwise_before hp hb) hij).elim

/-- Common successive band intervals can be chosen even if some or all
    bands are missing from the actual shared base. -/
theorem band_intervals {n : Nat} (band : F → Fin n) (x : F → Q) (bot top : Q)
    (hbt : bot < top) (hx : ∀ f, bot < x f ∧ x f < top)
    (hord : ∀ f g, band f < band g → x f < x g) :
    ∃ lo hi : Fin n → Q,
      (∀ b, bot < lo b ∧ lo b < hi b ∧ hi b < top) ∧
      (∀ b c, b < c → hi b ≤ lo c) ∧
      ∀ f, lo (band f) < x f ∧ x f < hi (band f) := by
  let l (k : Fin (n+1)) := lowerBound (fun f => (band f).val < k.val) x bot
  let r (k : Fin (n+1)) := upperBound (fun f => k.val ≤ (band f).val) x top
  have hwin (k : Fin (n+1)) : l k < r k := by
    apply lt_upper
    · exact lower_lt _ x bot top hbt (fun f _ => (hx f).2)
    · intro f hf
      exact lower_lt _ x bot (x f) (hx f).1 (fun g hg => hord g f (show (band g).val < (band f).val from lt_of_lt_of_le hg hf))
  have hm (i j : Fin (n+1)) (h : i < j) : r i ≤ r j :=
    upper_mono _ _ x top (fun f hf => le_trans (le_of_lt h) hf)
  -- The refinement is performed in the order of the right boundary's
  -- finite index, not in the order of the anchor values (which may tie).
  classical
  let xs := (Finset.univ : Finset (Fin (n+1))).toList
  let ys := xs.mergeSort (fun i j => decide (i ≤ j))
  have perm : ys.Perm xs := List.mergeSort_perm _ _
  have cover (i : Fin (n+1)) : i ∈ ys := perm.mem_iff.mpr (by simp [xs])
  have hn : ys.Nodup := perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hp : ys.Pairwise (fun i j => i ≤ j) := by
    have h := List.pairwise_mergeSort (le := fun i j : Fin (n+1) => decide (i ≤ j))
      (fun i j k h h' => decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true h')))
      (fun i j => by simp [le_total]) xs
    simpa [ys] using h
  have hr : ys.Pairwise (fun i j => r i ≤ r j) := by
    apply List.Pairwise.imp _ hp
    intro i j h
    rcases lt_or_eq_of_le h with h | h
    · exact hm i j h
    · rw [h]
  obtain ⟨p,q,hp',hsep⟩ := refine_intervals ys hn l r (fun k _ => hwin k) hr
  have hbound (k : Fin (n+1)) : l k < p k ∧ p k < r k :=
    ⟨(hp' k (cover k)).1,lt_trans (hp' k (cover k)).2.1 (hp' k (cover k)).2.2⟩
  have hstrict : StrictMono p := by
    intro i j hij
    rcases Before.total (cover i) (cover j) (ne_of_lt hij) with hb | hb
    · exact lt_of_lt_of_le (hp' i (cover i)).2.1 (pairwise_before hsep hb)
    · exact (not_lt_of_ge (pairwise_before hp hb) hij).elim
  let low (b : Fin n) : Fin (n+1) := ⟨b.val, Nat.lt_trans b.isLt (Nat.lt_succ_self n)⟩
  let high (b : Fin n) : Fin (n+1) := ⟨b.val+1,Nat.succ_lt_succ b.isLt⟩
  refine ⟨fun b => p (low b),fun b => p (high b),?_,?_,?_⟩
  · intro b
    exact ⟨lt_of_le_of_lt (le_lower _ x bot bot (Or.inl rfl)) (hbound (low b)).1,
      hstrict (Nat.lt_succ_self _),lt_of_lt_of_le (hbound (high b)).2 (upper_le _ x top top (Or.inl rfl))⟩
  · intro b c h
    exact hstrict.monotone (Nat.succ_le_of_lt h)
  · intro f
    exact ⟨lt_of_lt_of_le (hbound (low (band f))).2
      (upper_le _ x top (x f) (Or.inr ⟨f,le_rfl,rfl⟩)),
      lt_of_le_of_lt (le_lower _ x bot (x f) (Or.inr ⟨f,Nat.lt_succ_self _,rfl⟩))
        (hbound (high (band f))).1⟩

/-- The gap containing a free value is determined by the actual finite
    anchor values, with two outer sentinels. -/
noncomputable def gapLow (x : F → Q) (bot p : Q) : Q :=
  lowerBound (fun f => x f < p) x bot

noncomputable def gapHigh (x : F → Q) (top p : Q) : Q :=
  upperBound (fun f => p < x f) x top

omit [DenselyOrdered Q] in
theorem gap_contains (x : F → Q) (bot top p : Q) (h : bot < p ∧ p < top) :
    gapLow x bot p < p ∧ p < gapHigh x top p :=
  ⟨lower_lt _ x bot p h.1 (fun _ hf => hf),lt_upper _ x top p h.2 (fun _ hf => hf)⟩

omit [DenselyOrdered Q] in
theorem anchor_outside (x : F → Q) (bot top p : Q) (h : ∀ f, p ≠ x f) (f : F) :
    x f ≤ gapLow x bot p ∨ gapHigh x top p ≤ x f := by
  rcases lt_or_gt_of_ne (h f) with hp | hp
  · exact Or.inr (upper_le _ x top _ (Or.inr ⟨f,hp,rfl⟩))
  · exact Or.inl (le_lower _ x bot _ (Or.inr ⟨f,hp,rfl⟩))

omit [DenselyOrdered Q] in
theorem gapHigh_mono (x : F → Q) (top p q : Q) (h : p ≤ q) :
    gapHigh x top p ≤ gapHigh x top q :=
  upper_mono _ _ x top (fun _ hf => lt_of_le_of_lt h hf)

omit [DenselyOrdered Q] in
/-- Two unequal actual gaps have disjoint interiors. -/
theorem gap_disjoint (x : F → Q) (bot top p q : Q)
    (hp : ∀ f, p ≠ x f) (hq : ∀ f, q ≠ x f)
    (hne : (gapLow x bot p,gapHigh x top p) ≠ (gapLow x bot q,gapHigh x top q)) :
    gapHigh x top p ≤ gapLow x bot q ∨ gapHigh x top q ≤ gapLow x bot p := by
  have oneWay (a b : Q) (hab : a ≤ b) (ha : ∀ f, a ≠ x f) (hb : ∀ f, b ≠ x f)
      (hne' : (gapLow x bot a,gapHigh x top a) ≠ (gapLow x bot b,gapHigh x top b)) :
      gapHigh x top a ≤ gapLow x bot b := by
    by_contra h
    have noBetween (f : F) : ¬ (a < x f ∧ x f < b) := by
      rintro ⟨hf,hf'⟩
      exact h (le_trans (upper_le _ x top _ (Or.inr ⟨f,hf,rfl⟩))
        (le_lower _ x bot _ (Or.inr ⟨f,hf',rfl⟩)))
    have hlow : (fun f => x f < a) = (fun f => x f < b) := by
      funext f; apply propext; constructor
      · intro hf; exact lt_of_lt_of_le hf hab
      · intro hf
        rcases lt_or_gt_of_ne (ha f) with hfa | hfa
        · exact (noBetween f ⟨hfa,hf⟩).elim
        · exact hfa
    have hhigh : (fun f => a < x f) = (fun f => b < x f) := by
      funext f; apply propext; constructor
      · intro hf
        rcases lt_or_gt_of_ne (hb f) with hfb | hfb
        · exact hfb
        · exact (noBetween f ⟨hf,hfb⟩).elim
      · intro hf; exact lt_of_le_of_lt hab hf
    exact hne' (Prod.ext (congrArg (fun r => lowerBound r x bot) hlow)
      (congrArg (fun r => upperBound r x top) hhigh))
  rcases le_total p q with h | h
  · exact Or.inl (oneWay p q h hp hq hne)
  · exact Or.inr (oneWay q p h hq hp (Ne.symm hne))

variable {B : Type v} [Finite B]

/-- A side's free blocks can be allocated disjoint target intervals inside
    both their original fixed-anchor gaps and the requested common bands. -/
theorem refine_gaps_to_bands {n : Nat} (ab : F → Fin n) (x : F → Q)
    (band : B → Fin n) (pos : B → Q) (bot top : Q) (lo hi : Fin n → Q)
    (hband : ∀ b, bot < lo b ∧ lo b < hi b ∧ hi b < top)
    (hsep : ∀ b c, b < c → hi b ≤ lo c)
    (hanchor : ∀ f, lo (ab f) < x f ∧ x f < hi (ab f))
    (hpos : ∀ b, bot < pos b ∧ pos b < top)
    (hinj : Function.Injective pos)
    (hord : ∀ b c, band b < band c → pos b < pos c)
    (hleft : ∀ b f, ab f < band b → x f < pos b)
    (hright : ∀ b f, band b < ab f → pos b < x f) :
    ∃ l r : B → Q,
      (∀ b, gapLow x bot (pos b) < l b ∧ l b < r b ∧ r b < gapHigh x top (pos b)) ∧
      (∀ b, lo (band b) < l b ∧ r b < hi (band b)) ∧
      ∀ b c, pos b < pos c → r b ≤ l c := by
  let gl (b : B) := gapLow x bot (pos b)
  let gr (b : B) := gapHigh x top (pos b)
  let l' (b : B) := max (gl b) (lo (band b))
  let r' (b : B) := min (gr b) (hi (band b))
  have highMono (i j : Fin n) (h : i ≤ j) : hi i ≤ hi j := by
    rcases lt_or_eq_of_le h with h | rfl
    · exact le_trans (hsep i j h) (le_of_lt (hband j).2.1)
    · exact le_rfl
  have hgl (b : B) : gl b < hi (band b) := by
    apply lower_lt
    · exact lt_trans (hband _).1 (hband _).2.1
    · intro f hf
      have h : ab f ≤ band b := le_of_not_gt (fun he => (lt_asymm hf (hright b f he)))
      exact lt_of_lt_of_le (hanchor f).2 (highMono _ _ h)
  have hgr (b : B) : lo (band b) < gr b := by
    apply lt_upper
    · exact lt_trans (hband _).2.1 (hband _).2.2
    · intro f hf
      have h : band b ≤ ab f := le_of_not_gt (fun he => lt_asymm hf (hleft b f he))
      rcases lt_or_eq_of_le h with h | h
      · exact lt_trans (lt_of_lt_of_le (hband _).2.1 (hsep _ _ h)) (hanchor f).1
      · rw [h]; exact (hanchor f).1
  have hwindow (b : B) : l' b < r' b := by
    have hg := gap_contains x bot top (pos b) (hpos b)
    exact (lt_min_iff).mpr ⟨(max_lt_iff).mpr ⟨lt_trans hg.1 hg.2,hgr b⟩,
      (max_lt_iff).mpr ⟨hgl b,(hband _).2.1⟩⟩
  have hmono (b c : B) (h : pos b < pos c) : r' b ≤ r' c := by
    have hbc : band b ≤ band c := le_of_not_gt (fun he => lt_asymm h (hord c b he))
    exact le_min (le_trans (min_le_left _ _) (gapHigh_mono x top _ _ (le_of_lt h)))
      (le_trans (min_le_right _ _) (highMono _ _ hbc))
  obtain ⟨l,r,hints,horder⟩ := refine_by_position pos l' r' hinj hwindow hmono
  exact ⟨l,r,fun b => ⟨lt_of_le_of_lt (le_max_left _ _) (hints b).1,(hints b).2.1,
      lt_of_lt_of_le (hints b).2.2 (min_le_left _ _)⟩,
    fun b => ⟨lt_of_le_of_lt (le_max_right _ _) (hints b).1,
      lt_of_lt_of_le (hints b).2.2 (min_le_right _ _)⟩,horder⟩

end FiniteIntervals

section ActualPlacement
open SafeComponentIndependence SafeNativeRowCompiler SafeBandProfiles
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {J : S → Type v} {g : Assignment J X} {Q : Type v}
variable [LinearOrder Q] [DenselyOrdered Q]
variable (L : LocalOrder A g Q) (ref : S) (P : Geometry L ref)
variable (hn : ∀ T : S → Type v, TriangleNormal A T)
variable (hh : ∀ T : S → Type v, ExtendsFiniteIsomorphisms A T)
variable {E : S → Type v} (e : Assignment E X) (hE : FiniteFamily E)
variable {F B I : Type v} [Fintype F] [Finite B] [Finite I]

include P hn hh hE in
/-- Relative placement of every free block in one actual component. The
    gaps are constructed from the finite fixed frame, not supplied by an
    oracle. The frame may contain arbitrarily many internal values. -/
theorem place_free_blocks {n : Nat} (ab : F → Fin n) (x : F → Q)
    (coverage : ∀ t (j : E t), L.Domain t (e t j) → ∃ f, L.value t (e t j) = x f)
    (typ : I → S) (w : ∀ i, X (typ i)) (group : I → B) (band : B → Fin n)
    (pos : B → Q) (bot top : Q) (lo hi : Fin n → Q)
    (hw : ∀ i, L.Domain (typ i) (w i)) (hval : ∀ i, L.value (typ i) (w i) = pos (group i))
    (hband : ∀ b, bot < lo b ∧ lo b < hi b ∧ hi b < top)
    (hsep : ∀ b c, b < c → hi b ≤ lo c)
    (hanchor : ∀ f, lo (ab f) < x f ∧ x f < hi (ab f))
    (hpos : ∀ b, bot < pos b ∧ pos b < top) (hfree : ∀ b f, pos b ≠ x f)
    (hinj : Function.Injective pos)
    (hord : ∀ b c, band b < band c → pos b < pos c)
    (hleft : ∀ b f, ab f < band b → x f < pos b)
    (hright : ∀ b f, band b < ab f → pos b < x f) :
    ∃ a : Relabelling A, (∀ t j, a.forward t (e t j) = e t j) ∧
      ∀ i, L.Domain (typ i) (a.forward (typ i) (w i)) ∧
        lo (band (group i)) < L.value (typ i) (a.forward (typ i) (w i)) ∧
        L.value (typ i) (a.forward (typ i) (w i)) < hi (band (group i)) := by
  obtain ⟨l,r,hgap,hint,horder⟩ := refine_gaps_to_bands ab x band pos bot top lo hi
    hband hsep hanchor hpos hinj hord hleft hright
  let bounds (b : B) : Q × Q := (gapLow x bot (pos b),gapHigh x top (pos b))
  let G := {p : Q × Q // ∃ b : B, bounds b = p}
  let gap (b : B) : G := ⟨bounds b,⟨b,rfl⟩⟩
  let : Finite G := Finite.of_surjective gap (by
    intro j; obtain ⟨b,hb⟩ := j.property
    exact ⟨b,Subtype.ext hb⟩)
  have disjoint (i j : G) (hne : i ≠ j) : i.val.2 ≤ j.val.1 ∨ j.val.2 ≤ i.val.1 := by
    obtain ⟨b,hb⟩ := i.property
    obtain ⟨c,hc⟩ := j.property
    rw [← hb,← hc]
    exact gap_disjoint x bot top (pos b) (pos c) (hfree b) (hfree c)
      (fun he => hne (Subtype.ext (hb.symm.trans (he.trans hc))))
  have outside (k : G) (t : S) (j : E t) (hd : L.Domain t (e t j)) :
      L.value t (e t j) ≤ k.val.1 ∨ k.val.2 ≤ L.value t (e t j) := by
    obtain ⟨b,hb⟩ := k.property
    obtain ⟨f,hf⟩ := coverage t j hd
    rw [← hb,hf]
    exact anchor_outside x bot top (pos b) (hfree b) f
  obtain ⟨a,ha,hm⟩ := L.place_in_gaps e hE P.link hn hh P.triangles P.colour P.forward P.menu P.dense
    typ w group pos hw hval hinj gap (fun k => k.val.1) (fun k => k.val.2) l r
    (fun b => gap_contains x bot top (pos b) (hpos b))
    (fun b => ⟨le_of_lt (hgap b).1,(hgap b).2.1,le_of_lt (hgap b).2.2⟩)
    (fun b c _ h => horder b c h) disjoint outside
  exact ⟨a,ha,fun i => ⟨(hm i).1,lt_trans (hint (group i)).1 (hm i).2.1,
    lt_trans (hm i).2.2 (hint (group i)).2⟩⟩

omit [DenselyOrdered Q] in
/-- A point tied to an actual fixed base point retains its exact value,
    even when its own sort differs from that of the fixed representative. -/
theorem fixed_tied (D : DomainReader L) (a : Relabelling A)
    {s t : S} {x : X s} {y : X t}
    (hx : L.Domain s x) (hy : L.Domain t y) (hf : a.forward t y = y)
    (hv : L.value s x = L.value t y) :
    L.Domain s (a.forward s x) ∧ L.value s (a.forward s x) = L.value s x := by
  have hy' : L.Domain t (a.forward t y) := hf.symm ▸ hy
  have hd := (fibreLink L D t).transfer L a hx hy hy'
  refine ⟨hd,?_⟩
  apply le_antisymm
  · apply le_of_not_gt; intro h
    have h' : L.value t (a.forward t y) < L.value s (a.forward s x) := by
      rw [hf,← hv]; exact h
    have hc := (L.reads t s _ _ hy' hd).mp h'
    rw [a.preserves] at hc
    have hc' := (L.reads t s _ _ hy hx).mpr hc
    rw [hv] at hc'
    exact lt_irrefl _ hc'
  · apply le_of_not_gt; intro h
    have h' : L.value s (a.forward s x) < L.value t (a.forward t y) := by
      rw [hf,← hv]; exact h
    have hc := (L.reads s t _ _ hd hy').mp h'
    rw [a.preserves] at hc
    have hc' := (L.reads s t _ _ hx hy).mpr hc
    rw [hv] at hc'
    exact lt_irrefl _ hc'

include P hn hh hE in
/-- Relative placement of a complete displayed block family, including
    blocks tied to fixed values. Every anchor has an actual representative
    in the fixed frame. -/
theorem place_blocks {n : Nat} (D : DomainReader L) (ab : F → Fin n) (x : F → Q)
    (coverage : ∀ t (j : E t), L.Domain t (e t j) → ∃ f, L.value t (e t j) = x f)
    (represented : ∀ f, ∃ (t : S) (j : E t), L.Domain t (e t j) ∧ L.value t (e t j) = x f)
    (typ : I → S) (w : ∀ i, X (typ i)) (group : I → B) (band : B → Fin n)
    (pos : B → Q) (bot top : Q) (lo hi : Fin n → Q)
    (hw : ∀ i, L.Domain (typ i) (w i)) (hval : ∀ i, L.value (typ i) (w i) = pos (group i))
    (hband : ∀ b, bot < lo b ∧ lo b < hi b ∧ hi b < top)
    (hsep : ∀ b c, b < c → hi b ≤ lo c)
    (hanchor : ∀ f, lo (ab f) < x f ∧ x f < hi (ab f))
    (hpos : ∀ b, bot < pos b ∧ pos b < top) (hinj : Function.Injective pos)
    (hord : ∀ b c, band b < band c → pos b < pos c)
    (hleft : ∀ b f, ab f < band b → x f < pos b)
    (hright : ∀ b f, band b < ab f → pos b < x f) :
    ∃ a : Relabelling A, (∀ t j, a.forward t (e t j) = e t j) ∧
      ∀ i, L.Domain (typ i) (a.forward (typ i) (w i)) ∧
        lo (band (group i)) < L.value (typ i) (a.forward (typ i) (w i)) ∧
        L.value (typ i) (a.forward (typ i) (w i)) < hi (band (group i)) := by
  classical
  let Free := {b : B // ∀ f, pos b ≠ x f}
  let Moving := {i : I // ∀ f, pos (group i) ≠ x f}
  let grp (i : Moving) : Free := ⟨group i.val,i.property⟩
  obtain ⟨a,ha,hm⟩ := place_free_blocks L ref P hn hh e hE ab x coverage
    (fun i : Moving => typ i.val) (fun i => w i.val) grp
    (fun b => band b.val) (fun b => pos b.val) bot top lo hi
    (fun i => hw i.val) (fun i => hval i.val) hband hsep hanchor
    (fun b => hpos b.val) (fun b => b.property)
    (fun b c h => Subtype.ext (hinj h)) (fun b c h => hord b.val c.val h)
    (fun b f h => hleft b.val f h) (fun b f h => hright b.val f h)
  refine ⟨a,ha,?_⟩
  intro i
  by_cases h : ∀ f, pos (group i) ≠ x f
  · exact hm ⟨i,h⟩
  · have he : ∃ f, pos (group i) = x f := by
      by_contra hn'
      exact h (fun f hf => hn' ⟨f,hf⟩)
    obtain ⟨f,hf⟩ := he
    obtain ⟨t,j,hj,hxj⟩ := represented f
    have hb : band (group i) = ab f := by
      rcases lt_trichotomy (band (group i)) (ab f) with h' | h' | h'
      · exact (ne_of_lt (hright _ _ h') hf).elim
      · exact h'
      · exact ((ne_of_lt (hleft _ _ h')) hf.symm).elim
    obtain ⟨hd,hv⟩ := fixed_tied L D a (hw i) hj (ha t j) ((hval i).trans (hf.trans hxj.symm))
    refine ⟨hd,?_⟩
    rw [hv,hval i,hf,hb]
    exact hanchor f

end ActualPlacement

section Envelopes
variable {Q : Type a} [LinearOrder Q] [NoMinOrder Q] [NoMaxOrder Q] [Nonempty Q]

/-- One finite envelope for anchors and the blocks of both sides. -/
theorem envelope_list (xs : List Q) : ∃ l r : Q, l < r ∧ ∀ x ∈ xs, l < x ∧ x < r := by
  induction xs with
  | nil =>
    let x := Classical.choice (inferInstance : Nonempty Q)
    obtain ⟨r,hr⟩ := exists_gt x
    exact ⟨x,r,hr,by simp⟩
  | cons x xs ih =>
    obtain ⟨l,r,hlr,h⟩ := ih
    obtain ⟨l',hl⟩ := exists_lt (min l x)
    obtain ⟨r',hr⟩ := exists_gt (max r x)
    have hll : l' < l := lt_of_lt_of_le hl (min_le_left _ _)
    have hrr : r < r' := lt_of_le_of_lt (le_max_left _ _) hr
    refine ⟨l',r',lt_trans hll (lt_trans hlr hrr),?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨lt_of_lt_of_le hl (min_le_right _ _),lt_of_le_of_lt (le_max_right _ _) hr⟩
    · exact ⟨lt_trans hll (h y hy).1,lt_trans (h y hy).2 hrr⟩

end Envelopes

section BothSides
open SafeComponentIndependence SafeNativeRowCompiler
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {J : S → Type v} {g : Assignment J X} {Q : Type v}
variable [LinearOrder Q] [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q] [Nonempty Q]
variable (L : LocalOrder A g Q) (ref : S) (P : Geometry L ref) (D : DomainReader L)
variable (hn : ∀ T : S → Type v, TriangleNormal A T)
variable (hh : ∀ T : S → Type v, ExtendsFiniteIsomorphisms A T)
variable {E : Bool → S → Type v} (e : ∀ k, Assignment (E k) X) (hE : ∀ k, FiniteFamily (E k))
variable {F : Type v} [Fintype F] {B I : Bool → Type v} [∀ k, Finite (B k)] [∀ k, Finite (I k)]

include P D hn hh hE in
/-- Both sides of an aligned base can be placed in one common system of
    band intervals. Each automorphism fixes its own entire specified
    frame, so all fine colours on that side are preserved. -/
theorem place_both {n : Nat} (ab : F → Fin n) (x : F → Q)
    (coverage : ∀ k t (j : E k t), L.Domain t (e k t j) → ∃ f, L.value t (e k t j) = x f)
    (represented : ∀ k f, ∃ (t : S) (j : E k t), L.Domain t (e k t j) ∧ L.value t (e k t j) = x f)
    (typ : ∀ k, I k → S) (w : ∀ k i, X (typ k i)) (group : ∀ k, I k → B k)
    (band : ∀ k, B k → Fin n) (pos : ∀ k, B k → Q)
    (hw : ∀ k i, L.Domain (typ k i) (w k i))
    (hval : ∀ k i, L.value (typ k i) (w k i) = pos k (group k i))
    (hinj : ∀ k, Function.Injective (pos k))
    (hanchorOrder : ∀ f g, ab f < ab g → x f < x g)
    (hord : ∀ k b c, band k b < band k c → pos k b < pos k c)
    (hleft : ∀ k b f, ab f < band k b → x f < pos k b)
    (hright : ∀ k b f, band k b < ab f → pos k b < x f) :
    ∃ lo hi : Fin n → Q, (∀ b, lo b < hi b) ∧
      (∀ b c, b < c → hi b ≤ lo c) ∧
      (∀ f, lo (ab f) < x f ∧ x f < hi (ab f)) ∧
      ∃ a : Bool → Relabelling A,
        (∀ k t j, (a k).forward t (e k t j) = e k t j) ∧
        ∀ k i, L.Domain (typ k i) ((a k).forward (typ k i) (w k i)) ∧
          lo (band k (group k i)) < L.value (typ k i) ((a k).forward (typ k i) (w k i)) ∧
          L.value (typ k i) ((a k).forward (typ k i) (w k i)) < hi (band k (group k i)) := by
  classical
  let : ∀ k, Fintype (B k) := fun _ => Fintype.ofFinite _
  let xs := (Finset.univ : Finset F).toList.map x ++
    (Finset.univ : Finset (B false)).toList.map (pos false) ++
    (Finset.univ : Finset (B true)).toList.map (pos true)
  obtain ⟨bot,top,hbt,hbounds⟩ := envelope_list xs
  have ha (f : F) : bot < x f ∧ x f < top := by
    apply hbounds
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
      (List.mem_map.mpr ⟨f,by simp,rfl⟩))))
  have hp (k : Bool) (b : B k) : bot < pos k b ∧ pos k b < top := by
    apply hbounds
    cases k with
    | false => exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
        (List.mem_map.mpr ⟨b,by simp,rfl⟩))))
    | true => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨b,by simp,rfl⟩))
  obtain ⟨lo,hi,hb,hs,hanc⟩ := band_intervals ab x bot top hbt ha hanchorOrder
  choose a hfix hm using fun k => place_blocks L ref P hn hh (e k) (hE k) D ab x
    (coverage k) (represented k) (typ k) (w k) (group k) (band k) (pos k) bot top lo hi
    (hw k) (hval k) hb hs hanc (hp k) (hinj k) (hord k) (hleft k) (hright k)
  exact ⟨lo,hi,fun b => (hb b).2.1,hs,hanc,a,hfix,hm⟩

end BothSides
end NspFormalization.SafeBandIntervals
