import NspFormalization.DenseGapCuts
import NspFormalization.OrderedRootActions

namespace NspFormalization.DenseFrameInduction

open CutRigidity
universe v

section Gaps
variable {D : Type v} [LinearOrder D]

/-- The order profile of two points over an actual finite frame agrees. -/
def SameGap (L : Finset D) (x y : D) : Prop :=
  ∀ t ∈ L, (t < x ↔ t < y) ∧ (x < t ↔ y < t)

theorem same_refl (L : Finset D) (x : D) : SameGap L x x := fun _ _ => ⟨Iff.rfl,Iff.rfl⟩

theorem same_symm {L : Finset D} {x y : D} (h : SameGap L x y) : SameGap L y x :=
  fun t ht => ⟨(h t ht).1.symm,(h t ht).2.symm⟩

theorem same_trans {L : Finset D} {x y z : D} (h : SameGap L x y) (h' : SameGap L y z) :
    SameGap L x z := fun t ht => ⟨(h t ht).1.trans (h' t ht).1,(h t ht).2.trans (h' t ht).2⟩

theorem same_mono {L K : Finset D} (hLK : L ⊆ K) {x y : D} (h : SameGap K x y) : SameGap L x y :=
  fun t ht => h t (hLK ht)

theorem outside {L : Finset D} {x y : D} (hx : x ∉ L) (h : SameGap L x y) : y ∉ L := by
  intro hy
  have h' := h y hy
  rcases lt_or_gt_of_ne (show x ≠ y from fun e => hx (e ▸ hy)) with hlt | hlt
  · exact lt_irrefl _ (h'.2.mp hlt)
  · exact lt_irrefl _ (h'.1.mp hlt)

abbrev Gap (L : Finset D) (x : D) := {y : D // SameGap L x y}

theorem convex {L : Finset D} {x a b c : D} (ha : SameGap L x a) (hc : SameGap L x c)
    (hab : a < b) (hbc : b < c) : SameGap L x b := by
  intro t ht
  exact ⟨⟨fun h => ((ha t ht).1.mp h).trans hab,fun h => (hc t ht).1.mpr (h.trans hbc)⟩,
    ⟨fun h => hbc.trans ((hc t ht).2.mp h),fun h => (ha t ht).2.mpr (hab.trans h)⟩⟩

theorem gap_dense [DenselyOrdered D] (L : Finset D) (x : D) : DenselyOrdered (Gap L x) :=
  ⟨fun a b hab => by
    obtain ⟨c,hac,hcb⟩ := exists_between (show a.val < b.val from hab)
    exact ⟨⟨c,convex a.property b.property hac hcb⟩,hac,hcb⟩⟩

private theorem below_finite [DenselyOrdered D] [NoMinOrder D] (L : Finset D) (x : D) :
    ∃ y < x, ∀ t ∈ L, t < x → t < y := by
  classical
  induction L using Finset.induction_on with
  | empty => obtain ⟨y,hy⟩ := exists_lt x; exact ⟨y,hy,by simp⟩
  | @insert a L ha ih =>
    obtain ⟨y,hy,hy'⟩ := ih
    by_cases h : a < x
    · obtain ⟨z,hz,hzx⟩ := exists_between (max_lt h hy)
      refine ⟨z,hzx,fun t ht htx => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact lt_of_le_of_lt (le_max_left _ _) hz
      · exact (hy' t ht htx).trans (lt_of_le_of_lt (le_max_right _ _) hz)
    · exact ⟨y,hy,fun t ht htx => by
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact (h htx).elim
        · exact hy' t ht htx⟩

private theorem above_finite [DenselyOrdered D] [NoMaxOrder D] (L : Finset D) (x : D) :
    ∃ y, x < y ∧ ∀ t ∈ L, x < t → y < t := by
  classical
  induction L using Finset.induction_on with
  | empty => obtain ⟨y,hy⟩ := exists_gt x; exact ⟨y,hy,by simp⟩
  | @insert a L ha ih =>
    obtain ⟨y,hy,hy'⟩ := ih
    by_cases h : x < a
    · obtain ⟨z,hxz,hz⟩ := exists_between (lt_min h hy)
      refine ⟨z,hxz,fun t ht hxt => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact lt_of_lt_of_le hz (min_le_left _ _)
      · exact (lt_of_lt_of_le hz (min_le_right _ _)).trans (hy' t ht hxt)
    · exact ⟨y,hy,fun t ht hxt => by
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact (h hxt).elim
        · exact hy' t ht hxt⟩

theorem gap_no_min [DenselyOrdered D] [NoMinOrder D] {L : Finset D} {x : D} (hx : x ∉ L) :
    NoMinOrder (Gap L x) := by
  refine ⟨fun a => ?_⟩
  obtain ⟨b,hba,hb⟩ := below_finite L a.val
  have hab : SameGap L a.val b := by
    intro t ht
    have hne : t ≠ a.val := fun he => outside hx a.property (he ▸ ht)
    rcases lt_or_gt_of_ne hne with h | h
    · have h' := hb t ht h
      exact ⟨⟨fun _ => h',fun _ => h⟩,⟨fun he => (lt_asymm h he).elim,fun he => (lt_asymm h' he).elim⟩⟩
    · exact ⟨⟨fun he => (lt_asymm h he).elim,fun he => (lt_asymm (hba.trans h) he).elim⟩,
        ⟨fun _ => hba.trans h,fun _ => h⟩⟩
  exact ⟨⟨b,same_trans a.property hab⟩,hba⟩

theorem gap_no_max [DenselyOrdered D] [NoMaxOrder D] {L : Finset D} {x : D} (hx : x ∉ L) :
    NoMaxOrder (Gap L x) := by
  refine ⟨fun a => ?_⟩
  obtain ⟨b,hab,hb⟩ := above_finite L a.val
  have hab' : SameGap L a.val b := by
    intro t ht
    have hne : t ≠ a.val := fun he => outside hx a.property (he ▸ ht)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨⟨fun _ => h.trans hab,fun _ => h⟩,
        ⟨fun he => (lt_asymm h he).elim,fun he => (lt_asymm (h.trans hab) he).elim⟩⟩
    · have h' := hb t ht h
      exact ⟨⟨fun he => (lt_asymm h he).elim,fun he => (lt_asymm h' he).elim⟩,⟨fun _ => h',fun _ => h⟩⟩
  exact ⟨⟨b,same_trans a.property hab'⟩,hab⟩

private theorem finite_max (L : Finset D) (hne : L.Nonempty) : ∃ t ∈ L, ∀ a ∈ L, a ≤ t := by
  classical
  induction L using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a L ha ih =>
    by_cases h : L.Nonempty
    · obtain ⟨t,ht,hm⟩ := ih h
      by_cases hat : a ≤ t
      · exact ⟨t,Finset.mem_insert_of_mem ht,fun b hb => (Finset.mem_insert.mp hb).elim (fun e => e.symm ▸ hat) (hm b)⟩
      · exact ⟨a,Finset.mem_insert_self _ _,fun b hb => (Finset.mem_insert.mp hb).elim (fun e => e.symm ▸ le_refl a) (fun hb => (hm b hb).trans (le_of_lt (lt_of_not_ge hat)))⟩
    · have hL : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst L
      exact ⟨a,by simp,by simp⟩

private theorem finite_min (L : Finset D) (hne : L.Nonempty) : ∃ t ∈ L, ∀ a ∈ L, t ≤ a := by
  classical
  induction L using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a L ha ih =>
    by_cases h : L.Nonempty
    · obtain ⟨t,ht,hm⟩ := ih h
      by_cases hat : t ≤ a
      · exact ⟨t,Finset.mem_insert_of_mem ht,fun b hb => (Finset.mem_insert.mp hb).elim (fun e => e.symm ▸ hat) (hm b)⟩
      · exact ⟨a,Finset.mem_insert_self _ _,fun b hb => (Finset.mem_insert.mp hb).elim (fun e => e.symm ▸ le_refl a) (fun hb => (le_of_lt (lt_of_not_ge hat)).trans (hm b hb))⟩
    · have hL : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst L
      exact ⟨a,by simp,by simp⟩

/-- Delete a bounding point, so it lies in the same gap as the reference
    point over the remaining frame. -/
theorem delete_bound {L : Finset D} {x : D} (hx : x ∉ L) (hne : L.Nonempty) :
    ∃ t ∈ L, SameGap (L.erase t) t x := by
  classical
  let B := L.filter (fun t => t < x)
  by_cases hb : B.Nonempty
  · obtain ⟨t,htB,hmax⟩ := finite_max B hb
    have ht := Finset.mem_filter.mp htB
    refine ⟨t,ht.1,fun a ha => ?_⟩
    obtain ⟨hne',haL⟩ := Finset.mem_erase.mp ha
    rcases lt_or_gt_of_ne (show a ≠ x from fun he => hx (he ▸ haL)) with h | h
    · have hat : a < t := lt_of_le_of_ne (hmax a (Finset.mem_filter.mpr ⟨haL,h⟩)) hne'
      exact ⟨⟨fun _ => h,fun _ => hat⟩,⟨fun he => (lt_asymm hat he).elim,fun he => (lt_asymm h he).elim⟩⟩
    · have hta := ht.2.trans h
      exact ⟨⟨fun he => (lt_asymm hta he).elim,fun he => (lt_asymm h he).elim⟩,⟨fun _ => h,fun _ => hta⟩⟩
  · have allAbove (a : D) (ha : a ∈ L) : x < a := by
      rcases lt_or_gt_of_ne (show a ≠ x from fun he => hx (he ▸ ha)) with h | h
      · exact (hb ⟨a,Finset.mem_filter.mpr ⟨ha,h⟩⟩).elim
      · exact h
    obtain ⟨t,ht,hmin⟩ := finite_min L hne
    refine ⟨t,ht,fun a ha => ?_⟩
    obtain ⟨hne',haL⟩ := Finset.mem_erase.mp ha
    have hta : t < a := lt_of_le_of_ne (hmin a haL) (Ne.symm hne')
    have hxa := allAbove a haL
    exact ⟨⟨fun he => (lt_asymm hta he).elim,fun he => (lt_asymm hxa he).elim⟩,⟨fun _ => hxa,fun _ => hta⟩⟩

end Gaps

section Real
open RootedSquares OrderedRootActions CutGeometry
open Cslib.Complexity
variable {D : Type v} [LinearOrder D]
variable {A : Palette.{0,v,0} Unit (fun _ => D)}

abbrev frame (L : Finset D) : Assignment (fun _ : Unit => ↥L) (fun _ => D) := fun _ x => x.val

omit [LinearOrder D] in
theorem frame_finite (L : Finset D) : FiniteFamily (fun _ : Unit => ↥L) := by
  let e : (Σ _ : Unit, ↥L) → ↥L := Sigma.snd
  let : Finite (Σ _ : Unit, ↥L) := Finite.of_injective e (by rintro ⟨⟨⟩,a⟩ ⟨⟨⟩,b⟩ h; cases h; rfl)
  exact FiniteFamily.of_finite

omit [LinearOrder D] in
theorem root_iff {L : Finset D} {x y : D} : SameRoot (A := A) (s := ()) (frame L) x y ↔
    ∀ t ∈ L, A.colour () () t x = A.colour () () t y := by
  constructor
  · intro h t ht; exact h () ⟨t,ht⟩
  · intro h r j; cases r; exact h j.val j.property

theorem root_gap (ho : OrderReads A ()) {L : Finset D} {x y : D}
    (h : SameRoot (A := A) (s := ()) (frame L) x y) : SameGap L x y := by
  intro t ht
  have he := root_iff.mp h t ht
  refine ⟨ho _ _ _ _ he,ho _ _ _ _ ?_⟩
  rw [A.colour_converse () () t x,A.colour_converse () () t y,he]

omit [LinearOrder D] in
theorem fixes (L : Finset D) (e : Stabilizer (A := A) (frame L)) (t : D) (ht : t ∈ L) :
    e.val.forward () t = t := e.property () ⟨t,ht⟩

omit [LinearOrder D] in
theorem root_move {L : Finset D} (e : Stabilizer (A := A) (frame L)) (x y : D) :
    SameRoot (A := A) (s := ()) (frame L) (e.val.forward () x) y ↔ SameRoot (A := A) (s := ()) (frame L) x y := by
  rw [root_iff,root_iff]
  have he (t : D) (ht : t ∈ L) : A.colour () () t (e.val.forward () x) = A.colour () () t x := by
    have h := e.val.preserves () () t x
    rw [fixes L e t ht] at h
    exact h
  exact ⟨fun h t ht => (he t ht).symm.trans (h t ht),fun h t ht => (he t ht).trans (h t ht)⟩

theorem gap_move (ho : OrderReads A ()) {L : Finset D} (e : Stabilizer (A := A) (frame L)) (x y : D) :
    SameGap L y (e.val.forward () x) ↔ SameGap L y x := by
  have h : SameRoot (A := A) (s := ()) (frame L) (e.val.forward () x) x := (root_move e x x).mpr (fun _ _ => rfl)
  have h' := root_gap ho h
  exact ⟨fun h => same_trans h h',fun h => same_trans h (same_symm h')⟩

/-- Restrict the genuine frame stabilizer to the gap, without claiming
    that the gap itself is a single orbit. -/
def gapAction (ho : OrderReads A ()) (L : Finset D) (x : D) :
    Action (Stabilizer (A := A) (frame L)) (Gap L x) := fun e => {
  toFun := fun a => ⟨e.val.forward () a.val,(gap_move ho e a.val x).mpr a.property⟩
  invFun := fun a => ⟨e.val.backward () a.val,(gap_move ho e (e.val.backward () a.val) x).mp (by
    rw [e.val.forward_backward]; exact a.property)⟩
  left_inv := fun a => Subtype.ext (e.val.backward_forward () a.val)
  right_inv := fun a => Subtype.ext (e.val.forward_backward () a.val)
  map_rel_iff' := by
    intro a b
    change e.val.forward () a.val ≤ e.val.forward () b.val ↔ a.val ≤ b.val
    exact (orderIso ho e.val).le_iff_le }

/-- Density of the type in its ambient order gap. -/
def DenseAt (A : Palette Unit (fun _ => D)) (L : Finset D) (x : D) : Prop :=
  ∀ a b : Gap L x, a < b → ∃ y : Root (A := A) (s := ()) (frame L) x, a.val < y.val ∧ y.val < b.val

omit [LinearOrder D] in
private theorem root_erase_iff [DecidableEq D] {L : Finset D} {t x y : D} (ht : t ∈ L) :
    SameRoot (A := A) (s := ()) (frame L) x y ↔
      SameRoot (A := A) (s := ()) (frame (L.erase t)) x y ∧ A.colour () () t x = A.colour () () t y := by
  rw [root_iff,root_iff]
  refine ⟨fun h => ⟨fun a ha => h a (Finset.mem_of_mem_erase ha),h t ht⟩,?_⟩
  rintro ⟨h,h'⟩ a ha
  by_cases he : a = t
  · subst a; exact h'
  · exact h a (Finset.mem_erase.mpr ⟨he,ha⟩)

section Ends
variable [∀ t u, Finite (A.Colour t u)] [Countable D] [DenselyOrdered D] [NoMinOrder D] [NoMaxOrder D]
variable (ho : OrderReads A ())
variable (hn : ∀ I : Unit → Type v, TriangleNormal A I)
variable (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
variable (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hp : ∀ E : Setoid D, ColourInvariant (A.colour () ()) E →
  (∃ a b, E.r a b ∧ a ≠ b) → ∀ a b, E.r a b)
variable (hu : ∀ (L : Finset D) (x : D), UniqueOrder (rootAction (A := A) (s := ()) (frame L) x ho))

include ho hn hh h hp hu

/-- The deleted point's orbit in the old gap is a dense reference order.
    Transport an arbitrary new type along that orbit and apply the checked
    cut-end theorem. -/
theorem new_type_ends (L : Finset D) {t x : D} (ht : t ∈ L) (hx : x ∉ L)
    (hg : SameGap (L.erase t) t x) (hd : DenseAt A (L.erase t) t) :
    ∀ b : Gap L x,
      (∃ y : Root (A := A) (s := ()) (frame L) x, y.val < b.val) ∧
      (∃ y : Root (A := A) (s := ()) (frame L) x, b.val < y.val) := by
  classical
  let K := L.erase t
  have htk : t ∉ K := (fun he => (Finset.mem_erase.mp he).1 rfl)
  let G := Stabilizer (A := A) (frame K)
  let R := Root (A := A) (s := ()) (frame K) t
  let I := Gap K t
  let act : Action G R := rootAction (s := ()) (frame K) t ho
  let tar : Action G I := gapAction ho K t
  let e (a : R) : I := ⟨a.val,same_symm (root_gap ho a.property)⟩
  have em : StrictMono e := fun _ _ he => he
  have ed : DenseImage e := by
    intro a b hab
    obtain ⟨y,hay,hyb⟩ := hd a b hab
    exact ⟨y,hay,hyb⟩
  have ee : Equivariant act tar e := fun _ _ => Subtype.ext rfl
  let C (d : R) : Set I := {a | SameRoot (A := A) (s := ()) (frame K) a.val x ∧
    A.colour () () d.val a.val = A.colour () () t x}
  have ce : DenseGapCuts.FamilyEquivariant act tar C := by
    intro g d a
    change (SameRoot (A := A) (s := ()) (frame K) (g.val.forward () a.val) x ∧
      A.colour () () (g.val.forward () d.val) (g.val.forward () a.val) = A.colour () () t x) ↔
      (SameRoot (A := A) (s := ()) (frame K) a.val x ∧ A.colour () () d.val a.val = A.colour () () t x)
    rw [root_move g,g.val.preserves]
  let t' : R := ⟨t,fun _ _ => rfl⟩
  let x' : I := ⟨x,hg⟩
  have hx' : x' ∈ C t' := ⟨fun _ _ => rfl,rfl⟩
  have trans : Transitive act := root_transitive (s := ()) (frame K) t ho (frame_finite K) hh
  have cn (d : R) : ∃ a : I, a ∈ C d := by
    obtain ⟨g,hg⟩ := trans t' d
    exact ⟨tar g x',hg ▸ (ce g t' x').mpr hx'⟩
  let : Nonempty R := ⟨t'⟩
  let : DenselyOrdered I := gap_dense K t
  let : NoMinOrder I := gap_no_min htk
  let : NoMaxOrder I := gap_no_max htk
  have prim : Primitive act := root_primitive (s := ()) (frame K) t ho (frame_finite K) hn hh h hp
  have fp : FinitePairs act := root_finite_pairs (s := ()) (frame K) t ho (frame_finite K) hh
  have uo : UniqueOrder act := hu K t
  have lift (z : I) (hz : z ∈ C t') : SameRoot (A := A) (s := ()) (frame L) z.val x :=
    (root_erase_iff ht).mpr hz
  intro b
  let b' : I := ⟨b.val,same_trans hg (same_mono (Finset.erase_subset _ _) b.property)⟩
  have hne : t ≠ x := fun he => hx (he ▸ ht)
  rcases lt_or_gt_of_ne hne with hr | hl
  · have side (d : R) (a : I) (ha : a ∈ C d) : e d < a :=
      (ho _ _ _ _ ha.2).mpr hr
    obtain ⟨low,high⟩ := DenseGapCuts.ends_right act tar trans prim fp uo e em ed ee C ce cn side
    obtain ⟨z,hz,hzb⟩ := low t' b' ((b.property t ht).1.mp hr)
    obtain ⟨w,hw,hbw⟩ := high t' b'
    exact ⟨⟨⟨z.val,lift z hz⟩,hzb⟩,⟨⟨w.val,lift w hw⟩,hbw⟩⟩
  · have side (d : R) (a : I) (ha : a ∈ C d) : a < e d := by
      change a.val < d.val
      have he : A.colour () () a.val d.val = A.colour () () x t := by
        rw [A.colour_converse () () d.val a.val,A.colour_converse () () t x,ha.2]
      exact (ho _ _ _ _ he).mpr hl
    obtain ⟨high,low⟩ := DenseGapCuts.ends_left act tar trans prim fp uo e em ed ee C ce cn side
    obtain ⟨z,hz,hzb⟩ := low t' b'
    obtain ⟨w,hw,hbw⟩ := high t' b' ((b.property t ht).2.mp hl)
    exact ⟨⟨⟨z.val,lift z hz⟩,hzb⟩,⟨⟨w.val,lift w hw⟩,hbw⟩⟩

/-- Complete the finite partition step on the actual new gap, using the
    exact finite list of spokes as its colour. -/
theorem density_step (L : Finset D) {t x : D} (ht : t ∈ L) (hx : x ∉ L)
    (hg : SameGap (L.erase t) t x) (hd : DenseAt A (L.erase t) t) : DenseAt A L x := by
  classical
  let I := Gap L x
  let G := Stabilizer (A := A) (frame L)
  let act : Action G I := gapAction ho L x
  let C := (↥L → A.Colour () ())
  let : Fintype (A.Colour () ()) := Fintype.ofFinite _
  let : Finite C := Finite.of_fintype _
  let colour (y : I) : C := fun a => A.colour () () a.val y.val
  have ce (g : G) (y : I) : colour (act g y) = colour y := by
    funext a
    change A.colour () () a.val (g.val.forward () y.val) = A.colour () () a.val y.val
    have he := g.val.preserves () () a.val y.val
    rw [fixes L g a.val a.property] at he
    exact he
  have root_eq (a b : I) : colour a = colour b ↔ SameRoot (A := A) (s := ()) (frame L) a.val b.val := by
    rw [root_iff]
    exact ⟨fun h t ht => congrFun h ⟨t,ht⟩,fun h => funext (fun z => h z.val z.property)⟩
  have prim (k : C) : Primitive (DenseGapCuts.fibreAction act colour ce k) := by
    intro E hi he u v
    obtain ⟨a,b,hab,hne⟩ := he
    let R := Root (A := A) (s := ()) (frame L) a.val.val
    let toFibre (z : R) : {y : I // colour y = k} := by
      let y : I := ⟨z.val,same_trans a.val.property (same_symm (root_gap ho z.property))⟩
      exact ⟨y,((root_eq y a.val).mpr z.property).trans a.property⟩
    have onto : Function.Surjective toFibre := by
      intro y
      let z : R := ⟨y.val.val,(root_eq y.val a.val).mp (y.property.trans a.property.symm)⟩
      exact ⟨z,Subtype.ext (Subtype.ext rfl)⟩
    let E' : Setoid R := {
      r := fun z w => E.r (toFibre z) (toFibre w)
      iseqv := ⟨fun z => E.iseqv.refl _,fun h => E.iseqv.symm h,fun h h' => E.iseqv.trans h h'⟩ }
    have equiv (g : G) (z : R) :
        toFibre (rootAction (s := ()) (frame L) a.val.val ho g z) =
          DenseGapCuts.fibreAction act colour ce k g (toFibre z) := Subtype.ext (Subtype.ext rfl)
    have inv : Invariant (rootAction (s := ()) (frame L) a.val.val ho) E'.r := by
      intro g z w
      change E.r (toFibre _) (toFibre _) ↔ E.r (toFibre z) (toFibre w)
      rw [equiv g z,equiv g w]
      exact hi g _ _
    obtain ⟨a',ha'⟩ := onto a
    obtain ⟨b',hb'⟩ := onto b
    have hne' : a' ≠ b' := fun he => hne (ha'.symm.trans ((congrArg toFibre he).trans hb'))
    have hrel : E'.r a' b' := by change E.r (toFibre a') (toFibre b'); rwa [ha',hb']
    have all := root_primitive (s := ()) (frame L) a.val.val ho (frame_finite L) hn hh h hp E' inv ⟨a',b',hrel,hne'⟩
    obtain ⟨u',hu'⟩ := onto u
    obtain ⟨v',hv'⟩ := onto v
    have huv := all u' v'
    change E.r (toFibre u') (toFibre v') at huv
    rwa [hu',hv'] at huv
  have hend (k : C) (hne : ∃ y : I, colour y = k) (b : I) :
      (∃ y : I, colour y = k ∧ y < b) ∧ (∃ y : I, colour y = k ∧ b < y) := by
    obtain ⟨y,hy⟩ := hne
    have hyL := outside hx y.property
    have hgy := same_trans hg (same_mono (Finset.erase_subset _ _) y.property)
    let b' : Gap L y.val := ⟨b.val,same_trans (same_symm y.property) b.property⟩
    obtain ⟨⟨z,hzb⟩,w,hbw⟩ := new_type_ends ho hn hh h hp hu L ht hyL hgy hd b'
    let z' : I := ⟨z.val,same_trans y.property (same_symm (root_gap ho z.property))⟩
    let w' : I := ⟨w.val,same_trans y.property (same_symm (root_gap ho w.property))⟩
    exact ⟨⟨z',((root_eq z' y).mpr z.property).trans hy,hzb⟩,
      ⟨w',((root_eq w' y).mpr w.property).trans hy,hbw⟩⟩
  let : DenselyOrdered I := gap_dense L x
  let x' : I := ⟨x,same_refl L x⟩
  intro a b hab
  obtain ⟨z,hz,haz,hzb⟩ := DenseGapCuts.dense_partition act colour ce prim hend ⟨x',rfl⟩ a b hab
  exact ⟨⟨z.val,(root_eq z x').mp hz⟩,haz,hzb⟩

/-- The gap-density induction, with the invariant-order uniqueness input
    isolated at the actual rooted actions where it is used. -/
theorem density_of_unique : ∀ (L : Finset D) (x : D), x ∉ L → DenseAt A L x := by
  classical
  have bounded (n : Nat) : ∀ (L : Finset D), L.card = n → ∀ x : D, x ∉ L → DenseAt A L x := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro L hL x hx
      by_cases he : L = ∅
      · subst L
        intro a b hab
        obtain ⟨y,hay,hyb⟩ := exists_between (show a.val < b.val from hab)
        exact ⟨⟨y,root_iff.mpr (by simp)⟩,hay,hyb⟩
      · obtain ⟨t,ht,hg⟩ := delete_bound hx (Finset.ne_empty_iff_nonempty.mp he)
        have hl : (L.erase t).card < n := hL ▸ Finset.card_erase_lt_of_mem ht
        have hd := ih _ hl (L.erase t) rfl t ((fun he => (Finset.mem_erase.mp he).1 rfl))
        exact density_step ho hn hh h hp hu L ht hx hg hd
  exact fun L => bounded L.card L rfl

end Ends
end Real
end NspFormalization.DenseFrameInduction
