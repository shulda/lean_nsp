import NspFormalization.ExteriorSpokeExtrema
import NspFormalization.RootedOrderRectangles
import NspFormalization.CutCompletion

namespace NspFormalization.ExteriorSpokeCuts
open CutGeometry RankTransversal RankOrdered RankSigns ReferenceRankPlacement ExteriorSpokeExtrema
open RootedSquares AgeExtensionSchedule TransversalAge
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s t : S} {E F : Setoid (X s)} {h : Adjacent (A := A) E F} {o : X s}

section Reverse
variable (D : Data h o)

/-- The order on the exact transversal can be reversed while retaining its age. -/
noncomputable def reverseData : Data h o := by
  let M := D.M
  let B := RankOrderReadout.self M
  let Q := Owner h o
  let P := M.Point ()
  letI : LinearOrder P := D.order
  letI : LinearOrder Q := D.ownerOrder
  letI : DenselyOrdered Q := D.dense
  letI : NoMinOrder Q := D.noMin
  letI : NoMaxOrder Q := D.noMax
  let O := OrderDual.instLinearOrder P
  let OQ := OrderDual.instLinearOrder Q
  have flip (p : A.Colour s s) :
      @PrimitiveAcyclicOrder.Forward P B O p →
        @PrimitiveAcyclicOrder.Forward P B D.order (A.converse s s p) := by
    rintro ⟨x,y,hxy,hp⟩
    exact ⟨y,x,hxy,(M.converse () () x y).trans (congrArg (A.converse s s) hp)⟩
  have twice (p : A.Colour s s) (hp : @PrimitiveAcyclicOrder.Forward P B O p) :
      A.converse s s (A.converse s s p) = p := by
    obtain ⟨x,y,_,hxy⟩ := hp
    exact DiagramGlue.converse_twice (A := B) ⟨x,y,hxy⟩
  refine { D with
    order := O
    orderReads := ?_
    free := ?_
    ownerOrder := OQ
    owner_lt := ?_
    dense := ?_
    noMin := ?_
    noMax := ?_ }
  · intro a b c d he
    apply D.orderReads b a d c
    change M.colour () () a b = M.colour () () c d at he
    change M.colour () () b a = M.colour () () d c
    exact (M.converse () () a b).trans ((congrArg (A.converse s s) he).trans (M.converse () () c d).symm)
  · intro p q r hp hq hr
    have ht := D.free _ _ _ (flip q hq) (flip p hp) (flip r hr)
    have ht' := ht.swap12.swap23.swap12
    change Triangle B () () () (A.converse s s (A.converse s s p))
      (A.converse s s (A.converse s s q)) (A.converse s s (A.converse s s r)) at ht'
    rw [twice p hp,twice q hq,twice r hr] at ht'
    exact ht'
  · intro a b
    change Quotient.mk _ b < Quotient.mk _ a ↔ _
    rw [D.owner_lt]
    change (¬ E.r b.val a.val ∧ @PrimitiveAcyclicOrder.Forward P B D.order (A.colour s s b.val a.val)) ↔
      (¬ E.r a.val b.val ∧ @PrimitiveAcyclicOrder.Forward P B O (A.colour s s a.val b.val))
    have he : ¬ E.r b.val a.val ↔ ¬ E.r a.val b.val := not_congr ⟨E.iseqv.symm,E.iseqv.symm⟩
    rw [he,A.colour_converse s s a.val b.val]
    apply and_congr_right
    intro _
    refine ⟨?_,flip _⟩
    rintro ⟨x,y,hxy,hp⟩
    refine ⟨y,x,hxy,?_⟩
    change M.colour () () x y = A.converse s s (A.colour s s a.val b.val) at hp
    change M.colour () () y x = A.colour s s a.val b.val
    rw [M.converse,hp]
    exact DiagramGlue.converse_twice ⟨a.val,b.val,rfl⟩
  · exact @DenselyOrdered.mk Q OQ.toLT (fun a b hab => by
      obtain ⟨c,hbc,hca⟩ := exists_between (show b < a from hab)
      exact ⟨c,hca,hbc⟩)
  · exact @NoMinOrder.mk Q OQ.toLT (fun a => exists_gt a)
  · exact @NoMaxOrder.mk Q OQ.toLT (fun a => exists_lt a)

theorem reverse_value_lt (a b : Owner h o) :
    @LT.lt _ (reverseData D).ownerOrder.toLT a b ↔ @LT.lt _ D.ownerOrder.toLT b a := Iff.rfl

theorem reverse_value_le (a b : Owner h o) :
    @LE.le _ (reverseData D).ownerOrder.toLE a b ↔ @LE.le _ D.ownerOrder.toLE b a := Iff.rfl

theorem reverse_forward {p : A.Colour s s} (hp : RankColour E F p) :
    (reverseData D).Forward p ↔ ¬ D.Forward p := by
  obtain ⟨x,y,hxy⟩ := (D.realized p (rank_ne_id hp)).mp hp
  have hn : x ≠ y := fun he => rank_ne_id hp (hxy.symm.trans ((D.M.identity_iff () x y).mpr he))
  have hxy' : (reverseData D).M.colour () () x y = p := hxy
  rw [RankSigns.forward_iff (reverseData D) hxy',RankSigns.forward_iff D hxy]
  let _ := D.order
  change y < x ↔ ¬ x < y
  exact ⟨fun h => fun h' => lt_asymm h h',fun h => (lt_or_gt_of_ne hn).resolve_left h⟩

end Reverse

/-- Every owner has a representative in the named real parent. -/
theorem value_surj (q : Owner h o) : ∃ a : X s, F.r o a ∧ value h o a = q := by
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective q
  refine ⟨a.val,in_class a,?_⟩
  rw [value_of_class (in_class a)]
  rfl

include h in
/-- A relabelling taking the named parent to another parent preserves
    membership in those two actual classes. -/
theorem class_move_between {o' : X s} (e : Relabelling A) (he : F.r o' (e.forward s o)) (x : X s) :
    F.r o' (e.forward s x) ↔ F.r o x := by
  have hc := h.upper _ _ _ _ (e.preserves s s o x)
  exact ⟨fun hx => hc.mp (F.iseqv.trans (F.iseqv.symm he) hx),fun hx => F.iseqv.trans he (hc.mpr hx)⟩

include h in
/-- A real spoke fibre is transported even when the anchor has another sort. -/
theorem fibre_move_between {o' : X s} (e : Relabelling A) (he : F.r o' (e.forward s o))
    (p : A.Colour s t) (y : X t) (x : X s) :
    Fibre (F := F) (o := o') p (e.forward t y) (e.forward s x) ↔ Fibre (F := F) (o := o) p y x := by
  unfold Fibre
  rw [class_move_between (h := h) e he,e.preserves]

variable (D : Data h o)

/-- Two ordered certificates with the same forward rank colours have
    equivariant comparisons on the actual owner values of both parents. -/
theorem order_move_between {o' : X s} (D' : Data h o')
    (hs : ∀ q, RankColour E F q → (D.Forward q ↔ D'.Forward q))
    (e : Relabelling A) (he : F.r o' (e.forward s o)) {a b : X s}
    (ha : F.r o a) (hb : F.r o b) :
    @LT.lt _ D'.ownerOrder.toLT (value h o' (e.forward s a)) (value h o' (e.forward s b)) ↔
    @LT.lt _ D.ownerOrder.toLT (value h o a) (value h o b) := by
  rw [value_lt D' ((class_move_between (h := h) e he a).mpr ha)
    ((class_move_between (h := h) e he b).mpr hb),value_lt D ha hb,e.preserves]
  have heq := h.lower _ _ _ _ (e.preserves s s a b)
  constructor
  · rintro ⟨hn,hf⟩
    have hn' := fun he => hn (heq.mpr he)
    exact ⟨hn',(hs _ ⟨a,b,rfl,F.iseqv.trans (F.iseqv.symm ha) hb,hn'⟩).mpr hf⟩
  · rintro ⟨hn,hf⟩
    exact ⟨fun he => hn (heq.mp he),(hs _ ⟨a,b,rfl,F.iseqv.trans (F.iseqv.symm ha) hb,hn⟩).mp hf⟩

/-- The order on any other class certificate can be oriented consistently. -/
theorem orient_like {o' : X s} (D' : Data h o')
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) :
    ∃ D'' : Data h o', ∀ q, RankColour E F q → (D.Forward q ↔ D''.Forward q) := by
  classical
  obtain ⟨a,b,hab,he⟩ : ∃ a b : X s, F.r a b ∧ ¬ E.r a b := by
    by_contra hn
    apply h.strict
    intro a b hab
    by_contra he
    exact hn ⟨a,b,hab,he⟩
  let p := A.colour s s a b
  have hp : RankColour E F p := ⟨a,b,rfl,hab,he⟩
  let D'' := if D.Forward p ↔ D'.Forward p then D' else reverseData D'
  have hs : D.Forward p ↔ D''.Forward p := by
    dsimp [D'']
    split
    · assumption
    · rename_i hn
      rw [reverse_forward D' hp]
      by_cases h₁ : D.Forward p <;> by_cases h₂ : D'.Forward p <;> simp_all
  refine ⟨D'',fun q hq => ?_⟩
  have ha := signs_agree D D'' hh hp hq
  by_cases h₁ : D.Forward p
  · have h₂ := hs.mp h₁
    simpa [h₁,h₂] using ha
  · have h₂ : ¬ D''.Forward p := fun h₂ => h₁ (hs.mpr h₂)
    by_cases hq₁ : D.Forward q <;> by_cases hq₂ : D''.Forward q <;> simp_all

/-- The actual set of child values occupied by one spoke in a parent. -/
def Values (p : A.Colour s t) (y : X t) : Set (Owner h o) :=
  {q | ∃ x, Fibre (F := F) (o := o) p y x ∧ value h o x = q}

/-- An upper bound is expressed using the actual ordered owner carrier. -/
def Bounded (p : A.Colour s t) (y : X t) : Prop :=
  let _ := D.ownerOrder
  ∃ q, ∀ b ∈ Values (h := h) (o := o) p y, b ≤ q

noncomputable def cut (p : A.Colour s t) (y : X t)
    (hne : ∃ q, q ∈ Values (h := h) (o := o) p y) (hb : Bounded D p y) :
    let _ := D.ownerOrder
    OpenCut (Owner h o) := by
  let _ := D.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  exact OpenCut.supPoints _ hne hb

theorem mem_cut {p : A.Colour s t} {y : X t} {q : Owner h o}
    (hne : ∃ q, q ∈ Values (h := h) (o := o) p y) (hb : Bounded D p y) :
    let _ := D.ownerOrder
    q ∈ cut D p y hne hb ↔ ∃ x, Fibre (F := F) (o := o) p y x ∧ q < value h o x := by
  let _ := D.ownerOrder
  change (∃ b ∈ Values (h := h) (o := o) p y, q < b) ↔ _
  constructor
  · rintro ⟨b,⟨x,hx,rfl⟩,hqb⟩
    exact ⟨x,hx,hqb⟩
  · rintro ⟨x,hx,hq⟩
    exact ⟨value h o x,⟨x,hx,rfl⟩,hq⟩

/-- The order on the owner values transports the existence of upper bounds. -/
theorem bounded_move {o' : X s} (D' : Data h o')
    (hs : ∀ q, RankColour E F q → (D.Forward q ↔ D'.Forward q))
    (e : Relabelling A) (he : F.r o' (e.forward s o)) (p : A.Colour s t) (y : X t) :
    Bounded D' p (e.forward t y) ↔ Bounded D p y := by
  let _ := D.ownerOrder
  let _ := D'.ownerOrder
  have move := fibre_move_between (h := h) e he p y
  have le_move {a b : X s} (ha : F.r o a) (hb : F.r o b) :
      value h o' (e.forward s a) ≤ value h o' (e.forward s b) ↔ value h o a ≤ value h o b := by
    rw [← not_lt,← not_lt,order_move_between D D' hs e he hb ha]
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨b,hb,hbq⟩ := value_surj (h := h) (o := o') q
    let b' := e.backward s b
    have hb' : e.forward s b' = b := e.forward_backward s b
    have hbb : F.r o b' := (class_move_between (h := h) e he b').mp (hb' ▸ hb)
    refine ⟨value h o b',?_⟩
    rintro u ⟨x,hx,rfl⟩
    apply (le_move hx.1 hbb).mp
    rw [hb',hbq]
    exact hq _ ⟨e.forward s x,(move x).mpr hx,rfl⟩
  · rintro ⟨q,hq⟩
    obtain ⟨b,hb,hbq⟩ := value_surj (h := h) (o := o) q
    refine ⟨value h o' (e.forward s b),?_⟩
    rintro u ⟨x,hx,rfl⟩
    let x' := e.backward s x
    have hx' : e.forward s x' = x := e.forward_backward s x
    have hxx : Fibre (F := F) (o := o) p y x' := (move x').mp (hx' ▸ hx)
    have hh := (le_move hxx.1 hb).mpr (hbq.symm ▸ hq _ ⟨x',hxx,rfl⟩)
    rwa [hx'] at hh

/-- The strict cut membership test is equivariant under any actual motion
    taking the given parent to another consistently oriented parent. -/
theorem mem_cut_move {o' : X s} (D' : Data h o')
    (hs : ∀ q, RankColour E F q → (D.Forward q ↔ D'.Forward q))
    (e : Relabelling A) (he : F.r o' (e.forward s o)) (p : A.Colour s t) (y : X t)
    (hne : ∃ q, q ∈ Values (h := h) (o := o) p y) (hb : Bounded D p y)
    (hne' : ∃ q, q ∈ Values (h := h) (o := o') p (e.forward t y))
    (hb' : Bounded D' p (e.forward t y)) {a : X s} (ha : F.r o a) :
    let _ := D.ownerOrder
    let _ := D'.ownerOrder
    value h o' (e.forward s a) ∈ cut D' p (e.forward t y) hne' hb' ↔
      value h o a ∈ cut D p y hne hb := by
  let _ := D.ownerOrder
  let _ := D'.ownerOrder
  have hm₁ : value h o' (e.forward s a) ∈ cut D' p (e.forward t y) hne' hb' ↔
      ∃ x, Fibre (F := F) (o := o') p (e.forward t y) x ∧
        value h o' (e.forward s a) < value h o' x := mem_cut D' hne' hb'
  have hm₂ : value h o a ∈ cut D p y hne hb ↔
      ∃ x, Fibre (F := F) (o := o) p y x ∧ value h o a < value h o x := mem_cut D hne hb
  rw [hm₁,hm₂]
  constructor
  · rintro ⟨x,hx,hlt⟩
    let x' := e.backward s x
    have hx' : e.forward s x' = x := e.forward_backward s x
    have hxx := (fibre_move_between (h := h) e he p y x').mp (hx' ▸ hx)
    refine ⟨x',hxx,(order_move_between D D' hs e he ha hxx.1).mp ?_⟩
    rwa [hx']
  · rintro ⟨x,hx,hlt⟩
    exact ⟨e.forward s x,(fibre_move_between (h := h) e he p y x).mpr hx,
      (order_move_between D D' hs e he ha hx.1).mpr hlt⟩

/-- A pair of transported cuts has exactly the same inclusion comparison. -/
theorem cut_le_move {o' : X s} (D' : Data h o')
    (hs : ∀ q, RankColour E F q → (D.Forward q ↔ D'.Forward q))
    (e : Relabelling A) (he : F.r o' (e.forward s o)) (p : A.Colour s t) (y z : X t)
    (hy : ∃ q, q ∈ Values (h := h) (o := o) p y) (by' : Bounded D p y)
    (hz : ∃ q, q ∈ Values (h := h) (o := o) p z) (bz : Bounded D p z)
    (hy₁ : ∃ q, q ∈ Values (h := h) (o := o') p (e.forward t y))
    (by₁ : Bounded D' p (e.forward t y))
    (hz₁ : ∃ q, q ∈ Values (h := h) (o := o') p (e.forward t z))
    (bz₁ : Bounded D' p (e.forward t z)) :
    let _ := D.ownerOrder
    let _ := D'.ownerOrder
    cut D' p (e.forward t y) hy₁ by₁ ≤ cut D' p (e.forward t z) hz₁ bz₁ ↔
      cut D p y hy by' ≤ cut D p z hz bz := by
  let _ := D.ownerOrder
  let _ := D'.ownerOrder
  change (∀ q, q ∈ cut D' p (e.forward t y) hy₁ by₁ → q ∈ cut D' p (e.forward t z) hz₁ bz₁) ↔
    (∀ q, q ∈ cut D p y hy by' → q ∈ cut D p z hz bz)
  have my {a : X s} (ha : F.r o a) := mem_cut_move D D' hs e he p y hy by' hy₁ by₁ ha
  have mz {a : X s} (ha : F.r o a) := mem_cut_move D D' hs e he p z hz bz hz₁ bz₁ ha
  constructor
  · intro hm q hq
    obtain ⟨a,ha,haq⟩ := value_surj (h := h) (o := o) q
    rw [← haq] at hq ⊢
    exact (mz ha).mp (hm _ ((my ha).mpr hq))
  · intro hm q hq
    obtain ⟨a,ha,haq⟩ := value_surj (h := h) (o := o') q
    let a' := e.backward s a
    have ha' : e.forward s a' = a := e.forward_backward s a
    have haa := (class_move_between (h := h) e he a').mp (ha' ▸ ha)
    rw [← haq,← ha'] at hq ⊢
    exact (mz haa).mpr (hm _ ((my haa).mp hq))

section RootReadings
variable {J : S → Type v} (g : Assignment J X) {y : X t}

/-- The order on the upper cuts of fibres is determined by the actual
    pair colours in a rooted orbit fixing a representative of the parent. -/
theorem root_reads (hJ : FiniteFamily J)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hfix : ∀ e : Relabelling A, (∀ r j, e.forward r (g r j) = g r j) → F.r o (e.forward s o))
    (p : A.Colour s t)
    (hne : ∀ a : Root (A := A) g y, ∃ q, q ∈ Values (h := h) (o := o) p a.val)
    (hbd : ∀ a : Root (A := A) g y, Bounded D p a.val) :
    let _ := D.ownerOrder
    RootedOrderRectangles.Reads g (fun a : Root (A := A) g y => cut D p a.val (hne a) (hbd a)) := by
  let _ := D.ownerOrder
  change RootedOrderRectangles.Reads g (fun a : Root (A := A) g y => cut D p a.val (hne a) (hbd a))
  intro a b c d heq
  obtain ⟨e,he,hac,hbd'⟩ := RootedCuts.pair_align_rooted g hJ hh a b c d heq
  let f (z : Root (A := A) g y) := cut D p z.val (hne z) (hbd z)
  have le_move (a b c d : Root (A := A) g y) (hac : e.forward t a.val = c.val)
      (hbd' : e.forward t b.val = d.val) : f c ≤ f d ↔ f a ≤ f b := by
    have hc : ∃ q, q ∈ Values (h := h) (o := o) p (e.forward t a.val) := by rw [hac]; exact hne c
    have hd : ∃ q, q ∈ Values (h := h) (o := o) p (e.forward t b.val) := by rw [hbd']; exact hne d
    have hc' : Bounded D p (e.forward t a.val) := by rw [hac]; exact hbd c
    have hd' : Bounded D p (e.forward t b.val) := by rw [hbd']; exact hbd d
    have hm : cut D p (e.forward t a.val) hc hc' ≤ cut D p (e.forward t b.val) hd hd' ↔ f a ≤ f b :=
      cut_le_move D D (fun _ _ => Iff.rfl) e (hfix e he) p a.val b.val (hne a) (hbd a) (hne b) (hbd b) hc hc' hd hd'
    have eq_cut (z : X t) (u : Root (A := A) g y) (hu : z = u.val)
        (hz : ∃ q, q ∈ Values (h := h) (o := o) p z) (hbz : Bounded D p z) : cut D p z hz hbz = f u := by
      apply OpenCut.ext
      intro q
      have hm₁ : q ∈ cut D p z hz hbz ↔ ∃ x, Fibre (F := F) (o := o) p z x ∧ q < value h o x := mem_cut D hz hbz
      have hm₂ : q ∈ f u ↔ ∃ x, Fibre (F := F) (o := o) p u.val x ∧ q < value h o x := mem_cut D (hne u) (hbd u)
      rw [hm₁,hm₂,hu]
    rw [eq_cut _ _ hac hc hc',eq_cut _ _ hbd' hd hd'] at hm
    exact hm
  change f a < f b ↔ f c < f d
  rw [lt_iff_le_not_ge,lt_iff_le_not_ge,le_move a b c d hac hbd',le_move b a d c hbd' hac]

end RootReadings

section Native
open TopCuts
variable [Finite S] [DecidableEq S] [∀ r u, Finite (A.Colour r u)] [∀ r, Countable (X r)] [Infinite (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (floor : AboveFloor A s E)
include hn hh hno floor

/-- If the spoke also meets a different parent, every actual spoke owner is
    strictly below its finite upper cut. -/
theorem base_mem {p : A.Colour s t} {y : X t} {a b : X s}
    (ha : Fibre (F := F) (o := o) p y a) (hb : A.colour s t b y = p) (hout : ¬ F.r o b)
    (hne : ∃ q, q ∈ Values (h := h) (o := o) p y) (hbd : Bounded D p y) :
    let _ := D.ownerOrder
    value h o a ∈ cut D p y hne hbd := by
  let _ := D.ownerOrder
  apply (mem_cut D hne hbd).mpr
  by_contra he
  apply (no_extreme D hn hh hno floor (upper := true) ha hb hout)
  intro x hx
  exact le_of_not_gt (fun hl => he ⟨x,hx,hl⟩)

/-- Strictly above the base point, there are both a member and a nonmember
    of the finite upper cut, with actual real representatives. -/
theorem pivots {p : A.Colour s t} {y : X t} {a b : X s}
    (ha : Fibre (F := F) (o := o) p y a) (hb : A.colour s t b y = p) (hout : ¬ F.r o b)
    (hne : ∃ q, q ∈ Values (h := h) (o := o) p y) (hbd : Bounded D p y) :
    let _ := D.ownerOrder
    ∃ l r : X s, F.r o l ∧ F.r o r ∧ value h o a < value h o l ∧ value h o l < value h o r ∧
      value h o l ∈ cut D p y hne hbd ∧ value h o r ∉ cut D p y hne hbd := by
  let _ := D.ownerOrder
  let L := cut D p y hne hbd
  have ho : value h o a ∈ L := base_mem D hn hh hno floor ha hb hout hne hbd
  obtain ⟨q,hq,hlt⟩ := L.rounded _ ho
  obtain ⟨r,hr⟩ := L.proper
  obtain ⟨l,hl,hlq⟩ := value_surj (h := h) (o := o) q
  obtain ⟨u,hu,hur⟩ := value_surj (h := h) (o := o) r
  refine ⟨l,u,hl,hu,?_,?_,?_,?_⟩
  · simpa only [hlq] using hlt
  · rw [hlq,hur]
    exact OpenCut.lt_of_mem_notMem hq hr
  · change value h o l ∈ L
    rw [hlq]
    exact hq
  · change value h o u ∉ L
    rw [hur]
    exact hr

end Native

end NspFormalization.ExteriorSpokeCuts
