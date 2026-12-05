import NspFormalization.RootedSquares
import NspFormalization.BipartiteComponents

namespace NspFormalization.RootedComponents
open BipartiteComponents AlternatingWalks DirectedWalks
universe u v w
variable {L : Type u} {R : Type v} {p : L → R → Prop}

structure Rooting (p : L → R → Prop) where
  left : Setoid L
  right : Setoid R
  moveRight : ∀ {a a' b}, left.r a a' → p a b → ∃ b', right.r b' b ∧ p a' b'
  moveLeft : ∀ {a b b'}, right.r b b' → p a b → ∃ a', left.r a' a ∧ p a' b'
  squareLeft : ∀ {a b x x'}, p a b → left.r x a → left.r x' a →
    Step p p x x' → ∃ y, right.r y b ∧ p x y ∧ p x' y
  squareRight : ∀ {a b y y'}, p a b → right.r y b → right.r y' b →
    Step (BipartiteComponents.flip p) (BipartiteComponents.flip p) y y' → ∃ x, left.r x a ∧ p x y ∧ p x y'

namespace Rooting
variable (D : Rooting p)

def swap : Rooting (BipartiteComponents.flip p) :=
  ⟨D.right, D.left, D.moveLeft, D.moveRight, D.squareRight, D.squareLeft⟩

end Rooting

/-- Connectivity in the global square, using only vertices of one rooted type. -/
def RootConnected (p : L → R → Prop) (E : Setoid L) (x y : L) : Prop :=
  ∃ n, Directed (fun a b => E.r a b ∧ Step p p a b) x n y

namespace RootConnected
variable {E : Setoid L} {x y z : L}

theorem refl (x : L) : RootConnected p E x x := ⟨0, .nil x⟩

theorem step (h : E.r x y) (hs : Step p p x y) : RootConnected p E x y :=
  ⟨1, .edge ⟨h,hs⟩⟩

theorem trans (h : RootConnected p E x y) (h' : RootConnected p E y z) :
    RootConnected p E x z := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := h'
  exact ⟨m+n,hm.append hn⟩

theorem root (h : RootConnected p E x y) : E.r x y := by
  obtain ⟨n,h⟩ := h
  induction h with
  | nil x => exact E.iseqv.refl x
  | cons h _ ih => exact E.iseqv.trans h.1 ih

theorem global (h : RootConnected p E x y) : Connected p x y := by
  obtain ⟨n,h⟩ := h
  exact ⟨n, Walk.ofDirected (h.map id (fun _ _ h => h.2))⟩

end RootConnected

section Bridge
variable (D : Rooting p)

/-- A rooted square walk transports to the opposite rooted type. The
    intermediate witnesses are chosen in the prescribed type, not merely
    in the same global component. -/
theorem cross_forward {x x' : L} {y y' : R}
    (h : RootConnected p D.left x x') (hx : p x y) (hx' : p x' y')
    (hy : D.right.r y y') : RootConnected (BipartiteComponents.flip p) D.right y y' := by
  obtain ⟨n,hw⟩ := h
  induction hw generalizing y y' with
  | nil x => exact RootConnected.step hy ⟨x,hx,hx'⟩
  | @cons x z w n he _ ih =>
    obtain ⟨b,hb,hxb,hzb⟩ := D.squareLeft hx (D.left.iseqv.refl x) (D.left.iseqv.symm he.1) he.2
    exact (RootConnected.step (D.right.iseqv.symm hb) ⟨x,hx,hxb⟩).trans
      (ih hzb hx' (D.right.iseqv.trans hb hy))

theorem cross_iff_rooted {x x' : L} {y y' : R}
    (hx : p x y) (hx' : p x' y') (hl : D.left.r x x') (hr : D.right.r y y') :
    RootConnected p D.left x x' ↔ RootConnected (BipartiteComponents.flip p) D.right y y' :=
  ⟨fun h => cross_forward D h hx hx' hr, fun h => cross_forward D.swap h hx hx' hl⟩

/-- Goodness is indexed by a global component *and* a rooted type. -/
def GoodAt (p : L → R → Prop) (E : Setoid L) (a : L) : Prop :=
  ∀ x x', E.r x a → E.r x' a → Connected p a x → Connected p a x' → RootConnected p E x x'

def Defect (p : L → R → Prop) (E : Setoid L) (a : L) : Prop :=
  ∃ x x', E.r x a ∧ E.r x' a ∧ Connected p a x ∧ Connected p a x' ∧ ¬ RootConnected p E x x'

theorem defect_iff_not_good (a : L) : Defect p D.left a ↔ ¬ GoodAt p D.left a := by
  classical
  simp [Defect, GoodAt, not_forall, not_imp]

/-- Failure propagates across every actual incident edge, in its matched
    global components. -/
theorem defect_cross {a : L} {b : R} (hab : p a b)
    (h : Defect p D.left a) : Defect (BipartiteComponents.flip p) D.right b := by
  obtain ⟨x,x',hx,hx',hg,hg',hn⟩ := h
  obtain ⟨y,hy,hxy⟩ := D.moveRight (D.left.iseqv.symm hx) hab
  obtain ⟨y',hy',hxy'⟩ := D.moveRight (D.left.iseqv.symm hx') hab
  refine ⟨y,y',hy,hy',(cross_iff hab hxy).mp hg,(cross_iff hab hxy').mp hg',?_⟩
  intro hc
  exact hn ((cross_iff_rooted D hxy hxy' (D.left.iseqv.trans hx (D.left.iseqv.symm hx'))
    (D.right.iseqv.trans hy (D.right.iseqv.symm hy'))).mpr hc)

theorem defect_along {a a' : L} (h : Connected p a a') :
    Defect p D.left a → Defect p D.left a' := by
  obtain ⟨n,hw⟩ := h
  induction hw with
  | nil => exact id
  | cons y hxy hzy _ ih => exact fun d => ih (defect_cross D.swap hzy (defect_cross D hxy d))

theorem good_along {a a' : L} (h : Connected p a a') :
    GoodAt p D.left a' → GoodAt p D.left a := by
  classical
  intro hg
  by_contra hb
  exact ((defect_iff_not_good D a').mp (defect_along D h ((defect_iff_not_good D a).mpr hb))) hg

theorem good_cross {a : L} {b : R} (h : p a b) :
    GoodAt p D.left a → GoodAt (BipartiteComponents.flip p) D.right b := by
  classical
  intro hg
  by_contra hb
  exact ((defect_iff_not_good D a).mp (defect_cross D.swap h ((defect_iff_not_good D.swap b).mpr hb))) hg

/-- No defect when each global component has at least one good rooted type
    on the left. The existence of such types in the large components is
    the remaining geometric input. -/
theorem all_good (ht : Total p)
    (h : ∀ a : L, ∃ a', Connected p a a' ∧ GoodAt p D.left a') :
    (∀ a, GoodAt p D.left a) ∧ (∀ b, GoodAt (BipartiteComponents.flip p) D.right b) := by
  have hl (a : L) : GoodAt p D.left a := by
    obtain ⟨a',ha',hg⟩ := h a
    exact good_along D ha' hg
  refine ⟨hl,?_⟩
  intro b
  obtain ⟨a,ha⟩ := ht.right b
  exact good_cross D ha (hl a)

end Bridge

/-- A square path between distinct points of a component of size two
    must contain the edge joining them. -/
theorem square_of_two {a b : L} (hab : a ≠ b) (h : Connected p a b)
    (htwo : ∀ z, Connected p a z → z = a ∨ z = b) : Step p p a b := by
  obtain ⟨n,hw⟩ := h
  induction hw with
  | nil => exact (hab rfl).elim
  | @cons x z y n r hx hz _ ih =>
    rcases htwo z (Connected.step hx hz) with hza | hzb
    · subst z
      exact ih hab htwo
    · subst z
      exact ⟨r,hx,hz⟩

theorem good_of_two (E : Setoid L) (a : L)
    (htwo : ∀ x y z, Connected p a x → Connected p a y → Connected p a z →
      x ≠ y → z = x ∨ z = y) : GoodAt p E a := by
  intro x y hx hy hg hg'
  by_cases he : x = y
  · subst y
    exact RootConnected.refl x
  · exact RootConnected.step (E.iseqv.trans hx (E.iseqv.symm hy))
      (square_of_two he (hg.symm.trans hg') (fun z hz => htwo x y z hg hg' (hg.trans hz) he))

section Restricted
variable (D : Rooting p)

abbrev Root (E : Setoid L) (a : L) := {x : L // E.r x a}

def restricted (a : L) (b : R) (x : Root D.left a) (y : Root D.right b) : Prop := p x.val y.val

theorem restricted_total {a : L} {b : R} (hab : p a b) : Total (restricted D a b) := by
  constructor
  · intro x
    obtain ⟨y,hy,hxy⟩ := D.moveRight (D.left.iseqv.symm x.property) hab
    exact ⟨⟨y,hy⟩,hxy⟩
  · intro y
    obtain ⟨x,hx,hxy⟩ := D.moveLeft (D.right.iseqv.symm y.property) hab
    exact ⟨⟨x,hx⟩,hxy⟩

private theorem lift_path {a : L} {b : R} (hab : p a b) {x y : L} {n : Nat}
    (h : Directed (fun a b => D.left.r a b ∧ Step p p a b) x n y) :
    ∀ hx : D.left.r x a, ∃ hy : D.left.r y a,
      Connected (restricted D a b) ⟨x,hx⟩ ⟨y,hy⟩ := by
  induction h with
  | nil x => exact fun hx => ⟨hx,Connected.refl _⟩
  | @cons x z y n he _ ih =>
    intro hx
    have hz := D.left.iseqv.trans (D.left.iseqv.symm he.1) hx
    obtain ⟨hy,hzy⟩ := ih hz
    obtain ⟨r,hr,hxr,hzr⟩ := D.squareLeft hab hx hz he.2
    exact ⟨hy,(Connected.step (p := restricted D a b) (x := ⟨x,hx⟩) (y := ⟨z,hz⟩) (z := ⟨r,hr⟩) hxr hzr).trans hzy⟩

theorem restricted_iff {a : L} {b : R} (hab : p a b) (x y : Root D.left a) :
    Connected (restricted D a b) x y ↔ RootConnected p D.left x.val y.val := by
  constructor
  · rintro ⟨n,hw⟩
    refine ⟨n,hw.toDirected.map Subtype.val ?_⟩
    intro x y h
    obtain ⟨z,hx,hy⟩ := h
    exact ⟨D.left.iseqv.trans x.property (D.left.iseqv.symm y.property),⟨z.val,hx,hy⟩⟩
  · rintro ⟨n,hw⟩
    obtain ⟨_,h⟩ := lift_path D hab hw x.property
    exact h

theorem bridge_left_of_good {a : L} {b : R} (hab : p a b)
    (hg : ∀ x, GoodAt p D.left x) (x y : Root D.left a) :
    Connected (restricted D a b) x y ↔ Connected p x.val y.val := by
  constructor
  · intro h
    exact ((restricted_iff D hab x y).mp h).global
  · intro h
    apply (restricted_iff D hab x y).mpr
    exact hg x.val x.val y.val (D.left.iseqv.refl _)
      (D.left.iseqv.trans y.property (D.left.iseqv.symm x.property)) (Connected.refl _) h

theorem bridge_of_good (ht : Total p)
    (hg : ∀ a : L, ∃ a', Connected p a a' ∧ GoodAt p D.left a')
    {a : L} {b : R} (hab : p a b) :
    (∀ x y : Root D.left a, Connected (restricted D a b) x y ↔ Connected p x.val y.val) ∧
    (∀ x y : Root D.right b, Connected (BipartiteComponents.flip (restricted D a b)) x y ↔
      Connected (BipartiteComponents.flip p) x.val y.val) := by
  have h := all_good D ht hg
  exact ⟨bridge_left_of_good D hab h.1, bridge_left_of_good D.swap hab h.2⟩

/-- The natural map from a restricted component to a global component is
    an embedding when rooted component equality holds. -/
noncomputable def inclusion {a : L} {b : R} (hab : p a b)
    (hg : ∀ x, GoodAt p D.left x) : Quotient (components (restricted D a b)) ↪ Quotient (components p) where
  toFun := Quotient.lift (fun x => Quotient.mk _ x.val) (fun x y h =>
    Quotient.sound ((bridge_left_of_good D hab hg x y).mp h))
  inj' := by
    intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro x y he
    exact Quotient.sound ((bridge_left_of_good D hab hg x y).mpr (Quotient.exact he))

/-- The restricted component bijection is the restriction of the global
    component bijection, not just an unrelated bijection. -/
theorem componentEquiv_commutes (ht : Total p)
    {a : L} {b : R} (hab : p a b) (hg : ∀ x, GoodAt p D.left x)
    (hr : ∀ y, GoodAt (BipartiteComponents.flip p) D.right y)
    (q : Quotient (components (restricted D a b))) :
    inclusion D.swap hab hr ((restricted_total D hab).componentEquiv q) =
      ht.componentEquiv (inclusion D hab hg q) := by
  refine Quotient.inductionOn q ?_
  intro x
  obtain ⟨y,hy⟩ := (restricted_total D hab).left x
  rw [(restricted_total D hab).equiv_edge hy]
  change Quotient.mk _ y.val = ht.componentEquiv (Quotient.mk _ x.val)
  exact (ht.equiv_edge hy).symm

end Restricted

section Actual
open RootedSquares
universe z
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,z} S X}
variable {J : S → Type v} (g : Assignment J X)

def rootSetoid (s : S) : Setoid (X s) where
  r := SameRoot (A := A) g
  iseqv := ⟨fun _ _ _ => rfl,fun h r j => (h r j).symm,fun h k r j => (h r j).trans (k r j)⟩

/-- All four rooted graph properties follow from actual relative
    realization and homogeneity of the original palette. -/
def rooting (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {s t : S} (c : A.Colour s t) : Rooting (orbital c) where
  left := rootSetoid (A := A) g s
  right := rootSetoid (A := A) g t
  moveRight := by
    intro a a' b ha hb
    have ht := rooted_total (A := A) g hJ (fun I => relocates_of_homogeneous hh) hb
    obtain ⟨y,hy⟩ := ht.1 ⟨a',fun r j => (ha r j).symm⟩
    exact ⟨y.val,y.property,hy⟩
  moveLeft := by
    intro a b b' he hb
    have ht := rooted_total (A := A) g hJ (fun I => relocates_of_homogeneous hh) hb
    obtain ⟨x,hx⟩ := ht.2 ⟨b',fun r j => (he r j).symm⟩
    exact ⟨x.val,x.property,hx⟩
  squareLeft := by
    intro a b x x' hb hx hx' he
    obtain ⟨y,hy,hy'⟩ := (rooted_squares (A := A) g hJ hn hh hb).1 ⟨x,hx⟩ ⟨x',hx'⟩ |>.mpr he
    exact ⟨y.val,y.property,hy,hy'⟩
  squareRight := by
    intro a b y y' hb hy hy' he
    obtain ⟨x,hx,hx'⟩ := (rooted_squares (A := A) g hJ hn hh hb).2 ⟨y,hy⟩ ⟨y',hy'⟩ |>.mpr he
    exact ⟨x.val,x.property,hx,hx'⟩

/-- Exact rooted component theorem for a realized orbital, assuming one
    good rooted type in each large global component. Components of size
    at most two are handled directly. -/
theorem actual_bridge (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {s t : S} {c : A.Colour s t} {a : X s} {b : X t}
    (hab : orbital c a b)
    (large : ∀ o : X s,
      (∃ x y z, Connected (orbital c) o x ∧ Connected (orbital c) o y ∧ Connected (orbital c) o z ∧
        x ≠ y ∧ x ≠ z ∧ y ≠ z) →
      ∃ o', Connected (orbital c) o o' ∧ GoodAt (orbital c) (rootSetoid (A := A) g s) o') :
    (∀ x y : RootedSquares.Root (A := A) g a,
      Connected (fun (x : RootedSquares.Root (A := A) g a) (y : RootedSquares.Root (A := A) g b) => orbital c x.val y.val) x y ↔
        Connected (orbital c) x.val y.val) ∧
    (∀ x y : RootedSquares.Root (A := A) g b,
      Connected (fun (x : RootedSquares.Root (A := A) g b) (y : RootedSquares.Root (A := A) g a) => orbital c y.val x.val) x y ↔
        Connected (BipartiteComponents.flip (orbital c)) x.val y.val) := by
  classical
  have ht := orbital_total c (BinaryExtraction.full_edge_transitive hh) ⟨a,b,hab⟩
  apply bridge_of_good (rooting g hJ hn hh c) ht ?_ hab
  intro o
  by_cases h : ∃ x y z, Connected (orbital c) o x ∧ Connected (orbital c) o y ∧ Connected (orbital c) o z ∧
        x ≠ y ∧ x ≠ z ∧ y ≠ z
  · exact large o h
  · refine ⟨o,Connected.refl _,good_of_two _ o ?_⟩
    intro x y z hx hy hz hxy
    by_contra he
    exact h ⟨x,y,z,hx,hy,hz,hxy,fun hxz => he (Or.inl hxz.symm),fun hyz => he (Or.inr hyz.symm)⟩

end Actual
end NspFormalization.RootedComponents
