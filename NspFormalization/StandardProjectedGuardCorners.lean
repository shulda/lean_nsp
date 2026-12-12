import NspFormalization.StandardProjectedGuardMotion
import NspFormalization.PrefixParentOrbitalReturn

namespace NspFormalization.StandardProjectedGuardCorners
open Cslib.Complexity BinaryExtraction ActualCutForest AgeExtensionSchedule
open HierarchicalProjectionReadout SafeBandCorrespondence HierarchicalPlacementMotion
open StandardHierarchyPrefix StandardNativeRowReadout StandardNativeRowDisplayAlign
open StandardNativeGuardPlacement StandardProjectedGuardMotion
open HierarchicalCopiedAge PrefixProjectedAge
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Lift Grouped)
attribute [local instance] Atlas.order

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {d : Nat} (ls : Fin d → Level (A := A))
variable {bands : (restrict H (fun q => ∃ i, ls i = q)).Rank → Nat}
variable (P : Scheme S bands) (M : Model.{0,v,0} (copyLanguage P A))
local notation "R" => restrict H (fun q => ∃ i, ls i = q)
local notation "B" => orderedAtlas H p

section Windows
variable {E W : Copy P → Type v} {m : Nat} (label : Sigma (Grouped P W) → Fin m)
variable (f : Lift (X := X) P (fun c => E c ⊕ W c))
variable (k : Keys H p)

/-- The two actual terminal anchors of one guarded display. -/
noncomputable def terminalRead {i : Fin m} (g : GuardAt H p ls P label f k i)
    (side : Bool) : (B).Value k.1 k.2 :=
  chartRead H p k (terminalAssignment H ls P f) (if side then g.first else g.second)

/-- Strict separation of the prescribed terminal pairs in their display
    order is sufficient to choose all the intervening windows. -/
theorem choose_guard_windows (guards : (i : Fin m) → Option (GuardAt H p ls P label f k i))
    (hapart : ∀ i j g h, guards i = some g → guards j = some h → i < j →
      ∀ a b, terminalRead H p ls P label f k g a < terminalRead H p ls P label f k h b) :
    ∃ low high : Fin m → (B).Value k.1 k.2,
      (∀ i, low i < high i) ∧ (∀ i j, i < j → high i ≤ low j) ∧
        ∀ i g, guards i = some g → ∀ a,
          low i < terminalRead H p ls P label f k g a ∧ terminalRead H p ls P label f k g a < high i := by
  classical
  let D := chartData H p k.1 k.2
  let _ := D.dense
  let _ := D.noMin
  let _ := D.noMax
  let _ := D.nonempty
  let F := {t : Fin m × Bool // (guards t.1).isSome}
  let idx (t : F) : Fin m := t.val.1
  let corner (t : F) : GuardAt H p ls P label f k (idx t) := (guards (idx t)).get t.property
  let x (t : F) : (B).Value k.1 k.2 := terminalRead H p ls P label f k (corner t) t.val.2
  have hc (t : F) : guards (idx t) = some (corner t) := (Option.some_get t.property).symm
  let xs := (Finset.univ : Finset F).toList.map x
  obtain ⟨bot,top,hbt,hx⟩ := SafeBandIntervals.envelope_list xs
  obtain ⟨low,high,hwin,hsep,hbds⟩ := SafeBandIntervals.band_intervals idx x bot top hbt
    (fun t => hx _ (List.mem_map.mpr ⟨t,by simp,rfl⟩))
    (fun t u h => hapart _ _ _ _ (hc t) (hc u) h t.val.2 u.val.2)
  refine ⟨low,high,fun i => (hwin i).2.1,hsep,?_⟩
  intro i g hg a
  let t : F := ⟨(i,a),by rw [hg]; rfl⟩
  have ht : corner t = g := Option.get_of_eq_some t.property hg
  have hh := hbds t
  change low i < terminalRead H p ls P label f k (corner t) a ∧
    terminalRead H p ls P label f k (corner t) a < high i at hh
  rwa [ht] at hh

end Windows

section Projected
variable (hb : ∀ i, Before (ls i) p) (k : Component H p)

/-- The selected common-chart relation as a projected colour list. -/
def togetherList (c e : Copy P) (l : M.palette.Colour c e) : Prop :=
  ∃ x : X c.1, ∃ y : X e.1,
    pairProject R (copyLabels P c) (copyLabels P e) x y = l ∧
    H.Together (atRank H p k) x y

/-- The selected strict comparison as a projected colour list. -/
def lessList (c e : Copy P) (l : M.palette.Colour c e) : Prop :=
  ∃ x : X c.1, ∃ y : X e.1,
    pairProject R (copyLabels P c) (copyLabels P e) x y = l ∧
    H.Oriented (atRank H p k) x y

/-- Two points in one current ordered chart, expressed on the processed projection. -/
abbrev Together (u v : Sigma M.Point) : Prop :=
  togetherList H p ls P M k u.1 v.1 (M.colour u.1 v.1 u.2 v.2)

/-- The current strict comparison read on two points in the processed projection. -/
abbrev Less (u v : Sigma M.Point) : Prop :=
  lessList H p ls P M k u.1 v.1 (M.colour u.1 v.1 u.2 v.2)

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
include hb in
private theorem current_before : ∀ q, (∃ i, ls i = q) → Before q p := by
  rintro _ ⟨i,rfl⟩
  exact hb i

include hb in
theorem together_lift_iff {u v : Sigma M.Point} {x : X u.1.1} {y : X v.1.1}
    (hxy : pairProject R (copyLabels P u.1) (copyLabels P v.1) x y = M.colour u.1 v.1 u.2 v.2) :
    Together H p ls P M k u v ↔ H.Together (atRank H p k) x y := by
  constructor
  · rintro ⟨a,b,hab,hs⟩
    obtain ⟨q,ha,hb'⟩ := (together_iff H p k a b).mpr hs
    have hp : SameParent (levelChart H p) a b :=
      ⟨q,(B).parent k q _ _ ha,(B).parent k q _ _ hb'⟩
    have h := current_parent_visible H p (fun q => ∃ i, ls i = q) (current_before p ls hb)
      (copyLabels P u.1) (copyLabels P v.1) hp
    have hcol := (HierarchicalSelfRecurrence.visible_read R (hxy.trans (hab.symm.trans h))).2
    exact (H.together_fine hcol).mpr hs
  · exact fun h => ⟨x,y,hxy,h⟩

include hb in
theorem less_lift_iff {u v : Sigma M.Point} {x : X u.1.1} {y : X v.1.1}
    (hxy : pairProject R (copyLabels P u.1) (copyLabels P v.1) x y = M.colour u.1 v.1 u.2 v.2) :
    Less H p ls P M k u v ↔ H.Oriented (atRank H p k) x y := by
  constructor
  · rintro ⟨a,b,hab,hs⟩
    exact (current_orientation_fine H p (fun q => ∃ i, ls i = q) (current_before p ls hb)
      k (hab.trans hxy.symm)).mp hs
  · exact fun h => ⟨x,y,hxy,h⟩

/-- The projected comparisons are unchanged under actual relabellings. -/
theorem together_move (a : Relabelling M.palette) (u v : Sigma M.Point) :
    Together H p ls P M k ⟨u.1,a.forward u.1 u.2⟩ ⟨v.1,a.forward v.1 v.2⟩ ↔
      Together H p ls P M k u v := by
  have hc : M.colour u.1 v.1 (a.forward u.1 u.2) (a.forward v.1 v.2) =
      M.colour u.1 v.1 u.2 v.2 := a.preserves u.1 v.1 u.2 v.2
  simp only [Together,hc]

theorem less_move (a : Relabelling M.palette) (u v : Sigma M.Point) :
    Less H p ls P M k ⟨u.1,a.forward u.1 u.2⟩ ⟨v.1,a.forward v.1 v.2⟩ ↔
      Less H p ls P M k u v := by
  have hc : M.colour u.1 v.1 (a.forward u.1 u.2) (a.forward v.1 v.2) =
      M.colour u.1 v.1 u.2 v.2 := a.preserves u.1 v.1 u.2 v.2
  simp only [Less,hc]

end Projected

section ParentAlignment
open ProjectedOwnerReadout
variable {E W : Copy P → Type v} {I : Type v}
variable (cut : CutIndex A) (ha : ExactAge (restrict H (fun q => ∃ i, ls i = q)) P M)
variable (term : Assignment E M.Point) (g : Assignment W M.Point)
variable (near : I → Part (restrict H (fun q => ∃ i, ls i = q)) P M cut) (prescribed : I → Sigma E)
variable (part : ∀ i, Nonempty (SafeParentChart.ParentMap cut.invariant (prescribed i).1.1))

noncomputable def target (i : I) : Part R P M cut :=
  ⟨⟨(prescribed i).1,term (prescribed i).1 (prescribed i).2⟩,part i⟩

/-- A single projected parent-pair motion aligns all the chosen parents.
    The joint lift keeps the complete diagram of the near witness and the
    prescribed terminal frame, and reads all the aligned parent equalities
    in the original template. -/
theorem align_and_lift (hE : FiniteFamily E) (hW : FiniteFamily W)
    (horbit : ∃ a : Relabelling M.palette, ∀ i,
      (ownerAction R P M ha cut).act a (owner R P M ha cut (near i)) =
        owner R P M ha cut (target H ls P M cut term prescribed part i)) :
    ∃ f : Lift (X := X) P (fun c => E c ⊕ W c),
      Valid R P f ∧ Maximal R P f ∧
      (∀ c e i j, pairProject R (copyLabels P c) (copyLabels P e) (f c (.inr i)) (f e (.inr j)) =
        M.colour c e (g c i) (g e j)) ∧
      (∀ c e i j, pairProject R (copyLabels P c) (copyLabels P e) (f c (.inl i)) (f e (.inl j)) =
        M.colour c e (term c i) (term e j)) ∧
      ∀ i c j, Read R P M cut ⟨c,g c j⟩ (near i).val →
        SameParent (SafeParentChart.chart cut.invariant)
          (f c (.inr j)) (f (prescribed i).1 (.inl (prescribed i).2)) := by
  obtain ⟨a,halign⟩ := horbit
  let G : Assignment (fun c => E c ⊕ W c) M.Point :=
    fun c => Sum.elim (term c) (fun i => a.forward c (g c i))
  obtain ⟨f,hv,hm,hf⟩ := lift_assignment R P M ha (hE.sum hW) G
  refine ⟨f,hv,hm,fun c e i j => (hf c e (.inr i) (.inr j)).trans (a.preserves c e (g c i) (g e j)),
    fun c e i j => hf c e (.inl i) (.inl j),?_⟩
  intro i c j h
  have hc : Nonempty (SafeParentChart.ParentMap cut.invariant c.1) := by
    obtain ⟨x,y,hcolor,q,hx,hy⟩ := h
    exact HierarchicalRankReadout.parent_map_exists cut c.1 x q hx
  let one : Part R P M cut := ⟨⟨c,a.forward c (g c j)⟩,hc⟩
  let next := (partAction R P M cut).act a (near i)
  let last := target H ls P M cut term prescribed part i
  have hstep : Read R P M cut one.val next.val := (read_move R P M cut a _ _).mpr h
  have hlast : Read R P M cut next.val last.val := (owner_eq R P M ha cut next last).mp
    ((owner_equivariant R P M ha cut a (near i)).trans (halign i))
  exact (read_iff R P M cut (p := one.val) (q := last.val) (hf c (prescribed i).1 (.inr j) (.inl (prescribed i).2))).mp
    ((read_equivalence R P M ha cut).trans (x := one) (y := next) (z := last) hstep hlast)

end ParentAlignment

section Requests
variable {E W : Copy P → Type v} {m : Nat} (label : Sigma (Grouped P W) → Fin m)

/-- The same occurrence indexed by its real sort rather than its copied sort. -/
def realVar {K : Type v} {n : K → Nat} {P' : Scheme S n} {V : Copy P' → Type v}
    (i : Sigma V) : Sigma (Grouped P' V) :=
  ⟨i.1.1,⟨i.1.2,i.2⟩⟩

/-- A requested guard fixes two witness occurrences and two terminal
    occurrences, all meant to lie in one display's native chart. -/
structure Request (i : Fin m) where
  component : Component H p
  left : Sigma W
  right : Sigma W
  first : Sigma E
  second : Sigma E
  left_label : label (realVar left) = i
  right_label : label (realVar right) = i

variable {i : Fin m} (r : Request H p ls P label (E := E) i)

def point {V : Copy P → Type v} (g : Assignment V M.Point) (x : Sigma V) : Sigma M.Point :=
  ⟨x.1,g x.1 x.2⟩

/-- Placement requires the prescribed terminals to be in the current chart
    of the witness. The near comparison is required only in the forward corner. -/
def Aligned (g : Assignment W M.Point) (term : Assignment E M.Point) : Prop :=
  let x := point H ls P M g r.left
  let y := point H ls P M g r.right
  let first := point H ls P M term r.first
  let second := point H ls P M term r.second
  let k := r.component
  Together H p ls P M k x first ∧ Together H p ls P M k y first ∧
    (Less H p ls P M k first second ∨ Less H p ls P M k second first) ∧
    (Less H p ls P M k second first ∨ Less H p ls P M k x y)

variable (f : Lift (X := X) P (fun c => E c ⊕ W c))

/-- The guarded reads in a simultaneous real lift are attached to the
    original occurrence indices. -/
structure LiftedGuard where
  parent : Parent H p
  packed : GuardAt H p ls P label f (r.component,parent) i
  left_eq : packed.left.val = realVar r.left
  right_eq : packed.right.val = realVar r.right
  first_eq : packed.first.val = realVar r.first
  second_eq : packed.second.val = realVar r.second

/-- Pack the actual reads of a single aligned corner. -/
theorem pack_guard
    (read_xu : H.Together (atRank H p r.component)
      (f r.left.1 (.inr r.left.2)) (f r.first.1 (.inl r.first.2)))
    (read_yu : H.Together (atRank H p r.component)
      (f r.right.1 (.inr r.right.2)) (f r.first.1 (.inl r.first.2)))
    (hterm : H.Oriented (atRank H p r.component)
        (f r.first.1 (.inl r.first.2)) (f r.second.1 (.inl r.second.2)) ∨
      H.Oriented (atRank H p r.component) (f r.second.1 (.inl r.second.2)) (f r.first.1 (.inl r.first.2)))
    (hcorner : H.Oriented (atRank H p r.component)
        (f r.second.1 (.inl r.second.2)) (f r.first.1 (.inl r.first.2)) ∨
      H.Oriented (atRank H p r.component) (f r.left.1 (.inr r.left.2)) (f r.right.1 (.inr r.right.2))) :
    Nonempty (LiftedGuard H p ls P label r f) := by
  let u := r.first
  let v := r.second
  let x := r.left
  let y := r.right
  let k := r.component
  let a := f x.1 (.inr x.2)
  let b := f y.1 (.inr y.2)
  let s := f u.1 (.inl u.2)
  let t := f v.1 (.inl v.2)
  obtain ⟨q,hx,hu⟩ := (together_iff H p k a s).mpr read_xu
  obtain ⟨q',hy,hu'⟩ := (together_iff H p k b s).mpr read_yu
  have hq : q' = q := ((B).same_chart hu' hu).2
  have hy' := hq ▸ hy
  have ht : ((B).chart k q).Domain v.1.1 t := by
    rcases hterm with ht | ht
    · obtain ⟨q',hs,ht',_⟩ := (oriented_iff H p k s t).mpr ht
      exact ((B).same_chart hs hu).2 ▸ ht'
    · obtain ⟨q',ht',hs,_⟩ := (oriented_iff H p k t s).mpr ht
      exact ((B).same_chart hs hu).2 ▸ ht'
  refine ⟨⟨q,⟨⟨realVar x,hx⟩,⟨realVar y,hy'⟩,⟨realVar u,hu⟩,⟨realVar v,ht⟩,
    r.left_label,r.right_label,?_,?_⟩,rfl,rfl,rfl,rfl⟩⟩
  · rcases hterm with hlt | hlt
    · exact (ne_of_lt ((chart_oriented_iff H p hu ht).mp hlt).2)
    · exact (ne_of_gt ((chart_oriented_iff H p ht hu).mp hlt).2)
  · rcases hcorner with hlt | hlt
    · exact Or.inl ((chart_oriented_iff H p ht hu).mp hlt).2
    · exact Or.inr ((chart_oriented_iff H p hx hy').mp hlt).2


variable (g : Assignment W M.Point) (term : Assignment E M.Point)
variable (hb : ∀ i, Before (ls i) p)

include hb in
/-- Each aligned request in the processed projection becomes a literal
    guard inside an actual chart of any simultaneous fine lift. -/
theorem lift_aligned_guard
    (hf : ∀ c e (x : E c ⊕ W c) (y : E e ⊕ W e),
      pairProject R (copyLabels P c) (copyLabels P e) (f c x) (f e y) =
        M.colour c e (Sum.elim (term c) (g c) x) (Sum.elim (term e) (g e) y))
    (h : Aligned H p ls P M label r g term) :
    Nonempty (LiftedGuard H p ls P label r f) := by
  let u := r.first
  let v := r.second
  let x := r.left
  let y := r.right
  let k := r.component
  let inner := atRank H p k
  let a := f x.1 (.inr x.2)
  let b := f y.1 (.inr y.2)
  let s := f u.1 (.inl u.2)
  let t := f v.1 (.inl v.2)
  have read_xu := (together_lift_iff H p ls P M hb k
    (u := point H ls P M g x) (v := point H ls P M term u) (hf x.1 u.1 (.inr x.2) (.inl u.2))).mp h.1
  have read_yu := (together_lift_iff H p ls P M hb k
    (u := point H ls P M g y) (v := point H ls P M term u) (hf y.1 u.1 (.inr y.2) (.inl u.2))).mp h.2.1
  have read_uv : Less H p ls P M k (point H ls P M term u) (point H ls P M term v) ↔
      H.Oriented inner s t :=
    less_lift_iff H p ls P M hb k (hf u.1 v.1 (.inl u.2) (.inl v.2))
  have read_vu : Less H p ls P M k (point H ls P M term v) (point H ls P M term u) ↔
      H.Oriented inner t s :=
    less_lift_iff H p ls P M hb k (hf v.1 u.1 (.inl v.2) (.inl u.2))
  have read_xy : Less H p ls P M k (point H ls P M g x) (point H ls P M g y) ↔
      H.Oriented inner a b :=
    less_lift_iff H p ls P M hb k (hf x.1 y.1 (.inr x.2) (.inr y.2))
  exact pack_guard H p ls P label r f read_xu read_yu
    (h.2.2.1.imp read_uv.mp read_vu.mp) (h.2.2.2.imp read_vu.mp read_xy.mp)

/-- Two participating points of the same selected component have a
    common actual chart when their parent readouts agree. -/
theorem together_of_same_parent {k : Component H p} {s t : S} {x : X s} {y : X t}
    (hx : H.Together (atRank H p k) x x) (hy : H.Together (atRank H p k) y y)
    (h : SameParent (levelChart H p) x y) : H.Together (atRank H p k) x y := by
  obtain ⟨q,hx',_⟩ := (together_iff H p k x x).mpr hx
  obtain ⟨q',hy',_⟩ := (together_iff H p k y y).mpr hy
  obtain ⟨a,px,py⟩ := h
  have eq : q' = q := Option.some.inj (((B).parent k q' _ _ hy').symm.trans
    (py.trans (px.symm.trans ((B).parent k q _ _ hx'))))
  exact (together_iff H p k x y).mp ⟨q,hx',eq ▸ hy'⟩

include hb in
/-- The orbital alignment supplies the cross-parent equalities. Exact
    pair labels inside the two subframes suffice to read the remaining
    domain and orientation conditions for the packed guard. -/
theorem lift_parent_aligned_guard
    (hW : ∀ c e x y, pairProject R (copyLabels P c) (copyLabels P e)
      (f c (.inr x)) (f e (.inr y)) = M.colour c e (g c x) (g e y))
    (hE : ∀ c e x y, pairProject R (copyLabels P c) (copyLabels P e)
      (f c (.inl x)) (f e (.inl y)) = M.colour c e (term c x) (term e y))
    (hx : Together H p ls P M r.component (point H ls P M g r.left) (point H ls P M g r.left))
    (hy : Together H p ls P M r.component (point H ls P M g r.right) (point H ls P M g r.right))
    (hleft : SameParent (levelChart H p) (f r.left.1 (.inr r.left.2)) (f r.first.1 (.inl r.first.2)))
    (hright : SameParent (levelChart H p) (f r.right.1 (.inr r.right.2)) (f r.first.1 (.inl r.first.2)))
    (hterm : Less H p ls P M r.component (point H ls P M term r.first) (point H ls P M term r.second) ∨
      Less H p ls P M r.component (point H ls P M term r.second) (point H ls P M term r.first))
    (hcorner : Less H p ls P M r.component (point H ls P M term r.second) (point H ls P M term r.first) ∨
      Less H p ls P M r.component (point H ls P M g r.left) (point H ls P M g r.right)) :
    Nonempty (LiftedGuard H p ls P label r f) := by
  let k := r.component
  let u := r.first
  let v := r.second
  let x := r.left
  let y := r.right
  let s := f u.1 (.inl u.2)
  let t := f v.1 (.inl v.2)
  have read_uv : Less H p ls P M k (point H ls P M term u) (point H ls P M term v) ↔
      H.Oriented (atRank H p k) s t :=
    less_lift_iff H p ls P M hb k (hE u.1 v.1 u.2 v.2)
  have read_vu : Less H p ls P M k (point H ls P M term v) (point H ls P M term u) ↔
      H.Oriented (atRank H p k) t s :=
    less_lift_iff H p ls P M hb k (hE v.1 u.1 v.2 u.2)
  have read_xy : Less H p ls P M k (point H ls P M g x) (point H ls P M g y) ↔
      H.Oriented (atRank H p k) (f x.1 (.inr x.2)) (f y.1 (.inr y.2)) :=
    less_lift_iff H p ls P M hb k (hW x.1 y.1 x.2 y.2)
  have hs : H.Together (atRank H p k) s s := by
    apply (together_iff H p k s s).mp
    rcases hterm.imp read_uv.mp read_vu.mp with h | h
    · obtain ⟨q,hs,_,_⟩ := (oriented_iff H p k s t).mpr h
      exact ⟨q,hs,hs⟩
    · obtain ⟨q,_,hs,_⟩ := (oriented_iff H p k t s).mpr h
      exact ⟨q,hs,hs⟩
  have hx' := (together_lift_iff H p ls P M hb k
    (u := point H ls P M g x) (v := point H ls P M g x) (hW x.1 x.1 x.2 x.2)).mp hx
  have hy' := (together_lift_iff H p ls P M hb k
    (u := point H ls P M g y) (v := point H ls P M g y) (hW y.1 y.1 y.2 y.2)).mp hy
  exact pack_guard H p ls P label r f (together_of_same_parent H p hx' hs hleft)
    (together_of_same_parent H p hy' hs hright) (hterm.imp read_uv.mp read_vu.mp)
    (hcorner.imp read_vu.mp read_xy.mp)

end Requests

section PlaceOrdered
open StandardNativeDisplayWindows
variable {E W : Copy P → Type v} {m : Nat} (label : Sigma (Grouped P W) → Fin m)
variable (f : Lift (X := X) P (fun c => E c ⊕ W c))

/-- Once the actual terminal anchors are ordered, the windows can be
    chosen internally. The result satisfies the guarded comparisons as
    projected relations over the already prescribed terminal points. -/
theorem place_ordered_guards (ha : ExactAge R P M)
    (homM : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette F)
    (hE : FiniteFamily E) (hW : FiniteFamily W) (hb : ∀ i, Before (ls i) p)
    (ks : List (Keys H p)) (hnd : ks.Nodup)
    (hv : Valid R P f) (hm : Maximal R P f) (term : Assignment E M.Point)
    (hagree : ∀ c e i j, pairProject R (copyLabels P c) (copyLabels P e)
      (f c (.inl i)) (f e (.inl j)) = M.colour c e (term c i) (term e j))
    (guards : (k : Keys H p) → (i : Fin m) → Option (GuardAt H p ls P label f k i))
    (hapart : ∀ k ∈ ks, ∀ i j a b, guards k i = some a → guards k j = some b → i < j →
      ∀ u v, terminalRead H p ls P label f k a u < terminalRead H p ls P label f k b v) :
    ∃ z : Assignment (Grouped P W) X,
      LevelMove B label (witnessAssignment H ls P f) z ∧
      TerminalSpokes H p (terminalAssignment H ls P f) (witnessAssignment H ls P f) z ∧
      (∀ k ∈ ks, Windows ((B).chart k.1 k.2) label z) ∧
      let f' : Lift (X := X) P (fun c => E c ⊕ W c) :=
        fun c => Sum.elim (fun i => f c (.inl i)) (fun i => z c.1 ⟨c.2,i⟩)
      ∃ g : Assignment (fun c => E c ⊕ W c) M.Point, (∀ c i, g c (.inl i) = term c i) ∧
        (∀ c e i j, M.colour c e (g c i) (g e j) =
          pairProject R (copyLabels P c) (copyLabels P e) (f' c i) (f' e j)) ∧
        let wp (i : Sigma (Grouped P W)) : Sigma M.Point := ⟨⟨i.1,i.2.1⟩,g _ (.inr i.2.2)⟩
        let tp (i : Sigma (Grouped P E)) : Sigma M.Point := ⟨⟨i.1,i.2.1⟩,term _ i.2.2⟩
        ∀ k ∈ ks, ∀ i a, guards k i = some a →
          Less H p ls P M k.1 (wp a.left.val) (tp a.first.val) ∧
            Less H p ls P M k.1 (tp a.second.val) (wp a.right.val) := by
  classical
  have bounds (k : Keys H p) : ∃ low high : Fin m → (B).Value k.1 k.2,
      k ∈ ks → (∀ i, low i < high i) ∧ (∀ i j, i < j → high i ≤ low j) ∧
        ∀ i g, guards k i = some g → ∀ a,
          low i < terminalRead H p ls P label f k g a ∧ terminalRead H p ls P label f k g a < high i := by
    by_cases hk : k ∈ ks
    · obtain ⟨low,high,h⟩ := choose_guard_windows H p ls P label f k (guards k) (hapart k hk)
      exact ⟨low,high,fun _ => h⟩
    · let q := Classical.choice (chartData H p k.1 k.2).nonempty
      exact ⟨fun _ => q,fun _ => q,fun h => (hk h).elim⟩
  choose low high hrange using bounds
  obtain ⟨z,hz,hsp,hwin,hlocks,g,hterm,hcol⟩ := place_guard_corners H p ls P M label f ha homM
    hE hW hb ks hnd hv hm term hagree low high guards
    (fun k hk => (hrange k hk).1) (fun k hk => (hrange k hk).2.1)
    (fun k hk i a h => ⟨(hrange k hk).2.2 i a h true,(hrange k hk).2.2 i a h false⟩)
  refine ⟨z,hz,hsp,hwin,g,hterm,hcol,?_⟩
  dsimp only
  intro k hk i a h
  have hx := (hz.domain k.1 k.2 a.left.val.1 a.left.val.2).mp a.left.property
  have hy := (hz.domain k.1 k.2 a.right.val.1 a.right.val.2).mp a.right.property
  obtain ⟨hl,hr⟩ := hlocks k hk i a h
  constructor
  · refine ⟨z a.left.val.1 a.left.val.2,terminalAssignment H ls P f a.first.val.1 a.first.val.2,
      ?_,(chart_oriented_iff H p hx a.first.property).mpr ⟨rfl,hl⟩⟩
    have hc := (hcol ⟨a.left.val.1,a.left.val.2.1⟩ ⟨a.first.val.1,a.first.val.2.1⟩
      (.inr a.left.val.2.2) (.inl a.first.val.2.2)).symm
    rw [hterm] at hc
    exact hc
  · refine ⟨terminalAssignment H ls P f a.second.val.1 a.second.val.2,z a.right.val.1 a.right.val.2,
      ?_,(chart_oriented_iff H p a.second.property hy).mpr ⟨rfl,hr⟩⟩
    have hc := (hcol ⟨a.second.val.1,a.second.val.2.1⟩ ⟨a.right.val.1,a.right.val.2.1⟩
      (.inl a.second.val.2.2) (.inr a.right.val.2.2)).symm
    rw [hterm] at hc
    exact hc

end PlaceOrdered

end NspFormalization.StandardProjectedGuardCorners
