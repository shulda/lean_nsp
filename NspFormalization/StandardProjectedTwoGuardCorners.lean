import NspFormalization.StandardProjectedGuardCorners

namespace NspFormalization.StandardProjectedTwoGuardCorners

open Cslib.Complexity BinaryExtraction AgeExtensionSchedule
open HierarchicalProjectionReadout SafeBandCorrespondence
open StandardHierarchyPrefix StandardNativeRowReadout
open StandardNativeGuardPlacement StandardProjectedGuardMotion StandardProjectedGuardCorners
open StandardNativeDisplayWindows HierarchicalCopiedAge PrefixProjectedAge
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Lift Grouped grouped_finite)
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

/-- The chart keys represented in a finite occurrence assignment have a finite cover. -/
theorem represented_keys {V : S → Type v} (hV : FiniteFamily V) (w : Assignment V X) :
    ∃ ks : List (Keys H p), ks.Nodup ∧
      ∀ k (i : Sigma V), ((B).chart k.1 k.2).Domain i.1 (w i.1 i.2) → k ∈ ks := by
  classical
  obtain ⟨E,hE⟩ := hV
  let classify (i : Sigma V) : List (Keys H p) :=
    if h : ∃ k : Keys H p, ((B).chart k.1 k.2).Domain i.1 (w i.1 i.2) then [h.choose] else []
  refine ⟨(E.flatMap classify).toFinset.toList,Finset.nodup_toList _,?_⟩
  intro k i hi
  have h : ∃ a : Keys H p, ((B).chart a.1 a.2).Domain i.1 (w i.1 i.2) := ⟨k,hi⟩
  have he := (B).same_chart hi h.choose_spec
  have eq : k = h.choose := Prod.ext he.1 he.2
  apply Finset.mem_toList.mpr
  apply List.mem_toFinset.mpr
  refine List.mem_flatMap.mpr ⟨i,hE i,?_⟩
  simpa only [classify,dite_eq_left h,List.mem_singleton] using eq

section TwoSlots
variable {E W : Copy P → Type v} {m : Nat} (label : Sigma (Grouped P W) → Fin m)
variable (f : Lift (X := X) P (fun c => E c ⊕ W c))
local notation "Slot" => Keys H p × Fin m
abbrev GuardSlot (s : Slot) := GuardAt H p ls P label f s.1 s.2

def at_slot {s t : Slot} (h : s = t) (a : GuardSlot H p ls P label f s) :
    GuardSlot H p ls P label f t := h ▸ a

variable {k l : Keys H p} {i j : Fin m}
variable (a : GuardAt H p ls P label f k i) (b : GuardAt H p ls P label f l j)

/-- Two ordered displays give two typed guard entries, even if they occupy
    a common native chart. All other slots are left available for windows. -/
theorem two_slots (hij : i < j)
    (hapart : ∀ h : l = k, ∀ u v,
      terminalRead H p ls P label f k a u <
        terminalRead H p ls P label f k (at_slot H p ls P label f
          (congrArg (fun q => (q,j)) h) b) v) :
    ∃ guards : (q : Keys H p) → (e : Fin m) → Option (GuardAt H p ls P label f q e),
      guards k i = some a ∧ guards l j = some b ∧
      ∀ q e e' x y, guards q e = some x → guards q e' = some y → e < e' →
        ∀ u v, terminalRead H p ls P label f q x u < terminalRead H p ls P label f q y v := by
  classical
  let guards (q : Keys H p) (e : Fin m) : Option (GuardAt H p ls P label f q e) :=
    if h : (k,i) = (q,e) then some (at_slot H p ls P label f h a)
    else if h : (l,j) = (q,e) then some (at_slot H p ls P label f h b) else none
  have hne : (k,i) ≠ (l,j) := fun h => hij.ne (congrArg Prod.snd h)
  have left : guards k i = some a := by simp [guards,at_slot]
  have right : guards l j = some b := by
    simp only [guards,dite_eq_right hne]
    rfl
  have recover (q : Keys H p) (e : Fin m) (x : GuardSlot H p ls P label f (q,e)) (hx : guards q e = some x) :
      (∃ h : (k,i) = (q,e), at_slot H p ls P label f h a = x) ∨
        ∃ h : (l,j) = (q,e), at_slot H p ls P label f h b = x := by
    by_cases h : (k,i) = (q,e)
    · exact Or.inl ⟨h,Option.some.inj (by simpa only [guards,dite_eq_left h] using hx)⟩
    · by_cases h' : (l,j) = (q,e)
      · exact Or.inr ⟨h',Option.some.inj (by simpa only [guards,dite_eq_right h,dite_eq_left h'] using hx)⟩
      · simp only [guards,dite_eq_right h,dite_eq_right h'] at hx
        cases hx
  refine ⟨guards,left,right,?_⟩
  intro q e e' x y hx hy he u v
  rcases recover q e x hx with ⟨heq,rfl⟩ | ⟨heq,rfl⟩ <;>
    rcases recover q e' y hy with ⟨heq',rfl⟩ | ⟨heq',rfl⟩
  · have hxe : i = e := congrArg Prod.snd heq
    have hye : i = e' := congrArg Prod.snd heq'
    rw [← hxe,← hye] at he
    exact (lt_irrefl _ he).elim
  · have hxq : k = q := congrArg Prod.fst heq
    have hxe : i = e := congrArg Prod.snd heq
    have hyq : l = q := congrArg Prod.fst heq'
    have hye : j = e' := congrArg Prod.snd heq'
    subst q
    subst e
    subst e'
    exact hapart hyq u v
  · have hxe : j = e := congrArg Prod.snd heq
    have hye : i = e' := congrArg Prod.snd heq'
    rw [← hxe,← hye] at he
    exact (lt_asymm hij he).elim
  · have hxe : j = e := congrArg Prod.snd heq
    have hye : j = e' := congrArg Prod.snd heq'
    rw [← hxe,← hye] at he
    exact (lt_irrefl _ he).elim

end TwoSlots

section PlaceTwo
variable {E W : Copy P → Type v} {m : Nat} (label : Sigma (Grouped P W) → Fin m)
variable (f : Lift (X := X) P (fun c => E c ⊕ W c))
variable {k l : Keys H p} {i j : Fin m}
variable (a : GuardAt H p ls P label f k i) (b : GuardAt H p ls P label f l j)
variable (term : Assignment E M.Point)

/-- A grouped occurrence read from the assignment on its copied sort. -/
def at_copy {K : Type v} {labels : K → Nat} {T : Scheme S labels}
    (N : Model.{0,v,0} (copyLanguage T A)) {V : Copy T → Type v}
    (g : Assignment V N.Point) (x : Sigma (Grouped T V)) : Sigma N.Point :=
  ⟨⟨x.1,x.2.1⟩,g _ x.2.2⟩

/-- The prescribed projected terminal in the chosen slot of the guard. -/
def terminalPoint {q e} (c : GuardAt H p ls P label f q e) (side : Bool) : Sigma M.Point :=
  at_copy M term (if side then c.first.val else c.second.val)

variable (hb : ∀ i, Before (ls i) p)
variable (hagree : ∀ c e x y, pairProject (restrict H (fun q => ∃ i, ls i = q)) (copyLabels P c) (copyLabels P e)
  (f c (.inl x)) (f e (.inl y)) = M.colour c e (term c x) (term e y))

include hb hagree in
theorem terminal_lt_of_projected {b : GuardAt H p ls P label f k j} {u v : Bool}
    (h : Less H p ls P M k.1 (terminalPoint H p ls P M label f term a u)
      (terminalPoint H p ls P M label f term b v)) :
    terminalRead H p ls P label f k a u < terminalRead H p ls P label f k b v := by
  let x := if u then a.first else a.second
  let y := if v then b.first else b.second
  have hr := (less_lift_iff H p ls P M hb k.1
    (u := at_copy M term x.val) (v := at_copy M term y.val)
      (hagree _ _ x.val.2.2 y.val.2.2)).mp (by cases u <;> cases v <;> exact h)
  exact ((chart_oriented_iff H p x.property y.property).mp hr).2

include hb hagree in
/-- The two guards are placed over the prescribed projected terminals. The
    other displays move into disjoint windows at every represented chart. -/
theorem place_two_guards (ha : ExactAge R P M)
    (homM : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette F)
    (hE : FiniteFamily E) (hW : FiniteFamily W)
    (hv : Valid R P f) (hm : Maximal R P f) (hij : i < j)
    (hapart : k.1 = l.1 →
      Together H p ls P M k.1 (terminalPoint H p ls P M label f term a true)
        (terminalPoint H p ls P M label f term b true) →
      ∀ u v, Less H p ls P M k.1 (terminalPoint H p ls P M label f term a u)
        (terminalPoint H p ls P M label f term b v)) :
    ∃ z : Assignment (Grouped P W) X,
      LevelMove B label (witnessAssignment H ls P f) z ∧
      TerminalSpokes H p (terminalAssignment H ls P f) (witnessAssignment H ls P f) z ∧
      (∀ k q, Windows ((B).chart k q) label z) ∧
      let f' : Lift (X := X) P (fun c => E c ⊕ W c) :=
        fun c => Sum.elim (fun i => f c (.inl i)) (fun i => z c.1 ⟨c.2,i⟩)
      ∃ g : Assignment (fun c => E c ⊕ W c) M.Point,
        (∀ c i, g c (.inl i) = term c i) ∧
        (∀ c e i j, M.colour c e (g c i) (g e j) =
          pairProject R (copyLabels P c) (copyLabels P e) (f' c i) (f' e j)) ∧
        let w := at_copy M (fun c x => g c (.inr x))
        let t := at_copy M term
        (Less H p ls P M k.1 (w a.left.val) (t a.first.val) ∧
          Less H p ls P M k.1 (t a.second.val) (w a.right.val)) ∧
        (Less H p ls P M l.1 (w b.left.val) (t b.first.val) ∧
          Less H p ls P M l.1 (t b.second.val) (w b.right.val)) := by
  have hapart' (h : l = k) (u v : Bool) :
      terminalRead H p ls P label f k a u <
        terminalRead H p ls P label f k
          (at_slot H p ls P label f (congrArg (fun q => (q,j)) h) b) v := by
    subst l
    have ht : Together H p ls P M k.1 (terminalPoint H p ls P M label f term a true)
        (terminalPoint H p ls P M label f term b true) := by
      apply (together_lift_iff H p ls P M hb k.1 (hagree _ _ a.first.val.2.2 b.first.val.2.2)).mpr
      exact (together_iff H p k.1 _ _).mp ⟨k.2,a.first.property,b.first.property⟩
    exact terminal_lt_of_projected H p ls P M label f a term hb hagree (hapart rfl ht u v)
  obtain ⟨guards,hleft,hright,hordered⟩ := two_slots H p ls P label f a b hij hapart'
  obtain ⟨ks,hnd,hcover⟩ := represented_keys H p (grouped_finite P hW) (witnessAssignment H ls P f)
  obtain ⟨z,hz,hsp,hwin,g,hterm,hcol,hguard⟩ := place_ordered_guards H p ls P M label f ha homM
    hE hW hb ks hnd hv hm term hagree guards (fun q _ => hordered q)
  refine ⟨z,hz,hsp,?_,g,hterm,hcol,?_,?_⟩
  · intro q s x y hx hy hxy
    have hk := hcover (q,s) x ((hz.domain q s _ _).mpr hx)
    exact hwin (q,s) hk x y hx hy hxy
  · exact hguard k (hcover k a.left.val a.left.property) i a hleft
  · exact hguard l (hcover l b.left.val b.left.property) j b hright

end PlaceTwo

end NspFormalization.StandardProjectedTwoGuardCorners
