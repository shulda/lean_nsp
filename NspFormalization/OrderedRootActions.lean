import NspFormalization.CutRigidity
import NspFormalization.RootedInduced

namespace NspFormalization.OrderedRootActions
open CutRigidity
universe u v w

section Order
variable {D : Type u} {G : Type w} [LinearOrder D]

section TransitiveOrder
variable (act : Action G D)

theorem no_endpoints (ht : Transitive act) (hne : ∃ a b : D, a < b) :
    NoMinOrder D ∧ NoMaxOrder D := by
  obtain ⟨a,b,hab⟩ := hne
  constructor
  · exact ⟨fun x => by
      obtain ⟨g,hg⟩ := ht b x
      exact ⟨act g a,hg ▸ (act g).strictMono hab⟩⟩
  · exact ⟨fun x => by
      obtain ⟨g,hg⟩ := ht a x
      exact ⟨act g b,hg ▸ (act g).strictMono hab⟩⟩

private def Immediate (a b : D) : Prop := a < b ∧ ¬ ∃ x, a < x ∧ x < b

private theorem immediate_unique {a b c : D} (hb : Immediate a b) (hc : Immediate a c) : b = c := by
  rcases lt_trichotomy b c with h | h | h
  · exact (hc.2 ⟨b,hb.1,h⟩).elim
  · exact h
  · exact (hb.2 ⟨c,hc.1,h⟩).elim

private theorem immediate_map (g : G) {a b : D} (h : Immediate a b) :
    Immediate (act g a) (act g b) := by
  refine ⟨(act g).strictMono h.1,?_⟩
  rintro ⟨c,hac,hcb⟩
  apply h.2
  refine ⟨(act g).symm c,?_,?_⟩
  · simpa using (act g).symm.strictMono hac
  · simpa using (act g).symm.strictMono hcb

/-- A transitive ordered action with finitely many ordered-pair orbits has
    no adjacent pair: iterates of an immediate successor would distinguish
    infinitely many pair orbits. -/
theorem intrinsic_dense (ht : Transitive act) (hf : FinitePairs act) : DenselyOrdered D := by
  classical
  refine ⟨fun a b hab => ?_⟩
  by_contra hn
  have hsucc (x : D) : ∃ y, Immediate x y := by
    obtain ⟨g,hg⟩ := ht a x
    exact ⟨act g b,hg ▸ immediate_map act g (show Immediate a b from ⟨hab,hn⟩)⟩
  let succ (x : D) := Classical.choose (hsucc x)
  have hs (x : D) : Immediate x (succ x) := Classical.choose_spec (hsucc x)
  have equiv (g : G) (x : D) : succ (act g x) = act g (succ x) :=
    immediate_unique (hs (act g x)) (immediate_map act g (hs x))
  let it (n : Nat) (x : D) : D := Nat.rec x (fun _ z => succ z) n
  have ei (g : G) (x : D) (n : Nat) : it n (act g x) = act g (it n x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change succ (it n (act g x)) = act g (succ (it n x))
      rw [ih,equiv]
  have inc (x : D) : StrictMono (fun n => it n x) := strictMono_nat_of_lt_succ (fun n => (hs (it n x)).1)
  obtain ⟨reps,hrep⟩ := hf
  have choose_rep (n : Nat) : ∃ i : Fin reps.length, ∃ g : G,
      act g (reps.get i).1 = a ∧ act g (reps.get i).2 = it n a := by
    obtain ⟨p,hp,g,h1,h2⟩ := hrep a (it n a)
    obtain ⟨i,hi⟩ := List.get_of_mem hp
    exact ⟨i,g,hi ▸ h1,hi ▸ h2⟩
  let idx (n : Nat) := Classical.choose (choose_rep n)
  have rep_eq (n : Nat) : (reps.get (idx n)).2 = it n (reps.get (idx n)).1 := by
    obtain ⟨g,h1,h2⟩ := Classical.choose_spec (choose_rep n)
    apply (act g).injective
    rw [← ei g _ n,h1,h2]
  have inj : Function.Injective idx := by
    intro n m h
    have hn' := rep_eq n
    have hm' := rep_eq m
    rw [h] at hn'
    exact (inc (reps.get (idx m)).1).injective (hn'.symm.trans hm')
  let : Finite Nat := Finite.of_injective idx inj
  exact not_finite Nat

end TransitiveOrder

end Order

section Actual
open RootedSquares CutGeometry
open Cslib.Complexity
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {J : S → Type v} (g : Assignment J X) {s : S} (o : X s)
variable [LinearOrder (X s)]

/-- The order on the selected real sort is determined by its actual
    pair colours. -/
def OrderReads (A : Palette S X) (s : S) [LinearOrder (X s)] : Prop :=
  ∀ a b c d : X s, A.colour s s a b = A.colour s s c d → (a < b ↔ c < d)

/-- Actual pointwise stabilizer of the finite real frame. -/
abbrev Stabilizer (g : Assignment J X) := {e : Relabelling A // ∀ r j, e.forward r (g r j) = g r j}

/-- Every relabelling of a sort whose colours read its order is an
    order isomorphism of that actual sort. -/
def orderIso (ho : OrderReads A s) (a : Relabelling A) : X s ≃o X s where
  toFun := a.forward s
  invFun := a.backward s
  left_inv := a.backward_forward s
  right_inv := a.forward_backward s
  map_rel_iff' := by
    intro x y
    change a.forward s x ≤ a.forward s y ↔ x ≤ y
    have h := ho _ _ _ _ (a.preserves s s y x)
    simpa only [not_lt] using not_congr h

/-- The frame stabilizer acts on the exact rooted subtype, not on a
    completion or a quotient of that subtype. -/
def rootAction (ho : OrderReads A s) : Action (Stabilizer (A := A) g) (Root (A := A) g o) :=
  fun a => orderIso (A := RootedInduced.palette (A := A) g o) (s := ())
    (fun x y z t h => ho x.val y.val z.val t.val h) (RootedInduced.restrict g o a.val a.property)

@[simp] theorem rootAction_val (ho : OrderReads A s) (a : Stabilizer (A := A) g) (x : Root (A := A) g o) :
    (rootAction g o ho a x).val = a.val.forward s x.val := rfl

theorem pair_align (ho : OrderReads A s) (hJ : FiniteFamily J)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (a b c d : Root (A := A) g o) (h : A.colour s s a.val b.val = A.colour s s c.val d.val) :
    ∃ k : Stabilizer (A := A) g, rootAction g o ho k a = c ∧ rootAction g o ho k b = d := by
  obtain ⟨k,hk,hac,hbd⟩ := RootedCuts.pair_align_rooted g hJ hh a b c d h
  exact ⟨⟨k,hk⟩,Subtype.ext hac,Subtype.ext hbd⟩

theorem root_transitive (ho : OrderReads A s) (hJ : FiniteFamily J)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) : Transitive (rootAction g o ho) := by
  intro a b
  obtain ⟨k,hk,_⟩ := pair_align g o ho hJ hh a a b b
    (((A.identity_iff s _ _).mpr rfl).trans (((A.identity_iff s _ _).mpr rfl).symm))
  exact ⟨k,hk⟩

theorem root_finite_pairs [Finite (A.Colour s s)] (ho : OrderReads A s) (hJ : FiniteFamily J)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) : FinitePairs (rootAction g o ho) :=
  finitePairs_of_colours (rootAction g o ho) (fun a b => A.colour s s a.val b.val) (pair_align g o ho hJ hh)

theorem root_primitive [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [Countable (X s)]
    (ho : OrderReads A s) (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hp : ∀ E : Setoid (X s), ColourInvariant (A.colour s s) E →
      (∃ a b, E.r a b ∧ a ≠ b) → ∀ a b, E.r a b) : Primitive (rootAction g o ho) := by
  intro E hE he
  apply RootedInduced.primitive g o hJ hn hh h hp E _ he
  intro a b c d hcol
  obtain ⟨k,hac,hbd⟩ := pair_align g o ho hJ hh a b c d hcol
  rw [← hac,← hbd]
  exact (hE k a b).symm

theorem root_intrinsic_dense [Finite (A.Colour s s)] (ho : OrderReads A s) (hJ : FiniteFamily J)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) : DenselyOrdered (Root (A := A) g o) :=
  intrinsic_dense (rootAction g o ho) (root_transitive g o ho hJ hh) (root_finite_pairs g o ho hJ hh)

theorem root_no_endpoints (ho : OrderReads A s) (hJ : FiniteFamily J)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hne : ∃ a b : Root (A := A) g o, a ≠ b) :
    NoMinOrder (Root (A := A) g o) ∧ NoMaxOrder (Root (A := A) g o) := by
  obtain ⟨a,b,hab⟩ := hne
  apply no_endpoints (rootAction g o ho) (root_transitive g o ho hJ hh)
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a,b,h⟩
  · exact ⟨b,a,h⟩

/-- Every nonsingleton realized ordered rooted type is infinite. -/
theorem root_infinite (ho : OrderReads A s) (hJ : FiniteFamily J)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hne : ∃ a b : Root (A := A) g o, a ≠ b) : Infinite (Root (A := A) g o) := by
  let : NoMaxOrder (Root (A := A) g o) := (root_no_endpoints g o ho hJ hh hne).2
  let next (x : Root (A := A) g o) := Classical.choose (exists_gt x)
  let seq : Nat → Root (A := A) g o := Nat.rec (RootedInduced.point g o) (fun _ z => next z)
  have mono : StrictMono seq := strictMono_nat_of_lt_succ (fun n => Classical.choose_spec (exists_gt (seq n)))
  exact Infinite.of_injective seq mono.injective

end Actual

section UniqueOrder
variable {D : Type u} {G : Type w} [LinearOrder D]

/-- The no-partial-order theorem gives uniqueness of the invariant order up
    to reversal. The hypothesis is kept explicit for the application of FORK. -/
theorem unique_order_of_partial_total (act : Action G D)
    (htotal : ∀ R : D → D → Prop, (∀ x, ¬ R x x) →
      (∀ x y z, R x y → R y z → R x z) → Invariant act R →
      (∃ x y, R x y) → ∀ x y, x ≠ y → R x y ∨ R y x) : UniqueOrder act := by
  intro R hi ht hlin he
  have compatible (Q : D → D → Prop) (hqi : ∀ x, ¬ Q x x)
      (hqt : ∀ x y z, Q x y → Q y z → Q x z) (hqe : Invariant act Q)
      (hw : ∃ a b, a < b ∧ Q a b) : ∀ a b, Q a b ↔ a < b := by
    let T (a b : D) : Prop := a < b ∧ Q a b
    have ti : ∀ x, ¬ T x x := fun x h => lt_irrefl x h.1
    have tt : ∀ x y z, T x y → T y z → T x z :=
      fun x y z h h' => ⟨h.1.trans h'.1,hqt x y z h.2 h'.2⟩
    have te : Invariant act T := fun g x y => by
      change (act g x < act g y ∧ Q (act g x) (act g y)) ↔ x < y ∧ Q x y
      rw [(act g).strictMono.lt_iff_lt,hqe g x y]
    have total := htotal T ti tt te hw
    have forward (a b : D) (hab : a < b) : Q a b := by
      rcases total a b (ne_of_lt hab) with h | h
      · exact h.2
      · exact (lt_asymm hab h.1).elim
    intro a b
    refine ⟨?_,forward a b⟩
    intro h
    rcases lt_trichotomy a b with hab | hab | hab
    · exact hab
    · subst b; exact (hqi a h).elim
    · exact (hqi a (hqt a b a h (forward b a hab))).elim
  by_cases hn : ∃ a b : D, a < b
  · obtain ⟨a,b,hab⟩ := hn
    rcases hlin a b (ne_of_lt hab) with h | h
    · exact Or.inl (compatible R hi ht he ⟨a,b,hab,h⟩)
    · have hrev : ∀ x y, R y x ↔ x < y := compatible (fun x y => R y x) hi
        (fun x y z h₁ h₂ => ht z y x h₂ h₁) (fun g x y => he g y x) ⟨a,b,hab,h⟩
      exact Or.inr (fun x y => hrev y x)
  · left
    intro a b
    have hab : a = b := by
      rcases lt_trichotomy a b with h | h | h
      · exact (hn ⟨a,b,h⟩).elim
      · exact h
      · exact (hn ⟨b,a,h⟩).elim
    subst b
    exact ⟨fun h => (hi a h).elim,fun h => (lt_irrefl a h).elim⟩

end UniqueOrder

end NspFormalization.OrderedRootActions
