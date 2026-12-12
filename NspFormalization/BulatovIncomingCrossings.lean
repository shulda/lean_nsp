import NspFormalization.BulatovQuotientPaths
import NspFormalization.BulatovSimpleComponents

namespace NspFormalization.BulatovComponents

open DirectedWalks
open TransportReturns (Reach)

universe i u v
variable {I : Type i} {D : I → Type u} {B : Type v}

private abbrev tupleOp (w : ∀ i, D i → D i → D i → D i)
    (a b c : ∀ i, D i) (j : I) := w j (a j) (b j) (c j)

/-- The selected coordinates still allow two distinct right values. -/
def NonfunctionalProjection (S : Set ((∀ i, D i) × B)) (J : Finset I) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, (∀ j ∈ J, x.1 j = y.1 j) ∧ x.2 ≠ y.2

/-- A nontrivial strongly connected directed graph has an incoming edge
    at each vertex from a distinct vertex. -/
private theorem incoming_ne {E : B → B → Prop} (hc : StronglyConnected E)
    (hne : ∃ a b : B, a ≠ b) (b : B) : ∃ a : B, a ≠ b ∧ E a b := by
  obtain ⟨a,c,hac⟩ := hne
  have hs : ∃ x : B, x ≠ b := by
    by_cases hab : a = b
    · exact ⟨c,fun e => hac (hab.trans e.symm)⟩
    · exact ⟨a,hab⟩
  obtain ⟨a,ha⟩ := hs
  obtain ⟨n,hw⟩ := hc a b
  have cross {x y : B} {m : Nat} (walk : Directed E x m y)
      (hx : x ≠ b) (hy : y = b) : ∃ a : B, a ≠ b ∧ E a b := by
    induction walk with
    | nil => exact (hx hy).elim
    | @cons x y _ n hs _ ih =>
      by_cases hyb : y = b
      · exact ⟨x,hx,hyb ▸ hs⟩
      · exact ih hyb hy
  exact cross hw ha rfl

/-- Maximize the coordinates that do not determine the right value. A
    rectangle over those coordinates then provides a right class change
    that can enter any prescribed target tuple. -/
theorem incoming_crossing_of_projection_rectangles [Finite I]
    {w : ∀ i, D i → D i → D i → D i} {g : B → B → B → B}
    (hw : ∀ i, Laws (w i)) (hc : ∀ i, FiniteTermTheorem.Term.Conservative (w i))
    {S : Set ((∀ i, D i) × B)} (hS : Closed (productOp (tupleOp w) g) S)
    (hB : StronglyConnected (Step g)) (hne : ∃ a b : B, a ≠ b)
    (hs : ∀ b : B, ∃ x ∈ S, x.2 = b)
    (hrect : ∀ J : Finset I, NonfunctionalProjection S J →
      ∀ a ∈ S, ∀ b : B, ∃ x ∈ S, (∀ j ∈ J, x.1 j = a.1 j) ∧ x.2 = b) :
    ∀ a : S, ∃ x : S, x.val.2 ≠ a.val.2 ∧ Step (restrictOp hS) x a := by
  classical
  obtain ⟨b,c,hbc⟩ := hne
  obtain ⟨x,hx,hxb⟩ := hs b
  obtain ⟨y,hy,hyc⟩ := hs c
  have empty : NonfunctionalProjection S ∅ :=
    ⟨x,hx,y,hy,by simp,by simpa only [hxb,hyc] using hbc⟩
  let U := {J : Finset I // NonfunctionalProjection S J}
  let : Nonempty U := ⟨⟨∅,empty⟩⟩
  obtain ⟨J,hJ⟩ := Finite.exists_max (fun (J : U) => J.val.card)
  intro a
  obtain ⟨c,hcne,hstep⟩ := incoming_ne hB ⟨b,c,hbc⟩ a.val.2
  obtain ⟨x,hx,hagree,hxc⟩ := hrect J.val J.property a.val a.property c
  have hxne : x.2 ≠ a.val.2 := by simpa only [hxc] using hcne
  have hright : Step g x.2 a.val.2 := by simpa only [hxc] using hstep
  let z := productOp (tupleOp w) g a.val x x
  have hz : z ∈ S := hS a.property hx hx
  have hzright : z.2 = a.val.2 := hright
  have hleft (j : I) : z.1 j = a.val.1 j := by
    by_cases hj : j ∈ J.val
    · change w j (a.val.1 j) (x.1 j) (x.1 j) = a.val.1 j
      rw [hagree j hj]
      exact (hw j).idem _
    · change w j (a.val.1 j) (x.1 j) (x.1 j) = a.val.1 j
      rcases hc j (a.val.1 j) (x.1 j) (x.1 j) with ha | hx' | hx'
      · exact ha
      all_goals
        have hsJ : NonfunctionalProjection S (insert j J.val) := by
          refine ⟨z,hz,x,hx,fun k hk => ?_,fun hz' => hxne (hz'.symm.trans hzright)⟩
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact hx'
          · change w k (a.val.1 k) (x.1 k) (x.1 k) = x.1 k
            rw [hagree k hk]
            exact (hw k).idem _
        have hle : (insert j J.val).card ≤ J.val.card := hJ ⟨insert j J.val,hsJ⟩
        simp [Finset.card_insert_of_notMem hj] at hle
  refine ⟨⟨x,hx⟩,hxne,(step_restrict hS _ _).mpr ?_⟩
  exact Prod.ext (funext hleft) hzright

/-- A simple right factor supplies the projection rectangles needed to
    enter each target tuple across a change in its right coordinate. -/
theorem incoming_crossing_of_rightSimple [Finite I] [∀ i, Finite (D i)] [Finite B]
    {w : ∀ i, D i → D i → D i → D i} {g : B → B → B → B}
    (hw : ∀ i, Laws (w i)) (hc : ∀ i, FiniteTermTheorem.Term.Conservative (w i))
    (hg : Laws g) (hsimple : OperationSimple g)
    {S : Set ((∀ i, D i) × B)} (hS : Closed (productOp (tupleOp w) g) S)
    (hconn : StronglyConnected (Step (restrictOp hS)))
    (hB : StronglyConnected (Step g)) (hne : ∃ a b : B, a ≠ b)
    (hs : ∀ b : B, ∃ x ∈ S, x.2 = b) :
    ∀ a : S, ∃ x : S, x.val.2 ≠ a.val.2 ∧ Step (restrictOp hS) x a := by
  apply incoming_crossing_of_projection_rectangles hw hc hS hB hne hs
  intro J hJ
  let proj (x : (∀ i, D i) × B) (j : J) : D j := x.1 j
  let V := proj '' S
  let wJ (j : J) := w j
  have hV : Closed (tupleOp wJ) V := by
    rintro _ _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ ⟨z,hz,rfl⟩
    exact ⟨_,hS hx hy hz,rfl⟩
  let f := restrictOp hV
  let pr (x : S) : V := ⟨proj x.val,x.val,x.property,rfl⟩
  have hpr : Function.Surjective pr := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  have hpres (x y z : S) : pr (restrictOp hS x y z) = f (pr x) (pr y) (pr z) := rfl
  have hwalk : StronglyConnected (Step f) := by
    intro a b
    obtain ⟨x,rfl⟩ := hpr a
    obtain ⟨y,rfl⟩ := hpr b
    obtain ⟨n,path⟩ := hconn x y
    exact ⟨n,path.map pr (fun x y h => (hpres y x x).symm.trans (congrArg pr h))⟩
  let R (a : V) (b : B) : Prop := ∃ x : S, pr x = a ∧ x.val.2 = b
  have hR : Compatible f g R := by
    rintro _ _ _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩ ⟨z,rfl,rfl⟩
    exact ⟨restrictOp hS x y z,hpres x y z,rfl⟩
  have hleft (a : V) : ∃ b, R a b := by
    obtain ⟨x,hx⟩ := hpr a
    exact ⟨x.val.2,x,hx,rfl⟩
  have hright (b : B) : ∃ a, R a b := by
    obtain ⟨x,hx,hxb⟩ := hs b
    exact ⟨pr ⟨x,hx⟩,⟨x,hx⟩,rfl,hxb⟩
  obtain ⟨x,hx,y,hy,heq,hxy⟩ := hJ
  have hsame : pr ⟨y,hy⟩ = pr ⟨x,hx⟩ :=
    Subtype.ext (funext fun j => (heq j j.property).symm)
  have hwJ : Laws (tupleOp wJ) := Laws.pi (fun j => hw j)
  have hfull := relation_full_of_rightSimple (hwJ.restrict hV) hg hR hleft hright
    hsimple hwalk hB ⟨pr ⟨x,hx⟩,x.2,y.2,hxy,⟨⟨x,hx⟩,rfl,rfl⟩,⟨⟨y,hy⟩,hsame,rfl⟩⟩
  intro a ha b
  obtain ⟨t,ht,htb⟩ := hfull (pr ⟨a,ha⟩) b
  exact ⟨t.val,t.property,fun j hj => congrArg (fun x : V => x.val ⟨j,hj⟩) ht,htb⟩

/-- Connectivity of a quotient in a single conservative coordinate
    lifts when that quotient is simple and nontrivial. -/
theorem connected_of_simple_right_image {C : Type v} [Finite I] [∀ i, Finite (D i)] [Finite C]
    {w : ∀ i, D i → D i → D i → D i} {g : B → B → B → B} {g' : C → C → C → C}
    (q : B → C) (hq : ∀ a b c, q (g a b c) = g' (q a) (q b) (q c))
    (hw : ∀ i, Laws (w i)) (hc : ∀ i, FiniteTermTheorem.Term.Conservative (w i))
    (hg : Laws g) (hgc : FiniteTermTheorem.Term.Conservative g)
    (hg' : Laws g') (hsimple : OperationSimple g')
    {R : Set ((∀ i, D i) × B)} (hR : Closed (productOp (tupleOp w) g) R)
    (hs : ∀ b : B, ∃ x ∈ R, x.2 = b) (hqsurj : Function.Surjective q)
    (hconn : StronglyConnected (Step (restrictOp (rightImage_closed q hq hR))))
    (hC : StronglyConnected (Step g')) (hne : ∃ a b : C, a ≠ b) :
    StronglyConnected (Step (restrictOp hR)) := by
  have hproj (c : C) : ∃ x ∈ rightImage q R, x.2 = c := by
    obtain ⟨b,hb⟩ := hqsurj c
    obtain ⟨x,hx,hxb⟩ := hs b
    exact ⟨(x.1,q x.2),⟨x,hx,rfl⟩,(congrArg q hxb).trans hb⟩
  exact connected_of_incoming_crossings q hq (Laws.pi hw) hg hgc hR hconn
    (incoming_crossing_of_rightSimple hw hc hg' hsimple (rightImage_closed q hq hR)
      hconn hC hne hproj)

end NspFormalization.BulatovComponents
