import NspFormalization.BulatovIncomingCrossings
import NspFormalization.BulatovSimpleQuotient
import NspFormalization.BulatovComponentProducts
import NspFormalization.BulatovTerminalExtension

namespace NspFormalization.BulatovComponents

open DirectedWalks
open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3)

universe i u v z
variable {I : Type i} {D : I → Type u}

private abbrev tupleOp (w : ∀ i, D i → D i → D i → D i)
    (a b c : ∀ j, D j) (j : I) := w j (a j) (b j) (c j)

private theorem connected_image_iff {X : Type v} {Y : Type z} {f : X → X → X → X} {g : Y → Y → Y → Y}
    (e : X ≃ Y) (he : ∀ a b c, e (f a b c) = g (e a) (e b) (e c)) {S : Set X}
    (hS : Closed f S) (hT : Closed g (e '' S)) :
    StronglyConnected (Step (restrictOp hS)) ↔ StronglyConnected (Step (restrictOp hT)) := by
  let p (x : S) : (e '' S) := ⟨e x.val, x.val, x.property, rfl⟩
  let q (y : (e '' S)) : S := ⟨e.symm y.val, by
    obtain ⟨x, hx, ex⟩ := y.property
    simpa [← ex] using hx⟩
  have heq (a b : S) : Step (restrictOp hT) (p a) (p b) ↔ Step (restrictOp hS) a b := by
    rw [step_restrict, step_restrict]
    change g (e b.val) (e a.val) (e a.val) = e b.val ↔ f b.val a.val a.val = b.val
    rw [← he, e.injective.eq_iff]
  have hpq (y : e '' S) : p (q y) = y := Subtype.ext (e.apply_symm_apply _)
  have hqp (x : S) : q (p x) = x := Subtype.ext (e.symm_apply_apply _)
  constructor
  · intro h a b
    obtain ⟨n, hn⟩ := h (q a) (q b)
    exact ⟨n, by simpa only [hpq] using hn.map p (fun x y h => (heq x y).mpr h)⟩
  · intro h a b
    obtain ⟨n, hn⟩ := h (p a) (p b)
    exact ⟨n, by
      simpa only [hqp] using hn.map q (fun x y h => (heq (q x) (q y)).mp (by rwa [hpq, hpq]))⟩

private theorem connected_congr {X : Type v} {f : X → X → X → X} {S T : Set X}
    (eq : S = T) (hS : Closed f S) (hT : Closed f T)
    (h : StronglyConnected (Step (restrictOp hS))) : StronglyConnected (Step (restrictOp hT)) := by
  subst T
  exact h

private theorem connected_rightSimple {X : Type v} {B : Type z} [Finite X] [Finite B]
    {f : X → X → X → X} {g : B → B → B → B}
    (hf : Laws f) (hg : Laws g) (hs : OperationSimple g)
    {S : Set (X × B)} (hS : Closed (productOp f g) S)
    (hB : StronglyConnected (Step g)) (hproj : ∀ b : B, ∃ x ∈ S, x.2 = b)
    (hX : Closed f (Prod.fst '' S))
    (hV : StronglyConnected (Step (restrictOp hX))) : StronglyConnected (Step (restrictOp hS)) := by
  let V := Prod.fst '' S
  let T (a : V) (b : B) : Prop := (a.val, b) ∈ S
  let U : Set (V × B) := {x | T x.1 x.2}
  have hT : Compatible (restrictOp hX) g T := by
    intro _ _ _ _ _ _ ha hb hc
    exact hS ha hb hc
  have hU : Closed (productOp (restrictOp hX) g) U := fun _ _ _ ha hb hc => hT ha hb hc
  let up (s : S) : U := ⟨(⟨s.val.1, s.val, s.property, rfl⟩, s.val.2), s.property⟩
  let down (s : U) : S := ⟨(s.val.1.val, s.val.2), s.property⟩
  have hleft (a : V) : ∃ b, T a b := by
    obtain ⟨⟨x, b⟩, hx, he⟩ := a.property
    exact ⟨b, show (a.val,b) ∈ S from he ▸ hx⟩
  have hright (b : B) : ∃ a, T a b := by
    obtain ⟨⟨a, c⟩, ha, he⟩ := hproj b
    subst b
    exact ⟨⟨a, (a, c), ha, rfl⟩, ha⟩
  intro a b
  have hC : IsTerminalComponent (restrictOp hX) Set.univ :=
    ⟨⟨(up a).val.1, Set.mem_univ _⟩, fun {_ _} _ _ => hV _ _, fun {_ _} _ _ => Set.mem_univ _⟩
  have hD : IsTerminalComponent g Set.univ :=
    ⟨⟨a.val.2, Set.mem_univ _⟩, fun {_ _} _ _ => hB _ _, fun {_ _} _ _ => Set.mem_univ _⟩
  have hR := relation_terminal_of_rightSimple (hf.restrict hX) hg hT hleft hright hs hC hD
    ⟨(up a).val.1, Set.mem_univ _, a.val.2, Set.mem_univ _, a.property⟩
  obtain ⟨n, hn⟩ := hR.connected
    (a := up a) (b := up b) ⟨Set.mem_univ _, Set.mem_univ _⟩ ⟨Set.mem_univ _, Set.mem_univ _⟩
  refine ⟨n, hn.map down (fun x y he => ?_)⟩
  rw [step_restrict] at he ⊢
  exact congrArg (fun t : V × B => (t.1.val, t.2)) he

private theorem split_sum [Fintype I] [DecidableEq I] (i : I) (f : I → Nat) :
    (∑ j : {j // j ≠ i}, f j.val) + f i = ∑ j, f j := by
  classical
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)]
  congr 1
  rw [← Finset.filter_ne']
  rw [← Finset.sum_subtype_eq_sum_filter]
  congr 1
  ext x
  simp

set_option maxHeartbeats 800000 in
private theorem connected_subdirect_aux (size : Nat) {I : Type i} [Fintype I]
    {D : I → Type u} [∀ j, Finite (D j)] [∀ j, Nonempty (D j)]
    (hsize : (∑ j, Nat.card (D j)) = size)
    {w : ∀ j, D j → D j → D j → D j} (hc : ∀ j, Term.Conservative (w j))
    (hw : ∀ j, WNU3 (w j)) (hconn : ∀ j, StronglyConnected (Step (w j)))
    {R : Set (∀ j, D j)} (hR : Closed (tupleOp w) R)
    (hproj : ∀ j (a : D j), ∃ x ∈ R, x j = a) : StronglyConnected (Step (restrictOp hR)) := by
  classical
  induction size using Nat.strong_induction_on generalizing I with
  | ind size ih =>
    cases isEmpty_or_nonempty I with
    | inl h =>
      intro a b
      have he : a = b := Subtype.ext (funext fun j => (h.false j).elim)
      subst b
      exact ⟨0, Directed.nil _⟩
    | inr h =>
      let i := Classical.choice h
      let J := {j : I // j ≠ i}
      let E (j : J) := D j.val
      let wE := fun j : J => w j.val
      let tail := tupleOp wE
      let e : (∀ j, D j) ≃ (∀ j, E j) × D i := (Equiv.piSplitAt i D).trans (Equiv.prodComm _ _)
      have es (a : ∀ j, D j) : e a = (fun j : J => a j.val, a i) := by
        rfl
      have eh (a b c : ∀ j, D j) : e (tupleOp w a b c) = productOp tail (w i) (e a) (e b) (e c) := by
        simp only [es]
        rfl
      let S : Set ((∀ j, E j) × D i) := e '' R
      have hS : Closed (productOp tail (w i)) S := by
        rintro _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc', rfl⟩
        exact ⟨tupleOp w a b c, hR ha hb hc', eh a b c⟩
      have hright (b : D i) : ∃ x ∈ S, x.2 = b := by
        obtain ⟨x, hx, he⟩ := hproj i b
        exact ⟨e x, ⟨x, hx, rfl⟩, (congrArg Prod.snd (es x)).trans he⟩
      have hsum : (∑ j : J, Nat.card (E j)) + Nat.card (D i) = size :=
        (split_sum i (fun j => Nat.card (D j))).trans hsize
      apply (connected_image_iff e eh hR hS).mpr
      by_cases hs : OperationSimple (w i)
      · let V := Prod.fst '' S
        have hV : Closed tail V := by
          rintro _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc', rfl⟩
          exact ⟨productOp tail (w i) a b c, hS ha hb hc', rfl⟩
        have hpr (j : J) (b : E j) : ∃ x ∈ V, x j = b := by
          obtain ⟨x, hx, he⟩ := hproj j.val b
          exact ⟨(e x).1, ⟨e x, ⟨x, hx, rfl⟩, rfl⟩, by simpa only [es] using he⟩
        have hlt : (∑ j : J, Nat.card (E j)) < size := by
          have hp : 0 < Nat.card (D i) := Nat.card_pos
          omega
        have htail := ih _ hlt rfl (fun j : J => hc j.val) (fun j : J => hw j.val)
          (fun j : J => hconn j.val) hV hpr
        exact connected_rightSimple (g := w i) (f := tail) (Laws.pi (ws := wE) fun j : J => laws_of_wnu (hc j.val) (hw j.val))
          (laws_of_wnu (hc i) (hw i)) hs hS (hconn i) hright hV htail
      · obtain ⟨B, g, q, hfinite, hBsize, hqsurj, hne, hq, hgc, hgw, hgs⟩ :=
          exists_simple_quotient (hc i) (hw i) hs
        let : Finite B := hfinite
        let : Nonempty B := by obtain ⟨a, _, _⟩ := hne; exact ⟨a⟩
        let T : Option J → Type u := fun j => match j with | none => B | some k => E k
        let wT (j : Option J) : T j → T j → T j → T j :=
          match j with | none => g | some k => wE k
        let : ∀ j, Finite (T j) := fun j => by cases j <;> infer_instance
        let : ∀ j, Nonempty (T j) := fun j => by cases j <;> infer_instance
        let a : (∀ j, T j) ≃ (∀ j, E j) × B := Equiv.piOptionEquivProd.trans (Equiv.prodComm _ _)
        have ha (x : ∀ j, T j) : a x = (fun j : J => x (some j), x none) := rfl
        have aop (x y z : ∀ j, T j) : a (tupleOp wT x y z) = productOp tail g (a x) (a y) (a z) := rfl
        let U : Set (∀ j, T j) := a.symm '' rightImage q S
        have hUimg : a '' U = rightImage q S := by simp [U, Set.image_image]
        have hiS := rightImage_closed q hq hS
        have hU : Closed (tupleOp wT) U := by
          rintro _ _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ ⟨z,hz,rfl⟩
          refine ⟨productOp tail g x y z, hiS hx hy hz, a.injective ?_⟩
          simp only [aop, Equiv.apply_symm_apply]
        have hB : StronglyConnected (Step g) := by
          intro a b
          obtain ⟨a, rfl⟩ := hqsurj a
          obtain ⟨b, rfl⟩ := hqsurj b
          obtain ⟨n, hn⟩ := hconn i a b
          exact ⟨n, hn.map q (fun x y h => (hq y x x).symm.trans (congrArg q h))⟩
        have hconT (j : Option J) : Term.Conservative (wT j) := by
          cases j with | none => exact hgc | some j => exact hc j.val
        have hwnuT (j : Option J) : WNU3 (wT j) := by
          cases j with | none => exact hgw | some j => exact hw j.val
        have hconnT (j : Option J) : StronglyConnected (Step (wT j)) := by
          cases j with | none => exact hB | some j => exact hconn j.val
        have hprojT (j : Option J) (b : T j) : ∃ x ∈ U, x j = b := by
          cases j with
          | none =>
            obtain ⟨d,hd⟩ := hqsurj b
            obtain ⟨x,hx,hxd⟩ := hright d
            let y := a.symm (x.1,q x.2)
            refine ⟨y, ⟨_,⟨x,hx,rfl⟩,rfl⟩, ?_⟩
            have hz := congrArg Prod.snd (a.apply_symm_apply (x.1,q x.2))
            rw [ha] at hz
            exact hz.trans ((congrArg q hxd).trans hd)
          | some j =>
            obtain ⟨x,hx,hxd⟩ := hproj j.val b
            let y := a.symm ((e x).1,q (e x).2)
            refine ⟨y, ⟨_,⟨e x,⟨x,hx,rfl⟩,rfl⟩,rfl⟩, ?_⟩
            have hz := congrArg (fun t : (∀ j, E j) × B => t.1 j) (a.apply_symm_apply ((e x).1,q (e x).2))
            rw [ha] at hz
            exact hz.trans (by simpa only [es] using hxd)
        have hlt : (∑ j, Nat.card (T j)) < size := by
          rw [Fintype.sum_option]
          change Nat.card B + (∑ j : J, Nat.card (E j)) < size
          omega
        have hUconn := ih _ hlt rfl hconT hwnuT hconnT hU hprojT
        have hUright : Closed (productOp tail g) (a '' U) := by rwa [hUimg]
        have himage := (connected_image_iff a aop hU hUright).mp hUconn
        exact connected_of_simple_right_image q hq (fun j => laws_of_wnu (hc j.val) (hw j.val))
          (fun j => hc j.val) (laws_of_wnu (hc i) (hw i)) (hc i)
          (laws_of_wnu hgc hgw) hgs hS hright hqsurj (connected_congr hUimg hUright hiS himage) hB hne

/-- A subdirect product of strongly connected finite conservative WNU algebras
    is strongly connected for the simultaneous selector steps. -/
theorem connected_subdirect [Finite I] [∀ j, Finite (D j)] [∀ j, Nonempty (D j)]
    {w : ∀ j, D j → D j → D j → D j} (hc : ∀ j, Term.Conservative (w j))
    (hw : ∀ j, WNU3 (w j)) (hconn : ∀ j, StronglyConnected (Step (w j)))
    {R : Set (∀ j, D j)} (hR : Closed (tupleOp w) R)
    (hproj : ∀ j (a : D j), ∃ x ∈ R, x j = a) : StronglyConnected (Step (restrictOp hR)) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  exact connected_subdirect_aux _ rfl hc hw hconn hR hproj

/-- Bulatov's component product lemma. Every nonempty restriction to one terminal
    component per scalar coordinate is itself a terminal component of the relation. -/
theorem restrict_product_terminal [Finite I] [∀ j, Finite (D j)]
    {w : ∀ j, D j → D j → D j → D j} (hc : ∀ j, Term.Conservative (w j))
    (hw : ∀ j, WNU3 (w j)) {R : Set (∀ j, D j)} (hR : Closed (tupleOp w) R)
    (hproj : ∀ j (a : D j), ∃ x ∈ R, x j = a) {C : ∀ j, Set (D j)}
    (hC : ∀ j, IsTerminalComponent (w j) (C j))
    (hmeet : ∃ x ∈ R, ∀ j, x j ∈ C j) :
    IsTerminalComponent (restrictOp hR) {x : R | ∀ j, x.val j ∈ C j} := by
  let E (j : I) := C j
  let : ∀ j, Nonempty (E j) := fun j => (hC j).nonempty.to_subtype
  have hClosed (j : I) : Closed (w j) (C j) := by
    intro a b c ha hb hc'
    rcases hc j a b c with h | h | h
    · exact h.symm ▸ ha
    · exact h.symm ▸ hb
    · exact h.symm ▸ hc'
  let wE (j : I) := restrictOp (hClosed j)
  have hcE (j : I) : Term.Conservative (wE j) := by
    intro a b c
    rcases hc j a.val b.val c.val with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  have hwE (j : I) : WNU3 (wE j) := by
    intro x y
    obtain ⟨h₁,h₂,h₃⟩ := hw j x.val y.val
    exact ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃⟩
  have hconnE (j : I) : StronglyConnected (Step (wE j)) := by
    intro a b
    obtain ⟨n, hn⟩ := (hC j).connected a.property b.property
    have hlift {x y : D j} {m : Nat} (p : Directed (Step (w j)) x m y)
        (hx : x ∈ C j) (hy : y ∈ C j) : Directed (Step (wE j)) ⟨x,hx⟩ m ⟨y,hy⟩ := by
      induction p with
      | nil => exact Directed.nil _
      | cons h _ ih =>
        exact Directed.cons ((step_restrict (hClosed j) _ _).mpr h) (ih ((hC j).forward_closed hx h) hy)
    exact ⟨n, hlift hn a.property b.property⟩
  let U : Set (∀ j, E j) := {x | (fun j => (x j).val) ∈ R}
  have hU : Closed (tupleOp wE) U := fun _ _ _ a b c => hR a b c
  have hprU (j : I) (a : E j) : ∃ x ∈ U, x j = a := by
    obtain ⟨x, hx, hxC, hxa⟩ := restrict_product_subdirect
      (fun j => laws_of_wnu (hc j) (hw j)) hR hproj hC hmeet j a.val a.property
    exact ⟨fun i => ⟨x i, hxC i⟩, hx, Subtype.ext hxa⟩
  have hUconn := connected_subdirect hcE hwE hconnE hU hprU
  let down (a : U) : R := ⟨fun j => (a.val j).val, a.property⟩
  obtain ⟨a, ha, haC⟩ := hmeet
  refine ⟨⟨⟨a,ha⟩,haC⟩, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨n, hn⟩ := hUconn ⟨fun j => ⟨x.val j, hx j⟩, x.property⟩
      ⟨fun j => ⟨y.val j, hy j⟩, y.property⟩
    refine ⟨n, hn.map down (fun a b h => ?_)⟩
    rw [step_restrict] at h ⊢
    exact congrArg (fun t : ∀ j, E j => fun j => (t j).val) h
  · intro a b ha hab j
    have h := (step_restrict hR a b).mp hab
    exact (hC j).forward_closed (ha j) (show Step (w j) (a.val j) (b.val j) from congrFun h j)

/-- Bulatov's terminal-coordinate extension. Every prescribed value in a
    terminal component can be kept while making all coordinates terminal. -/
theorem extends_terminal_coordinates_of_wnu [Finite I] [∀ j, Finite (D j)]
    {w : ∀ j, D j → D j → D j → D j} (hc : ∀ j, Term.Conservative (w j))
    (hw : ∀ j, WNU3 (w j)) {R : Set (∀ j, D j)} (hR : Closed (tupleOp w) R)
    (hproj : ∀ j (a : D j), ∃ x ∈ R, x j = a) (J : Set I)
    {C : ∀ j : J, Set (D j.val)} (hC : ∀ j : J, IsTerminalComponent (w j.val) (C j))
    (a : R) (ha : ∀ j : J, a.val j.val ∈ C j) :
    ∃ b : R, (∀ j : J, b.val j.val = a.val j.val) ∧
      ∀ j, ∃ E : Set (D j), IsTerminalComponent (w j) E ∧ b.val j ∈ E := by
  refine extends_terminal_coordinates hR J (fun j => laws_of_wnu (hc j) (hw j)) hproj C hC ?_ a ha
  have hterm := restrict_product_terminal (fun j : J => hc j.val) (fun j : J => hw j.val)
    (projectRows_closed hR J) (projectRows_subdirect J hproj) hC
    ⟨fun j : J => a.val j.val, ⟨a.val, a.property, rfl⟩, ha⟩
  intro x y hx hy
  exact hterm.connected hx hy

end NspFormalization.BulatovComponents
