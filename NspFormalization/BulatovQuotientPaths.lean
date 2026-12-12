import NspFormalization.BulatovComponents

namespace NspFormalization.BulatovComponents

open DirectedWalks
open TransportReturns (Reach)

universe u v z
variable {A : Type u} {B : Type v} {C : Type z}

section ImageWalk

variable {w : A → A → A → A} {w' : B → B → B → B}
variable (p : A → B) (hp : ∀ a b c, p (w a b c) = w' (p a) (p b) (p c))

include hp in
private theorem step_map {a b : A} (h : Step w a b) : Step w' (p a) (p b) :=
  (hp b a a).symm.trans (congrArg p h)

include hp in
/-- Selector closure lifts each image step from an already prescribed
    representative of its source, including repeated image vertices. -/
theorem lift_image_walk (hw : Laws w) (hs : Function.Surjective p) {x y : B} {n : Nat}
    (walk : Directed (Step w') x n y) {a : A} (ha : p a = x) :
    ∃ b : A, p b = y ∧ Directed (Step w) a n b := by
  induction walk generalizing a with
  | nil => exact ⟨a,ha,.nil _⟩
  | @cons x y _ n h _ ih =>
    obtain ⟨b,hb⟩ := hs y
    let c := select w b a
    have hc : p c = y := by
      change p (w b a a) = y
      rw [hp,hb,ha]
      exact h
    obtain ⟨d,hd,hd'⟩ := ih hc
    exact ⟨d,hd,.cons (hw.select_step a b) hd'⟩

include hp in
/-- Connectivity inside image fibres is sufficient to prescribe the final
    representative as well as the initial representative. -/
theorem image_reach_iff_of_fibres (hw : Laws w) (hs : Function.Surjective p)
    (hfibre : ∀ a b, p a = p b → Reach (Step w) a b) (a b : A) :
    Reach (Step w') (p a) (p b) ↔ Reach (Step w) a b := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨b',hb',hw'⟩ := lift_image_walk p hp hw hs hn rfl
    obtain ⟨m,hm⟩ := hfibre b' b hb'
    exact ⟨n+m,hw'.append hm⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,hn.map p (fun _ _ => step_map p hp)⟩

include hp in
/-- On a conservative scalar algebra a step between distinct image
    values works for every pair of representatives. -/
theorem scalar_step_of_image_ne (hw : FiniteTermTheorem.Term.Conservative w) {a b : A}
    (hne : p a ≠ p b) (h : Step w' (p a) (p b)) : Step w a b := by
  change w b a a = b
  rcases hw b a a with hb | ha | ha
  · exact hb
  · exact (hne ((congrArg p ha).symm.trans ((hp b a a).trans h))).elim
  · exact (hne ((congrArg p ha).symm.trans ((hp b a a).trans h))).elim

include hp in
/-- The image of a terminal component is again a terminal component under
    a surjective operation homomorphism. -/
theorem terminal_component_image (hw : Laws w) (hs : Function.Surjective p)
    {K : Set A} (hK : IsTerminalComponent w K) : IsTerminalComponent w' (p '' K) := by
  refine ⟨hK.nonempty.image p,?_,?_⟩
  · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    obtain ⟨n,hn⟩ := hK.connected ha hb
    exact ⟨n,hn.map p (fun _ _ => step_map p hp)⟩
  · rintro _ y ⟨a,ha,rfl⟩ he
    obtain ⟨b,hb,h⟩ := lift_image_walk p hp hw hs (Directed.edge he) rfl
    cases h with
    | cons hStep rest =>
      have he := rest.nil_eq
      subst b
      exact ⟨_,hK.forward_closed ha hStep,hb⟩

include hp in
/-- A conservative terminal component meeting two image values contains
    every representative of each image value it meets. -/
theorem terminal_component_saturated (hw : FiniteTermTheorem.Term.Conservative w)
    {K : Set A} (hK : IsTerminalComponent w K) (hmix : ∃ a ∈ K, ∃ b ∈ K, p a ≠ p b) :
    p ⁻¹' (p '' K) = K := by
  have hback : K ⊆ p ⁻¹' (p '' K) := by
    intro a ha
    exact ⟨a,ha,rfl⟩
  apply Set.Subset.antisymm _ hback
  rintro target ⟨a,ha,he⟩
  have hs : ∃ b ∈ K, p b ≠ p target := by
    obtain ⟨b,hb,c,hc,hne⟩ := hmix
    by_cases h : p b = p target
    · exact ⟨c,hc,fun hcq => hne (h.trans hcq.symm)⟩
    · exact ⟨b,hb,h⟩
  obtain ⟨b,hb,hbq⟩ := hs
  have along {x y : A} {n : Nat} (path : Directed (Step w) x n y)
      (hx : x ∈ K) (hxq : p x ≠ p target) (hyq : p y = p target) : target ∈ K := by
    induction path with
    | nil => exact (hxq hyq).elim
    | @cons x y _ n hs _ ih =>
      by_cases hy : p y = p target
      · have step := step_map p hp hs
        rw [hy] at step
        exact hK.forward_closed hx (scalar_step_of_image_ne p hp hw hxq step)
      · exact ih (hK.forward_closed hx hs) hy hyq
  obtain ⟨n,path⟩ := hK.connected hb ha
  exact along path hb hbq he

end ImageWalk

section OneCoordinate

variable {f : A → A → A → A} {g : B → B → B → B} {g' : C → C → C → C}

abbrev productOp (f : A → A → A → A) (g : B → B → B → B) (x y z : A × B) : A × B :=
  (f x.1 y.1 z.1,g x.2 y.2 z.2)

theorem Laws.prod (hf : Laws f) (hg : Laws g) : Laws (productOp f g) := by
  refine ⟨fun a => Prod.ext (hf.idem a.1) (hg.idem a.2),?_,?_,?_⟩
  · intro a b
    exact Prod.ext (hf.select_step a.1 b.1) (hg.select_step a.2 b.2)
  · intro a b
    exact Prod.ext (hf.select_absorb a.1 b.1) (hg.select_absorb a.2 b.2)
  · intro a b h
    have h₁ : Step f a.1 b.1 := congrArg Prod.fst h
    have h₂ : Step g a.2 b.2 := congrArg Prod.snd h
    exact ⟨Prod.ext (hf.minority_step h₁).1 (hg.minority_step h₂).1,
      Prod.ext (hf.minority_step h₁).2 (hg.minority_step h₂).2⟩

variable (q : B → C) (hq : ∀ a b c, q (g a b c) = g' (q a) (q b) (q c))

/-- Image of a binary relation with the second factor replaced by its quotient. -/
abbrev rightImage (R : Set (A × B)) : Set (A × C) := (fun x : A × B => (x.1,q x.2)) '' R

include hq in
theorem rightImage_closed {R : Set (A × B)} (hR : Closed (productOp f g) R) :
    Closed (productOp f g') (rightImage q R) := by
  rintro _ _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩
  exact ⟨productOp f g a b c,hR ha hb hc,Prod.ext rfl (hq a.2 b.2 c.2)⟩

def rightImageMap {R : Set (A × B)} (a : R) : rightImage q R :=
  ⟨(a.val.1,q a.val.2),a.val,a.property,rfl⟩

theorem rightImageMap_surjective {R : Set (A × B)} : Function.Surjective (rightImageMap q (R := R)) := by
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

private theorem rightImageMap_preserves {R : Set (A × B)} (hR : Closed (productOp f g) R) (a b c : R) :
    rightImageMap q (restrictOp hR a b c) =
      restrictOp (rightImage_closed q hq hR) (rightImageMap q a) (rightImageMap q b) (rightImageMap q c) :=
  Subtype.ext (Prod.ext rfl (hq a.val.2 b.val.2 c.val.2))

/-- For a relation quotiented in its second factor, a last step crossing
    two quotient classes lets the lift finish at the prescribed tuple. -/
theorem lift_last_crossing (hf : Laws f) (hg : Laws g) (hc : FiniteTermTheorem.Term.Conservative g)
    {R : Set (A × B)} (hR : Closed (productOp f g) R) (a b : R) {v : rightImage q R} {n : Nat}
    (path : Directed (Step (restrictOp (rightImage_closed q hq hR))) (rightImageMap q a) n v)
    (last : Step (restrictOp (rightImage_closed q hq hR)) v (rightImageMap q b))
    (hne : v.val.2 ≠ q b.val.2) : Directed (Step (restrictOp hR)) a (n+1) b := by
  obtain ⟨v',hv',walk⟩ := lift_image_walk (rightImageMap q) (rightImageMap_preserves q hq hR)
    ((hf.prod hg).restrict hR) (rightImageMap_surjective q) path rfl
  have hend : Step (restrictOp hR) v' b := by
    apply (step_restrict hR v' b).mpr
    rw [← hv',step_restrict] at last
    have h₁ : Step f v'.val.1 b.val.1 := congrArg Prod.fst last
    have h₂ : Step g' (q v'.val.2) (q b.val.2) := congrArg Prod.snd last
    have he : q v'.val.2 = v.val.2 := congrArg (fun x : rightImage q R => x.val.2) hv'
    have hd : q v'.val.2 ≠ q b.val.2 := by rwa [he]
    exact Prod.ext h₁ (scalar_step_of_image_ne q hq hc hd h₂)
  exact walk.append (Directed.edge hend)

/-- If each image tuple can be entered across right quotient classes,
    image connectivity lifts to the relation with both endpoints fixed. -/
theorem connected_of_incoming_crossings (hf : Laws f) (hg : Laws g) (hc : FiniteTermTheorem.Term.Conservative g)
    {R : Set (A × B)} (hR : Closed (productOp f g) R)
    (hconn : StronglyConnected (Step (restrictOp (rightImage_closed q hq hR))))
    (hin : ∀ b : rightImage q R, ∃ a : rightImage q R, a.val.2 ≠ b.val.2 ∧
      Step (restrictOp (rightImage_closed q hq hR)) a b) : StronglyConnected (Step (restrictOp hR)) := by
  intro a b
  obtain ⟨v,hne,last⟩ := hin (rightImageMap q b)
  obtain ⟨n,path⟩ := hconn (rightImageMap q a) v
  exact ⟨n+1,lift_last_crossing q hq hf hg hc hR a b path last hne⟩

end OneCoordinate

end NspFormalization.BulatovComponents
