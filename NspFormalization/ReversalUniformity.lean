import NspFormalization.BipartiteComponents
import Mathlib.Data.Finset.Basic

namespace NspFormalization.ReversalUniformity
open BipartiteComponents
universe v
variable {D : Type v} {R : D → D → Prop} {n : Nat}
variable {F : (Fin n → D) → D}

abbrev Signed (R : D → D → Prop) (e : D × D) : Prop := R e.1 e.2 ∨ R e.2 e.1
abbrev SameCone (R : D → D → Prop) (a y z : D) : Prop :=
  (R a y ∧ R a z) ∨ (R y a ∧ R z a)

def ConePaths (R : D → D → Prop) : Prop :=
  (∀ a y z, R a y → R a z → ∃ w t, R a w ∧ R a t ∧ R y w ∧ R w t ∧ R t z) ∧
  (∀ a y z, R y a → R z a → ∃ w t, R w a ∧ R t a ∧ R y w ∧ R w t ∧ R t z)

structure MonotoneMoves (R : D → D → Prop) (F : (Fin n → D) → D) : Prop where
  head : ∀ x y z : Fin n → D, (∀ i, R (y i) (z i)) →
    (∀ i, SameCone R (x i) (y i) (z i)) → R (F x) (F y) → R (F x) (F z)
  tail : ∀ x y z : Fin n → D, (∀ i, R (x i) (y i)) →
    (∀ i, SameCone R (z i) (x i) (y i)) → R (F y) (F z) → R (F x) (F z)

/-- The synchronized movement can use both orientations in different coordinates. -/
theorem simultaneous (hc : ConePaths R) (a y z : Fin n → D)
    (hs : ∀ i, SameCone R (a i) (y i) (z i)) :
    ∃ w t : Fin n → D, (∀ i, R (y i) (w i)) ∧ (∀ i, R (w i) (t i)) ∧
      (∀ i, R (t i) (z i)) ∧ (∀ i, SameCone R (a i) (y i) (w i)) ∧
      (∀ i, SameCone R (a i) (w i) (t i)) ∧ (∀ i, SameCone R (a i) (t i) (z i)) := by
  classical
  have hw (i : Fin n) : ∃ w t, R (y i) w ∧ R w t ∧ R t (z i) ∧
      SameCone R (a i) (y i) w ∧ SameCone R (a i) w t ∧ SameCone R (a i) t (z i) := by
    rcases hs i with ⟨hy,hz⟩ | ⟨hy,hz⟩
    · obtain ⟨w,t,hw,ht,h₁,h₂,h₃⟩ := hc.1 _ _ _ hy hz
      exact ⟨w,t,h₁,h₂,h₃,Or.inl ⟨hy,hw⟩,Or.inl ⟨hw,ht⟩,Or.inl ⟨ht,hz⟩⟩
    · obtain ⟨w,t,hw,ht,h₁,h₂,h₃⟩ := hc.2 _ _ _ hy hz
      exact ⟨w,t,h₁,h₂,h₃,Or.inr ⟨hy,hw⟩,Or.inr ⟨hw,ht⟩,Or.inr ⟨ht,hz⟩⟩
  choose w t h₁ h₂ h₃ h₄ h₅ h₆ using hw
  exact ⟨w,t,h₁,h₂,h₃,h₄,h₅,h₆⟩

theorem sameCone_symm {a y z : D} (h : SameCone R a y z) : SameCone R a z y :=
  h.imp And.symm And.symm

theorem head_imp (hc : ConePaths R) (hm : MonotoneMoves R F) (a y z : Fin n → D)
    (hs : ∀ i, SameCone R (a i) (y i) (z i)) : R (F a) (F y) → R (F a) (F z) := by
  obtain ⟨w,t,h₁,h₂,h₃,h₄,h₅,h₆⟩ := simultaneous hc a y z hs
  exact fun h => hm.head a t z h₃ h₆ (hm.head a w t h₂ h₅ (hm.head a y w h₁ h₄ h))

theorem fixed_first (hc : ConePaths R) (hm : MonotoneMoves R F) (a y z : Fin n → D)
    (hs : ∀ i, SameCone R (a i) (y i) (z i)) : R (F a) (F y) ↔ R (F a) (F z) :=
  ⟨head_imp hc hm a y z hs,head_imp hc hm a z y (fun i => sameCone_symm (hs i))⟩

theorem tail_imp (hc : ConePaths R) (hm : MonotoneMoves R F) (a y z : Fin n → D)
    (hs : ∀ i, SameCone R (a i) (y i) (z i)) : R (F z) (F a) → R (F y) (F a) := by
  obtain ⟨w,t,h₁,h₂,h₃,h₄,h₅,h₆⟩ := simultaneous hc a y z hs
  exact fun h => hm.tail y w a h₁ h₄ (hm.tail w t a h₂ h₅ (hm.tail t z a h₃ h₆ h))

theorem fixed_second (hc : ConePaths R) (hm : MonotoneMoves R F) (a y z : Fin n → D)
    (hs : ∀ i, SameCone R (a i) (y i) (z i)) : R (F y) (F a) ↔ R (F z) (F a) :=
  ⟨tail_imp hc hm a z y (fun i => sameCone_symm (hs i)),tail_imp hc hm a y z hs⟩

abbrev Edges (D : Type v) (n : Nat) := Fin n → D × D

def Forward (R : D → D → Prop) (F : (Fin n → D) → D) (e : Edges D n) : Prop :=
  R (F (fun i => (e i).1)) (F (fun i => (e i).2))

def replace (e : Edges D n) (k : Fin n) (d : D × D) : Edges D n :=
  fun i => if i = k then d else e i

def orient (b : Bool) (x y : D) : D × D := if b then (x,y) else (y,x)

/-- Changing only a head or a tail, also at a reversed input edge, preserves the output sign. -/
theorem change_head (hc : ConePaths R) (hm : MonotoneMoves R F) (e : Edges D n) (k : Fin n)
    (he : ∀ i, i ≠ k → Signed R (e i)) (b : Bool) {x y z : D} (hy : R x y) (hz : R x z) :
    Forward R F (replace e k (orient b x y)) ↔ Forward R F (replace e k (orient b x z)) := by
  cases b
  · let a (i : Fin n) := (replace e k (y,x) i).2
    let u (i : Fin n) := (replace e k (y,x) i).1
    let v (i : Fin n) := (replace e k (z,x) i).1
    have ha : (fun i => (replace e k (z,x) i).2) = a := by
      funext i; by_cases h : i = k <;> simp [replace,a,h]
    change R (F u) (F a) ↔ R (F v) (F (fun i => (replace e k (z,x) i).2))
    rw [ha]
    apply fixed_second hc hm a u v
    intro i
    by_cases h : i = k
    · simp [a,u,v,replace,h,SameCone,hy,hz]
    · rcases he i h with hr|hr
      · exact Or.inr ⟨by simpa [a,u,replace,h] using hr,by simpa [a,v,replace,h] using hr⟩
      · exact Or.inl ⟨by simpa [a,u,replace,h] using hr,by simpa [a,v,replace,h] using hr⟩
  · let a (i : Fin n) := (replace e k (x,y) i).1
    let u (i : Fin n) := (replace e k (x,y) i).2
    let v (i : Fin n) := (replace e k (x,z) i).2
    have ha : (fun i => (replace e k (x,z) i).1) = a := by
      funext i; by_cases h : i = k <;> simp [replace,a,h]
    change R (F a) (F u) ↔ R (F (fun i => (replace e k (x,z) i).1)) (F v)
    rw [ha]
    apply fixed_first hc hm a u v
    intro i
    by_cases h : i = k
    · simp [a,u,v,replace,h,SameCone,hy,hz]
    · rcases he i h with hr|hr
      · exact Or.inl ⟨by simpa [a,u,replace,h] using hr,by simpa [a,v,replace,h] using hr⟩
      · exact Or.inr ⟨by simpa [a,u,replace,h] using hr,by simpa [a,v,replace,h] using hr⟩

theorem change_tail (hc : ConePaths R) (hm : MonotoneMoves R F) (e : Edges D n) (k : Fin n)
    (he : ∀ i, i ≠ k → Signed R (e i)) (b : Bool) {x y z : D} (hy : R y x) (hz : R z x) :
    Forward R F (replace e k (orient b y x)) ↔ Forward R F (replace e k (orient b z x)) := by
  cases b
  · let a (i : Fin n) := (replace e k (x,y) i).1
    let u (i : Fin n) := (replace e k (x,y) i).2
    let v (i : Fin n) := (replace e k (x,z) i).2
    have ha : (fun i => (replace e k (x,z) i).1) = a := by
      funext i; by_cases h : i = k <;> simp [replace,a,h]
    change R (F a) (F u) ↔ R (F (fun i => (replace e k (x,z) i).1)) (F v)
    rw [ha]
    apply fixed_first hc hm a u v
    intro i
    by_cases h : i = k
    · exact Or.inr ⟨by simpa [a,u,replace,h] using hy,by simpa [a,v,replace,h] using hz⟩
    · rcases he i h with hr|hr
      · exact Or.inl ⟨by simpa [a,u,replace,h] using hr,by simpa [a,v,replace,h] using hr⟩
      · exact Or.inr ⟨by simpa [a,u,replace,h] using hr,by simpa [a,v,replace,h] using hr⟩
  · let a (i : Fin n) := (replace e k (y,x) i).2
    let u (i : Fin n) := (replace e k (y,x) i).1
    let v (i : Fin n) := (replace e k (z,x) i).1
    have ha : (fun i => (replace e k (z,x) i).2) = a := by
      funext i; by_cases h : i = k <;> simp [replace,a,h]
    change R (F u) (F a) ↔ R (F v) (F (fun i => (replace e k (z,x) i).2))
    rw [ha]
    apply fixed_second hc hm a u v
    intro i
    by_cases h : i = k
    · exact Or.inr ⟨by simpa [a,u,replace,h] using hy,by simpa [a,v,replace,h] using hz⟩
    · rcases he i h with hr|hr
      · exact Or.inr ⟨by simpa [a,u,replace,h] using hr,by simpa [a,v,replace,h] using hr⟩
      · exact Or.inl ⟨by simpa [a,u,replace,h] using hr,by simpa [a,v,replace,h] using hr⟩

/-- Connect oriented edges by the actual common-head witnesses in an alternating walk. -/
theorem replace_component (hc : ConePaths R) (hm : MonotoneMoves R F) (e : Edges D n) (k : Fin n)
    (he : ∀ i, i ≠ k → Signed R (e i)) (b : Bool) {x z : D} (h : Connected R x z)
    (y t : D) (hy : R x y) (ht : R z t) :
    Forward R F (replace e k (orient b x y)) ↔ Forward R F (replace e k (orient b z t)) := by
  obtain ⟨l,w⟩ := h
  induction w generalizing y t with
  | nil x => exact change_head hc hm e k he b hy ht
  | @cons x u z l c hxc huc w ih =>
    exact (change_head hc hm e k he b hy hxc).trans
      ((change_tail hc hm e k he b hxc huc).trans (ih c t huc ht))

/-- Related signed edges have the same orientation and their positive tails
    belong to the same repeated-square component. -/
def Related (R : D → D → Prop) (e d : D × D) : Prop :=
  (R e.1 e.2 ∧ R d.1 d.2 ∧ Connected R e.1 d.1) ∨
    (R e.2 e.1 ∧ R d.2 d.1 ∧ Connected R e.2 d.2)

theorem replace_related (hc : ConePaths R) (hm : MonotoneMoves R F) (e : Edges D n) (k : Fin n)
    (he : ∀ i, i ≠ k → Signed R (e i)) (d : D × D) (hr : Related R (e k) d) :
    Forward R F e ↔ Forward R F (replace e k d) := by
  have same : replace e k (e k) = e := by funext i; by_cases h : i = k <;> simp [replace,h]
  rcases hr with ⟨ha,hb,hc'⟩ | ⟨ha,hb,hc'⟩
  · have h := replace_component hc hm e k he true hc' (e k).2 d.2 ha hb
    simpa only [orient, Bool.true_eq, ite_true, Prod.mk.eta, same] using h
  · have h := replace_component hc hm e k he false hc' (e k).1 d.1 ha hb
    simpa only [orient, Bool.false_eq_true, ite_false, Prod.mk.eta, same] using h

/-- The actual forward output is uniform over all words of componentwise
    related signed edges, without assuming any canonical operation. -/
theorem uniform (hc : ConePaths R) (hm : MonotoneMoves R F) (e d : Edges D n)
    (hr : ∀ i, Related R (e i) (d i)) : Forward R F e ↔ Forward R F d := by
  classical
  let patch (s : Finset (Fin n)) : Edges D n := fun i => if i ∈ s then d i else e i
  have hed (i : Fin n) : Signed R (e i) ∧ Signed R (d i) := by
    rcases hr i with ⟨he,hd,_⟩ | ⟨he,hd,_⟩
    · exact ⟨Or.inl he,Or.inl hd⟩
    · exact ⟨Or.inr he,Or.inr hd⟩
  have hs (s : Finset (Fin n)) (i : Fin n) : Signed R (patch s i) := by
    by_cases h : i ∈ s
    · simpa only [patch,h,ite_true] using (hed i).2
    · simpa only [patch,h,ite_false] using (hed i).1
  have hrec (s : Finset (Fin n)) : Forward R F e ↔ Forward R F (patch s) := by
    induction s using Finset.induction_on with
    | empty => simp [patch]
    | insert k s hk ih =>
      have hp : patch (insert k s) = replace (patch s) k (d k) := by
        funext i; by_cases h : i = k
        · subst i; simp [patch,replace]
        · simp [patch,replace,h]
      rw [hp]
      apply ih.trans
      apply replace_related hc hm (patch s) k (fun i _ => hs s i)
      simpa only [patch,hk,ite_false] using hr k
  have hp : patch Finset.univ = d := by funext i; simp [patch]
  simpa only [hp] using hrec Finset.univ

end NspFormalization.ReversalUniformity
