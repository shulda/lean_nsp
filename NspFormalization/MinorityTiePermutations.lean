import NspFormalization.MinorityProjectionClassification
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Fintype.Perm

namespace NspFormalization.MinorityTiePermutations
noncomputable section
open MinorityProjectionClassification
universe u v
variable {I : Type u} {G : Type v}
variable {R : Set (I → Letter)}

abbrev Perm := Equiv.Perm Letter

def Tie (R : Set (I → Letter)) (x y : I) (p : Perm) : Prop :=
  ∀ r : Row R, r.val y = p (r.val x)

theorem tie_refl (x : I) : Tie R x x 1 := fun _ => rfl

theorem tie_symm {x y : I} {p : Perm} (h : Tie R x y p) : Tie R y x p⁻¹ := by
  intro r
  rw [h r]
  exact (p.symm_apply_apply _).symm

theorem tie_trans {x y z : I} {p q : Perm} (h : Tie R x y p) (h' : Tie R y z q) :
    Tie R x z (q * p) := by
  intro r
  rw [h' r,h r,Equiv.Perm.mul_apply]

theorem tie_unique (h : Flexible R) {x y : I} {p q : Perm}
    (hp : Tie R x y p) (hq : Tie R x y q) : p = q := by
  apply Equiv.ext
  intro c
  obtain ⟨r,hr⟩ := h.surj x c
  have he := (hp r).symm.trans (hq r)
  rwa [hr] at he

/-- Independent relabellings are used here only through their actual
    invertible actions, row-space closure and transitivity. -/
structure Moves (R : Set (I → Letter)) (act : G → I ≃ I) : Prop where
  closed : ∀ (r : Row R) g, r.val ∘ act g ∈ R
  closed_inv : ∀ (r : Row R) g, r.val ∘ (act g).symm ∈ R
  transitive : ∀ x y, ∃ g, act g x = y

theorem tie_move {act : G → I ≃ I} (hm : Moves R act) (g : G) {x y : I} {p : Perm}
    (h : Tie R x y p) : Tie R (act g x) (act g y) p := by
  intro r
  exact h ⟨r.val ∘ act g,hm.closed r g⟩

theorem tie_move_iff {act : G → I ≃ I} (hm : Moves R act) (g : G) (x y : I) (p : Perm) :
    Tie R (act g x) (act g y) p ↔ Tie R x y p := by
  refine ⟨?_,tie_move hm g⟩
  intro h r
  have he := h ⟨r.val ∘ (act g).symm,hm.closed_inv r g⟩
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using he

def tieSetoid (R : Set (I → Letter)) : Setoid I where
  r x y := ∃ p, Tie R x y p
  iseqv := ⟨fun x => ⟨1,tie_refl x⟩,fun ⟨p,h⟩ => ⟨p⁻¹,tie_symm h⟩,
    fun ⟨p,h⟩ ⟨q,h'⟩ => ⟨q*p,tie_trans h h'⟩⟩

def identitySetoid (R : Set (I → Letter)) : Setoid I :=
  Setoid.ker (fun x (r : Row R) => r.val x)

theorem identity_tie {x y : I} : (identitySetoid R).r x y ↔ Tie R x y 1 := by
  change (fun r : Row R => r.val x) = (fun r : Row R => r.val y) ↔ _
  exact ⟨fun he r => (congrFun he r).symm,fun he => funext (fun r => (he r).symm)⟩

theorem identity_refines {x y : I} (h : (identitySetoid R).r x y) : (tieSetoid R).r x y :=
  ⟨1,identity_tie.mp h⟩

theorem tie_invariant {act : G → I ≃ I} (hm : Moves R act) (g : G) (x y : I) :
    (tieSetoid R).r (act g x) (act g y) ↔ (tieSetoid R).r x y := by
  exact ⟨fun ⟨p,h⟩ => ⟨p,(tie_move_iff hm g x y p).mp h⟩,
    fun ⟨p,h⟩ => ⟨p,tie_move hm g h⟩⟩

theorem identity_invariant {act : G → I ≃ I} (hm : Moves R act) (g : G) (x y : I) :
    (identitySetoid R).r (act g x) (act g y) ↔ (identitySetoid R).r x y := by
  rw [identity_tie,identity_tie,tie_move_iff hm]

/-- The permutations realized by ties out of one actual test form a
    subgroup, since transitive moves preserve each tying permutation. -/
def tieGroup {act : G → I ≃ I} (hm : Moves R act) (x : I) : Subgroup Perm where
  carrier := {p | ∃ y, Tie R x y p}
  one_mem' := ⟨x,tie_refl x⟩
  mul_mem' := by
    rintro p q ⟨z,hz⟩ ⟨y,hy⟩
    obtain ⟨g,hg⟩ := hm.transitive x y
    have h' := tie_move hm g hz
    rw [hg] at h'
    exact ⟨act g z,tie_trans hy h'⟩
  inv_mem' := by
    rintro p ⟨y,hy⟩
    obtain ⟨g,hg⟩ := hm.transitive y x
    have h' := tie_move hm g (tie_symm hy)
    rw [hg] at h'
    exact ⟨act g x,h'⟩

theorem group_same {act : G → I ≃ I} (hm : Moves R act) (x y : I) :
    tieGroup hm x = tieGroup hm y := by
  apply le_antisymm
  · rintro p ⟨z,hz⟩
    obtain ⟨g,hg⟩ := hm.transitive x y
    have h' := tie_move hm g hz
    rw [hg] at h'
    exact ⟨act g z,h'⟩
  · rintro p ⟨z,hz⟩
    obtain ⟨g,hg⟩ := hm.transitive y x
    have h' := tie_move hm g hz
    rw [hg] at h'
    exact ⟨act g z,h'⟩

abbrev TiedAt (R : Set (I → Letter)) (x : I) := {y : I // (tieSetoid R).r x y}

def identityOnTied (R : Set (I → Letter)) (x : I) : Setoid (TiedAt R x) :=
  Setoid.ker (fun y (r : Row R) => r.val y.val)

def permutationAt {act : G → I ≃ I} (hm : Moves R act) (x : I) (y : TiedAt R x) : tieGroup hm x :=
  ⟨Classical.choose y.property,⟨y.val,Classical.choose_spec y.property⟩⟩

theorem permutationAt_reads {act : G → I ≃ I} (hm : Moves R act) (x : I) (y : TiedAt R x) :
    Tie R x y.val (permutationAt hm x y).val := Classical.choose_spec y.property

theorem permutationAt_eq_iff (h : Flexible R) {act : G → I ≃ I} (hm : Moves R act)
    (x : I) (y z : TiedAt R x) :
    permutationAt hm x y = permutationAt hm x z ↔ (identityOnTied R x).r y z := by
  change _ ↔ (fun r : Row R => r.val y.val) = (fun r : Row R => r.val z.val)
  constructor
  · intro he
    funext r
    exact (permutationAt_reads hm x y r).trans ((congrArg (fun p : tieGroup hm x => p.val (r.val x)) he).trans
      (permutationAt_reads hm x z r).symm)
  · intro he
    apply Subtype.ext
    apply tie_unique h (permutationAt_reads hm x y)
    intro r
    exact (congrFun he r).trans (permutationAt_reads hm x z r)

/-- The index of the identity refinement in an actual tie class is
    precisely the order of its tying permutation subgroup. -/
def quotientEquiv (h : Flexible R) {act : G → I ≃ I} (hm : Moves R act) (x : I) :
    Quotient (identityOnTied R x) ≃ tieGroup hm x := by
  let f : Quotient (identityOnTied R x) → tieGroup hm x :=
    Quotient.lift (permutationAt hm x) (fun y z he => (permutationAt_eq_iff h hm x y z).mpr he)
  have inj : Function.Injective f := by
    intro a b he
    induction a using Quotient.inductionOn with
    | _ y =>
      induction b using Quotient.inductionOn with
      | _ z => exact Quotient.sound ((permutationAt_eq_iff h hm x y z).mp he)
  have surj : Function.Surjective f := by
    intro p
    obtain ⟨y,hy⟩ := p.property
    let z : TiedAt R x := ⟨y,⟨p.val,hy⟩⟩
    refine ⟨Quotient.mk _ z,Subtype.ext ?_⟩
    exact tie_unique h (permutationAt_reads hm x z) hy
  exact Equiv.ofBijective f ⟨inj,surj⟩

 theorem quotient_card (h : Flexible R) {act : G → I ≃ I} (hm : Moves R act) (x : I) :
    Nat.card (Quotient (identityOnTied R x)) = Nat.card (tieGroup hm x) :=
  Nat.card_congr (quotientEquiv h hm x)

theorem fin3_cases : ∀ c : Letter, c = 0 ∨ c = 1 ∨ c = 2 := by decide

theorem involution_fixed (p : Perm) (hp : p * p = 1) : ∃ c : Letter, p c = c := by
  have hi (c : Letter) : p (p c) = c := congrArg (fun q : Perm => q c) hp
  rcases fin3_cases (p 0) with h0 | h1 | h2
  · exact ⟨0,h0⟩
  · have h10 : p 1 = 0 := by simpa only [h1] using hi 0
    refine ⟨2,?_⟩
    rcases fin3_cases (p 2) with e | e | e
    · have h := p.injective (e.trans h10.symm); exact False.elim ((by decide : (2 : Letter) ≠ 1) h)
    · have h := p.injective (e.trans h1.symm); exact False.elim ((by decide : (2 : Letter) ≠ 0) h)
    · exact e
  · have h20 : p 2 = 0 := by simpa only [h2] using hi 0
    refine ⟨1,?_⟩
    rcases fin3_cases (p 1) with e | e | e
    · have h := p.injective (e.trans h20.symm); exact False.elim ((by decide : (1 : Letter) ≠ 2) h)
    · exact e
    · have h := p.injective (e.trans h2.symm); exact False.elim ((by decide : (1 : Letter) ≠ 0) h)

theorem pow2_small (H : Subgroup Perm) (n : Nat) (hc : Nat.card H = 2 ^ n) : Nat.card H ≤ 2 := by
  have hd := H.card_subgroup_dvd_card
  have h6 : Nat.card Perm = 6 := by rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]; decide
  rw [h6,hc] at hd
  have hn : n < 2 := by
    by_contra hn
    have hn' : 2 ≤ n := Nat.le_of_not_gt hn
    have h4 : 4 ∣ 2 ^ n := Nat.pow_dvd_pow 2 hn'
    exact (by decide : ¬ (4 : Nat) ∣ 6) (dvd_trans h4 hd)
  rw [hc]
  have he : n = 0 ∨ n = 1 := by omega
  rcases he with rfl | rfl <;> decide

/-- Every subgroup of the symmetric group on three letters whose order
    is a power of two has a common fixed letter. -/
theorem subgroup_fixed (H : Subgroup Perm) (n : Nat) (hc : Nat.card H = 2 ^ n) :
    ∃ c : Letter, ∀ p : H, p.val c = c := by
  classical
  have small := pow2_small H n hc
  by_cases hn : ∀ p : H, p = 1
  · exact ⟨0,fun p => by rw [hn p]; rfl⟩
  push Not at hn
  obtain ⟨p,hp⟩ := hn
  have cases' (q : H) : q = 1 ∨ q = p := by
    by_contra hq
    push Not at hq
    let f : Fin 3 → H := fun i => if i = 0 then 1 else if i = 1 then p else q
    have inj : Function.Injective f := by
      intro i j he
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [f,hp,hp.symm,hq.1,hq.1.symm,hq.2,hq.2.symm] at he ⊢
    have hb := Nat.card_le_card_of_injective f inj
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hb
    omega
  have hpp : p * p = 1 := by
    rcases cases' (p*p) with h | h
    · exact h
    · exact False.elim (hp (mul_left_cancel (h.trans (mul_one p).symm)))
  have hpp' : p.val * p.val = 1 := congrArg Subtype.val hpp
  obtain ⟨c,hc'⟩ := involution_fixed p.val hpp'
  refine ⟨c,fun q => ?_⟩
  rcases cases' q with rfl | rfl
  · rfl
  · exact hc'

theorem constant_feasible (h : Flexible R) {act : G → I ≃ I} (hm : Moves R act) (x : I)
    (n : Nat) (hindex : Nat.card (Quotient (identityOnTied R x)) = 2 ^ n) :
    ∃ c : Letter, ∀ K : Finset I, ∃ r : Row R, ∀ j ∈ K, r.val j = c := by
  classical
  obtain ⟨c,hc⟩ := subgroup_fixed (tieGroup hm x) n ((quotient_card h hm x).symm.trans hindex)
  refine ⟨c,fun K => pairwise_realized h K (fun _ => c) ?_⟩
  intro i _ j _
  by_cases hp : PairFull R i j
  · exact hp c c
  obtain ⟨p,hp'⟩ := binary_bijection h hp
  have hm' : p ∈ tieGroup hm i := ⟨j,hp'⟩
  rw [group_same hm i x] at hm'
  obtain ⟨r,hr⟩ := h.surj i c
  exact ⟨r,hr,(hp' r).trans ((congrArg p hr).trans (hc ⟨p,hm'⟩))⟩

end
end NspFormalization.MinorityTiePermutations
