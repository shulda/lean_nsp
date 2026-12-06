import NspFormalization.RankMenuReduction

namespace NspFormalization.SafeGadgetLayout
open RankMenuGadget RankMenuReduction
open BooleanCode (NotAllEqual)
universe v

/-- Flip the two adjacent slots of an additional matching occurrence.
    The chosen breaking occurrence is left unchanged. -/
def flipSlot (side : Bool) (k : Fin 3) (b : Fin 3 → Bool) (i : Slot) : Slot :=
  if i.2 ≠ k ∧ b i.2 = side then (!i.1,i.2) else i

theorem flipSlot_involution (side : Bool) (k : Fin 3) (b : Fin 3 → Bool) :
    Function.Involutive (flipSlot side k b) := by
  intro i
  rcases i with ⟨a,i⟩
  by_cases h : i ≠ k ∧ b i = side <;> simp [flipSlot,h]

def pos (k : Fin 3) (b : Fin 3 → Bool) (i : Slot) : Fin 6 :=
  positiveOrder k (flipSlot true k b i)

def neg (k : Fin 3) (b : Fin 3 → Bool) (i : Slot) : Fin 6 :=
  negativeOrder k (flipSlot false k b i)

theorem pos_injective (k : Fin 3) (b : Fin 3 → Bool) : Function.Injective (pos k b) :=
  (positive_injective k).comp (flipSlot_involution true k b).injective

theorem neg_injective (k : Fin 3) (b : Fin 3 → Bool) : Function.Injective (neg k b) :=
  (negative_injective k).comp (flipSlot_involution false k b).injective

theorem pos_cross (k : Fin 3) (b : Fin 3 → Bool) (i : Fin 3) :
    pos k b (true,i) < pos k b (false,next i) := by
  have h : ∀ (k : Fin 3) (b : Fin 3 → Bool) (i : Fin 3),
      pos k b (true,i) < pos k b (false,next i) := by decide
  exact h k b i

theorem neg_cross (k : Fin 3) (b : Fin 3 → Bool) (i : Fin 3) :
    neg k b (false,next i) < neg k b (true,i) := by
  have h : ∀ (k : Fin 3) (b : Fin 3 → Bool) (i : Fin 3),
      neg k b (false,next i) < neg k b (true,i) := by decide
  exact h k b i

theorem pos_test (k : Fin 3) (b : Fin 3 → Bool) (hk : b k = true) (i : Fin 3) :
    pos k b (true,i) < pos k b (false,i) ↔ b i = true := by
  have h : ∀ (k : Fin 3) (b : Fin 3 → Bool) (i : Fin 3), b k = true →
      (pos k b (true,i) < pos k b (false,i) ↔ b i = true) := by decide
  exact h k b i hk

theorem neg_test (k : Fin 3) (b : Fin 3 → Bool) (hk : b k = false) (i : Fin 3) :
    neg k b (false,i) < neg k b (true,i) ↔ b i = false := by
  have h : ∀ (k : Fin 3) (b : Fin 3 → Bool) (i : Fin 3), b k = false →
      (neg k b (false,i) < neg k b (true,i) ↔ b i = false) := by decide
  exact h k b i hk

section Rows
variable {V K : Type v} {n m : Nat}
variable (cs : K → Fin 3 → V) (σ : V → Bool)
variable (kp kn : K → Fin 3)

/-- A permutation within each six-slot private gadget; the shared rows
    and guard remain in their original positions. -/
def flipRow : Row V K → Row V K
  | none => none
  | some (.inl x) => rep x
  | some (.inr (side,k,i)) => privateRow side k
      (flipSlot side (if side then kp k else kn k) (fun j => σ (cs k j)) i)

theorem flipRow_involution : Function.Involutive (flipRow cs σ kp kn) := by
  rintro (_|(_|⟨side,k,i⟩))
  · rfl
  · rfl
  · change privateRow side k (flipSlot side (if side then kp k else kn k) (fun j => σ (cs k j))
        (flipSlot side (if side then kp k else kn k) (fun j => σ (cs k j)) i)) = privateRow side k i
    rw [flipSlot_involution]

variable (ev : V ≃ Fin n) (ek : K ≃ Fin m)

/-- Reuse the checked original global row layout after the private
    involutions. -/
@[instance_reducible] noncomputable def order : LinearOrder (Row V K) := by
  let old := RankMenuReduction.rowOrder ev ek kp kn
  exact PrimitiveAcyclicOrder.strictOrder
    (fun x y => @LT.lt _ old.toLT (flipRow cs σ kp kn x) (flipRow cs σ kp kn y))
    ⟨fun x => @lt_irrefl _ old.toPreorder _, fun {x y z} h h' => @lt_trans _ old.toPreorder _ _ _ h h'⟩
    (fun x y => by
      let _ := old
      rcases lt_trichotomy (flipRow cs σ kp kn x) (flipRow cs σ kp kn y) with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl ((flipRow_involution cs σ kp kn).injective h)
      · exact Or.inr (Or.inr h))

theorem order_read (x y : Row V K) :
    @LT.lt _ (order cs σ kp kn ev ek).toLT x y ↔
    key ev ek kp kn (flipRow cs σ kp kn x) < key ev ek kp kn (flipRow cs σ kp kn y) := Iff.rfl

theorem link_lt {x y : Row V K} (h : Link cs x y) :
    @LT.lt _ (order cs σ kp kn ev ek).toLT x y := by
  apply (order_read cs σ kp kn ev ek x y).mpr
  rcases h with ⟨k,i,rfl,rfl⟩|⟨k,i,rfl,rfl⟩
  · change 1 + 6*(ek k).val + (pos (kp k) (fun j => σ (cs k j)) (false,i)).val <
      1 + 6*m + (ev (cs k i)).val
    have hk := (ek k).isLt
    have hi := (pos (kp k) (fun j => σ (cs k j)) (false,i)).isLt
    omega
  · change 1 + 6*m + (ev (cs k i)).val <
      1 + 6*m + n + 6*(ek k).val + (neg (kn k) (fun j => σ (cs k j)) (false,i)).val
    have hx := (ev (cs k i)).isLt
    omega

theorem cross_lt {x y : Row V K} (h : Cross x y) :
    @LT.lt _ (order cs σ kp kn ev ek).toLT x y := by
  apply (order_read cs σ kp kn ev ek x y).mpr
  rcases h with ⟨k,i,rfl,rfl⟩|⟨k,i,rfl,rfl⟩
  · change 1+6*(ek k).val+(pos (kp k) (fun j => σ (cs k j)) (true,i)).val <
      1+6*(ek k).val+(pos (kp k) (fun j => σ (cs k j)) (false,next i)).val
    exact Nat.add_lt_add_left (pos_cross (kp k) (fun j => σ (cs k j)) i) _
  · change 1+6*m+n+6*(ek k).val+(neg (kn k) (fun j => σ (cs k j)) (false,next i)).val <
      1+6*m+n+6*(ek k).val+(neg (kn k) (fun j => σ (cs k j)) (true,i)).val
    exact Nat.add_lt_add_left (neg_cross (kn k) (fun j => σ (cs k j)) i) _

theorem test_iff (hp : ∀ k, σ (cs k (kp k)) = true) (hn : ∀ k, σ (cs k (kn k)) = false)
    {x y : Row V K} (ht : Test x y) :
    @LT.lt _ (order cs σ kp kn ev ek).toLT x y ↔ rowBit cs σ x = rowBit cs σ y := by
  rw [order_read]
  rcases ht with ⟨k,i,rfl,rfl⟩|⟨k,i,rfl,rfl⟩
  · change (1+6*(ek k).val+(pos (kp k) (fun j => σ (cs k j)) (true,i)).val <
      1+6*(ek k).val+(pos (kp k) (fun j => σ (cs k j)) (false,i)).val) ↔ true = σ (cs k i)
    rw [Nat.add_lt_add_iff_left]
    exact (pos_test (kp k) (fun j => σ (cs k j)) (hp k) i).trans eq_comm
  · change (1+6*m+n+6*(ek k).val+(neg (kn k) (fun j => σ (cs k j)) (false,i)).val <
      1+6*m+n+6*(ek k).val+(neg (kn k) (fun j => σ (cs k j)) (true,i)).val) ↔ σ (cs k i) = false
    rw [Nat.add_lt_add_iff_left]
    exact neg_test (kn k) (fun j => σ (cs k j)) (hn k) i

end Rows

/-- All private gadgets and shared representatives admit one actual
    finite order. Test edges go forward exactly on equal-state pairs.
    A reverse test therefore never requires a second repeated colour. -/
theorem exists_layout {V K : Type v} [Finite V] [Finite K]
    (cs : K → Fin 3 → V) (σ : V → Bool) (hs : ∀ k, NotAllEqual (fun i => σ (cs k i))) :
    ∃ O : LinearOrder (Row V K),
      (∀ i j, Link cs i j → @LT.lt _ O.toLT i j) ∧
      (∀ i j, Cross i j → @LT.lt _ O.toLT i j) ∧
      (∀ i j, Test i j → (@LT.lt _ O.toLT i j ↔ rowBit cs σ i = rowBit cs σ j)) := by
  classical
  have both (k : K) : (∃ i, σ (cs k i) = true) ∧ (∃ i, σ (cs k i) = false) := by
    obtain ⟨i,j,hij⟩ := hs k
    cases hi : σ (cs k i) <;> cases hj : σ (cs k j) <;> simp_all
    · exact ⟨⟨j,hj⟩,⟨i,hi⟩⟩
    · exact ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  let kp (k : K) := Classical.choose (both k).1
  let kn (k : K) := Classical.choose (both k).2
  let : Fintype V := Fintype.ofFinite V
  let : Fintype K := Fintype.ofFinite K
  let ev := Fintype.equivFin V
  let ek := Fintype.equivFin K
  exact ⟨order cs σ kp kn ev ek,fun _ _ => link_lt cs σ kp kn ev ek,
    fun _ _ => cross_lt cs σ kp kn ev ek,
    fun _ _ => test_iff cs σ kp kn ev ek (fun k => Classical.choose_spec (both k).1)
      (fun k => Classical.choose_spec (both k).2)⟩

end NspFormalization.SafeGadgetLayout
