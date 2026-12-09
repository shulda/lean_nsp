import NspFormalization.FiniteRamsey
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

namespace NspFormalization.FiniteProductRamsey

universe u v

abbrev Pair (n : Nat) := {p : Finset (Fin n) // p.card = 2}

/-- Read a two-element subset in increasing order. -/
noncomputable def pairOrder {n : Nat} (p : Pair n) : Fin 2 → Fin n :=
  p.val.orderEmbOfFin p.property

theorem pairOrder_mono {n : Nat} (p : Pair n) : StrictMono (pairOrder p) :=
  (p.val.orderEmbOfFin p.property).strictMono

theorem pairOrder_mem {n : Nat} (p : Pair n) (i : Fin 2) : pairOrder p i ∈ p.val :=
  p.val.orderEmbOfFin_mem p.property i

noncomputable def pairOf {n : Nat} (f : Fin 2 → Fin n) (hf : StrictMono f) : Pair n :=
  ⟨Finset.univ.image f,by rw [Finset.card_image_of_injective _ hf.injective]; simp⟩

theorem pairOrder_pairOf {n : Nat} (f : Fin 2 → Fin n) (hf : StrictMono f) :
    pairOrder (pairOf f hf) = f := by
  symm
  exact Finset.orderEmbOfFin_unique (pairOf f hf).property
    (fun i => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) hf

/-- Choose three positions in each of finitely many factors, simultaneously
    homogeneous for records on a choice of two positions per factor. -/
theorem exists_fin_bound (r : Nat) (C : Type v) [Finite C] [Nonempty C] :
    ∃ n : Fin r → Nat, (∀ i, 3 ≤ n i) ∧
      ∀ χ : ((i : Fin r) → Pair (n i)) → C,
      ∃ U : (i : Fin r) → Finset (Fin (n i)), (∀ i, (U i).card = 3) ∧
        ∃ c : C, ∀ p : (i : Fin r) → Pair (n i),
          (∀ i, (p i).val ⊆ U i) → χ p = c := by
  classical
  induction r with
  | zero =>
    refine ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun χ => ?_⟩
    let p : (i : Fin 0) → Pair (Fin.elim0 i) := fun i => Fin.elim0 i
    refine ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,χ p,fun q _ => ?_⟩
    congr 1
    funext i
    exact Fin.elim0 i
  | succ r ih =>
    obtain ⟨m,hm,htail⟩ := ih
    let T := (i : Fin r) → Pair (m i)
    let : Fintype C := Fintype.ofFinite C
    let (i : Fin r) : Fintype (Pair (m i)) := inferInstance
    let : Fintype T := by dsimp [T]; infer_instance
    let : Finite (T → C) := Finite.of_fintype _
    let : Nonempty (T → C) := ⟨fun _ => Classical.choice inferInstance⟩
    obtain ⟨N,hN⟩ := FiniteRamsey.exists_position_bound (C := T → C) 2 3
    let n : Fin (r + 1) → Nat := Fin.cons (max N 3) m
    refine ⟨n,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact le_max_right _ _
      · exact hm j
    · intro χ
      let χ₀ : Pair (max N 3) → T → C := fun a b => χ (Fin.cons a b)
      obtain ⟨U₀,hU₀,g,hg⟩ := hN (max N 3) (le_max_left _ _) χ₀
      obtain ⟨Us,hUs,c,hc⟩ := htail g
      refine ⟨Fin.cons U₀ Us,?_,c,?_⟩
      · intro i
        refine Fin.cases hU₀ (fun j => hUs j) i
      · intro p hp
        have he : χ₀ (p 0) = g := hg (p 0) (hp 0)
        have ht : g (Fin.tail p) = c := hc (Fin.tail p) (fun i => hp i.succ)
        calc
          χ p = χ₀ (p 0) (Fin.tail p) := by simp [χ₀,Fin.cons_self_tail]
          _ = c := by rw [he,ht]

/-- A fixed finite index type need not be given an enumeration as data. -/
theorem exists_bound (K : Type u) [Finite K] (C : Type v) [Finite C] [Nonempty C] :
    ∃ n : K → Nat, (∀ i, 3 ≤ n i) ∧
      ∀ χ : ((i : K) → Pair (n i)) → C,
      ∃ U : (i : K) → Finset (Fin (n i)), (∀ i, (U i).card = 3) ∧
        ∃ c : C, ∀ p : (i : K) → Pair (n i),
          (∀ i, (p i).val ⊆ U i) → χ p = c := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let e := Fintype.equivFin K
  obtain ⟨m,hm,h⟩ := exists_fin_bound (Fintype.card K) C
  let n (i : K) := m (e i)
  refine ⟨n,fun i => hm (e i),fun χ => ?_⟩
  obtain ⟨U,hU,c,hc⟩ := h (fun p => χ (fun i => p (e i)))
  refine ⟨fun i => U (e i),fun i => hU (e i),c,fun p hp => ?_⟩
  let eqv := Equiv.piCongrLeft (fun j => Pair (m j)) e
  let q := eqv p
  have he : (fun i => q (e i)) = p := eqv.symm_apply_apply p
  have hq (j : Fin (Fintype.card K)) : (q j).val ⊆ U j := by
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [congrFun he i]
    exact hp i
  simpa only [he] using hc q hq

/-- Two (possibly equal) positions in a homogeneous triple fit in a
    two-element subset of that triple. -/
theorem pair_cover {n : Nat} {U : Finset (Fin n)} (hU : U.card = 3)
    {x y : Fin n} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ p : Pair n, p.val ⊆ U ∧ x ∈ p.val ∧ y ∈ p.val := by
  classical
  by_cases h : x = y
  · subst y
    have hp : 0 < (U.erase x).card := by rw [Finset.card_erase_of_mem hx,hU]; decide
    obtain ⟨y,hy⟩ := Finset.card_pos.mp hp
    obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
    exact ⟨⟨{x,y},Finset.card_eq_two.mpr ⟨x,y,hne.symm,rfl⟩⟩,
      by exact Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩,by simp,by simp⟩
  · exact ⟨⟨{x,y},Finset.card_eq_two.mpr ⟨x,y,h,rfl⟩⟩,
      by exact Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩,by simp,by simp⟩

end NspFormalization.FiniteProductRamsey
