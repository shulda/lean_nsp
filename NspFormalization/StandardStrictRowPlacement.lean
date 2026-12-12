import NspFormalization.StandardStrictRows
import NspFormalization.StrictAssembly
import Mathlib.Data.List.Dedup

namespace NspFormalization.RowSearch.Assembly

universe d b w

variable {D : Type d} {B : Type b} {W : Type w} (A : Assembly D B W)
variable [DecidableEq D] [DecidableEq B]

/-- A valid order with the untested blocks before the centre, and the
    tested ones after it. All displays retain their original blocks. -/
def strictPlacementOrder (d : D) (x : B) (T : List B) (e : D) : List B :=
  if e = d then
    let others := drop x (A.family d).active.dedup
    (others.filter (fun y => decide (y ∉ T))) ++ x :: (others.filter (fun y => decide (y ∈ T)))
  else (A.family e).active.dedup

theorem strictPlacementOrder_valid {d : D} {x : B} (hx : x ∈ (A.family d).active) (T : List B) :
    A.Valid (A.strictPlacementOrder d x T) := by
  intro e _
  by_cases hed : e = d
  · subst e
    unfold strictPlacementOrder
    rw [ite_eq_left rfl]
    let L := drop x (A.family d).active.dedup
    let P := L.filter (fun y => decide (y ∉ T))
    let Q := L.filter (fun y => decide (y ∈ T))
    have hL : L.Nodup := (List.nodup_dedup _).filter _
    have hp (y : B) : y ∈ P ↔ y ∈ (A.family d).active ∧ y ≠ x ∧ y ∉ T := by
      simp [P,L,mem_drop,and_assoc]
    have hq (y : B) : y ∈ Q ↔ y ∈ (A.family d).active ∧ y ≠ x ∧ y ∈ T := by
      simp [Q,L,mem_drop,and_assoc]
    change (P ++ x::Q).Nodup ∧ ∀ y, y ∈ P ++ x::Q ↔ y ∈ (A.family d).active
    constructor
    · rw [List.nodup_append]
      refine ⟨hL.filter _,List.nodup_cons.mpr ⟨fun h => ((hq x).mp h).2.1 rfl,hL.filter _⟩,?_⟩
      intro y hy z hz hyz
      subst z
      rcases List.mem_cons.mp hz with he | hz
      · exact ((hp y).mp hy).2.1 he
      · exact ((hp y).mp hy).2.2 ((hq y).mp hz).2.2
    · intro y
      simp only [List.mem_append,List.mem_cons,hp,hq]
      by_cases hy : y = x
      · simpa [hy] using hx
      · simp [hy,← and_or_left]
        exact fun _ => (em (y ∈ T)).symm
  · rw [strictPlacementOrder,ite_eq_right hed]
    exact ⟨List.nodup_dedup _, fun _ => List.mem_dedup⟩

theorem strictPlacement_of_rowPlacement (place : A.RowPlacement)
    {d : D} (hd : d ∈ A.displays) :
    (A.family d).StrictPlacement := by
  intro x hx T U hpass hU
  obtain ⟨hLegal,g,hg⟩ := hpass
  let o := A.strictPlacementOrder d x T
  have before_tested (y : B) (hy : y ∈ T) : Before (o d) x y := by
    have h := ((A.family d).targets_iff x hx y).mp (hLegal.2.1 hy)
    unfold o strictPlacementOrder
    rw [ite_eq_left rfl]
    exact Before.append_iff.mpr (Or.inr (Or.inl (.here (by simp [mem_drop,h.1,h.2,hy]))))
  obtain ⟨g',hg',horder,hlists⟩ := place o
    (A.strictPlacementOrder_valid hx T) d hd x hx T before_tested
    ⟨g,by rw [← A.base_eq d hd x hx]; exact hg.1,hg.2.2⟩
  refine ⟨g',⟨by rwa [A.base_eq d hd x hx],by simp,
    fun y hy => ⟨hlists y hy,horder d hd x y (before_tested y hy)⟩⟩,?_⟩
  intro y hy
  obtain ⟨hTar,huntested⟩ := hU y hy
  have h := ((A.family d).targets_iff x hx y).mp hTar
  apply (A.family d).reverse_strict
  apply horder d hd y x
  unfold o strictPlacementOrder
  rw [ite_eq_left rfl]
  exact Before.append_iff.mpr (Or.inr (Or.inr ⟨by simp [mem_drop,h.1,h.2,huntested],List.mem_cons_self⟩))

end NspFormalization.RowSearch.Assembly
