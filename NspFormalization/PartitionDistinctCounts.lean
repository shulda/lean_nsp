import NspFormalization.PartitionProgress
import NspFormalization.ChildOrder

namespace NspFormalization.ParentSearch

open RowSearch

theorem length_le_of_nodup_subset {B : Type*} [DecidableEq B] (L M : List B)
    (hn : L.Nodup) (hs : L ⊆ M) : L.length ≤ M.length := by
  induction L generalizing M with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hn
    have hm : x ∈ M := hs List.mem_cons_self
    have hdrop := Family.drop_decreases M x hm
    have hh := ih (drop x M) hxs (by
      intro y hy
      exact (mem_drop x y M).mpr ⟨hs (List.mem_cons_of_mem _ hy),fun e => hx (e ▸ hy)⟩)
    simp only [List.length_cons]
    omega

theorem classCount_dedup {B : Type*} [DecidableEq B] (xs : List B) :
    classCount (fun x y => decide (x = y)) xs = xs.dedup.length := by
  induction xs with
  | nil => simp [classCount]
  | cons x xs ih =>
    have h (u : B) : xs.any (fun y => decide (u = y)) = true ↔ u ∈ xs := by
      simp only [List.any_eq_true,decide_eq_true_eq]
      exact ⟨fun ⟨y,hy,he⟩ => he.symm ▸ hy,fun hy => ⟨u,hy,rfl⟩⟩
    by_cases hm : x ∈ xs
    · simp [classCount,(h x).mpr hm,hm,ih]
    · have hh := Bool.eq_false_iff.mpr (mt (h x).mp hm)
      simp [classCount,hh,hm,ih,Nat.add_comm]

end NspFormalization.ParentSearch
