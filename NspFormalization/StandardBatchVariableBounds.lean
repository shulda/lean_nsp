import NspFormalization.PartitionDistinctCounts
import NspFormalization.StandardRowState
import NspFormalization.StandardParentBatch

namespace NspFormalization.StandardBatchVariableBounds

open StandardIndexEncoding
open StandardParentPartitionState (selected initial)
open StandardParentQueries (Packet block)
open StandardRowQueries (occurrences display child)
open ParentSearch (classCount_dedup length_le_of_nodup_subset)

universe v p

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable [DecidableEq S]

/-- Count distinct variables independently of the multiplicity of their
    occurrences in compiled lists. -/
def variableCount (I : Packet A) : Nat := (occurrences I).dedup.length

private theorem length_dedup_le_of_map_subset {B C : Type*} [DecidableEq B] [DecidableEq C]
    (x : List C) (y : List B) (f : B → C) (h : x ⊆ y.map f) :
    x.dedup.length ≤ y.dedup.length := by
  calc
    x.dedup.length ≤ (y.dedup.map f).length := by
      apply length_le_of_nodup_subset _ _ (List.nodup_dedup _)
      intro z hz
      obtain ⟨t,ht,he⟩ := List.mem_map.mp (h (List.mem_dedup.mp hz))
      exact List.mem_map.mpr ⟨t,List.mem_dedup.mpr ht,he⟩
    _ = y.dedup.length := by simp only [List.length_map]

theorem parent_initial_le {Q : Type p} (R : ParentSearch.Scope A Q) (J : Packet A) {n : Nat}
    (hv : valid n (J.1 ++ J.2) = true) :
    StandardParentPartitionState.count R (StandardParentPartitionState.initial J) ≤ variableCount J := by
  change ParentSearch.classCount (fun a b : Tag S => decide (block a.2 = block b.2))
    (selected R (initial J)) ≤ (occurrences J).dedup.length
  rw [← StandardParentPartitionState.classCount_map (fun a : Tag S => block a.2)
    (fun x y : Nat => decide (x = y)), classCount_dedup]
  apply length_dedup_le_of_map_subset _ _ (fun a : Tag S => block (StandardParentPartitionState.initName a.2))
  intro z hz
  obtain ⟨a,ha,ha'⟩ := List.mem_map.mp hz
  have hm := ((StandardParentPartitionState.selected_iff R _ a).mp ha).1
  change a ∈ StandardParentQueries.occurrences
    (StandardParentPartitionState.relabel StandardParentPartitionState.initName J) at hm
  rw [StandardParentPartitionState.occurrences_relabel _ _ ((valid_iff _ _).mp hv).1] at hm
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  exact List.mem_map.mpr ⟨b,hb,ha'⟩

theorem child_initial_le (J : Packet A) {n : Nat} (hv : valid n (J.1 ++ J.2) = true) :
    StandardRowState.count (StandardRowState.initial J) ≤ variableCount J := by
  rw [StandardRowState.count, classCount_dedup]
  change ((StandardParentQueries.occurrences
    (StandardParentPartitionState.relabel StandardRowState.initName J)).map
      (fun a : Tag S => (display a.2, child a.2))).dedup.length ≤ (occurrences J).dedup.length
  rw [StandardParentPartitionState.occurrences_relabel _ _ ((valid_iff _ _).mp hv).1, List.map_map]
  exact length_dedup_le_of_map_subset _ _
    (fun a : Tag S => (display (StandardRowState.initName a.2),child (StandardRowState.initName a.2)))
    (by intro z hz; exact hz)

theorem compiled_le {Q : Type p} (R : ParentSearch.Scope A Q)
    (component : S → Nat) (I : Packet A) (E : StandardParentBatch.Tests S) {n : Nat}
    (hv : valid (n+1) (I.1 ++ I.2) = true) (hE : StandardParentBatch.ValidTests R I E) :
    variableCount (StandardParentBatch.compile R component I E) ≤ (tags (StandardParentQueries.original I)).dedup.length := by
  let f : Tag S → Tag S := fun a => (a.1, StandardDisplayPacket.addHeader (StandardDisplayPacket.table component (occurrences I)) a.2)
  change (occurrences (StandardParentBatch.compile R component I E)).dedup.length ≤ _
  apply length_dedup_le_of_map_subset _ _ f
  intro a ha
  obtain ⟨b,hb,hb'⟩ := (StandardDisplayPacket.occurrences_compile R component n I
    (StandardParentBatch.extra R E) (StandardParentBatch.query_valid R hE hv)
    (StandardParentBatch.tags_extra R hE) a).mp ha
  exact List.mem_map.mpr ⟨StandardParentQueries.stripTag b,
    by rw [StandardParentQueries.tags_original]; exact List.mem_map.mpr ⟨b,hb,rfl⟩,hb'.symm⟩

end NspFormalization.StandardBatchVariableBounds
