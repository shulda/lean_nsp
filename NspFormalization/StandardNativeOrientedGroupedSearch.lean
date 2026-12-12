import NspFormalization.StandardNativeOrientedSearchRecursion
import NspFormalization.StandardGroupedSearch
import NspFormalization.StandardNativeDisplayUniformOrientation

namespace NspFormalization.StandardNativeOrientedGroupedSearch

open BinaryExtraction Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge SafeBandProjectedAge AgeExtensionSchedule
open HierarchicalIndexTable (RawCopyOp CopyLaws)
open StandardHierarchyPrefix (Level Before prepend coversOfEquiv mask)
open StandardProtectedLevelMotion (config)
open StandardProtectedOracle (extendHard HardOK)
open StandardWindowAudit (ProtectedRel)
open StandardSearchRecursion (RankConfig RootMask flat)
open StandardRowQueries (Packet)
open StandardNativeDisplayUniformOrientation (sortDirection)
open StandardNativeOrientedSearchTime (OrientedRank)
open StandardNativeOrientedSearchRecursion (RankGeometryOn RankGeometriesOn DisplayGeometry)
open StandardGroupedSearch (processed prefix_succ processed_append processed_injective processed_image)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

private theorem protected_append (done : List (RankConfig.{v,v} A)) (r : RankConfig.{v,v} A) :
    ProtectedRel (done ++ [r]) = extendHard r (ProtectedRel done) := by
  funext rel
  apply propext
  constructor
  · rintro ⟨q,hq,b,s,t,he⟩
    rcases List.mem_append.mp hq with h | h
    · exact Or.inl ⟨q,h,b,s,t,he⟩
    · exact Or.inr ⟨b,s,t,List.mem_singleton.mp h ▸ he⟩
  · rintro (⟨q,h,b,s,t,he⟩ | ⟨b,s,t,he⟩)
    · exact ⟨q,List.mem_append.mpr (Or.inl h),b,s,t,he⟩
    · exact ⟨r,List.mem_append.mpr (Or.inr (by simp)),b,s,t,he⟩

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]

noncomputable def rank (p : Level (A := A)) : OrientedRank.{v,v} A := ⟨config H p,sortDirection H p⟩

/-- The hierarchy uses the native parent layout and its chosen uniform directions
    at each scheduled level. -/
def Step (L : List (Level (A := A))) : Prop :=
  ∀ (done todo : List (Level (A := A))) (p : Level (A := A)), L = done ++ p :: todo →
    RankGeometryOn (ProtectedRel (done.map (config H))) (rank H p) done.length
      (mask H (processed L done.length)) (mask H (prepend p (processed L done.length)))

private theorem geometries_aux (L : List (Level (A := A))) (h : Step H L)
    (done todo : List (Level (A := A))) (he : L = done ++ todo) :
    RankGeometriesOn (fun n => mask H (processed L n))
      (ProtectedRel (done.map (config H))) done.length (todo.map (rank H)) := by
  induction todo generalizing done with
  | nil => trivial
  | cons p todo ih =>
    change RankGeometryOn _ _ _ _ _ ∧ RankGeometriesOn _ _ _ _
    constructor
    · dsimp only
      have hp : L[done.length]?.getD none = p := by simp [he]
      rw [prefix_succ,hp]
      exact h done todo p he
    · have ht := ih (done ++ [p]) (by simpa [List.append_assoc] using he)
      simpa [List.map_append,protected_append,rank] using ht

theorem geometries (L : List (Level (A := A))) (h : Step H L) :
    RankGeometriesOn (fun n => mask H (processed L n)) (fun _ => False) 0 (L.map (rank H)) := by
  have hnone : ProtectedRel ([] : List (RankConfig.{v,v} A)) = fun _ => False := by
    funext c
    simp [ProtectedRel]
  simpa only [List.map_nil,List.length_nil,hnone] using geometries_aux H L h [] L rfl

/-- The base and separation semantics of each literal display packet at its actual rank. -/
def DisplayStep (L : List (Level (A := A))) : Prop :=
  ∀ (done todo : List (Level (A := A))) (p : Level (A := A)), L = done ++ p :: todo →
    ∀ I : Packet A, HardOK (ProtectedRel (done.map (config H))) I →
      StandardIndexEncoding.valid (done.length + 1) (flat I) = true →
    let r := config H p
    let M := mask H (processed L done.length)
    let Mnext := mask H (prepend p (processed L done.length))
    DisplayGeometry (sortDirection H p) done.length M Mnext
        (StandardDisplayPacket.base r.scope r.component I) (StandardParentQueries.relaxed r.scope I) ∧
      ∀ q ∈ StandardParentPartitionState.pairs r.scope I,
        DisplayGeometry (sortDirection H p) done.length M Mnext
          (StandardDisplayPacket.separation r.scope r.component I q.1 q.2)
          (StandardParentQueries.separated r.scope I q.1 q.2)

variable [∀ s, Nonempty (X s)]

theorem native_mem_P (hp : Nonempty (Sigma X)) (L : List (Level (A := A))) (hstep : Step H L)
    (hleaf : StandardIndexedCertificate.problem (mask H (processed L L.length)) ∈
      P (StandardIndexEncoding.encInput A)) :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) := by
  have hroot : RootMask (mask H (processed L 0)) :=
    fun s t rel x y => (StandardHierarchyPrefix.empty_mask H (processed L 0) s t rel _).mpr ⟨x,y,rfl⟩
  apply StandardNativeOrientedSearchRecursion.native_mem_P_on _ hp (L.map (rank H)) hroot
    (geometries H L hstep)
  rw [List.length_map]
  exact hleaf

section Native

open HierarchicalRankCoverage

variable (ha : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (hn : ∀ F : S → Type v, TriangleNormal A F)
variable (hh : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

local notation "Hactual" => allHierarchy ha hn hh

local instance actualRootFinite : Finite (Hactual).RootType := all_root_finite ha hn hh
local instance actualProperFinite (k : ActualCutForest.CutIndex.Kind A) :
    Finite ((Hactual).ProperType k) := all_proper_finite ha hn hh k
local instance actualRankFinite : Finite (Hactual).Rank := all_rank_finite ha hn hh

/-- The existing least-partition argument applies to the actual oriented schedule. -/
theorem step_of_display (L : List (Level (A := A)))
    (ho : L.Pairwise Before) (hall : ∀ q, q ∈ L) (hd : DisplayStep Hactual L) : Step Hactual L := by
  intro done todo p he
  constructor
  · intro I hv h
    have hdn : done.Nodup := (List.nodup_append.mp
      (he ▸ StandardHierarchyPrefix.schedule_nodup L ho)).1
    have hinj : Function.Injective (processed L done.length) := by
      rw [he,processed_append]
      exact processed_injective done hdn
    have hprefix (q : Level (A := A)) : StandardPrefixCopyScheme.keep (processed L done.length) q ↔ q ∈ done := by
      rw [he,processed_append]
      exact processed_image done q
    exact StandardParentLeast.scheduled_packet_least ha hn hh _ p done todo
      hinj (he ▸ ho) (fun q => he ▸ hall q) hprefix I hv h
  · intro I hI hv
    exact (hd done todo p he I hI hv).1
  · intro I hI hv
    exact (hd done todo p he I hI hv).2

/-- The oriented schedule consumes exactly the existing finite copied-age leaf result. -/
theorem actual_mem_P (hp : Nonempty (Sigma X)) (L : List (Level (A := A)))
    (ho : L.Pairwise Before) (hall : ∀ q, q ∈ L) (hdisplay : DisplayStep Hactual L)
    (hfinite : FineWNUCertificate.FiniteWNUTractability)
    (available : StandardGroupedSearch.CopiesAvailable ha hn hh) :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) := by
  apply native_mem_P Hactual hp L (step_of_display ha hn hh L ho hall hdisplay)
  let he := Equiv.ofBijective (processed L L.length)
    ⟨processed_injective L (StandardHierarchyPrefix.schedule_nodup L ho),fun l => (processed_image L l).mpr (hall l)⟩
  let _ := Fintype.ofFinite (Hactual).Rank
  exact StandardHierarchyPrefix.grouped_hierarchy_leaf_mem_P Hactual (processed L L.length)
    (Fintype.equivFin (Hactual).Rank).symm (coversOfEquiv Hactual he) hfinite available

end Native

end NspFormalization.StandardNativeOrientedGroupedSearch
