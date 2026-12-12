import NspFormalization.StandardCopiedLeafInterface
import NspFormalization.StandardProtectedLevelMotion
import NspFormalization.StandardProtectedOracle
import NspFormalization.StandardParentLeast

namespace NspFormalization.StandardGroupedSearch

open BinaryExtraction Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge SafeBandProjectedAge AgeExtensionSchedule
open HierarchicalIndexTable (RawCopyOp CopyLaws)
open StandardHierarchyPrefix (Level Before prepend coversOfEquiv)
open StandardProtectedLevelMotion (config)
open StandardProtectedOracle (RankGeometryOn RankGeometriesOn extendHard)
open StandardWindowAudit (ProtectedRel)
open StandardSearchRecursion (RankConfig RootMask DisplayGeometry flat)
open StandardProtectedOracle (DecidesOn HardOK)
open StandardRowQueries (Packet)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- At depth `n` the solver has prepended the first `n` levels, so they
    appear in reverse chronological order in its index annotations. -/
def processed (L : List (Level (A := A))) (n : Nat) (i : Fin n) : Level (A := A) :=
  L[n - 1 - i.val]?.getD none

theorem prefix_succ (L : List (Level (A := A))) (n : Nat) :
    processed L (n+1) = prepend (L[n]?.getD none) (processed L n) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [processed, prepend]
  · have he : n + 1 - 1 - (j.succ : Fin (n+1)).val = n - 1 - j.val := by
      simp only [Fin.val_succ]
      omega
    change L[n + 1 - 1 - j.succ.val]?.getD none = L[n - 1 - j.val]?.getD none
    rw [he]

private theorem processed_lt (L : List (Level (A := A))) (i : Fin L.length) :
    L.length - 1 - i.val < L.length := by
  have := i.isLt
  omega

private theorem processed_get (L : List (Level (A := A))) (i : Fin L.length) :
    processed L L.length i = L[L.length - 1 - i.val]'(processed_lt L i) := by
  simp [processed, List.getElem?_eq_getElem (processed_lt L i)]

theorem processed_append (done todo : List (Level (A := A))) :
    processed (done ++ todo) done.length = processed done done.length := by
  funext i
  simp [processed, List.getElem?_append_left (processed_lt done i)]

theorem processed_injective (L : List (Level (A := A))) (hn : L.Nodup) :
    Function.Injective (processed L L.length) := by
  intro i j h
  rw [processed_get, processed_get] at h
  have he := (List.Nodup.getElem_inj_iff hn).mp h
  have := i.isLt
  have := j.isLt
  exact Fin.ext (by omega)

theorem processed_image (L : List (Level (A := A))) (l : Level (A := A)) :
    (∃ i : Fin L.length, processed L L.length i = l) ↔ l ∈ L := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [processed_get]
    exact List.getElem_mem (processed_lt L i)
  · intro hl
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
    let j : Fin L.length := ⟨L.length - 1 - i, by omega⟩
    refine ⟨j, ?_⟩
    rw [processed_get]
    have he : L.length - 1 - j.val = i := by
      dsimp [j]
      omega
    congr

theorem prefix_mem (done todo : List (Level (A := A))) (i : Fin done.length) :
    processed (done ++ todo) done.length i ∈ done := by
  rw [processed_append]
  exact (processed_image done _).mp ⟨i,rfl⟩

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
private theorem protected_append (done : List (RankConfig.{v,v} A)) (r : RankConfig.{v,v} A) :
    ProtectedRel (done ++ [r]) = extendHard r (ProtectedRel done) := by
  funext rel
  apply propext
  constructor
  · rintro ⟨q,hq,b,s,t,he⟩
    rcases List.mem_append.mp hq with h | h
    · exact Or.inl ⟨q,h,b,s,t,he⟩
    · have hqr := List.mem_singleton.mp h
      exact Or.inr ⟨b,s,t,hqr ▸ he⟩
  · rintro (⟨q,h,b,s,t,he⟩ | ⟨b,s,t,he⟩)
    · exact ⟨q,List.mem_append.mpr (Or.inl h),b,s,t,he⟩
    · exact ⟨r,List.mem_append.mpr (Or.inr (by simp)),b,s,t,he⟩

/-- The correctness contract for a rank step on a fixed schedule. -/
def ScheduledStep (L : List (Level (A := A)))
    (step : Level (A := A) → Nat → (Packet A → Bool) → Packet A → Bool) : Prop :=
  ∀ (done todo : List (Level (A := A))) (p : Level (A := A)), L = done ++ p :: todo →
    ∀ next : Packet A → Bool,
      DecidesOn (extendHard (config H p) (ProtectedRel (done.map (config H))))
        (StandardHierarchyPrefix.mask H (prepend p (processed L done.length))) next →
      DecidesOn (ProtectedRel (done.map (config H))) (StandardHierarchyPrefix.mask H (processed L done.length))
        (step p done.length next)

/-- Apply a rank step at each level, passing the rest of the schedule as
    the next-level decision procedure. -/
def solveLevels (step : Level (A := A) → Nat → (Packet A → Bool) → Packet A → Bool)
    (leaf : Packet A → Bool) : Nat → List (Level (A := A)) → Packet A → Bool
  | _, [] => leaf
  | n, p :: rest => step p n (solveLevels step leaf (n+1) rest)

private theorem solveSuffix_correct
    (L : List (Level (A := A)))
    (step : Level (A := A) → Nat → (Packet A → Bool) → Packet A → Bool)
    (hstep : ScheduledStep H L step)
    (leaf : Packet A → Bool)
    (hl : StandardSearchRecursion.Decides (StandardHierarchyPrefix.mask H (processed L L.length)) leaf)
    (done todo : List (Level (A := A))) (hL : L = done ++ todo) :
    DecidesOn (ProtectedRel (done.map (config H))) (StandardHierarchyPrefix.mask H (processed L done.length))
      (solveLevels step leaf done.length todo) := by
  induction todo generalizing done with
  | nil =>
    intro I _
    simp only [List.append_nil] at hL
    subst L
    exact hl I
  | cons p todo ih =>
    have hp' : L[done.length]?.getD none = p := by simp [hL]
    have hn := ih (done ++ [p]) (by simpa [List.append_assoc] using hL)
    have hlen : (done ++ [p]).length = done.length + 1 := by simp
    rw [hlen, prefix_succ, hp'] at hn
    have hnext : DecidesOn (extendHard (config H p) (ProtectedRel (done.map (config H))))
        (StandardHierarchyPrefix.mask H (prepend p (processed L done.length)))
        (solveLevels step leaf (done.length + 1) todo) := by
      simpa only [List.map_append, List.map_singleton, protected_append] using hn
    exact hstep done todo p hL _ hnext

variable [∀ s, Nonempty (X s)] in
/-- An exact leaf and correct scheduled rank steps decide the original
    network problem, including the native input validation convention. -/
theorem solveLevels_correct
    (L : List (Level (A := A)))
    (step : Level (A := A) → Nat → (Packet A → Bool) → Packet A → Bool)
    (hstep : ScheduledStep H L step)
    (leaf : Packet A → Bool)
    (hl : StandardSearchRecursion.Decides (StandardHierarchyPrefix.mask H (processed L L.length)) leaf)
    (F : StandardCertificateTime.Input A) :
    solveLevels step leaf 0 L (StandardSearchRecursion.inputPacket
      (StandardSearchRecursion.rootInput F)) = true ↔ F ∈ StandardNetwork.problem A := by
  have h : DecidesOn (ProtectedRel ([] : List (RankConfig.{v,v} A)))
      (StandardHierarchyPrefix.mask H (processed L 0)) (solveLevels step leaf 0 L) := by
    have he := solveSuffix_correct H L step hstep leaf hl [] L rfl
    rw [List.length_nil] at he
    exact he
  have hr : StandardSearchRecursion.RootMask (StandardHierarchyPrefix.mask H (processed L 0)) :=
    fun s t rel x y => (StandardHierarchyPrefix.empty_mask H (processed L 0) s t rel _).mpr ⟨x,y,rfl⟩
  have hc : HardOK (ProtectedRel ([] : List (StandardSearchRecursion.RankConfig.{v,v} A)))
      (StandardSearchRecursion.inputPacket (StandardSearchRecursion.rootInput F)) := by
    simp [HardOK, StandardSearchRecursion.inputPacket]
  refine (h _ hc).trans ?_
  simpa only [flat, StandardSearchRecursion.inputPacket, List.append_nil] using
    StandardSearchRecursion.rootInput_correct (StandardHierarchyPrefix.mask H (processed L 0)) hr F

/-- Only the parent levels already traversed contribute any protected
    relations. The next mask adds one parent level. -/
def Step (L : List (Level (A := A))) : Prop :=
  ∀ (done todo : List (Level (A := A))) (p : Level (A := A)), L = done ++ p :: todo →
    RankGeometryOn (ProtectedRel (done.map (config H))) (config H p) done.length
      (StandardHierarchyPrefix.mask H (processed L done.length))
      (StandardHierarchyPrefix.mask H (prepend p (processed L done.length)))

private theorem geometries_aux (L : List (Level (A := A))) (h : Step H L)
    (done todo : List (Level (A := A))) (he : L = done ++ todo) :
    RankGeometriesOn (fun n => StandardHierarchyPrefix.mask H (processed L n))
      (ProtectedRel (done.map (config H))) done.length (todo.map (config H)) := by
  induction todo generalizing done with
  | nil => trivial
  | cons p todo ih =>
    change RankGeometryOn _ _ _ _ _ ∧ RankGeometriesOn _ _ _ _
    constructor
    · dsimp only
      have hp : L[done.length]?.getD none = p := by
        simp [he]
      rw [prefix_succ, hp]
      exact h done todo p he
    · have ht := ih (done ++ [p]) (by simpa [List.append_assoc] using he)
      simpa [List.map_append, protected_append] using ht

theorem geometries (L : List (Level (A := A))) (h : Step H L) :
    RankGeometriesOn (fun n => StandardHierarchyPrefix.mask H (processed L n))
      (fun _ => False) 0 (L.map (config H)) := by
  have hnone : ProtectedRel ([] : List (RankConfig.{v,v} A)) = fun _ => False := by
    funext c
    simp [ProtectedRel]
  simpa only [List.map_nil, List.length_nil, hnone] using geometries_aux H L h [] L rfl

section Leaf

variable [∀ s, Nonempty (X s)] [Finite H.Rank]

/-- On the actual grouped schedule, the finite copied-age algorithm solves
    the leaf. The protected search then solves the original network problem. -/
theorem native_mem_P (hp : Nonempty (Sigma X)) (L : List (Level (A := A)))
    (hs : ∀ l, l ∈ L) (hn : L.Nodup) (hstep : Step H L)
    (hfinite : FineWNUCertificate.FiniteWNUTractability)
    (available : ∀ n : H.Rank → Nat, (∀ k, 3 ≤ n k) →
      ∃ N : Model.{0,v,0} (copyLanguage (nativeScheme H n) A),
        ExactAge H (nativeScheme H n) N ∧
          ∃ f : RawCopyOp (A := A) H (nativeScheme H n), CopyLaws H N f) :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) := by
  let e := Equiv.ofBijective (processed L L.length)
    ⟨processed_injective L hn, fun l => (processed_image L l).mpr (hs l)⟩
  have hroot : RootMask (StandardHierarchyPrefix.mask H (processed L 0)) :=
    fun s t p x y => (StandardHierarchyPrefix.empty_mask H (processed L 0) s t p _).mpr ⟨x,y,rfl⟩
  apply StandardProtectedOracle.native_mem_P_on _ hp (L.map (config H)) hroot
    (geometries H L hstep)
  rw [List.length_map]
  let _ := Fintype.ofFinite H.Rank
  exact StandardHierarchyPrefix.grouped_hierarchy_leaf_mem_P H (processed L L.length)
    (Fintype.equivFin H.Rank).symm (coversOfEquiv H e) hfinite available

end Leaf

/-- The outstanding part of a scheduled rank step is correctness of
    the two native display calls on the protected domain. The least
    partition follows separately from the actual ancestor-first schedule. -/
def DisplayStep (L : List (Level (A := A))) : Prop :=
  ∀ (done todo : List (Level (A := A))) (p : Level (A := A)), L = done ++ p :: todo →
    ∀ I : Packet A, HardOK (ProtectedRel (done.map (config H))) I →
      StandardIndexEncoding.valid (done.length + 1) (flat I) = true →
    let r := config H p
    let M := StandardHierarchyPrefix.mask H (processed L done.length)
    let Mnext := StandardHierarchyPrefix.mask H (prepend p (processed L done.length))
    DisplayGeometry done.length M Mnext (StandardDisplayPacket.base r.scope r.component I)
        (StandardParentQueries.relaxed r.scope I) ∧
      ∀ q ∈ StandardParentPartitionState.pairs r.scope I,
        DisplayGeometry done.length M Mnext (StandardDisplayPacket.separation r.scope r.component I q.1 q.2)
          (StandardParentQueries.separated r.scope I q.1 q.2)

section Native

open HierarchicalRankCoverage

variable (ha : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable [∀ s, Nonempty (X s)]

local notation "Hactual" => allHierarchy ha hn hh

local instance actualRootFinite : Finite (Hactual).RootType := all_root_finite ha hn hh
local instance actualProperFinite (k : ActualCutForest.CutIndex.Kind A) :
    Finite ((Hactual).ProperType k) := all_proper_finite ha hn hh k
local instance actualRankFinite : Finite (Hactual).Rank := all_rank_finite ha hn hh

/-- On the complete ancestor-first schedule the least-partition obligation
    already follows from the actual hierarchy. -/
theorem step_of_display (L : List (Level (A := A)))
    (ho : L.Pairwise Before) (hall : ∀ q, q ∈ L) (hd : DisplayStep Hactual L) :
    Step Hactual L := by
  intro done todo p he
  constructor
  · intro I hv h
    have hdn : done.Nodup := (List.nodup_append.mp
      (he ▸ StandardHierarchyPrefix.schedule_nodup L ho)).1
    have hinj : Function.Injective (processed L done.length) := by
      rw [he, processed_append]
      exact processed_injective done hdn
    have hprefix (q : Level (A := A)) :
        StandardPrefixCopyScheme.keep (processed L done.length) q ↔ q ∈ done := by
      rw [he, processed_append]
      exact processed_image done q
    exact StandardParentLeast.scheduled_packet_least ha hn hh _ p done todo
      hinj (he ▸ ho) (fun q => he ▸ hall q) hprefix I hv h
  · intro I hI hv
    exact (hd done todo p he I hI hv).1
  · intro I hI hv
    exact (hd done todo p he I hI hv).2

/-- The search needs the display correctness contracts on one complete
    ancestor-first schedule. -/
def DisplaySchedule : Prop :=
  ∃ L : List (Level (A := A)), L.Pairwise Before ∧ (∀ q, q ∈ L) ∧ DisplayStep Hactual L

/-- The nonzero hierarchy needs the display correctness contracts and a
    finite copied-age operation. Neither is used in the zero-rank branch. -/
def GeometricAssumptions : Prop :=
  Nonempty (Hactual).Rank → DisplaySchedule ha hn hh ∧ CopiesAvailable ha hn hh

/-- The two remaining geometric inputs give a polynomial algorithm on the
    original palette, using a complete schedule with one slot per parent. -/
theorem actual_mem_P (hp : Nonempty (Sigma X))
    (L : List (Level (A := A))) (ho : L.Pairwise Before) (hall : ∀ q, q ∈ L)
    (hdisplay : DisplayStep Hactual L)
    (hfinite : FineWNUCertificate.FiniteWNUTractability)
    (available : CopiesAvailable ha hn hh) :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) := by
  exact native_mem_P Hactual hp L hall (StandardHierarchyPrefix.schedule_nodup L ho)
    (step_of_display ha hn hh L ho hall hdisplay)
    hfinite available

end Native

end NspFormalization.StandardGroupedSearch
