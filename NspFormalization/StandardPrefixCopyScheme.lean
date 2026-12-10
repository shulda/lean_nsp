import NspFormalization.StandardHierarchyPrefix
import NspFormalization.PrefixProjectedAge

namespace NspFormalization.StandardPrefixCopyScheme

open ActualCutForest HierarchicalProjectionReadout Cslib.Complexity
open StandardIndexEncoding StandardHierarchyPrefix
open SafeBandProjectedAge (Scheme Copy copyLabels Grouped Lift groupAssign copy_finite)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) {d : Nat} (ls : Fin d → Level (A := A))

/-- The selected components are exactly those with an annotated parent. -/
def keep (p : Level (A := A)) : Prop := ∃ i, ls i = p

abbrev Selected := PrefixProjectedAge.restrict H (keep ls)

@[simp] theorem rankParent_level (k : H.Rank) :
    PrefixProjectedAge.rankParent H k = rankLevel H k := by cases k <;> rfl

noncomputable def slot (k : (Selected H ls).Rank) : Fin d :=
  (PrefixProjectedAge.rankIn_kept H (keep ls) k).choose

theorem slot_correct (k : (Selected H ls).Rank) :
    ls (slot H ls k) = rankLevel H (PrefixProjectedAge.rankIn H (keep ls) k) :=
  (PrefixProjectedAge.rankIn_kept H (keep ls) k).choose_spec.trans (rankParent_level H _)

theorem slot_of (hinj : Function.Injective ls) (k : H.Rank) (i : Fin d)
    (hi : ls i = rankLevel H k) :
    slot H ls (PrefixProjectedAge.rankOut H (keep ls) k ⟨i,hi.trans (rankParent_level H k).symm⟩) = i := by
  apply hinj
  let hk : keep ls (PrefixProjectedAge.rankParent H k) := ⟨i,hi.trans (rankParent_level H k).symm⟩
  calc
    ls (slot H ls (PrefixProjectedAge.rankOut H (keep ls) k hk)) = rankLevel H (PrefixProjectedAge.rankIn H (keep ls) (PrefixProjectedAge.rankOut H (keep ls) k hk)) := slot_correct H ls _
    _ = rankLevel H k := congrArg (rankLevel H) (PrefixProjectedAge.rankIn_out H (keep ls) k hk)
    _ = ls i := hi.symm

/-- One finite copied sort per original sort and occurring annotation vector.
    No copy is indexed by the magnitude of an original variable number. -/
def annotations (F : Input A) : Finset (List Nat) := ((tags F).map (fun a => a.2.2)).toFinset

abbrev Annotation (F : Input A) := {a : List Nat // a ∈ annotations F}

noncomputable def annotationEquiv (F : Input A) : Annotation F ≃ Fin (Fintype.card (Annotation F)) :=
  Fintype.equivFin _

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem annotation_mem (F : Input A) (s : S) (a : Name) (ha : (s,a) ∈ tags F) : a.2 ∈ annotations F := by
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(s,a),ha,rfl⟩)

/-- Each component uses the annotation at its parent slot. The bound is
    only for the finite auxiliary geometry, not an algorithmic loop bound. -/
noncomputable def bands (F : Input A) (k : (Selected H ls).Rank) : Nat :=
  (annotations F).sup (fun a => a.getD (slot H ls k).val 0) + 1

theorem label_lt (F : Input A) (k : (Selected H ls).Rank) (a : Annotation F) :
    a.val.getD (slot H ls k).val 0 < bands H ls F k := by
  exact Nat.lt_succ_of_le (Finset.le_sup (f := fun b : List Nat => b.getD (slot H ls k).val 0) a.property)

noncomputable def scheme (F : Input A) : Scheme S (bands H ls F) where
  count _ := Fintype.card (Annotation F)
  tag k _ i := ⟨((annotationEquiv F).symm i).val.getD (slot H ls k).val 0,
    label_lt H ls F k ((annotationEquiv F).symm i)⟩

noncomputable def copied (F : Input A) (s : S) (a : Name) (ha : (s,a) ∈ tags F) : Copy (scheme H ls F) :=
  ⟨s,annotationEquiv F ⟨a.2,annotation_mem F s a ha⟩⟩

@[simp] theorem copied_sort (F : Input A) (s : S) (a : Name) (ha : (s,a) ∈ tags F) :
    (copied H ls F s a ha).1 = s := rfl

@[simp] theorem copied_label (F : Input A) (s : S) (a : Name) (ha : (s,a) ∈ tags F)
    (k : (Selected H ls).Rank) :
    copyLabels (scheme H ls F) (copied H ls F s a ha) k = a.2.getD (slot H ls k).val 0 := by
  change ((annotationEquiv F).symm (annotationEquiv F ⟨a.2,annotation_mem F s a ha⟩)).val.getD _ _ = _
  rw [Equiv.symm_apply_apply]

theorem copied_eq_iff (F : Input A) (s : S) (a b : Name) (ha : (s,a) ∈ tags F) (hb : (s,b) ∈ tags F) :
    copied H ls F s a ha = copied H ls F s b hb ↔ a.2 = b.2 := by
  constructor
  · intro h
    have he := congrArg (fun c : Copy (scheme H ls F) => c.2.val) h
    exact congrArg Subtype.val ((annotationEquiv F).injective (Fin.ext he))
  · intro h
    exact congrArg (fun p : Annotation F => (⟨s,annotationEquiv F p⟩ : Copy (scheme H ls F))) (Subtype.ext h)

/-- The variable number is kept inside its copy; repeated occurrences of
    the same typed annotated name refer to literally the same variable. -/
abbrev Vars (F : Input A) (c : Copy (scheme H ls F)) : Type v :=
  ULift.{v} {a : Name // (c.1,a) ∈ tags F ∧ a.2 = ((annotationEquiv F).symm c.2).val}

def name {F : Input A} {c : Copy (scheme H ls F)} (x : Vars H ls F c) : Name := x.down.val

theorem name_mem {F : Input A} {c : Copy (scheme H ls F)} (x : Vars H ls F c) :
    (c.1,name H ls x) ∈ tags F := x.down.property.1

noncomputable def occurrence (F : Input A) (s : S) (a : Name) (ha : (s,a) ∈ tags F) :
    Vars H ls F (copied H ls F s a ha) :=
  ⟨⟨a,ha,by change a.2 = ((annotationEquiv F).symm (annotationEquiv F ⟨a.2,annotation_mem F s a ha⟩)).val; rw [Equiv.symm_apply_apply]⟩⟩

@[simp] theorem name_occurrence (F : Input A) (s : S) (a : Name) (ha : (s,a) ∈ tags F) :
    name H ls (occurrence H ls F s a ha) = a := rfl

theorem var_label {F : Input A} (c : Copy (scheme H ls F)) (x : Vars H ls F c)
    (k : (Selected H ls).Rank) :
    copyLabels (scheme H ls F) c k = (name H ls x).2.getD (slot H ls k).val 0 := by
  change ((annotationEquiv F).symm c.2).val.getD _ _ = x.down.val.2.getD _ _
  rw [x.down.property.2]

section PairReadout

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem cmp_lt_iff (a b : Nat) : StandardIndexEncoding.cmp a b = .lt ↔ a < b := by
  unfold StandardIndexEncoding.cmp
  by_cases h : a < b
  · simp [h]
  · by_cases h' : b < a <;> simp [h,h']

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem cmp_gt_iff (a b : Nat) : StandardIndexEncoding.cmp a b = .gt ↔ b < a := by
  unfold StandardIndexEncoding.cmp
  by_cases h : a < b
  · simp [h,not_lt_of_ge h.le]
  · by_cases h' : b < a <;> simp [h,h']

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem cmp_eq_iff (a b : Nat) : StandardIndexEncoding.cmp a b = .eq ↔ a = b := by
  unfold StandardIndexEncoding.cmp
  by_cases h : a < b
  · simp [h,ne_of_lt h]
  · by_cases h' : b < a
    · simp [h,h',ne_of_gt h']
    · have he : a = b := by omega
      simp [he]

variable (hinj : Function.Injective ls)
include hinj

/-- The mask is exactly the two directed eligibility tests and the
    absence of a hidden strict pair, for the selected components only. -/
theorem fits_iff {s t : S} (a b : List Nat) (x : X s) (y : X t) :
    FitsPrefix H ls (compareIndices d a b) x y ↔
      (Selected H ls).EligiblePair (fun k => a.getD (slot H ls k).val 0)
        (fun k => b.getD (slot H ls k).val 0) x y ∧
      (Selected H ls).EligiblePair (fun k => b.getD (slot H ls k).val 0)
        (fun k => a.getD (slot H ls k).val 0) y x ∧
      ¬ ∃ k : (Selected H ls).Rank, (Selected H ls).Hidden k
        (fun k => a.getD (slot H ls k).val 0) (fun k => b.getD (slot H ls k).val 0) x y := by
  constructor
  · intro h
    have read (k : (Selected H ls).Rank) := h (slot H ls k)
      (PrefixProjectedAge.rankIn H (keep ls) k) (slot_correct H ls k).symm
    refine ⟨?_,?_,?_⟩
    · intro k ht hl
      exact (PrefixProjectedAge.oriented_in H (keep ls) k x y).mpr ((read k).1
        ((PrefixProjectedAge.together_in H (keep ls) k x y).mp ht) ((cmp_lt_iff _ _).mpr hl))
    · intro k ht hl
      exact (PrefixProjectedAge.oriented_in H (keep ls) k y x).mpr ((read k).2.1
        ((PrefixProjectedAge.together_in H (keep ls) k y x).mp ht) ((cmp_gt_iff _ _).mpr hl))
    · rintro ⟨k,hs,he⟩
      exact (read k).2.2 ((PrefixProjectedAge.strict_in H (keep ls) k x y).mp hs)
        ((cmp_eq_iff _ _).mpr he)
  · rintro ⟨hf,hr,hn⟩ i k hk
    let k' := PrefixProjectedAge.rankOut H (keep ls) k ⟨i,hk.symm.trans (rankParent_level H k).symm⟩
    have he : PrefixProjectedAge.rankIn H (keep ls) k' = k := PrefixProjectedAge.rankIn_out H (keep ls) k _
    have hslot : slot H ls k' = i := slot_of H ls hinj k i hk.symm
    have ht (x : X s) (y : X t) : (Selected H ls).Together k' x y ↔ H.Together k x y := by
      rw [PrefixProjectedAge.together_in,he]
    have ht' : (Selected H ls).Together k' y x ↔ H.Together k y x := by
      rw [PrefixProjectedAge.together_in,he]
    have ho : (Selected H ls).Oriented k' x y ↔ H.Oriented k x y := by
      rw [PrefixProjectedAge.oriented_in,he]
    have ho' : (Selected H ls).Oriented k' y x ↔ H.Oriented k y x := by
      rw [PrefixProjectedAge.oriented_in,he]
    have hs : (Selected H ls).Strict k' x y ↔ H.Strict k x y := by
      rw [PrefixProjectedAge.strict_in,he]
    refine ⟨?_,?_,?_⟩
    · intro hTogether hCmp
      apply ho.mp (hf k' (ht x y |>.mpr hTogether) ?_)
      change a.getD (slot H ls k').val 0 < b.getD (slot H ls k').val 0
      rw [hslot]
      exact (cmp_lt_iff _ _).mp hCmp
    · intro hTogether hCmp
      apply ho'.mp (hr k' (ht'.mpr hTogether) ?_)
      change b.getD (slot H ls k').val 0 < a.getD (slot H ls k').val 0
      rw [hslot]
      exact (cmp_gt_iff _ _).mp hCmp
    · intro hStrict hCmp
      apply hn
      refine ⟨k',hs.mpr hStrict,?_⟩
      change a.getD (slot H ls k').val 0 = b.getD (slot H ls k').val 0
      rw [hslot]
      exact (cmp_eq_iff _ _).mp hCmp

/-- Pair readout for the actual grouped copied variables. -/
theorem mask_iff_copy (F : Input A) (c e : Copy (scheme H ls F))
    (u : Vars H ls F c) (w : Vars H ls F e) (x : X c.1) (y : X e.1) :
    mask H ls c.1 e.1 (compareIndices d (name H ls u).2 (name H ls w).2) (A.colour c.1 e.1 x y) ↔
    (Selected H ls).EligiblePair (copyLabels (scheme H ls F) c) (copyLabels (scheme H ls F) e) x y ∧
    (Selected H ls).EligiblePair (copyLabels (scheme H ls F) e) (copyLabels (scheme H ls F) c) y x ∧
    ¬ ∃ k, (Selected H ls).Hidden k (copyLabels (scheme H ls F) c) (copyLabels (scheme H ls F) e) x y := by
  have hu : copyLabels (scheme H ls F) c = fun k => (name H ls u).2.getD (slot H ls k).val 0 :=
    funext (var_label H ls c u)
  have hw : copyLabels (scheme H ls F) e = fun k => (name H ls w).2.getD (slot H ls k).val 0 :=
    funext (var_label H ls e w)
  rw [hu,hw,mask_iff]
  exact fits_iff H ls hinj _ _ x y

end PairReadout

/-- Every strict ancestor, and the root, has already been processed at a
    proper step of the actual root-first schedule. -/
theorem keepsAncestors_of_schedule (done todo : List (Level (A := A))) (c : CutIndex A)
    (horder : (done ++ some c.kind :: todo).Pairwise Before)
    (hall : ∀ p : Level (A := A), p ∈ done ++ some c.kind :: todo)
    (hprefix : ∀ p : Level (A := A), keep ls p ↔ p ∈ done) :
    PrefixProjectedAge.KeepsAncestors H (keep ls) c := by
  have ht := (List.pairwise_cons.mp (List.pairwise_append.mp horder).2.1).1
  constructor
  · apply (hprefix none).mpr
    rcases List.mem_append.mp (hall none) with h | h
    · exact h
    · rcases List.mem_cons.mp h with he | hmem
      · cases he
      · exact False.elim (ht none hmem)
  · intro p hcp hpc
    have hle : c.kind ≤ p := by
      change c.kind ≤ (H.rep p).kind at hcp
      rwa [H.repKind] at hcp
    have hne : ¬ p ≤ c.kind := by
      change ¬ (H.rep p).kind ≤ c.kind at hpc
      rwa [H.repKind] at hpc
    apply (hprefix (some p)).mpr
    rcases List.mem_append.mp (hall (some p)) with h | h
    · exact h
    · rcases List.mem_cons.mp h with he | hmem
      · exact (hne (le_of_eq (Option.some.inj he))).elim
      · exact (ht (some p) hmem hle).elim

end NspFormalization.StandardPrefixCopyScheme
