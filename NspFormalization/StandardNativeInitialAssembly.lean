import NspFormalization.StandardNativeRowFamily
import NspFormalization.StandardNativeWindowCompleteness

namespace NspFormalization.StandardNativeInitialAssembly

open StandardIndexEncoding StandardParentQueries StandardHierarchyPrefix
open StandardRowQueries (child old)
open StandardRowState (initial initName initName_child stripChild stripChild_initName)
open StandardNativeRowReadout (ChildTies strict_iff)
open StandardNativeRowSemantics (OldMask)
open StandardNativeRowFamily (assembly)
open StandardNativeWindowSemantics (OldAnnotated DisplayWitness headerName oldAnnotated_transfer compiled_tags all_compile_transfer)
open StandardIndexedCertificate (problem)
open StandardWindowAudit (Protected ProtectedRel)
open StandardProtectedLevelMotion (config)
open HierarchicalProjectionReadout SafeBandCorrespondence BinaryExtraction Cslib.Complexity
open Cslib.Logic.PL (Constraint)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A))

private theorem old_initName (a : Name) : old (initName a) = (strip a).2 := by
  rcases a with ⟨i,l⟩
  cases l <;> simp [initName,old,strip]

omit [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
private theorem initial_occurrences (J : Packet A) (hv : valid (n+1) (J.1 ++ J.2) = true) :
    StandardRowQueries.occurrences (initial J) = (occurrences J).map (fun a => (a.1,initName a.2)) :=
  StandardParentPartitionState.occurrences_relabel _ _ ((valid_iff _ _).mp hv).1

/-- At initialization, equal child labels on occurring names refer to the
same variable, so they impose no further geometric restriction. -/
theorem childTies (J : Packet A) (hv : valid (n+1) (J.1 ++ J.2) = true) (h : Values X) :
    ChildTies H p (initial J) h := by
  intro k a ha b hb _ hab
  rw [initial_occurrences J hv] at ha hb
  obtain ⟨a,ha',rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hb
  have hvalid := (valid_iff _ _).mp hv
  have nonempty (a : Tag S) (ha : a ∈ occurrences J) : a.2.2 ≠ [] := by
    intro he
    have hl := hvalid.2.1 a ha
    simp [he] at hl
  rw [initName_child _ (nonempty a ha'),initName_child _ (nonempty b hb')] at hab
  obtain rfl := hvalid.2.2 a ha' b hb' hab
  intro hs
  obtain ⟨_,hs⟩ := (strict_iff H p k _ _).mpr hs
  exact hs.2.2.1 rfl

private theorem annotation_iff (J : Packet A) (hv : valid (n+1) (J.1 ++ J.2) = true)
    (g h : Values X) (hag : ∀ a ∈ occurrences J, h a.1 (initName a.2) = g a.1 a.2) :
    OldMask (initial J) (mask H ls) h ↔ OldAnnotated (mask H ls) J g := by
  constructor
  · intro hm a ha b hb
    have hm' := hm (a.1,initName a.2) ((initial_occurrences J hv).symm ▸ List.mem_map.mpr ⟨a,ha,rfl⟩)
      (b.1,initName b.2) ((initial_occurrences J hv).symm ▸ List.mem_map.mpr ⟨b,hb,rfl⟩)
    simpa only [old_initName,hag a ha,hag b hb] using hm'
  · intro hm a ha b hb
    rw [initial_occurrences J hv] at ha hb
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp ha
    obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hb
    simpa only [old_initName,hag a ha',hag b hb'] using hm a ha' b hb'

/-- Before any merges, the full assembly imposes exactly the old annotations
and both literal lists of the display packet. -/
theorem full_iff (J : Packet A) (hv : valid (n+1) (J.1 ++ J.2) = true)
    (g h : Values X) (hag : ∀ a ∈ occurrences J, h a.1 (initName a.2) = g a.1 a.2) :
    (assembly H p ls (initial J)).Full h ↔ OldAnnotated (mask H ls) J g ∧ All g (J.1 ++ J.2) := by
  have hl : All h ((initial J).1 ++ (initial J).2) ↔ All g (J.1 ++ J.2) := by
    change All h ((J.1.map _) ++ (J.2.map _)) ↔ _
    rw [← List.map_append]
    exact all_relabel initName g h _ hag
  rw [StandardNativeRowFamily.full_iff H p ls _ (StandardRowState.initial_valid n J hv)]
  constructor
  · rintro ⟨⟨_,hm,_,hh⟩,hs⟩
    exact ⟨(annotation_iff H ls J hv g h hag).mp hm,hl.mp (fun c hc => (List.mem_append.mp hc).elim (hs c) (hh c))⟩
  · rintro ⟨hm,ha⟩
    have hall := hl.mpr ha
    have hs : All h (initial J).1 := fun c hc => hall c (List.mem_append_left _ hc)
    have hh : All h (initial J).2 := fun c hc => hall c (List.mem_append_right _ hc)
    exact ⟨⟨childTies H p J hv h,(annotation_iff H ls J hv g h hag).mpr hm,
      (fun c hc => Or.inr (hs c hc)),hh⟩,hs⟩

/-- A windowed assignment provides a full initial assembly witness. -/
theorem of_display_witness (J : Packet A) (hv : valid (n+1) (J.1 ++ J.2) = true)
    {g : Values X} (hg : DisplayWitness H p ls J g) :
    (assembly H p ls (initial J)).Full (fun s a => g s (stripChild a)) :=
  (full_iff H p ls J hv g _ (fun _ _ => by simp)).mpr ⟨hg.1,hg.2.1⟩

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]

private theorem compiled_literal (I : Packet A) (extra : Input A)
    (hc : valid n (relaxed (levelScope H p) I ++ extra) = true)
    (he : ∀ a ∈ tags extra, a ∈ tags (original I))
    (hs : ∃ h, (assembly H p ls (initial
      (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) I extra))).Full h) :
    ∃ g : Values X, Annotated (mask H ls) g (original I) ∧
      All g (relaxed (levelScope H p) I ++ extra) := by
  obtain ⟨h,hh⟩ := hs
  let J := StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) I extra
  have hv := StandardDisplayPacket.compile_valid (levelScope H p) (levelComponent H p) n I extra hc
  let g : Values X := fun s a => h s (initName a)
  obtain ⟨hm,hl⟩ := (full_iff H p ls J hv g h (fun _ _ => rfl)).mp hh
  let f : Values X := fun s a => g s (headerName H p I a)
  have ha : ∀ a ∈ occurrences I, g a.1 (headerName H p I (strip a.2)) = f a.1 (strip a.2) := fun _ _ => rfl
  exact ⟨f,(oldAnnotated_transfer H p I _ J f g (compiled_tags H p I extra hc he) ha).mp hm,
    (all_compile_transfer H p I extra f g he ha).mp hl⟩

variable [∀ s, Nonempty (X s)]
variable (I : Packet A) (hv : valid (n+1) (I.1 ++ I.2) = true)
variable (done : List (Level (A := A))) (hb : ∀ q ∈ done, Before q p)
variable (hprefix : ∀ i, ls i ∈ done) (hI : Protected (done.map (config H)) I)

omit [∀ s, Nonempty (X s)] in
/-- Appending the separation test to the relaxation preserves validity, uses
only existing variables, and contributes a protected current-level constraint. -/
theorem separation_extra (a b : Tag S) (ha : a ∈ occurrences I) (hab : b ∈ occurrences I)
    (hv : valid (n+1) (I.1 ++ I.2) = true) :
    let R := levelScope H p
    let c := testC R false a b
    (relaxed R I ++ [c]).Perm (separated R I a b) ∧
      valid n (relaxed R I ++ [c]) = true ∧
      (∀ q ∈ tags [c], q ∈ tags (original I)) ∧
      ∀ e ∈ [c].map Constraint.rel, ProtectedRel ((p :: done).map (config H)) e := by
  dsimp only
  let R := levelScope H p
  let c := testC R false a b
  have hperm : (relaxed R I ++ [c]).Perm (separated R I a b) := by
    simpa only [separated,List.append_nil] using
      (List.perm_middle (a := c) (l₁ := relaxed R I) (l₂ := []))
  refine ⟨hperm,(StandardDisplayPacket.valid_perm n _ _ hperm).mpr
    (separated_valid R n I a b ha hab hv),?_,?_⟩
  · intro q hq
    apply (mem_tags_separated R I a b q ha hab).mp
    change q ∈ tagsC c ++ tags (relaxed R I)
    exact List.mem_append_left _ (by simpa [tags,c,R] using hq)
  · intro e he
    have hec : e = c.rel := by simpa using he
    subst e
    exact ⟨config H p,by simp,false,a.1,b.1,rfl⟩

include hv done hb hprefix hI

/-- Full initialization for the actual protected base query. -/
theorem base_exact (hp : Nonempty (Sigma X)) :
    (∃ h, (assembly H p ls (initial (StandardDisplayPacket.base (levelScope H p) (levelComponent H p) I))).Full h) ↔
    relaxed (levelScope H p) I ∈ problem (mask H ls) := by
  let R := levelScope H p
  have hc : valid n (relaxed R I ++ []) = true := by simpa using relaxed_valid R n I hv
  constructor
  · intro hs
    obtain ⟨g,hm,hl⟩ := compiled_literal H p ls I [] hc (by simp [tags]) hs
    exact (native_iff _ _ (relaxed_valid R n I hv)).mpr ⟨hp,g,(annotated_relaxed R _ g I).mpr hm,by simpa using hl⟩
  · intro hs
    obtain ⟨g,hg⟩ := (StandardNativeWindowCompleteness.base_witness_exact H p I ls hv done hb hprefix hI hp).mpr hs
    exact ⟨_,of_display_witness H p ls _ (StandardDisplayPacket.base_valid R (levelComponent H p) n I hv) hg⟩

/-- Full initialization for the actual protected separation query, retaining
the additional literal disequality. -/
theorem separation_exact (a b : Tag S) (ha : a ∈ occurrences I) (hab : b ∈ occurrences I)
    (hp : Nonempty (Sigma X)) :
    (∃ h, (assembly H p ls (initial
      (StandardDisplayPacket.separation (levelScope H p) (levelComponent H p) I a b))).Full h) ↔
    separated (levelScope H p) I a b ∈ problem (mask H ls) := by
  let R := levelScope H p
  let c := testC R false a b
  obtain ⟨hperm,hc,he,_⟩ := separation_extra H p I done a b ha hab hv
  have hvalid := separated_valid R n I a b ha hab hv
  constructor
  · intro hs
    obtain ⟨g,hm,hl⟩ := compiled_literal H p ls I [c] hc he hs
    exact (native_iff _ _ hvalid).mpr ⟨hp,g,(annotated_separated R _ g I a b ha hab).mpr hm,
      fun c hc => hl c (hperm.mem_iff.mpr hc)⟩
  · intro hs
    obtain ⟨g,hg⟩ := (StandardNativeWindowCompleteness.separation_witness_exact H p I ls hv done hb hprefix hI a b ha hab hp).mpr hs
    exact ⟨_,of_display_witness H p ls _ (StandardDisplayPacket.separation_valid R (levelComponent H p) n I a b ha hab hv) hg⟩

end NspFormalization.StandardNativeInitialAssembly
