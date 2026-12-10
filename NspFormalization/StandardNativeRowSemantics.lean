import NspFormalization.StandardNativeWindowCompleteness
import NspFormalization.StandardRowStateSize

namespace NspFormalization.StandardNativeRowSemantics

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardParentQueries (Values Holds All Annotated native_iff)
open StandardIndexedCertificate (Var varOf var_finite Mask problem left_mem right_mem)
open Cslib.Logic.PL hiding occurrences
open HierarchicalProjectionReadout BinaryExtraction Cslib.Complexity

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Compiler
variable (I : Packet A) (q : Row)

abbrev RowVar (I : Packet A) := Var (I.1 ++ I.2)

def tag (i : Sigma (RowVar I)) : Tag S := (i.1,i.2.down.val)

theorem tag_mem (i : Sigma (RowVar I)) : tag I i ∈ occurrences I := i.2.down.property

def label (i : Sigma (RowVar I)) : Fin ((occurrences I).length+1) :=
  ⟨index q (occurrences I) (tag I i).2, Nat.lt_succ_of_le (index_bound _ _ _)⟩

theorem label_eq (i j : Sigma (RowVar I)) : label I q i = label I q j ↔
    display (tag I i).2 = display (tag I j).2 ∧ child (tag I i).2 = child (tag I j).2 := by
  rw [Fin.ext_iff]
  exact index_eq_blocks q _ _ _ i.1 j.1 (tag_mem I i) (tag_mem I j)

/-- The selected centre is a single index, if represented at all. -/
noncomputable def centreLabel : Option (Fin ((occurrences I).length+1)) := by
  classical
  exact if h : ∃ i : Sigma (RowVar I), centre q (tag I i).2 = true then
    some (label I q (Classical.choose h)) else none

def testedLabel (l : Fin ((occurrences I).length+1)) : Prop :=
  ∃ i : Sigma (RowVar I), label I q i = l ∧ target q (tag I i).2 = true

theorem centre_agree (i j : Sigma (RowVar I)) (h : label I q i = label I q j) :
    centre q (tag I i).2 = centre q (tag I j).2 := by
  obtain ⟨hd,hc⟩ := (label_eq I q i j).mp h
  simp only [centre,inDisplay,hd,hc]

theorem target_agree (i j : Sigma (RowVar I)) (h : label I q i = label I q j) :
    target q (tag I i).2 = target q (tag I j).2 := by
  obtain ⟨hd,hc⟩ := (label_eq I q i j).mp h
  simp only [target,inDisplay,hd,hc]

theorem centre_label_iff (i : Sigma (RowVar I)) :
    centreLabel I q = some (label I q i) ↔ centre q (tag I i).2 = true := by
  classical
  unfold centreLabel
  split
  · rename_i h
    have hh := Classical.choose_spec h
    constructor
    · intro he
      exact (centre_agree I q _ _ (Option.some.inj he)) ▸ hh
    · intro hi
      have hh' : q.1 ≠ 0 ∧ display (tag I (Classical.choose h)).2 = q.1 ∧
          child (tag I (Classical.choose h)).2 = q.2.1 := by
        simpa [centre,inDisplay,and_assoc] using hh
      have hi' : q.1 ≠ 0 ∧ display (tag I i).2 = q.1 ∧ child (tag I i).2 = q.2.1 := by
        simpa [centre,inDisplay,and_assoc] using hi
      exact congrArg some ((label_eq I q _ _).mpr ⟨hh'.2.1.trans hi'.2.1.symm,hh'.2.2.trans hi'.2.2.symm⟩)
  · rename_i h
    simp only [reduceCtorEq,false_iff]
    exact fun hi => h ⟨i,hi⟩

theorem tested_label_iff (i : Sigma (RowVar I)) :
    testedLabel I q (label I q i) ↔ target q (tag I i).2 = true := by
  constructor
  · rintro ⟨j,hj,ht⟩
    exact (target_agree I q j i hj) ▸ ht
  · intro ht; exact ⟨i,rfl,ht⟩

theorem row_label_order (i j : Sigma (RowVar I))
    (hc : centreLabel I q = some (label I q i)) (ht : testedLabel I q (label I q j))
    (hne : label I q i ≠ label I q j) :
    if q.2.2.1 then label I q i < label I q j else label I q j < label I q i := by
  have hci := (centre_label_iff I q i).mp hc
  have htj := (tested_label_iff I q j).mp ht
  have hd : display (tag I i).2 = display (tag I j).2 := by
    have h₁ : display (tag I i).2 = q.1 := by
      have hh : q.1 ≠ 0 ∧ display (tag I i).2 = q.1 ∧ child (tag I i).2 = q.2.1 := by
        simpa [centre,inDisplay,and_assoc] using hci
      exact hh.2.1
    have h₂ : display (tag I j).2 = q.1 := by
      have hh : q.1 ≠ 0 ∧ display (tag I j).2 = q.1 ∧ child (tag I j).2 ∈ q.2.2.2 := by
        simpa [target,inDisplay,List.any_eq_true,and_assoc] using htj
      exact hh.2.1
    exact h₁.trans h₂.symm
  have hn : centre q (tag I j).2 = false := by
    apply Bool.eq_false_of_not_eq_true
    intro hj
    exact hne (Option.some.inj (hc.symm.trans ((centre_label_iff I q j).mpr hj)))
  have hh := row_indices q (occurrences I) (tag I i).2 (tag I j).2 i.1 j.1
    (tag_mem I i) (tag_mem I j) hci hn hd
  cases h : q.2.2.1 <;> simpa [h,label] using hh

theorem name_ne_nil [DecidableEq S] (d : Nat) (hv : valid (d+2) (I.1 ++ I.2) = true)
    (a : Tag S) (ha : a ∈ occurrences I) : a.2.2 ≠ [] := by
  intro he
  have hl := ((valid_iff _ _).mp hv).2.1 a ha
  rw [he,List.length_nil] at hl
  omega

/-- Read the literal query on the original child names. -/
def RowLists (g : Values X) : Prop :=
  (∀ c ∈ I.1, opened q (c.scope.headD (0,[])) (c.scope.tail.headD (0,[])) = true ∨ Holds g c) ∧ All g I.2

def OldMask {d : Nat} (M : Mask A d) (g : Values X) : Prop :=
  ∀ a ∈ occurrences I, ∀ b ∈ occurrences I,
    M a.1 b.1 (compareIndices d (old a.2) (old b.2)) (A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2))

theorem lists_transfer (g h : Values X)
    (hw : (I.1 ++ I.2).WellFormed (StandardNetwork.arity A))
    (ha : ∀ a ∈ occurrences I, h a.1 (rename q (occurrences I) a.2) = g a.1 a.2) :
    All h (query q I) ↔ RowLists I q g := by
  rw [all_query_iff q I h hw]
  have each (c : InConstraint A) (hc : c ∈ I.1 ++ I.2) :
      Holds h (keepC q (occurrences I) c) ↔ Holds g c :=
    holds_relabel (rename q (occurrences I)) g h c
      (fun a hm => ha a (List.mem_flatMap.mpr ⟨c,hc,hm⟩))
  constructor <;> rintro ⟨hs,ht⟩
  · exact ⟨fun c hc => (hs c hc).imp_right ((each c (List.mem_append_left _ hc)).mp),
      fun c hc => (each c (List.mem_append_right _ hc)).mp (ht c hc)⟩
  · exact ⟨fun c hc => (hs c hc).imp_right ((each c (List.mem_append_left _ hc)).mpr),
      fun c hc => (each c (List.mem_append_right _ hc)).mpr (ht c hc)⟩

end Compiler

section Native
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable (p : Level (A := A)) (I : Packet A) (q : Row)

def RowFits (g : Values X) : Prop :=
  ∀ a ∈ occurrences I, ∀ b ∈ occurrences I,
    FitsLevel H p (StandardIndexEncoding.cmp (index q (occurrences I) a.2) (index q (occurrences I) b.2)) (g a.1 a.2) (g b.1 b.2)

variable {d : Nat} (ls : Fin d → Level (A := A))

theorem annotation_transfer (hv : valid (d+2) (I.1 ++ I.2) = true) (g h : Values X)
    (ha : ∀ a ∈ occurrences I, h a.1 (rename q (occurrences I) a.2) = g a.1 a.2) :
    Annotated (mask H (prepend p ls)) h (query q I) ↔ RowFits H p I q g ∧ OldMask I (mask H ls) g := by
  unfold Annotated
  rw [tags_query]
  have each (a : Tag S) (ham : a ∈ occurrences I) (b : Tag S) (hbm : b ∈ occurrences I) :
      mask H (prepend p ls) a.1 b.1
        (compareIndices (d+1) (rename q (occurrences I) a.2).2 (rename q (occurrences I) b.2).2)
        (A.colour a.1 b.1 (h a.1 (rename q (occurrences I) a.2)) (h b.1 (rename q (occurrences I) b.2))) ↔
      FitsLevel H p (StandardIndexEncoding.cmp (index q (occurrences I) a.2) (index q (occurrences I) b.2)) (g a.1 a.2) (g b.1 b.2) ∧
      mask H ls a.1 b.1 (compareIndices d (old a.2) (old b.2)) (A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2)) := by
    rw [ha a ham,ha b hbm,rename_nonempty _ _ _ (name_ne_nil I d hv a ham),
      rename_nonempty _ _ _ (name_ne_nil I d hv b hbm)]
    exact mask_prepend H ls p _ _ _ _ _ _
  constructor
  · intro hm
    have hh (a : Tag S) (ham : a ∈ occurrences I) (b : Tag S) (hbm : b ∈ occurrences I) :=
      (each a ham b hbm).mp (hm (renameTag q (occurrences I) a) (List.mem_map.mpr ⟨a,ham,rfl⟩)
        (renameTag q (occurrences I) b) (List.mem_map.mpr ⟨b,hbm,rfl⟩))
    exact ⟨fun a ha b hb => (hh a ha b hb).1,fun a ha b hb => (hh a ha b hb).2⟩
  · rintro ⟨hf,ho⟩ a ha' b hb'
    obtain ⟨a',ham,rfl⟩ := List.mem_map.mp ha'
    obtain ⟨b',hbm,rfl⟩ := List.mem_map.mp hb'
    exact (each a' ham b' hbm).mpr ⟨hf a' ham b' hbm,ho a' ham b' hbm⟩

/-- Literal compiler soundness and completeness before using geometry. -/
theorem query_exact [∀ s, Nonempty (X s)] (hv : valid (d+2) (I.1 ++ I.2) = true) :
    query q I ∈ StandardIndexedCertificate.problem (mask H (prepend p ls)) ↔ Nonempty (Sigma X) ∧
      ∃ g : Values X, RowFits H p I q g ∧ OldMask I (mask H ls) g ∧ RowLists I q g := by
  rw [native_iff _ _ (query_valid d q I hv)]
  have hw := ((valid_iff _ _).mp hv).1
  constructor
  · rintro ⟨hn,h,hm,hl⟩
    let g : Values X := fun s a => h s (rename q (occurrences I) a)
    have he : ∀ a ∈ occurrences I, h a.1 (rename q (occurrences I) a.2) = g a.1 a.2 := fun _ _ => rfl
    obtain ⟨hf,ho⟩ := (annotation_transfer H p I q ls hv g h he).mp hm
    exact ⟨hn,g,hf,ho,(lists_transfer I q g h hw he).mp hl⟩
  · rintro ⟨hn,g,hf,ho,hl⟩
    classical
    let h : Values X := fun s a => if he : ∃ i : RowVar I s, rename q (occurrences I) i.down.val = a then
      g s (Classical.choose he).down.val else g s a
    have he (a : Tag S) (ha : a ∈ occurrences I) : h a.1 (rename q (occurrences I) a.2) = g a.1 a.2 := by
      let hex : ∃ i : RowVar I a.1, rename q (occurrences I) i.down.val = rename q (occurrences I) a.2 :=
        ⟨varOf _ a.1 a.2 ha,rfl⟩
      change (if h' : ∃ i : RowVar I a.1, rename q (occurrences I) i.down.val = rename q (occurrences I) a.2 then
        g a.1 (Classical.choose h').down.val else g a.1 (rename q (occurrences I) a.2)) = _
      rw [dite_eq_left hex]
      have hn' := congrArg Prod.fst (Classical.choose_spec hex)
      simp only [rename_name] at hn'
      have eq := ((valid_iff _ _).mp hv).2.2 (a.1,(Classical.choose hex).down.val)
        (Classical.choose hex).down.property a ha hn'
      exact congrArg (g a.1) (congrArg Prod.snd eq)
    exact ⟨hn,h,(annotation_transfer H p I q ls hv g h he).mpr ⟨hf,ho⟩,
      (lists_transfer I q g h hw he).mpr hl⟩

end Native
section DisplaySource
open StandardProtectedLevelMotion (config)
attribute [local instance] SafeBandCorrespondence.Atlas.order
open SafeBandCharts SafeBandCorrespondence SafeBandProjectedAP
open StandardNativeDisplayWindows (RelaxedList relaxed_pair_iff)
open StandardNativeWindowSemantics (headerName)
open StandardRowStateSize (insertChild ChildState)
open StandardWindowAudit (Protected ProtectedRel protected_relabel protected_compile)
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (p : Level (A := A)) (P : Packet A)

/-- The actual two header insertions, following the original parent strip. -/
noncomputable def childHeader (f : Name → Nat) (a : Name) : Name :=
  insertChild (f (headerName H p P a)) (headerName H p P a)

theorem childHeader_display (d : Nat) (hv : valid (d+1) (P.1 ++ P.2) = true)
    (f : Name → Nat) (a : Tag S) (ha : a ∈ StandardParentQueries.occurrences P) :
    display (childHeader H p P f (StandardParentQueries.strip a.2)) =
      StandardDisplayPacket.labelTag (levelComponent H p) (StandardParentQueries.occurrences P) a := by
  rw [childHeader,StandardRowStateSize.insertChild_display]
  exact StandardDisplayPacket.header_of_occurrence _ d P hv a ha

/-- A source pair in a common actual chart has two positive display labels;
    equality of these labels is precisely equality of the provisional parent
    blocks, even after arbitrary child-state contractions. -/
theorem source_display (d : Nat) (hv : valid (d+1) (P.1 ++ P.2) = true)
    (f : Name → Nat) (a b : Tag S) (ha : a ∈ StandardParentQueries.occurrences P)
    (hb : b ∈ StandardParentQueries.occurrences P) {x : X a.1} {y : X b.1}
    (k : Component H p) (r : Parent H p)
    (hx : ((levelAtlas H p).chart k r).Domain a.1 x)
    (hy : ((levelAtlas H p).chart k r).Domain b.1 y) :
    display (childHeader H p P f (StandardParentQueries.strip a.2)) ≠ 0 ∧
    display (childHeader H p P f (StandardParentQueries.strip b.2)) ≠ 0 ∧
    (display (childHeader H p P f (StandardParentQueries.strip a.2)) =
      display (childHeader H p P f (StandardParentQueries.strip b.2)) ↔
      StandardParentQueries.block a.2 = StandardParentQueries.block b.2) := by
  have hci : levelComponent H p a.1 = code k := component_of (levelAtlas H p) (full_edge_transitive hom) ⟨r,x,hx⟩
  have hcj : levelComponent H p b.1 = code k := component_of (levelAtlas H p) (full_edge_transitive hom) ⟨r,y,hy⟩
  have hni : levelComponent H p a.1 ≠ 0 := by rw [hci]; exact code_pos k
  have hnj : levelComponent H p b.1 ≠ 0 := by rw [hcj]; exact code_pos k
  rw [childHeader_display H p P d hv f a ha,childHeader_display H p P d hv f b hb]
  refine ⟨fun h => hni ((StandardDisplayPacket.labelTag_zero _ _ _).mp h),
    fun h => hnj ((StandardDisplayPacket.labelTag_zero _ _ _).mp h),?_⟩
  rw [StandardDisplayPacket.labelTag_eq_iff _ _ _ _ ha hb]
  simp [hnj,hci.trans hcj.symm]

/-- Cross-window source edges that share a real chart were already relaxed
    by the parent compiler, independently of their fine colour. -/
theorem cross_display_source (d : Nat) (hv : valid (d+1) (P.1 ++ P.2) = true)
    (f : Name → Nat) (g : Values X) {s t : S} {L : A.Colour s t → Bool} {a b : Name}
    (hc : (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A) ∈ P.1)
    (k : Component H p) (r : Parent H p)
    (hx : ((levelAtlas H p).chart k r).Domain s (g s (childHeader H p P f (StandardParentQueries.strip a))))
    (hy : ((levelAtlas H p).chart k r).Domain t (g t (childHeader H p P f (StandardParentQueries.strip b))))
    (hne : display (childHeader H p P f (StandardParentQueries.strip a)) ≠
      display (childHeader H p P f (StandardParentQueries.strip b))) :
    Holds g ((StandardParentQueries.relaxC (levelScope H p) (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A)).relabel
      (childHeader H p P f)) := by
  have ha := left_mem (List.mem_append_left P.2 hc)
  have hb := right_mem (List.mem_append_left P.2 hc)
  have hd := (source_display H p P d hv f (s,a) (t,b) ha hb k r hx hy).2.2
  have hneq : StandardParentQueries.block a ≠ StandardParentQueries.block b := fun he => hne (hd.mpr he)
  let h : Values X := fun s n => g s (childHeader H p P f n)
  have ht := holds_relabel (childHeader H p P f) h g
    (StandardParentQueries.relaxC (levelScope H p) (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A)) (fun _ _ => rfl)
  apply ht.mpr
  apply (relaxed_pair_iff H p h L a b).mpr
  exact Or.inr ⟨hneq,r,(levelAtlas H p).parent k r _ _ hx,(levelAtlas H p).parent k r _ _ hy⟩

/-- Recover exactly a relaxed source constraint from a literal child state. -/
theorem source_origin (extra : Input A) (I : Packet A)
    (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)
    (c : InConstraint A) (hc : c ∈ I.1) :
    ∃ f : Name → Nat, ∃ b ∈ P.1,
      c = (StandardParentQueries.relaxC (levelScope H p) b).relabel (childHeader H p P f) := by
  obtain ⟨f,rfl,_⟩ := hs
  simp only [StandardParentPartitionState.relabel,StandardDisplayPacket.compile,
    StandardDisplayPacket.splitPacket,List.mem_map] at hc
  obtain ⟨c',⟨c'',⟨b,hb,rfl⟩,rfl⟩,rfl⟩ := hc
  exact ⟨f,b,hb,by simp [Constraint.relabel,List.map_map,Function.comp_def,childHeader,headerName]⟩

/-- Child-state contractions and header insertions never change the
    protected parent relations. -/
theorem protected_child (done : List (Level (A := A))) (extra : Input A) (I : Packet A)
    (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)
    (hP : Protected (done.map (config H)) P)
    (he : ∀ c ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) c) :
    Protected ((p :: done).map (config H)) I := by
  obtain ⟨f,rfl,_⟩ := hs
  apply (protected_relabel _ _ _).mpr
  exact protected_compile (done.map (config H)) (config H p) P extra hP he

end DisplaySource

section Readouts
open StandardProtectedLevelMotion (WithinValues earlier_mask)
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable (p : Level (A := A)) (I : Packet A) (q : Row)

def values (g : Values X) : Assignment (RowVar I) X := fun s i => g s i.down.val

/-- The mask really enforces ties within each represented child label. -/
theorem fits_tied {g : Values X} (hf : RowFits H p I q g) (k : Component H p)
    (i j : Sigma (RowVar I)) (he : label I q i = label I q j) :
    ¬ H.Strict (atRank H p k) (values I g i.1 i.2) (values I g j.1 j.2) := by
  have hh := hf (tag I i) (tag_mem I i) (tag I j) (tag_mem I j) (atRank H p k) (rankLevel_atRank H p k)
  have he' : index q (occurrences I) (tag I i).2 = index q (occurrences I) (tag I j).2 := congrArg Fin.val he
  rw [he',StandardIndexEncoding.cmp_self] at hh
  exact fun hs => hh.2.2 hs rfl

/-- The mask enforces every strict index comparison in a common actual chart. -/
theorem fits_order {g : Values X} (hf : RowFits H p I q g) (k : Component H p)
    (i j : Sigma (RowVar I)) (ht : H.Together (atRank H p k) (values I g i.1 i.2) (values I g j.1 j.2))
    (he : label I q i < label I q j) :
    H.Oriented (atRank H p k) (values I g i.1 i.2) (values I g j.1 j.2) := by
  have hh := hf (tag I i) (tag_mem I i) (tag I j) (tag_mem I j) (atRank H p k) (rankLevel_atRank H p k)
  have he' : index q (occurrences I) (tag I i).2 < index q (occurrences I) (tag I j).2 := he
  exact hh.1 ht (by simp [StandardIndexEncoding.cmp,he'])

/-- Window order is a consequence of the actual compiler's first key. -/
theorem fits_windows {g : Values X} (hf : RowFits H p I q g) :
    StandardNativeWindowSemantics.ChildWindows H p I g := by
  intro k a ha b hb ht hl
  let i := varOf (I.1 ++ I.2) a.1 a.2 ha
  let j := varOf (I.1 ++ I.2) b.1 b.2 hb
  exact fits_order H p I q hf k ⟨a.1,i⟩ ⟨b.1,j⟩ ht (index_window q _ _ _ a.1 ha hl)

/-- The old mask on child names is preserved by any genuine current-parent
    move, with no restriction on the as-yet unprocessed index. -/
theorem oldMask_kept {d : Nat} (ls : Fin d → Level (A := A))
    (hb : ∀ i, Before (ls i) p) {g h : Values X} (hm : WithinValues H p g h) :
    OldMask I (mask H ls) g ↔ OldMask I (mask H ls) h := by
  constructor <;> intro ha a ha' b hb'
  · exact (earlier_mask H ls hb _ (hm a.1 a.2) (hm b.1 b.2)).mp (ha a ha' b hb')
  · exact (earlier_mask H ls hb _ (hm a.1 a.2) (hm b.1 b.2)).mpr (ha a ha' b hb')

end Readouts

end NspFormalization.StandardNativeRowSemantics
