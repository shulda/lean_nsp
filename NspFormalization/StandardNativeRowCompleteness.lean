import NspFormalization.StandardNativeRowSemantics
import NspFormalization.StandardNativeRowAtlas

namespace NspFormalization.StandardNativeRowCompleteness
open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardParentQueries (Values Holds All)
open StandardIndexedCertificate (Var varOf var_finite Mask left_mem right_mem)
open StandardNativeRowSemantics StandardNativeRowAtlas
open StandardProtectedLevelMotion (WithinValues config keeps_parent_tests)
open StandardWindowAudit (Protected ProtectedRel protected_all)
open StandardRowStateSize (ChildState)
open HierarchicalProjectionReadout SafeBandCharts SafeBandCorrespondence SafeBandProjectedAP
open BinaryExtraction Cslib.Complexity
open Cslib.Logic.PL hiding occurrences
attribute [local instance] SafeBandCorrespondence.Atlas.order

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Names
variable (I : Packet A)

/-- Extend a finite assignment on the literal child names, fixing unused names. -/
noncomputable def reassemble (g : Values X) (z : Assignment (RowVar I) X) : Values X := by
  classical
  exact fun s a => if he : (s,a) ∈ occurrences I then z s (varOf _ s a he) else g s a

theorem reassemble_on (g : Values X) (z : Assignment (RowVar I) X) (s : S) (i : RowVar I s) :
    reassemble I g z s i.down.val = z s i := by
  classical
  unfold reassemble
  split
  · rfl
  · rename_i hn
    exact (hn i.down.property).elim

theorem reassemble_off (g : Values X) (z : Assignment (RowVar I) X) (s : S) (a : Name)
    (hn : (s,a) ∉ occurrences I) : reassemble I g z s a = g s a := by
  classical
  simp [reassemble,hn]

/-- An unopened edge within a positive display has equal child indices or
    is one of the tested spokes of the literal row. -/
theorem kept_of_unopened (q : Row) (i j : Sigma (RowVar I))
    (hpos : display (tag I i).2 ≠ 0) (hd : display (tag I i).2 = display (tag I j).2)
    (ho : opened q (tag I i).2 (tag I j).2 = false) :
    StandardNativeRowPlacement.Kept (label I q) (centreLabel I q) (testedLabel I q) i j := by
  by_cases he : child (tag I i).2 = child (tag I j).2
  · exact Or.inl ((label_eq I q i j).mpr ⟨hd,he⟩)
  · have hi := (inter_iff _ _).mpr ⟨hpos,hd,he⟩
    have hs : selected q (tag I i).2 (tag I j).2 = true := by
      cases h : selected q (tag I i).2 (tag I j).2 with
      | true => rfl
      | false => simp [opened,hi,h] at ho
    simp only [selected,Bool.or_eq_true,Bool.and_eq_true] at hs
    rcases hs with ⟨hc,ht⟩ | ⟨ht,hc⟩
    · exact Or.inr (Or.inl ⟨(centre_label_iff I q i).mpr hc,(tested_label_iff I q j).mpr ht⟩)
    · exact Or.inr (Or.inr ⟨(centre_label_iff I q j).mpr hc,(tested_label_iff I q i).mpr ht⟩)
end Names

section Native
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable (p : Level (A := A)) (I : Packet A) (q : Row)

/-- The finite row movement extends to a genuine parent-preserving total assignment. -/
theorem within_reassemble {g : Values X} {z : Assignment (RowVar I) X}
    (hm : RowMove (levelAtlas H p) (label I q) (centreLabel I q) (testedLabel I q) (values I g) z) :
    WithinValues H p g (reassemble I g z) := by
  classical
  intro s a
  by_cases he : (s,a) ∈ occurrences I
  · let i := varOf (I.1 ++ I.2) s a he
    have hi := reassemble_on I g z s i
    change reassemble I g z s a = z s i at hi
    rw [hi]
    have hp := hm.level.parent s i
    change (levelChart H p).value s (z s i) = (levelChart H p).value s (g s a) at hp
    cases hv : (levelChart H p).value s (g s a) with
    | none => exact Or.inl (hm.level.absent s i hv).symm
    | some r => exact Or.inr ⟨r,hv,hp.trans hv⟩
  · exact Or.inl (reassemble_off I g z s a he).symm

/-- Exact colour preservation for unopened pairs inside one display, and
    for every pair outside a common actual component. -/
theorem pair_colour {g : Values X} {z : Assignment (RowVar I) X}
    (hm : RowMove (levelAtlas H p) (label I q) (centreLabel I q) (testedLabel I q) (values I g) z)
    (i j : Sigma (RowVar I))
    (he : (display (tag I i).2 ≠ 0 ∧ display (tag I i).2 = display (tag I j).2 ∧
      opened q (tag I i).2 (tag I j).2 = false) ∨
      ¬ ∃ k r, ((levelAtlas H p).chart k r).Domain i.1 (values I g i.1 i.2) ∧
        ((levelAtlas H p).chart k r).Domain j.1 (values I g j.1 j.2)) :
    A.colour i.1 j.1 (z i.1 i.2) (z j.1 j.2) =
      A.colour i.1 j.1 (values I g i.1 i.2) (values I g j.1 j.2) := by
  rcases he with ⟨hp,hd,ho⟩ | hn
  · exact hm.kept i j (kept_of_unopened I q i j hp hd ho)
  · exact hm.level.colour i j (Or.inr hn)

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (P : Packet A)

/-- Source edges at distinct windows can change their fine colour only in
    a common actual chart, where the parent relaxation already permits it. -/
theorem source_pair_kept {d : Nat} (hv : valid (d+1) (P.1 ++ P.2) = true)
    (f : Name → Nat) {s t : S} {L : A.Colour s t → Bool} {a b : Name}
    (hc : (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A) ∈ P.1)
    {g : Values X} {z : Assignment (RowVar I) X}
    (hm : RowMove (levelAtlas H p) (label I q) (centreLabel I q) (testedLabel I q) (values I g) z)
    (hi : ((StandardParentQueries.relaxC (levelScope H p) (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A)).relabel
      (childHeader H p P f)) ∈ I.1)
    (ho : opened q (childHeader H p P f (StandardParentQueries.strip a))
      (childHeader H p P f (StandardParentQueries.strip b)) = false)
    (hg : Holds g ((StandardParentQueries.relaxC (levelScope H p) (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A)).relabel
      (childHeader H p P f))) :
    Holds (reassemble I g z) ((StandardParentQueries.relaxC (levelScope H p) (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A)).relabel
      (childHeader H p P f)) := by
  classical
  let a' := childHeader H p P f (StandardParentQueries.strip a)
  let b' := childHeader H p P f (StandardParentQueries.strip b)
  let M : A.Colour s t → Bool := fun x => if StandardParentQueries.block a = StandardParentQueries.block b then L x
    else L x || StandardParentQueries.eqMask (levelScope H p) s t x
  have he : ((StandardParentQueries.relaxC (levelScope H p) (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A)).relabel
      (childHeader H p P f)) = (⟨.inr ⟨s,t,M⟩,[a',b']⟩ : InConstraint A) := by
    by_cases h : StandardParentQueries.block a = StandardParentQueries.block b <;>
      simp [StandardParentQueries.relaxC,StandardParentQueries.chooseRel,StandardParentQueries.relaxRel,
        Constraint.relabel,h,a',b',M]
  have hi' := he ▸ hi
  let i := varOf (I.1 ++ I.2) s a' (left_mem (List.mem_append_left I.2 hi'))
  let j := varOf (I.1 ++ I.2) t b' (right_mem (List.mem_append_left I.2 hi'))
  have hia := reassemble_on I g z s i
  have hjb := reassemble_on I g z t j
  change reassemble I g z s a' = z s i at hia
  change reassemble I g z t b' = z t j at hjb
  have finish (hc' : A.colour s t (z s i) (z t j) = A.colour s t (g s a') (g t b')) :
      Holds (reassemble I g z) ((StandardParentQueries.relaxC (levelScope H p) (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A)).relabel
        (childHeader H p P f)) := by
    rw [he] at hg ⊢
    change M (A.colour s t (g s a') (g t b')) = true at hg
    change M (A.colour s t (reassemble I g z s a') (reassemble I g z t b')) = true
    rwa [hia,hjb,hc']
  by_cases hchart : ∃ k r, ((levelAtlas H p).chart k r).Domain s (g s a') ∧
      ((levelAtlas H p).chart k r).Domain t (g t b')
  · obtain ⟨k,r,hx,hy⟩ := hchart
    by_cases hd : display a' = display b'
    · have hpos := (source_display H p P d hv f (s,a) (t,b)
          (left_mem (List.mem_append_left P.2 hc)) (right_mem (List.mem_append_left P.2 hc)) k r hx hy).1
      apply finish
      exact hm.kept ⟨s,i⟩ ⟨t,j⟩ (kept_of_unopened I q ⟨s,i⟩ ⟨t,j⟩ hpos hd ho)
    · apply cross_display_source H p P d hv f (reassemble I g z) hc k r
      · rw [show childHeader H p P f (StandardParentQueries.strip a) = a' from rfl,hia]
        exact (hm.level.domain k r s i).mp hx
      · rw [show childHeader H p P f (StandardParentQueries.strip b) = b' from rfl,hjb]
        exact (hm.level.domain k r t j).mp hy
      · exact hd
  · apply finish
    exact hm.level.colour ⟨s,i⟩ ⟨t,j⟩ (Or.inr hchart)

/-- Every unopened source list from a literal child state survives. -/
theorem source_kept {d : Nat} (hv : valid (d+1) (P.1 ++ P.2) = true)
    (extra : Input A)
    (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)
    {g : Values X} {z : Assignment (RowVar I) X}
    (hm : RowMove (levelAtlas H p) (label I q) (centreLabel I q) (testedLabel I q) (values I g) z)
    (c : InConstraint A) (hc : c ∈ I.1)
    (ho : opened q (c.scope.headD (0,[])) (c.scope.tail.headD (0,[])) = false) (hg : Holds g c) :
    Holds (reassemble I g z) c := by
  obtain ⟨f,b,hb,rfl⟩ := source_origin H p P extra I hs c hc
  have hw := ((valid_iff _ _).mp hv).1 b (List.mem_append_left P.2 hb)
  rcases b with ⟨rel,names⟩
  cases rel with
  | inl s =>
    rcases names with _ | ⟨a,_ | ⟨b,bs⟩⟩
    · simp [StandardNetwork.arity] at hw
    · simp [StandardParentQueries.relaxC,StandardParentQueries.chooseRel,StandardParentQueries.relaxRel,Constraint.relabel,Holds]
    · simp [StandardNetwork.arity] at hw
  | inr r =>
    obtain ⟨s,t,L⟩ := r
    rcases names with _ | ⟨a,_ | ⟨b,_ | ⟨e,es⟩⟩⟩
    · simp [StandardNetwork.arity] at hw
    · simp [StandardNetwork.arity] at hw
    · apply source_pair_kept H p I q P hv f hb hm hc _ hg
      simpa only [Constraint.relabel,StandardParentQueries.relaxC,List.map_cons,List.map_nil,List.headD_cons,List.tail_cons] using ho
    · simp [StandardNetwork.arity] at hw

/-- Source and hard constraints survive the same actual movement. -/
theorem lists_kept {d : Nat} (hv : valid (d+1) (P.1 ++ P.2) = true)
    (done : List (Level (A := A))) (hb : ∀ r ∈ done, Before r p) (extra : Input A)
    (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)
    (hP : Protected (done.map (config H)) P)
    (he : ∀ c ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) c)
    {g : Values X} {z : Assignment (RowVar I) X}
    (hm : RowMove (levelAtlas H p) (label I q) (centreLabel I q) (testedLabel I q) (values I g) z)
    (hg : RowLists I q g) : RowLists I q (reassemble I g z) := by
  refine ⟨?_,?_⟩
  · intro c hc
    by_cases h : opened q (c.scope.headD (0,[])) (c.scope.tail.headD (0,[])) = true
    · exact Or.inl h
    · have ho := Bool.eq_false_of_not_eq_true h
      exact Or.inr (source_kept H p I q P hv extra hs hm c hc ho ((hg.1 c hc).resolve_left h))
  · exact (protected_all _ (keeps_parent_tests H done hb (within_reassemble H p I q hm)) I
      (protected_child H p P done extra I hs hP he)).mp hg.2


/-- The witness only specifies tied child labels, selected strict spokes,
    earlier indices and the literal unopened and protected lists. -/
def RowTies (g : Values X) : Prop :=
  ∀ k : Component H p, ∀ i j : Sigma (RowVar I), label I q i = label I q j →
    ¬ H.Strict (atRank H p k) (values I g i.1 i.2) (values I g j.1 j.2)

def RowTests (g : Values X) : Prop :=
  ∀ k : Component H p, ∀ i j : Sigma (RowVar I),
    H.Together (atRank H p k) (values I g i.1 i.2) (values I g j.1 j.2) →
    centreLabel I q = some (label I q i) → testedLabel I q (label I q j) → label I q i ≠ label I q j →
    (label I q i < label I q j → H.Oriented (atRank H p k) (values I g i.1 i.2) (values I g j.1 j.2)) ∧
    (label I q j < label I q i → H.Oriented (atRank H p k) (values I g j.1 j.2) (values I g i.1 i.2))

omit [Finite H.RootType] [∀ k, Finite (H.ProperType k)] in
theorem tests_of_fits {g : Values X} (hf : RowFits H p I q g) : RowTests H p I q g := by
  intro k i j ht _ _ _
  refine ⟨fits_order H p I q hf k i j ht,?_⟩
  have hsym : H.Together (atRank H p k) (values I g j.1 j.2) (values I g i.1 i.2) := by
    cases p <;> (obtain ⟨r,hi,hj⟩ := ht; exact ⟨r,hj,hi⟩)
  exact fits_order H p I q hf k j i hsym

/-- Actual simultaneous placement is complete for one literal row query. -/
theorem place_witness {d : Nat} (ls : Fin d → Level (A := A))
    (hv : valid (d+1) (P.1 ++ P.2) = true)
    (done : List (Level (A := A))) (hb : ∀ r ∈ done, Before r p) (hprefix : ∀ i, ls i ∈ done)
    (extra : Input A)
    (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)
    (hP : Protected (done.map (config H)) P)
    (he : ∀ c ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) c)
    (g : Values X) (ht : RowTies H p I q g) (htest : RowTests H p I q g)
    (ho : OldMask I (mask H ls) g) (hl : RowLists I q g) :
    ∃ h : Values X, WithinValues H p g h ∧ RowFits H p I q h ∧
      OldMask I (mask H ls) h ∧ RowLists I q h := by
  obtain ⟨z,hm,hz,hw⟩ := native_place H (label I q) (centreLabel I q) (testedLabel I q)
    p (var_finite (I.1 ++ I.2)) (values I g) ht htest
  let h := reassemble I g z
  have hwithin := within_reassemble H p I q hm
  refine ⟨h,hwithin,?_,(oldMask_kept H p I ls (fun i => hb _ (hprefix i)) hwithin).mp ho,
    lists_kept H p I q P hv done hb extra hs hP he hm hl⟩
  intro a ha b hba
  let i := varOf (I.1 ++ I.2) a.1 a.2 ha
  let j := varOf (I.1 ++ I.2) b.1 b.2 hba
  have hi := reassemble_on I g z a.1 i
  have hj := reassemble_on I g z b.1 j
  change h a.1 a.2 = z a.1 i at hi
  change h b.1 b.2 = z b.1 j at hj
  rw [hi,hj]
  exact fits_of_orders H (label I q) p z hz hw ⟨a.1,i⟩ ⟨b.1,j⟩

/-- Exact semantic interface for base and strict queries, including temporary
    contractions that are literal child states of the original display. -/
theorem row_query_exact [∀ s, Nonempty (X s)] {d : Nat} (ls : Fin d → Level (A := A))
    (hv : valid (d+1) (P.1 ++ P.2) = true) (hI : valid (d+2) (I.1 ++ I.2) = true)
    (done : List (Level (A := A))) (hb : ∀ r ∈ done, Before r p) (hprefix : ∀ i, ls i ∈ done)
    (extra : Input A)
    (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)
    (hP : Protected (done.map (config H)) P)
    (he : ∀ c ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) c) :
    query q I ∈ StandardIndexedCertificate.problem (mask H (prepend p ls)) ↔ Nonempty (Sigma X) ∧
      ∃ g : Values X, RowTies H p I q g ∧ RowTests H p I q g ∧
        OldMask I (mask H ls) g ∧ RowLists I q g := by
  rw [query_exact H p I q ls hI]
  constructor
  · rintro ⟨hn,g,hf,ho,hl⟩
    exact ⟨hn,g,fun k i j hij => fits_tied H p I q hf k i j hij,tests_of_fits H p I q hf,ho,hl⟩
  · rintro ⟨hn,g,ht,htest,ho,hl⟩
    obtain ⟨h,_,hf,ho',hl'⟩ := place_witness H p I q P ls hv done hb hprefix extra hs hP he g ht htest ho hl
    exact ⟨hn,h,hf,ho',hl'⟩


/-- Literal child occurrences come from the original parent packet, provided
    the extra tests mention no fresh names (as in the actual separation query). -/
theorem child_origins {d : Nat} (extra : Input A)
    (hc : valid d (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
    (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
    (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I) :
    ∃ f : Name → Nat,
      I = StandardParentPartitionState.relabel (fun a => StandardRowStateSize.insertChild (f a) a)
        (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) ∧
      ∀ a ∈ occurrences I, ∃ b ∈ StandardParentQueries.occurrences P,
        a = (b.1,childHeader H p P f (StandardParentQueries.strip b.2)) := by
  obtain ⟨f,rfl,_⟩ := hs
  refine ⟨f,rfl,?_⟩
  intro a ha
  have hv := StandardDisplayPacket.compile_valid (levelScope H p) (levelComponent H p) d P extra hc
  change a ∈ StandardParentQueries.occurrences (StandardParentPartitionState.relabel (fun a => StandardRowStateSize.insertChild (f a) a)
    (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra)) at ha
  rw [StandardParentPartitionState.occurrences_relabel _ _ ((valid_iff _ _).mp hv).1] at ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  obtain ⟨c,hc',rfl⟩ := (StandardNativeWindowSemantics.compiled_tags H p P extra hc he b).mp hb
  exact ⟨c,hc',rfl⟩

/-- A positive common display is a genuine common chart, not merely a
    syntactic label. This uses the literal generated parent equality test. -/
theorem display_together {d : Nat} (hv : valid (d+1) (P.1 ++ P.2) = true)
    (extra : Input A)
    (hc : valid d (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
    (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
    (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)
    (g : Values X) (hg : All g I.2) (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (hpos : display a.2 ≠ 0) (hd : display a.2 = display b.2) :
    ∃ k : Component H p, H.Together (atRank H p k) (g a.1 a.2) (g b.1 b.2) := by
  obtain ⟨f,hI,ho⟩ := child_origins H p I P extra hc he hs
  obtain ⟨a',ha',rfl⟩ := ho a ha
  obtain ⟨b',hb',rfl⟩ := ho b hb
  rw [childHeader_display H p P d hv f a' ha',childHeader_display H p P d hv f b' hb'] at hd
  rw [childHeader_display H p P d hv f a' ha'] at hpos
  have hn : levelComponent H p a'.1 ≠ 0 := fun h => hpos ((StandardDisplayPacket.labelTag_zero _ _ _).mpr h)
  obtain ⟨_,hblock,hcomp⟩ := ((StandardDisplayPacket.labelTag_eq_iff _ _ _ _ ha' hb').mp hd).resolve_left
    (fun h => hn h.1)
  have hna : (levelScope H p).active a'.1 = true := levelComponent_active H p hn
  have hnb : (levelScope H p).active b'.1 = true := levelComponent_active H p (hcomp ▸ hn)
  let c := StandardParentQueries.testC (levelScope H p) true a' b'
  have hm : c ∈ StandardParentQueries.equalities (levelScope H p) P :=
    (StandardParentQueries.equalities_mem _ _ _).mpr ⟨a',ha',b',hb',
      (StandardParentQueries.imposed_iff _ _ _).mpr ⟨hna,hnb,hblock⟩,rfl⟩
  have hmem : c.relabel (childHeader H p P f) ∈ I.2 := by
    rw [hI]
    have hp := StandardDisplayPacket.hard_contains (levelScope H p) (levelComponent H p) P extra c
      (List.mem_append_left _ (List.mem_append_right _ hm))
    refine List.mem_map.mpr ⟨_,hp,?_⟩
    simp [Constraint.relabel,List.map_map,Function.comp_def,childHeader,StandardNativeWindowSemantics.headerName]
  let z : Values X := fun s n => g s (childHeader H p P f n)
  have htest := (holds_relabel (childHeader H p P f) z g c (fun _ _ => rfl)).mp (hg _ hmem)
  have hp := (StandardParentQueries.testC_true (levelScope H p) z a' b' hna hnb).mp htest
  change (levelChart H p).value a'.1 (z a'.1 (StandardParentQueries.strip a'.2)) =
    (levelChart H p).value b'.1 (z b'.1 (StandardParentQueries.strip b'.2)) at hp
  obtain ⟨r,hr⟩ := parent_exists (levelChart H p) (full_edge_transitive hom)
    ((active_iff _ _ _).mp hna) (z a'.1 (StandardParentQueries.strip a'.2))
  have hpar : SameParent (levelChart H p) (z a'.1 (StandardParentQueries.strip a'.2)) (z b'.1 (StandardParentQueries.strip b'.2)) :=
    ⟨r,hr,hp.symm.trans hr⟩
  obtain ⟨k,hk,ht⟩ := (levelTogether_iff H p _ _).mpr ⟨hpar,hn,hcomp⟩
  cases hk
  obtain ⟨j,hj⟩ := rankLevel_exists H k
  exact ⟨j,by rw [hj]; exact ht⟩

end Native
end NspFormalization.StandardNativeRowCompleteness
