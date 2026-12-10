import NspFormalization.StandardWeakStarCompiler
import NspFormalization.StandardNativeWeakRowSemantics

namespace NspFormalization.StandardNativeStarRowCompleteness

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowSemantics StandardNativeRowCompleteness StandardNativeRowAtlas
open StandardNativeWeakRowSemantics (renamed renamed_mem lift_values WeakTies WeakTests ties_transfer tests_transfer old_transfer opened_relabel)
open StandardWeakRowQuery (Request contract relabelName finalName guard)
open StandardWeakStarCompiler (starRow hardC old_open_implies_star_open)
open StandardParentQueries (Values Holds All Annotated)
open StandardIndexedCertificate (varOf var_finite Mask left_mem right_mem)
open StandardProtectedLevelMotion (WithinValues config keeps_parent_tests)
open StandardWindowAudit (Protected ProtectedRel protected_all)
open StandardRowStateSize (ChildState)
open HierarchicalProjectionReadout BinaryExtraction Cslib.Complexity
open Cslib.Logic.PL hiding occurrences

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Lists
variable (r : Request A)

def StarLists (g : Values X) : Prop :=
  (∀ c ∈ r.2.1, opened (starRow r) (c.scope.headD (0,[])) (c.scope.tail.headD (0,[])) = true ∨ Holds g c) ∧
  All g r.2.2

/-- The selected source list is determined before contracting the names. -/
def ContractedLists (g : Values X) : Prop :=
  (∀ c ∈ r.2.1, opened (starRow r) (c.scope.headD (0,[])) (c.scope.tail.headD (0,[])) = true ∨
    Holds g (c.relabel (relabelName r))) ∧ All g (contract r).2

theorem lists_transfer (g h : Values X)
    (ha : ∀ a ∈ occurrences r.2, h a.1 (relabelName r a.2) = g a.1 a.2) :
    ContractedLists r h ↔ StarLists r g := by
  have each (c : InConstraint A) (hc : c ∈ r.2.1 ++ r.2.2) :=
    holds_relabel (relabelName r) g h c (fun a hm => ha a (List.mem_flatMap.mpr ⟨c,hc,hm⟩))
  change (_ ∧ All h (r.2.2.map (Constraint.relabel (relabelName r)))) ↔ StarLists r g
  constructor <;> rintro ⟨hs,hh⟩
  · exact ⟨fun c hc => (hs c hc).imp_right ((each c (List.mem_append_left _ hc)).mp),
      fun c hc => (each c (List.mem_append_right _ hc)).mp (hh _ (List.mem_map.mpr ⟨c,hc,rfl⟩))⟩
  · refine ⟨fun c hc => (hs c hc).imp_right ((each c (List.mem_append_left _ hc)).mpr),?_⟩
    intro c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    exact (each b (List.mem_append_right _ hb)).mpr (hh b hb)

theorem kept_old [DecidableEq S] (n : Nat) (hg : guard r = true)
    (hv : valid (n+2) (r.2.1 ++ r.2.2) = true) (c : InConstraint A) (hc : c ∈ r.2.1)
    (ho : opened (starRow r) (c.scope.headD (0,[])) (c.scope.tail.headD (0,[])) = false) :
    opened r.1.1 ((c.relabel (relabelName r)).scope.headD (0,[]))
      ((c.relabel (relabelName r)).scope.tail.headD (0,[])) = false := by
  have hw := ((valid_iff _ _).mp hv).1 c (List.mem_append_left _ hc)
  rcases c with ⟨rel,names⟩
  cases rel with
  | inl s =>
    rcases names with _ | ⟨a,_ | ⟨b,bs⟩⟩
    · simp [StandardNetwork.arity] at hw
    · simp [Constraint.relabel,opened,inter,display]
    · simp [StandardNetwork.arity] at hw
  | inr rel =>
    obtain ⟨s,t,L⟩ := rel
    rcases names with _ | ⟨a,_ | ⟨b,_ | ⟨z,zs⟩⟩⟩
    · simp [StandardNetwork.arity] at hw
    · simp [StandardNetwork.arity] at hw
    · change opened r.1.1 (relabelName r a) (relabelName r b) = false
      apply Bool.eq_false_of_not_eq_true
      intro he
      have hx := left_mem (List.mem_append_left r.2.2 hc)
      have hy := right_mem (List.mem_append_left r.2.2 hc)
      have hh := old_open_implies_star_open n r hg hv (s,a) (t,b) hx hy he
      change opened (starRow r) a b = false at ho
      rw [ho] at hh
      contradiction
    · simp [StandardNetwork.arity] at hw

/-- Transfer the selected lists through the final index renaming, without
    identifying any variable values in the contracted packet. -/
theorem final_lists (h z : Values X)
    (hw : (r.2.1 ++ r.2.2).WellFormed (StandardNetwork.arity A))
    (ha : ∀ a ∈ occurrences (contract r), z a.1 (rename r.1.1 (occurrences (contract r)) a.2) = h a.1 a.2) :
    ((∀ c ∈ r.2.1, opened (starRow r) (c.scope.headD (0,[])) (c.scope.tail.headD (0,[])) = true ∨
      Holds z (hardC r c)) ∧ (∀ c ∈ r.2.2, Holds z (hardC r c))) ↔ ContractedLists r h := by
  have each (c : InConstraint A) (hc : c ∈ r.2.1 ++ r.2.2) :
      Holds z (hardC r c) ↔ Holds h (c.relabel (relabelName r)) := by
    let g : Values X := fun s a => h s (relabelName r a)
    have he := holds_relabel (finalName r) g z c (fun a hm =>
      ha (renamed r a) (renamed_mem r hw a (List.mem_flatMap.mpr ⟨c,hc,hm⟩)))
    exact he.trans ((holds_relabel (relabelName r) g h c (fun _ _ => rfl)).symm)
  change _ ↔ (_ ∧ All h (r.2.2.map (Constraint.relabel (relabelName r))))
  constructor <;> rintro ⟨hs,hh⟩
  · refine ⟨fun c hc => (hs c hc).imp_right ((each c (List.mem_append_left _ hc)).mp),?_⟩
    intro c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    exact (each b (List.mem_append_right _ hb)).mp (hh b hb)
  · exact ⟨fun c hc => (hs c hc).imp_right ((each c (List.mem_append_left _ hc)).mpr),
      fun c hc => (each c (List.mem_append_right _ hc)).mpr (hh _ (List.mem_map.mpr ⟨c,hc,rfl⟩))⟩

/-- The literal original-centre spoke lists for one target, in both
    directions and on all variables of the two blocks. -/
def SpokeLists (I : Packet A) (d c x : Nat) (g : Values X) : Prop :=
  ∀ b ∈ I.1, selected (d,c,true,[x]) (b.scope.headD (0,[]))
    (b.scope.tail.headD (0,[])) = true → Holds g b

@[simp] theorem base_open (a b : Name) : opened baseRow a b = inter a b := by
  simp [opened,selected,centre,target,inDisplay,baseRow]

theorem selected_split (r : Request A) (a b : Name) : selected (starRow r) a b = true ↔
    ∃ x ∈ r.1.2 ++ r.1.1.2.2.2, selected (r.1.1.1,r.1.1.2.1,true,[x]) a b = true := by
  simp only [selected_iff,StandardWeakStarCompiler.star_display,StandardWeakStarCompiler.star_centre,
    StandardWeakStarCompiler.star_targets,List.mem_singleton]
  constructor
  · rintro ⟨hp,ha,hb,hc⟩
    rcases hc with ⟨hc,hm⟩ | ⟨hc,hm⟩
    · exact ⟨child b,hm,hp,ha,hb,Or.inl ⟨hc,rfl⟩⟩
    · exact ⟨child a,hm,hp,ha,hb,Or.inr ⟨hc,rfl⟩⟩
  · rintro ⟨x,hm,hp,ha,hb,hc⟩
    rcases hc with ⟨hc,he⟩ | ⟨hc,he⟩
    · exact ⟨hp,ha,hb,Or.inl ⟨hc,he.symm ▸ hm⟩⟩
    · exact ⟨hp,ha,hb,Or.inr ⟨hc,he.symm ▸ hm⟩⟩

/-- The list part of a weak test is exactly the base plus the original
    centre's spokes to the tied and strict targets. No lists among other
    distinct old child blocks are added. -/
theorem starLists_iff (r : Request A) (g : Values X) : StarLists r g ↔
    RowLists r.2 baseRow g ∧
      (∀ x ∈ r.1.2, SpokeLists r.2 r.1.1.1 r.1.1.2.1 x g) ∧
      (∀ x ∈ r.1.1.2.2.2, SpokeLists r.2 r.1.1.1 r.1.1.2.1 x g) := by
  constructor
  · intro h
    have each (x : Nat) (hx : x ∈ r.1.2 ++ r.1.1.2.2.2) : SpokeLists r.2 r.1.1.1 r.1.1.2.1 x g := by
      intro c hc hs
      have hs' := (selected_split r _ _).mpr ⟨x,hx,hs⟩
      exact (h.1 c hc).resolve_left (fun ho => by
        have hn := ((opened_iff _ _ _).mp ho).2
        rw [hs'] at hn
        contradiction)
    refine ⟨⟨?_,h.2⟩,fun x hx => each x (List.mem_append_left _ hx),fun x hx => each x (List.mem_append_right _ hx)⟩
    intro c hc
    rcases h.1 c hc with ho | hh
    · exact Or.inl (by rw [base_open]; exact ((opened_iff _ _ _).mp ho).1)
    · exact Or.inr hh
  · rintro ⟨hb,hC,hT⟩
    refine ⟨?_,hb.2⟩
    intro c hc
    by_cases h : opened (starRow r) (c.scope.headD (0,[])) (c.scope.tail.headD (0,[])) = true
    · exact Or.inl h
    · apply Or.inr
      rcases (StandardWeakStarCompiler.retained_iff r _ _).mp (Bool.eq_false_of_not_eq_true h) with hi | hs
      · exact (hb.1 c hc).resolve_left (by rw [base_open,hi]; decide)
      · obtain ⟨x,hx,hsel⟩ := (selected_split r _ _).mp hs
        rcases List.mem_append.mp hx with hx | hx
        · exact hC x hx c hc hsel
        · exact hT x hx c hc hsel

end Lists
section Native
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A)) (r : Request A)

/-- The corrected compiler has exactly the contracted comparisons and the
    original star lists, prior to the geometric placement argument. -/
theorem compiled_exact [∀ s, Nonempty (X s)] {d : Nat} (ls : Fin d → Level (A := A))
    (hv : valid (d+2) (r.2.1 ++ r.2.2) = true) :
    StandardWeakStarCompiler.query r ∈ StandardIndexedCertificate.problem (mask H (prepend p ls)) ↔
      Nonempty (Sigma X) ∧ ∃ g : Values X, RowFits H p (contract r) r.1.1 g ∧
        OldMask (contract r) (mask H ls) g ∧ ContractedLists r g := by
  have hw := ((valid_iff _ _).mp hv).1
  have hc := StandardWeakRowQuery.contract_valid d r hv
  rw [StandardWeakStarCompiler.native_query _ r hv]
  change (Nonempty (Sigma X) ∧ ∃ z : Values X,
    Annotated (mask H (prepend p ls)) z (StandardRowQueries.query r.1.1 (contract r)) ∧ _) ↔ _
  constructor
  · rintro ⟨hn,z,hannot,hl⟩
    let g : Values X := fun s a => z s (rename r.1.1 (occurrences (contract r)) a)
    have he : ∀ a ∈ occurrences (contract r), z a.1 (rename r.1.1 (occurrences (contract r)) a.2) = g a.1 a.2 :=
      fun _ _ => rfl
    obtain ⟨hf,ho⟩ := (annotation_transfer H p (contract r) r.1.1 ls hc g z he).mp hannot
    exact ⟨hn,g,hf,ho,(final_lists r g z hw he).mp hl⟩
  · rintro ⟨hn,g,hf,ho,hl⟩
    classical
    let I := contract r
    let q := r.1.1
    let z : Values X := fun s a => if he : ∃ i : RowVar I s, rename q (occurrences I) i.down.val = a then
      g s (Classical.choose he).down.val else g s a
    have he (a : Tag S) (ha : a ∈ occurrences I) : z a.1 (rename q (occurrences I) a.2) = g a.1 a.2 := by
      let hex : ∃ i : RowVar I a.1, rename q (occurrences I) i.down.val = rename q (occurrences I) a.2 :=
        ⟨varOf _ a.1 a.2 ha,rfl⟩
      change (if h' : ∃ i : RowVar I a.1, rename q (occurrences I) i.down.val = rename q (occurrences I) a.2 then
        g a.1 (Classical.choose h').down.val else g a.1 (rename q (occurrences I) a.2)) = _
      rw [dite_eq_left hex]
      have hn' := congrArg Prod.fst (Classical.choose_spec hex)
      simp only [rename_name] at hn'
      have eq := ((valid_iff _ _).mp hc).2.2 (a.1,(Classical.choose hex).down.val)
        (Classical.choose hex).down.property a ha hn'
      exact congrArg (g a.1) (congrArg Prod.snd eq)
    exact ⟨hn,z,(annotation_transfer H p I q ls hc g z he).mpr ⟨hf,ho⟩,(final_lists r g z hw he).mpr hl⟩

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
attribute [local instance] SafeBandCorrespondence.Atlas.order

/-- A single actual row movement preserves precisely the retained star lists;
    it need not satisfy the additional lists of the previous compiler. -/
theorem place_star {d : Nat} (ls : Fin d → Level (A := A)) (P : Packet A)
    (hv : valid (d+1) (P.1 ++ P.2) = true) (hI : valid (d+2) (r.2.1 ++ r.2.2) = true)
    (hg : guard r = true)
    (done : List (Level (A := A))) (hb : ∀ t ∈ done, Before t p) (hprefix : ∀ i, ls i ∈ done)
    (extra : Input A)
    (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) r.2)
    (hP : Protected (done.map (config H)) P)
    (he : ∀ c ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) c)
    (g : Values X) (ht : RowTies H p (contract r) r.1.1 g) (htest : RowTests H p (contract r) r.1.1 g)
    (ho : OldMask (contract r) (mask H ls) g) (hl : ContractedLists r g) :
    ∃ h : Values X, WithinValues H p g h ∧ RowFits H p (contract r) r.1.1 h ∧
      OldMask (contract r) (mask H ls) h ∧ ContractedLists r h := by
  let I := contract r
  let q := r.1.1
  have hs' : ChildState _ I := StandardRowStateSize.merge_state _ _ hs _ _
  obtain ⟨z,hm,hz,hw⟩ := native_place H (label I q) (centreLabel I q) (testedLabel I q)
    p (var_finite (I.1 ++ I.2)) (values I g) ht htest
  let h := reassemble I g z
  have hwithin := within_reassemble H p I q hm
  have hhard := (protected_all _ (keeps_parent_tests H done hb hwithin) I
      (protected_child H p P done extra I hs' hP he)).mp hl.2
  refine ⟨h,hwithin,?_,(oldMask_kept H p I ls (fun i => hb _ (hprefix i)) hwithin).mp ho,?_,hhard⟩
  · intro a ha b hba
    let i := varOf (I.1 ++ I.2) a.1 a.2 ha
    let j := varOf (I.1 ++ I.2) b.1 b.2 hba
    have hi := reassemble_on I g z a.1 i
    have hj := reassemble_on I g z b.1 j
    change h a.1 a.2 = z a.1 i at hi
    change h b.1 b.2 = z b.1 j at hj
    rw [hi,hj]
    exact fits_of_orders H (label I q) p z hz hw ⟨a.1,i⟩ ⟨b.1,j⟩
  · intro c hc
    by_cases hopen : opened (starRow r) (c.scope.headD (0,[])) (c.scope.tail.headD (0,[])) = true
    · exact Or.inl hopen
    · have hkeep := kept_old r d hg hI c hc (Bool.eq_false_of_not_eq_true hopen)
      have hc' : c.relabel (relabelName r) ∈ I.1 := List.mem_map.mpr ⟨c,hc,rfl⟩
      exact Or.inr (source_kept H p I q P hv extra hs' hm _ hc' hkeep ((hl.1 c hc).resolve_left hopen))

/-- Exact corrected weak witness on the uncontracted child occurrences. -/
def StarWitness {d : Nat} (ls : Fin d → Level (A := A)) (g : Values X) : Prop :=
  WeakTies H p r g ∧ WeakTests H p r g ∧ OldMask r.2 (mask H ls) g ∧ StarLists r g

variable [∀ s, Nonempty (X s)]

/-- Actual geometry completes the original-centre star test, with no
    retained noncentre spokes beyond those of the original base. -/
theorem star_query_exact {d : Nat} (ls : Fin d → Level (A := A)) (P : Packet A)
    (hv : valid (d+1) (P.1 ++ P.2) = true) (hI : valid (d+2) (r.2.1 ++ r.2.2) = true)
    (hg : guard r = true)
    (done : List (Level (A := A))) (hb : ∀ t ∈ done, Before t p) (hprefix : ∀ i, ls i ∈ done)
    (extra : Input A)
    (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) r.2)
    (hP : Protected (done.map (config H)) P)
    (he : ∀ c ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) c) :
    StandardWeakStarCompiler.query r ∈ StandardIndexedCertificate.problem (mask H (prepend p ls)) ↔
      Nonempty (Sigma X) ∧ ∃ g : Values X, StarWitness H p r ls g := by
  have hw := ((valid_iff _ _).mp hI).1
  rw [compiled_exact H p r ls hI]
  constructor
  · rintro ⟨hn,h,hf,ho,hl⟩
    let g : Values X := fun s a => h s (relabelName r a)
    have ha : ∀ a ∈ occurrences r.2, h a.1 (relabelName r a.2) = g a.1 a.2 := fun _ _ => rfl
    have ht : RowTies H p (contract r) r.1.1 h := fun k i j hij => fits_tied H p _ _ hf k i j hij
    exact ⟨hn,g,(ties_transfer H p r d hg hI g h ha).mp ht,
      (tests_transfer H p r d hg hI g h ha).mp (tests_of_fits H p _ _ hf),
      (old_transfer r _ g h hw ha).mp ho,(lists_transfer r g h ha).mp hl⟩
  · rintro ⟨hn,g,ht,hT,ho,hl⟩
    obtain ⟨h,ha⟩ := lift_values r d hI g
    obtain ⟨z,_,hf,ho',hl'⟩ := place_star H p r ls P hv hI hg done hb hprefix extra hs hP he h
      ((ties_transfer H p r d hg hI g h ha).mpr ht) ((tests_transfer H p r d hg hI g h ha).mpr hT)
      ((old_transfer r _ g h hw ha).mpr ho) ((lists_transfer r g h ha).mpr hl)
    exact ⟨hn,z,hf,ho',hl'⟩

end Native

end NspFormalization.StandardNativeStarRowCompleteness
