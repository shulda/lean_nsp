import NspFormalization.StandardNativeRowCompleteness
import NspFormalization.StandardWeakRowQuery

namespace NspFormalization.StandardNativeWeakRowSemantics

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowSemantics StandardNativeRowCompleteness
open StandardParentQueries (Values Holds All)
open StandardIndexedCertificate (varOf Mask)
open StandardWeakRowQuery (Request group contract relabelName newIndex guard)
open StandardWindowAudit (Protected ProtectedRel)
open StandardProtectedLevelMotion (config)
open StandardRowStateSize (ChildState)
open HierarchicalProjectionReadout BinaryExtraction Cslib.Complexity
open Cslib.Logic.PL hiding occurrences

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Relabel
variable (r : Request A)

def renamed (a : Tag S) : Tag S := (a.1,relabelName r a.2)

theorem renamed_mem (hw : (r.2.1 ++ r.2.2).WellFormed (StandardNetwork.arity A))
    (a : Tag S) (ha : a ∈ occurrences r.2) : renamed r a ∈ occurrences (contract r) := by
  rw [StandardWeakRowQuery.contract_occurrences r hw]
  exact List.mem_map.mpr ⟨a,ha,rfl⟩

/-- Contraction changes the child block, not the identity of a variable. -/
theorem lift_values [DecidableEq S] (n : Nat) (hv : valid (n+2) (r.2.1 ++ r.2.2) = true)
    (g : Values X) : ∃ h : Values X, ∀ a ∈ occurrences r.2,
      h a.1 (relabelName r a.2) = g a.1 a.2 := by
  classical
  let h : Values X := fun s a => if he : ∃ i : RowVar r.2 s, relabelName r i.down.val = a then
    g s (Classical.choose he).down.val else g s a
  refine ⟨h,?_⟩
  intro a ha
  let hex : ∃ i : RowVar r.2 a.1, relabelName r i.down.val = relabelName r a.2 :=
    ⟨varOf _ a.1 a.2 ha,rfl⟩
  change (if h' : ∃ i : RowVar r.2 a.1, relabelName r i.down.val = relabelName r a.2 then
    g a.1 (Classical.choose h').down.val else g a.1 (relabelName r a.2)) = _
  rw [dite_eq_left hex]
  have he := congrArg Prod.fst (Classical.choose_spec hex)
  simp only [StandardWeakRowQuery.relabel_id] at he
  have eq := ((valid_iff _ _).mp hv).2.2 (a.1,(Classical.choose hex).down.val)
    (Classical.choose hex).down.property a ha he
  exact congrArg (g a.1) (congrArg Prod.snd eq)

/-- Retained source constraints, evaluated on the *original* names. -/
def WeakLists (g : Values X) : Prop :=
  (∀ c ∈ r.2.1, opened r.1.1 (relabelName r (c.scope.headD (0,[])))
    (relabelName r (c.scope.tail.headD (0,[]))) = true ∨ Holds g c) ∧ All g r.2.2

theorem opened_relabel (c : InConstraint A) :
    opened r.1.1 ((c.relabel (relabelName r)).scope.headD (0,[]))
      ((c.relabel (relabelName r)).scope.tail.headD (0,[])) =
    opened r.1.1 (relabelName r (c.scope.headD (0,[]))) (relabelName r (c.scope.tail.headD (0,[]))) := by
  rcases c with ⟨rel,l⟩
  cases l with
  | nil => rfl
  | cons a t => cases t <;> rfl

theorem lists_transfer (g h : Values X)
    (ha : ∀ a ∈ occurrences r.2, h a.1 (relabelName r a.2) = g a.1 a.2) :
    RowLists (contract r) r.1.1 h ↔ WeakLists r g := by
  have each (c : InConstraint A) (hc : c ∈ r.2.1 ++ r.2.2) :
      Holds h (c.relabel (relabelName r)) ↔ Holds g c :=
    holds_relabel _ g h c (fun a hm => ha a (List.mem_flatMap.mpr ⟨c,hc,hm⟩))
  change ( (∀ c ∈ r.2.1.map (Constraint.relabel (relabelName r)),
      opened r.1.1 (c.scope.headD (0,[])) (c.scope.tail.headD (0,[])) = true ∨ Holds h c) ∧
      All h (r.2.2.map (Constraint.relabel (relabelName r)))) ↔ WeakLists r g
  constructor
  · rintro ⟨hs,hh⟩
    refine ⟨?_,?_⟩
    · intro c hc
      have hm := hs _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
      rw [opened_relabel r c] at hm
      exact hm.imp_right ((each c (List.mem_append_left _ hc)).mp)
    · intro c hc
      exact (each c (List.mem_append_right _ hc)).mp (hh _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
  · rintro ⟨hs,hh⟩
    refine ⟨?_,?_⟩
    · intro c hc
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
      rw [opened_relabel r b]
      exact (hs b hb).imp_right ((each b (List.mem_append_left _ hb)).mpr)
    · intro c hc
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
      exact (each b (List.mem_append_right _ hb)).mpr (hh b hb)

theorem old_transfer {d : Nat} (M : Mask A d) (g h : Values X)
    (hw : (r.2.1 ++ r.2.2).WellFormed (StandardNetwork.arity A))
    (ha : ∀ a ∈ occurrences r.2, h a.1 (relabelName r a.2) = g a.1 a.2) :
    OldMask (contract r) M h ↔ OldMask r.2 M g := by
  constructor
  · intro hm a ha' b hb'
    have he := hm (renamed r a) (renamed_mem r hw a ha') (renamed r b) (renamed_mem r hw b hb')
    simpa only [renamed,StandardWeakRowQuery.relabel_old,ha a ha',ha b hb'] using he
  · intro hm a ha' b hb'
    rw [StandardWeakRowQuery.contract_occurrences r hw] at ha' hb'
    obtain ⟨a',ha'',rfl⟩ := List.mem_map.mp ha'
    obtain ⟨b',hb'',rfl⟩ := List.mem_map.mp hb'
    simpa only [StandardWeakRowQuery.relabel_old,ha a' ha'',ha b' hb''] using hm a' ha'' b' hb''

end Relabel

section Native
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A)) (r : Request A)

/-- Equal labels and the temporary centre group are tied on the original
    occurrences.  The implication is harmless for nonparticipating sorts. -/
def WeakTies (g : Values X) : Prop :=
  ∀ k : Component H p, ∀ a ∈ occurrences r.2, ∀ b ∈ occurrences r.2,
    display a.2 = display b.2 →
    (child a.2 = child b.2 ∨ (display a.2 = r.1.1.1 ∧ child a.2 ∈ group r ∧ child b.2 ∈ group r)) →
    ¬ H.Strict (atRank H p k) (g a.1 a.2) (g b.1 b.2)

/-- Strict spokes from every temporary centre member to every tested target. -/
def WeakTests (g : Values X) : Prop :=
  ∀ k : Component H p, ∀ a ∈ occurrences r.2, ∀ b ∈ occurrences r.2,
    H.Together (atRank H p k) (g a.1 a.2) (g b.1 b.2) →
    display a.2 = r.1.1.1 → display b.2 = r.1.1.1 →
    child a.2 ∈ group r → child b.2 ∈ r.1.1.2.2.2 →
    if r.1.1.2.2.1 then H.Oriented (atRank H p k) (g a.1 a.2) (g b.1 b.2)
      else H.Oriented (atRank H p k) (g b.1 b.2) (g a.1 a.2)

theorem ties_transfer (n : Nat) (hg : guard r = true)
    (hv : valid (n+2) (r.2.1 ++ r.2.2) = true) (g h : Values X)
    (ha : ∀ a ∈ occurrences r.2, h a.1 (relabelName r a.2) = g a.1 a.2) :
    RowTies H p (contract r) r.1.1 h ↔ WeakTies H p r g := by
  have hw := ((valid_iff _ _).mp hv).1
  constructor
  · intro ht k a ham b hbm hd he
    let i : Sigma (RowVar (contract r)) := ⟨a.1,varOf _ a.1 (relabelName r a.2) (renamed_mem r hw a ham)⟩
    let j : Sigma (RowVar (contract r)) := ⟨b.1,varOf _ b.1 (relabelName r b.2) (renamed_mem r hw b hbm)⟩
    have eq : label (contract r) r.1.1 i = label (contract r) r.1.1 j := by
      apply Fin.ext
      exact (StandardWeakRowQuery.index_eq_iff n r hg hv a b ham hbm).mpr ⟨hd,he⟩
    have hz := ht k i j eq
    change ¬ H.Strict (atRank H p k) (h a.1 (relabelName r a.2)) (h b.1 (relabelName r b.2)) at hz
    simpa only [ha a ham,ha b hbm] using hz
  · intro ht k i j he
    have hi := tag_mem (contract r) i
    have hj := tag_mem (contract r) j
    rw [StandardWeakRowQuery.contract_occurrences r hw] at hi hj
    obtain ⟨a,ham,ea⟩ := List.mem_map.mp hi
    obtain ⟨b,hbm,eb⟩ := List.mem_map.mp hj
    have eq : newIndex r a.2 = newIndex r b.2 := by
      have e := congrArg Fin.val he
      change index r.1.1 (occurrences (contract r)) (tag (contract r) i).2 =
        index r.1.1 (occurrences (contract r)) (tag (contract r) j).2 at e
      simpa only [newIndex,← ea,← eb] using e
    obtain ⟨hd,hc⟩ := (StandardWeakRowQuery.index_eq_iff n r hg hv a b ham hbm).mp eq
    have hz := ht k a ham b hbm hd hc
    change ¬ H.Strict (atRank H p k) (h (tag (contract r) i).1 (tag (contract r) i).2)
      (h (tag (contract r) j).1 (tag (contract r) j).2)
    rw [← ea,← eb,ha a ham,ha b hbm]
    exact hz

/-- The selected indices are read on the original occurrences, with the
    centre extended exactly by the temporary group. -/
theorem tests_transfer (n : Nat) (hg : guard r = true)
    (hv : valid (n+2) (r.2.1 ++ r.2.2) = true) (g h : Values X)
    (ha : ∀ a ∈ occurrences r.2, h a.1 (relabelName r a.2) = g a.1 a.2) :
    RowTests H p (contract r) r.1.1 h ↔ WeakTests H p r g := by
  have hw := ((valid_iff _ _).mp hv).1
  constructor
  · intro ht k a ham b hbm hT hd he hc hs
    let i : Sigma (RowVar (contract r)) := ⟨a.1,varOf _ a.1 (relabelName r a.2) (renamed_mem r hw a ham)⟩
    let j : Sigma (RowVar (contract r)) := ⟨b.1,varOf _ b.1 (relabelName r b.2) (renamed_mem r hw b hbm)⟩
    have hi : centreLabel (contract r) r.1.1 = some (label (contract r) r.1.1 i) :=
      (centre_label_iff _ _ _).mpr ((StandardWeakRowQuery.contracted_centre r hg _
        (StandardRowState.tail_ne_nil_of_valid n r.2 hv a ham)).mpr ⟨hd,hc⟩)
    have hj : testedLabel (contract r) r.1.1 (label (contract r) r.1.1 j) :=
      (tested_label_iff _ _ _).mpr ((StandardWeakRowQuery.contracted_target r hg _
        (StandardRowState.tail_ne_nil_of_valid n r.2 hv b hbm)).mpr ⟨he,hs⟩)
    have hn : label (contract r) r.1.1 i ≠ label (contract r) r.1.1 j := by
      intro eq
      have ee : newIndex r a.2 = newIndex r b.2 := congrArg Fin.val eq
      have ec := ((StandardWeakRowQuery.index_eq_iff n r hg hv a b ham hbm).mp ee).2
      have hbg := ((StandardWeakRowQuery.guard_iff r).mp hg).2.2.2 _ hs
      exact hbg (ec.elim (fun e => e ▸ hc) (fun e => e.2.2))
    have ht' : H.Together (atRank H p k) (values (contract r) h i.1 i.2) (values (contract r) h j.1 j.2) := by
      change H.Together (atRank H p k) (h a.1 (relabelName r a.2)) (h b.1 (relabelName r b.2))
      rw [ha a ham,ha b hbm]
      exact hT
    have hor := ht k i j ht' hi hj hn
    have hord := row_label_order (contract r) r.1.1 i j hi hj hn
    cases e : r.1.1.2.2.1
    · simp [e] at hord ⊢
      have h' := hor.2 hord
      change H.Oriented (atRank H p k) (h b.1 (relabelName r b.2)) (h a.1 (relabelName r a.2)) at h'
      simpa only [ha a ham,ha b hbm] using h'
    · simp [e] at hord ⊢
      have h' := hor.1 hord
      change H.Oriented (atRank H p k) (h a.1 (relabelName r a.2)) (h b.1 (relabelName r b.2)) at h'
      simpa only [ha a ham,ha b hbm] using h'
  · intro ht k i j hT hi hj hn
    have ham := tag_mem (contract r) i
    have hbm := tag_mem (contract r) j
    rw [StandardWeakRowQuery.contract_occurrences r hw] at ham hbm
    obtain ⟨a,ha',ea⟩ := List.mem_map.mp ham
    obtain ⟨b,hb',eb⟩ := List.mem_map.mp hbm
    have hc := (centre_label_iff _ _ _).mp hi
    have hs := (tested_label_iff _ _ _).mp hj
    rw [← ea] at hc
    rw [← eb] at hs
    obtain ⟨hd,hcg⟩ := (StandardWeakRowQuery.contracted_centre r hg _
      (StandardRowState.tail_ne_nil_of_valid n r.2 hv a ha')).mp hc
    obtain ⟨he,hst⟩ := (StandardWeakRowQuery.contracted_target r hg _
      (StandardRowState.tail_ne_nil_of_valid n r.2 hv b hb')).mp hs
    have hT' : H.Together (atRank H p k) (g a.1 a.2) (g b.1 b.2) := by
      change H.Together (atRank H p k) (h (tag (contract r) i).1 (tag (contract r) i).2)
        (h (tag (contract r) j).1 (tag (contract r) j).2) at hT
      rw [← ea,← eb,ha a ha',ha b hb'] at hT
      exact hT
    have hor := ht k a ha' b hb' hT' hd he hcg hst
    have hord := row_label_order (contract r) r.1.1 i j hi hj hn
    cases e : r.1.1.2.2.1
    · simp [e] at hor hord
      refine ⟨fun hlt => (lt_asymm hlt hord).elim,fun _ => ?_⟩
      change H.Oriented (atRank H p k) (h (tag (contract r) j).1 (tag (contract r) j).2)
        (h (tag (contract r) i).1 (tag (contract r) i).2)
      rw [← ea,← eb,ha a ha',ha b hb']
      exact hor
    · simp [e] at hor hord
      refine ⟨fun _ => ?_,fun hlt => (lt_asymm hlt hord).elim⟩
      change H.Oriented (atRank H p k) (h (tag (contract r) i).1 (tag (contract r) i).2)
        (h (tag (contract r) j).1 (tag (contract r) j).2)
      rw [← ea,← eb,ha a ha',ha b hb']
      exact hor

/-- The semantic content of one legal weak query on the unchanged child
    packet.  The temporary group is local to this query. -/
def WeakWitness {d : Nat} (ls : Fin d → Level (A := A)) (g : Values X) : Prop :=
  WeakTies H p r g ∧ WeakTests H p r g ∧ OldMask r.2 (mask H ls) g ∧ WeakLists r g

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable [∀ s, Nonempty (X s)]

/-- Actual weak-query feasibility, expressed on original variables, not on
    a fictitious quotient of their values. -/
theorem weak_query_exact {d : Nat} (ls : Fin d → Level (A := A)) (P : Packet A)
    (hv : valid (d+1) (P.1 ++ P.2) = true) (hI : valid (d+2) (r.2.1 ++ r.2.2) = true)
    (hg : guard r = true)
    (done : List (Level (A := A))) (hb : ∀ t ∈ done, Before t p) (hprefix : ∀ i, ls i ∈ done)
    (extra : Input A)
    (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) r.2)
    (hP : Protected (done.map (config H)) P)
    (he : ∀ c ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) c) :
    StandardWeakRowQuery.query r ∈ StandardIndexedCertificate.problem (mask H (prepend p ls)) ↔
      Nonempty (Sigma X) ∧ ∃ g : Values X, WeakWitness H p r ls g := by
  have hw := ((valid_iff _ _).mp hI).1
  have hs' : ChildState _ (contract r) := StandardRowStateSize.merge_state _ _ hs _ _
  change StandardRowQueries.query r.1.1 (contract r) ∈ _ ↔ _
  rw [row_query_exact H p (contract r) r.1.1 P ls hv (StandardWeakRowQuery.contract_valid d r hI)
    done hb hprefix extra hs' hP he]
  constructor
  · rintro ⟨hn,h,ht,hT,ho,hl⟩
    let g : Values X := fun s a => h s (relabelName r a)
    have ha : ∀ a ∈ occurrences r.2, h a.1 (relabelName r a.2) = g a.1 a.2 := fun _ _ => rfl
    exact ⟨hn,g,(ties_transfer H p r d hg hI g h ha).mp ht,
      (tests_transfer H p r d hg hI g h ha).mp hT,
      (old_transfer r _ g h hw ha).mp ho,(lists_transfer r g h ha).mp hl⟩
  · rintro ⟨hn,g,ht,hT,ho,hl⟩
    obtain ⟨h,ha⟩ := lift_values r d hI g
    exact ⟨hn,h,(ties_transfer H p r d hg hI g h ha).mpr ht,
      (tests_transfer H p r d hg hI g h ha).mpr hT,
      (old_transfer r _ g h hw ha).mpr ho,(lists_transfer r g h ha).mpr hl⟩

end Native
end NspFormalization.StandardNativeWeakRowSemantics
