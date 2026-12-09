import NspFormalization.StandardRowState

namespace NspFormalization.StandardWeakRowQuery

open StandardIndexEncoding StandardRowQueries
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime
open Cslib.Logic.PL hiding occurrences

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- The row's centre and strict targets are retained. The second list
    consists of temporary ties to that centre. -/
abbrev Request (A : Palette.{0,v,0} S X) := (Row × List Nat) × Packet A

abbrev available := StandardRowState.available (A := A)
abbrev legal := StandardRowState.legal (A := A)

def group (p : Request A) : List Nat := p.1.1.2.1 :: p.1.2

def guard (p : Request A) : Bool :=
  decide (legal p.2 p.1.1.1 (group p) = group p) &&
  !(decide (p.1.1.2.1 ∈ p.1.2)) &&
  decide (legal p.2 p.1.1.1 p.1.1.2.2.2 = p.1.1.2.2.2) &&
  p.1.1.2.2.2.all (fun c => decide (c ∉ group p))

theorem legal_all (I : Packet A) (d : Nat) (cs : List Nat) :
    legal I d cs = cs ↔ ∀ c ∈ cs, available I d c = true := by
  exact List.filter_eq_self

theorem guard_iff (p : Request A) : guard p = true ↔
    (∀ c ∈ group p, available p.2 p.1.1.1 c = true) ∧
    p.1.1.2.1 ∉ p.1.2 ∧
    (∀ c ∈ p.1.1.2.2.2, available p.2 p.1.1.1 c = true) ∧
    (∀ c ∈ p.1.1.2.2.2, c ∉ group p) := by
  simp [guard,legal_all,List.all_eq_true,and_assoc]

theorem group_legal (p : Request A) (h : guard p = true) :
    legal p.2 p.1.1.1 (group p) = group p := (legal_all _ _ _).mpr ((guard_iff p).mp h).1

theorem display_positive (p : Request A) (h : guard p = true) : p.1.1.1 ≠ 0 := by
  have ha := ((guard_iff p).mp h).1 p.1.1.2.1 (by simp [group])
  intro he
  simp [StandardRowState.available,he] at ha

def contract (p : Request A) : Packet A := StandardRowState.merge p.2 p.1.1.1 (group p)

def relabelName (p : Request A) (a : Name) : Name :=
  StandardRowState.rename p.1.1.1 (legal p.2 p.1.1.1 (group p)) a

def compiled (p : Request A) : Packet A := StandardRowQueries.compiled p.1.1 (contract p)

def query (p : Request A) : Input A := (compiled p).1 ++ (compiled p).2

theorem contract_saved (p : Request A) : StandardRowState.saved (contract p) = StandardRowState.saved p.2 :=
  StandardRowState.saved_merge _ _ _

theorem contract_valid [DecidableEq S] (n : Nat) (p : Request A)
    (h : valid (n+2) (p.2.1 ++ p.2.2) = true) : valid (n+2) ((contract p).1 ++ (contract p).2) = true :=
  StandardRowState.merge_valid n _ _ _ h

theorem contract_occurrences (p : Request A) (h : (p.2.1 ++ p.2.2).WellFormed (StandardNetwork.arity A)) :
    occurrences (contract p) = (occurrences p.2).map (fun a => (a.1,relabelName p a.2)) :=
  StandardRowState.occurrences_merge _ _ _ h

@[simp] theorem relabel_id (p : Request A) (a : Name) : (relabelName p a).1 = a.1 :=
  StandardRowState.rename_id _ _ _
@[simp] theorem relabel_display (p : Request A) (a : Name) : display (relabelName p a) = display a :=
  StandardRowState.rename_display _ _ _
@[simp] theorem relabel_old (p : Request A) (a : Name) : old (relabelName p a) = old a :=
  StandardRowState.rename_old _ _ _

theorem contracted_child (p : Request A) (h : guard p = true) (a : Name) (ha : a.2.tail ≠ []) :
    child (relabelName p a) = if display a = p.1.1.1 ∧ child a ∈ group p then p.1.1.2.1 else child a := by
  unfold relabelName
  rw [StandardRowState.rename_child _ _ _ ha,group_legal p h]
  simp [StandardRowState.redirect,display_positive p h,group]

theorem contracted_centre (p : Request A) (h : guard p = true) (a : Name) (ha : a.2.tail ≠ []) :
    centre p.1.1 (relabelName p a) = true ↔ display a = p.1.1.1 ∧ child a ∈ group p := by
  simp only [centre,inDisplay,relabel_display,contracted_child p h a ha, Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  have hd := display_positive p h
  by_cases he : display a = p.1.1.1 <;> by_cases hc : child a ∈ group p
  · simp [hd,he,hc]
  · have hn : child a ≠ p.1.1.2.1 := fun e => hc (by simp [group,e])
    simp [hd,he,hc,hn]
  · simp [he]
  · simp [he]

theorem contracted_target (p : Request A) (h : guard p = true) (a : Name) (ha : a.2.tail ≠ []) :
    target p.1.1 (relabelName p a) = true ↔ display a = p.1.1.1 ∧ child a ∈ p.1.1.2.2.2 := by
  have hd := display_positive p h
  have hdis := ((guard_iff p).mp h).2.2.2
  simp only [target,inDisplay,relabel_display,contracted_child p h a ha,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,List.any_eq_true]
  by_cases he : display a = p.1.1.1 <;> by_cases hc : child a ∈ group p
  · have hn : p.1.1.2.1 ∉ p.1.1.2.2.2 := fun hm => hdis _ hm (by simp [group])
    have hn' : child a ∉ p.1.1.2.2.2 := fun hm => hdis _ hm hc
    simp [hd,he,hc,hn,hn']
  · simp [hd,he,hc]
  · simp [he]
  · simp [he]

theorem contracted_equal [DecidableEq S] (n : Nat) (p : Request A) (h : guard p = true)
    (hv : valid (n+2) (p.2.1 ++ p.2.2) = true) (a b : Tag S)
    (ha : a ∈ occurrences p.2) (hb : b ∈ occurrences p.2) (hd : display a.2 = display b.2) :
    child (relabelName p a.2) = child (relabelName p b.2) ↔
      child a.2 = child b.2 ∨ (display a.2 = p.1.1.1 ∧ child a.2 ∈ group p ∧ child b.2 ∈ group p) := by
  have hh := StandardRowState.merge_eq_iff n p.2 p.1.1.1 (group p) hv a b ha hb hd
  simpa [relabelName,group_legal p h,display_positive p h] using hh

/-- Exact new index for an occurrence of the uncontracted input. -/
def newIndex (p : Request A) (a : Name) : Nat := index p.1.1 (occurrences (contract p)) (relabelName p a)

theorem index_eq_iff [DecidableEq S] (n : Nat) (p : Request A) (h : guard p = true)
    (hv : valid (n+2) (p.2.1 ++ p.2.2) = true) (a b : Tag S)
    (ha : a ∈ occurrences p.2) (hb : b ∈ occurrences p.2) :
    newIndex p a.2 = newIndex p b.2 ↔ display a.2 = display b.2 ∧
      (child a.2 = child b.2 ∨ (display a.2 = p.1.1.1 ∧ child a.2 ∈ group p ∧ child b.2 ∈ group p)) := by
  have hw := ((valid_iff _ _).mp hv).1
  have ha' : (a.1,relabelName p a.2) ∈ occurrences (contract p) := by
    rw [contract_occurrences p hw]; exact List.mem_map.mpr ⟨a,ha,rfl⟩
  have hb' : (b.1,relabelName p b.2) ∈ occurrences (contract p) := by
    rw [contract_occurrences p hw]; exact List.mem_map.mpr ⟨b,hb,rfl⟩
  unfold newIndex
  rw [index_eq_blocks _ _ _ _ _ _ ha' hb',relabel_display,relabel_display]
  constructor
  · rintro ⟨hd,hc⟩; exact ⟨hd,(contracted_equal n p h hv a b ha hb hd).mp hc⟩
  · rintro ⟨hd,hc⟩; exact ⟨hd,(contracted_equal n p h hv a b ha hb hd).mpr hc⟩

theorem strict_indices [DecidableEq S] (n : Nat) (p : Request A) (h : guard p = true)
    (hv : valid (n+2) (p.2.1 ++ p.2.2) = true) (a b : Tag S)
    (ha : a ∈ occurrences p.2) (hb : b ∈ occurrences p.2)
    (hd : display a.2 = p.1.1.1) (he : display b.2 = p.1.1.1)
    (hc : child a.2 ∈ group p) (ht : child b.2 ∈ p.1.1.2.2.2) :
    if p.1.1.2.2.1 then newIndex p a.2 < newIndex p b.2 else newIndex p b.2 < newIndex p a.2 := by
  have hw := ((valid_iff _ _).mp hv).1
  have ha' : (a.1,relabelName p a.2) ∈ occurrences (contract p) := by
    rw [contract_occurrences p hw]; exact List.mem_map.mpr ⟨a,ha,rfl⟩
  have hb' : (b.1,relabelName p b.2) ∈ occurrences (contract p) := by
    rw [contract_occurrences p hw]; exact List.mem_map.mpr ⟨b,hb,rfl⟩
  have hca := (contracted_centre p h _ (StandardRowState.tail_ne_nil_of_valid n p.2 hv a ha)).mpr ⟨hd,hc⟩
  have hcb : centre p.1.1 (relabelName p b.2) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro hh
    exact ((guard_iff p).mp h).2.2.2 _ ht
      ((contracted_centre p h _ (StandardRowState.tail_ne_nil_of_valid n p.2 hv b hb)).mp hh).2
  exact row_indices _ _ _ _ _ _ ha' hb' hca hcb (by simpa only [relabel_display] using hd.trans he.symm)

/-- The original lists inside the contracted group and the strict spokes
    to its tested targets are not opened. -/
theorem keeps_group [DecidableEq S] (n : Nat) (p : Request A) (h : guard p = true)
    (hv : valid (n+2) (p.2.1 ++ p.2.2) = true) (a b : Tag S)
    (ha : a ∈ occurrences p.2) (hb : b ∈ occurrences p.2)
    (hd : display a.2 = p.1.1.1) (he : display b.2 = p.1.1.1)
    (hc : child a.2 ∈ group p) (hk : child b.2 ∈ group p) :
    opened p.1.1 (relabelName p a.2) (relabelName p b.2) = false := by
  have hh := (contracted_equal n p h hv a b ha hb (hd.trans he.symm)).mpr (Or.inr ⟨hd,hc,hk⟩)
  simp [opened,inter,hh]

theorem keeps_spoke [DecidableEq S] (n : Nat) (p : Request A) (h : guard p = true)
    (hv : valid (n+2) (p.2.1 ++ p.2.2) = true) (a b : Tag S)
    (ha : a ∈ occurrences p.2) (hb : b ∈ occurrences p.2)
    (hd : display a.2 = p.1.1.1) (he : display b.2 = p.1.1.1)
    (hc : child a.2 ∈ group p) (ht : child b.2 ∈ p.1.1.2.2.2) :
    opened p.1.1 (relabelName p a.2) (relabelName p b.2) = false := by
  have hca := (contracted_centre p h _ (StandardRowState.tail_ne_nil_of_valid n p.2 hv a ha)).mpr ⟨hd,hc⟩
  have htb := (contracted_target p h _ (StandardRowState.tail_ne_nil_of_valid n p.2 hv b hb)).mpr ⟨he,ht⟩
  simp [opened,selected,hca,htb]

theorem hard_relations (p : Request A) : (compiled p).2.map Constraint.rel = p.2.2.map Constraint.rel := by
  rw [← (StandardRowState.relations_merge p.2 p.1.1.1 (group p)).2]
  change ((contract p).2.map (keepC p.1.1 (occurrences (contract p)))).map Constraint.rel = _
  simp [keepC,Constraint.relabel,List.map_map,Function.comp_def,contract]

theorem query_valid [DecidableEq S] (n : Nat) (p : Request A)
    (hv : valid (n+2) (p.2.1 ++ p.2.2) = true) : valid (n+1) (query p) = true :=
  StandardRowQueries.query_valid n _ _ (contract_valid n p hv)

/-- The occurrence map of the actual recursive query, expressed on the
    uncontracted packet. -/
def finalName (p : Request A) (a : Name) : Name :=
  StandardRowQueries.rename p.1.1 (occurrences (contract p)) (relabelName p a)

theorem finalName_eq [DecidableEq S] (n : Nat) (p : Request A)
    (hv : valid (n+2) (p.2.1 ++ p.2.2) = true) (a : Tag S) (ha : a ∈ occurrences p.2) :
    finalName p a.2 = (a.2.1,newIndex p a.2 :: old a.2) := by
  have hn : (relabelName p a.2).2 ≠ [] := by
    intro he
    have hl := StandardRowState.rename_length p.1.1.1 (legal p.2 p.1.1.1 (group p)) a.2
    change (relabelName p a.2).2.length = a.2.2.length at hl
    rw [he,List.length_nil,((valid_iff _ _).mp hv).2.1 a ha] at hl
    omega
  unfold finalName
  rw [rename_nonempty _ _ _ hn,relabel_id,relabel_old]
  rfl

theorem tags_query (p : Request A) (hw : (p.2.1 ++ p.2.2).WellFormed (StandardNetwork.arity A)) :
    tags (query p) = (occurrences p.2).map (fun a => (a.1,finalName p a.2)) := by
  change tags (StandardRowQueries.query p.1.1 (contract p)) = _
  simp only [StandardRowQueries.tags_query,finalName,contract_occurrences p hw,List.map_map,Function.comp_def,renameTag]

/-- The full opening criterion on original occurrences. In particular no
    exterior, contracted, or tested spoke can be inadvertently opened. -/
theorem opened_exact [DecidableEq S] (n : Nat) (p : Request A) (h : guard p = true)
    (hv : valid (n+2) (p.2.1 ++ p.2.2) = true) (a b : Tag S)
    (ha : a ∈ occurrences p.2) (hb : b ∈ occurrences p.2) :
    opened p.1.1 (relabelName p a.2) (relabelName p b.2) = true ↔
    display a.2 ≠ 0 ∧ display a.2 = display b.2 ∧
      ¬ (child a.2 = child b.2 ∨ (display a.2 = p.1.1.1 ∧ child a.2 ∈ group p ∧ child b.2 ∈ group p)) ∧
      ¬ ((display a.2 = p.1.1.1 ∧ child a.2 ∈ group p) ∧
          (display b.2 = p.1.1.1 ∧ child b.2 ∈ p.1.1.2.2.2) ∨
        (display b.2 = p.1.1.1 ∧ child b.2 ∈ group p) ∧
          (display a.2 = p.1.1.1 ∧ child a.2 ∈ p.1.1.2.2.2)) := by
  have hna := StandardRowState.tail_ne_nil_of_valid n p.2 hv a ha
  have hnb := StandardRowState.tail_ne_nil_of_valid n p.2 hv b hb
  have hs : selected p.1.1 (relabelName p a.2) (relabelName p b.2) = true ↔
      ((display a.2 = p.1.1.1 ∧ child a.2 ∈ group p) ∧
          (display b.2 = p.1.1.1 ∧ child b.2 ∈ p.1.1.2.2.2) ∨
        (display b.2 = p.1.1.1 ∧ child b.2 ∈ group p) ∧
          (display a.2 = p.1.1.1 ∧ child a.2 ∈ p.1.1.2.2.2)) := by
    simp only [selected,Bool.or_eq_true,Bool.and_eq_true,contracted_centre p h _ hna,
      contracted_centre p h _ hnb,contracted_target p h _ hna,contracted_target p h _ hnb]
    tauto
  rw [opened_iff,inter_iff,relabel_display,relabel_display,Bool.eq_false_iff]
  simp only [ne_eq,hs]
  by_cases hd : display a.2 = display b.2
  · simp [hd,contracted_equal n p h hv a b ha hb hd,and_assoc]
  · simp [hd]

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

def encTest : (Row × List Nat) ↪ List Bool := encProd encRow (encList encNat)
noncomputable def encRequest : Request A ↪ List Bool := encProd encTest encPacket

theorem group_time : ComputableInPolyTime (group (A := A)) encRequest (encList encNat) := by
  have hp := fst encTest (encPacket (A := A))
  exact (cons encNat).comp (hp.fst'.snd'.fst'.prod hp.snd')

theorem contract_time : ComputableInPolyTime (contract (A := A)) encRequest encPacket := by
  have hi := snd encTest (encPacket (A := A))
  have hd := (fst encTest (encPacket (A := A))).fst'.fst'
  exact StandardRowState.merge_time.comp (hi.prod (hd.prod group_time))

theorem compiled_time : ComputableInPolyTime (compiled (A := A)) encRequest encPacket :=
  StandardRowQueries.compiled_time.comp ((fst encTest (encPacket (A := A))).fst'.prod contract_time)

theorem query_time : ComputableInPolyTime (query (A := A)) encRequest (encInput A) :=
  listAppend' compiled_time.fst' compiled_time.snd'

theorem guard_time : ComputableInPolyTime (guard (A := A)) encRequest encBool := by
  let e := encRequest (A := A)
  have hp := fst encTest (encPacket (A := A))
  have hi := snd encTest (encPacket (A := A))
  have hd := hp.fst'.fst'
  have hc := hp.fst'.snd'.fst'
  have ht := hp.fst'.snd'.snd'.snd'
  have hC := hp.snd'
  have hL := StandardRowState.legal_time.comp (hi.prod (hd.prod group_time))
  have hT := StandardRowState.legal_time.comp (hi.prod (hd.prod ht))
  have hg := decide_eq' hL group_time
  have htg := decide_eq' hT ht
  have hmem : ComputableInPolyTime (fun p : Request A => p.1.2.any (fun k => decide (k = p.1.1.2.1))) e encBool := by
    apply anyWithInput hC
    exact decide_eq' (snd e encNat) (hc.comp (fst e encNat))
  have hnc : ComputableInPolyTime (fun p : Request A => !(decide (p.1.1.2.1 ∈ p.1.2))) e encBool := by
    apply (bool_not.comp hmem).of_enc_eq
    intro p
    have he : decide (p.1.1.2.1 ∈ p.1.2) = p.1.2.any (fun k => decide (k = p.1.1.2.1)) := by
      apply Bool.eq_iff_iff.mpr
      simp [List.any_eq_true]
    simp [Function.comp_apply,he]
  have hdis : ComputableInPolyTime (fun p : Request A => p.1.1.2.2.2.all (fun k => decide (k ∉ group p))) e encBool := by
    apply allWithInput ht
    let e' := encProd e encNat
    have hm : ComputableInPolyTime (fun p : Request A × Nat => (group p.1).any (fun c => decide (c = p.2))) e' encBool := by
      apply anyWithInput (group_time.comp (fst e encNat))
      exact decide_eq' (snd e' encNat) (fst e' encNat).snd'
    apply (bool_not.comp hm).of_enc_eq
    intro p
    have he : decide (p.2 ∈ group p.1) = (group p.1).any (fun c => decide (c = p.2)) := by
      apply Bool.eq_iff_iff.mpr
      simp [List.any_eq_true]
    simp [Function.comp_apply,← he]
  exact bool_and.comp ((bool_and.comp ((bool_and.comp (hg.prod hnc)).prod htg)).prod hdis)

variable [DecidableEq S]

def solve (n : Nat) (next : Packet A → Bool) (p : Request A) : Bool :=
  valid (n+2) (p.2.1 ++ p.2.2) && guard p && next (compiled p)

def problem {n : Nat} (M : StandardIndexedCertificate.Mask A (n+1)) : Set (Request A) :=
  {p | valid (n+2) (p.2.1 ++ p.2.2) = true ∧ guard p = true ∧ query p ∈ StandardIndexedCertificate.problem M}

omit [Finite S] [∀ s t, Finite (A.Colour s t)] in
/-- The recursive decider receives both halves of the compiled packet. -/
theorem solve_correct {n : Nat} (M : StandardIndexedCertificate.Mask A (n+1)) (next : Packet A → Bool)
    (hn : ∀ I : Packet A, next I = true ↔ I.1 ++ I.2 ∈ StandardIndexedCertificate.problem M) (p : Request A) :
    solve n next p = true ↔ p ∈ problem M := by
  simp [solve,problem,query,hn,Bool.and_eq_true,and_assoc]

theorem solve_time (n : Nat) (next : Packet A → Bool) (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (solve n next) encRequest encBool := by
  have hi := snd encTest (encPacket (A := A))
  have hv := (valid_time (A := A) (n+2)).comp (listAppend' hi.fst' hi.snd')
  exact bool_and.comp ((bool_and.comp (hv.prod guard_time)).prod (hn.comp compiled_time))

end Time

end NspFormalization.StandardWeakRowQuery
