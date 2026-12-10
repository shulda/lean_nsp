import NspFormalization.StandardWeakRowQuery

namespace NspFormalization.StandardWeakStarCompiler

open StandardIndexEncoding StandardRowQueries
open StandardWeakRowQuery (Request group contract relabelName finalName guard encRequest)
open StandardParentQueries (Values Holds All Annotated native_iff)
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime
open Cslib.Logic.PL hiding occurrences

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- The list-selection row is on the original child blocks. The index row
    is separately computed on the temporary contraction. -/
def starRow (p : Request A) : Row :=
  (p.1.1.1,p.1.1.2.1,p.1.1.2.2.1,p.1.2 ++ p.1.1.2.2.2)

def sourceC (p : Request A) (c : InConstraint A) : InConstraint A :=
  ⟨chooseRel (opened (starRow p) (c.scope.headD (0,[])) (c.scope.tail.headD (0,[]))) c.rel,
    c.scope.map (finalName p)⟩

def hardC (p : Request A) (c : InConstraint A) : InConstraint A := c.relabel (finalName p)

def compiled (p : Request A) : Packet A :=
  (p.2.1.map (sourceC p),p.2.2.map (hardC p))

def query (p : Request A) : Input A := (compiled p).1 ++ (compiled p).2

@[simp] theorem star_display (p : Request A) : (starRow p).1 = p.1.1.1 := rfl
@[simp] theorem star_centre (p : Request A) : (starRow p).2.1 = p.1.1.2.1 := rfl
@[simp] theorem star_targets (p : Request A) : (starRow p).2.2.2 = p.1.2 ++ p.1.1.2.2.2 := rfl

theorem selected_star (p : Request A) (a b : Name) : selected (starRow p) a b = true ↔
    p.1.1.1 ≠ 0 ∧ display a = p.1.1.1 ∧ display b = p.1.1.1 ∧
      ((child a = p.1.1.2.1 ∧ (child b ∈ p.1.2 ∨ child b ∈ p.1.1.2.2.2)) ∨
       (child b = p.1.1.2.1 ∧ (child a ∈ p.1.2 ∨ child a ∈ p.1.1.2.2.2))) := by
  rw [selected_iff]; simp only [star_display,star_centre,star_targets,List.mem_append]

theorem retained_iff (p : Request A) (a b : Name) :
    opened (starRow p) a b = false ↔ inter a b = false ∨ selected (starRow p) a b = true := by
  cases hi : inter a b <;> cases hs : selected (starRow p) a b <;> simp [opened,hi,hs]

/-- Opening by the previous contracted-list rule can only open lists that
    the original star also opens. This is a geometric preservation bridge,
    not equality of the two rules. -/
theorem old_open_implies_star_open [DecidableEq S] (n : Nat) (p : Request A)
    (hg : guard p = true) (hv : valid (n+2) (p.2.1 ++ p.2.2) = true)
    (a b : Tag S) (ha : a ∈ occurrences p.2) (hb : b ∈ occurrences p.2)
    (ho : opened p.1.1 (relabelName p a.2) (relabelName p b.2) = true) :
    opened (starRow p) a.2 b.2 = true := by
  obtain ⟨hp,hd,hn,hsel⟩ := (StandardWeakRowQuery.opened_exact n p hg hv a b ha hb).mp ho
  apply (opened_iff _ _ _).mpr
  refine ⟨(inter_iff _ _).mpr ⟨hp,hd,fun h => hn (Or.inl h)⟩,?_⟩
  apply Bool.eq_false_of_not_eq_true
  intro hs
  obtain ⟨_,hda,hdb,hs⟩ := (selected_star p _ _).mp hs
  rcases hs with ⟨hc,ht | ht⟩ | ⟨hc,ht | ht⟩
  · exact hn (Or.inr ⟨hda,by simp [group,hc],by simp [group,ht]⟩)
  · exact hsel (Or.inl ⟨⟨hda,by simp [group,hc]⟩,hdb,ht⟩)
  · exact hn (Or.inr ⟨hda,by simp [group,ht],by simp [group,hc]⟩)
  · exact hsel (Or.inr ⟨⟨hdb,by simp [group,hc]⟩,hda,ht⟩)

@[simp] theorem source_arity (p : Request A) (c : InConstraint A) :
    StandardNetwork.arity A (sourceC p c).rel = StandardNetwork.arity A c.rel := by simp [sourceC]
@[simp] theorem source_scope_length (p : Request A) (c : InConstraint A) :
    (sourceC p c).scope.length = c.scope.length := by simp [sourceC]
@[simp] theorem source_slots (p : Request A) (c : InConstraint A) :
    StandardCertificateTime.slots (sourceC p c).rel = StandardCertificateTime.slots c.rel := by simp [sourceC]

theorem hard_relations (p : Request A) : (compiled p).2.map Constraint.rel = p.2.2.map Constraint.rel := by
  simp [compiled,hardC,Constraint.relabel,List.map_map,Function.comp_def]

@[simp] theorem final_default (p : Request A) : finalName p (0,[]) = (0,[]) := by
  rfl

theorem source_tags (p : Request A) (c : InConstraint A) :
    tagsC (sourceC p c) = (tagsC c).map (fun a => (a.1,finalName p a.2)) := by
  rcases c with ⟨r,l⟩
  cases l with
  | nil => simp [tagsC,sourceC,List.map_map,Function.comp_def]
  | cons a t => cases t <;> simp [tagsC,sourceC,List.map_map,Function.comp_def]

theorem hard_tags (p : Request A) (c : InConstraint A) :
    tagsC (hardC p c) = (tagsC c).map (fun a => (a.1,finalName p a.2)) := by
  rcases c with ⟨r,l⟩
  cases l with
  | nil => simp [tagsC,hardC,Constraint.relabel,List.map_map,Function.comp_def]
  | cons a t => cases t <;> simp [tagsC,hardC,Constraint.relabel,List.map_map,Function.comp_def]

theorem tags_query (p : Request A) : tags (query p) = (occurrences p.2).map (fun a => (a.1,finalName p a.2)) := by
  simp [query,compiled,tags,List.flatMap_append,List.flatMap_map,List.map_flatMap,source_tags,hard_tags,occurrences,List.map_append]

theorem tags_same (p : Request A) (hw : (p.2.1 ++ p.2.2).WellFormed (StandardNetwork.arity A)) :
    tags (query p) = tags (StandardWeakRowQuery.query p) := by
  rw [tags_query,StandardWeakRowQuery.tags_query p hw]

theorem query_valid [DecidableEq S] (n : Nat) (p : Request A)
    (hv : valid (n+2) (p.2.1 ++ p.2.2) = true) : valid (n+1) (query p) = true := by
  have hw := ((valid_iff _ _).mp hv).1
  have ho := (valid_iff _ _).mp (StandardWeakRowQuery.query_valid n p hv)
  apply (valid_iff _ _).mpr
  refine ⟨?_,?_,?_⟩
  · intro c hc
    simp only [query,compiled,List.mem_append,List.mem_map] at hc
    rcases hc with ⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩
    · simpa only [source_scope_length,source_arity] using hw b (List.mem_append_left _ hb)
    · simpa [hardC,Constraint.relabel] using hw b (List.mem_append_right _ hb)
  · rw [tags_same p hw]; exact ho.2.1
  · rw [tags_same p hw]; exact ho.2.2

theorem source_holds (p : Request A) (g : Values X) (c : InConstraint A)
    (hw : c.scope.length = StandardNetwork.arity A c.rel) :
    Holds g (sourceC p c) ↔ opened (starRow p) (c.scope.headD (0,[])) (c.scope.tail.headD (0,[])) = true ∨
      Holds g (hardC p c) := by
  rcases c with ⟨r,l⟩
  cases r with
  | inl s =>
    cases l with
    | nil => simp [StandardNetwork.arity] at hw
    | cons a t =>
      cases t with
      | nil => simp [sourceC,hardC,Constraint.relabel,Holds,chooseRel,openRel]
      | cons b t => simp [StandardNetwork.arity] at hw
  | inr r =>
    rcases r with ⟨s,t,L⟩
    cases l with
    | nil => simp [StandardNetwork.arity] at hw
    | cons a l =>
      cases l with
      | nil => simp [StandardNetwork.arity] at hw
      | cons b l =>
        cases l with
        | nil => by_cases h : opened (starRow p) a b = true <;> simp [sourceC,hardC,Constraint.relabel,Holds,chooseRel,openRel,h]
        | cons z l => simp [StandardNetwork.arity] at hw

theorem all_query (p : Request A) (g : Values X) (hw : (p.2.1 ++ p.2.2).WellFormed (StandardNetwork.arity A)) :
    All g (query p) ↔
      (∀ c ∈ p.2.1, opened (starRow p) (c.scope.headD (0,[])) (c.scope.tail.headD (0,[])) = true ∨
        Holds g (hardC p c)) ∧ (∀ c ∈ p.2.2, Holds g (hardC p c)) := by
  constructor
  · intro h
    constructor
    · intro c hc
      exact (source_holds p g c (hw c (List.mem_append_left _ hc))).mp
        (h _ (List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩)))
    · intro c hc
      exact h _ (List.mem_append_right _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
  · rintro ⟨hs,hh⟩ c hc
    simp only [query,compiled,List.mem_append,List.mem_map] at hc
    rcases hc with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
    · exact (source_holds p g a (hw a (List.mem_append_left _ ha))).mpr (hs a ha)
    · exact hh a ha

theorem native_query [DecidableEq S] [∀ s, Nonempty (X s)] {n : Nat}
    (M : StandardIndexedCertificate.Mask A (n+1)) (p : Request A)
    (hv : valid (n+2) (p.2.1 ++ p.2.2) = true) :
    query p ∈ StandardIndexedCertificate.problem M ↔
      Nonempty (Sigma X) ∧ ∃ g : Values X, Annotated M g (StandardWeakRowQuery.query p) ∧
        (∀ c ∈ p.2.1, opened (starRow p) (c.scope.headD (0,[])) (c.scope.tail.headD (0,[])) = true ∨
          Holds g (hardC p c)) ∧ (∀ c ∈ p.2.2, Holds g (hardC p c)) := by
  have hw := ((valid_iff _ _).mp hv).1
  rw [native_iff M _ (query_valid n p hv)]
  simp only [Annotated,tags_same p hw,all_query p _ hw]

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

theorem starRow_time : ComputableInPolyTime (starRow (A := A)) encRequest encRow := by
  have hp := fst StandardWeakRowQuery.encTest (encPacket (A := A))
  exact hp.fst'.fst'.prod (hp.fst'.snd'.fst'.prod (hp.fst'.snd'.snd'.fst'.prod
    (listAppend' hp.snd' hp.fst'.snd'.snd'.snd')))

theorem relabelName_time : ComputableInPolyTime (fun x : Request A × Name => relabelName x.1 x.2)
    (encProd encRequest encName) encName := by
  let e := encRequest (A := A)
  have hp := fst e encName
  have hn := snd e encName
  have hd := (fst StandardWeakRowQuery.encTest (encPacket (A := A))).fst'.fst'
  have hi := snd StandardWeakRowQuery.encTest (encPacket (A := A))
  have hl := StandardRowState.legal_time.comp (hi.prod (hd.prod StandardWeakRowQuery.group_time))
  exact StandardRowState.rename_time.comp (((hd.prod hl).comp hp).prod hn)

theorem finalName_time : ComputableInPolyTime (fun x : Request A × Name => finalName x.1 x.2)
    (encProd encRequest encName) encName := by
  have hp := fst (encRequest (A := A)) encName
  have hq := (fst StandardWeakRowQuery.encTest (encPacket (A := A))).fst'
  have hts := (occurrences_time (A := A)).comp (StandardWeakRowQuery.contract_time (A := A))
  exact rename_time.comp (((hq.prod hts).comp hp).prod relabelName_time)

theorem sourceC_time : ComputableInPolyTime (fun x : Request A × InConstraint A => sourceC x.1 x.2)
    (encProd encRequest (encInC A)) (encInC A) := by
  have hp := fst (encRequest (A := A)) (encInC A)
  have hc := snd (encRequest (A := A)) (encInC A)
  have ho := opened_time.comp ((starRow_time.comp hp).prod ((name0_time.comp hc).prod (name1_time.comp hc)))
  unfold sourceC
  exact encConstraint_mk_polyTime ((of_finite (fun q : Bool × StandardNetwork.Rel A => chooseRel q.1 q.2)).comp
    (ho.prod (encConstraint_rel_polyTime hc))) (mapWith finalName_time hp (encConstraint_scope_polyTime hc))

theorem hardC_time : ComputableInPolyTime (fun x : Request A × InConstraint A => hardC x.1 x.2)
    (encProd encRequest (encInC A)) (encInC A) := by
  have hp := fst (encRequest (A := A)) (encInC A)
  have hc := snd (encRequest (A := A)) (encInC A)
  unfold hardC Constraint.relabel
  exact encConstraint_mk_polyTime (encConstraint_rel_polyTime hc)
    (mapWith finalName_time hp (encConstraint_scope_polyTime hc))

theorem compiled_time : ComputableInPolyTime (compiled (A := A)) encRequest encPacket := by
  have hi := snd StandardWeakRowQuery.encTest (encPacket (A := A))
  exact (mapWith sourceC_time id' hi.fst').prod
    (mapWith hardC_time id' hi.snd')

theorem query_time : ComputableInPolyTime (query (A := A)) encRequest (encInput A) :=
  listAppend' compiled_time.fst' compiled_time.snd'

variable [DecidableEq S]

def solve (n : Nat) (next : Packet A → Bool) (p : Request A) : Bool :=
  valid (n+2) (p.2.1 ++ p.2.2) && guard p && next (compiled p)

theorem solve_time (n : Nat) (next : Packet A → Bool) (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (solve n next) encRequest encBool := by
  have hi := snd StandardWeakRowQuery.encTest (encPacket (A := A))
  have hv := (valid_time (A := A) (n+2)).comp (listAppend' hi.fst' hi.snd')
  exact bool_and.comp ((bool_and.comp (hv.prod StandardWeakRowQuery.guard_time)).prod (hn.comp compiled_time))

end Time

end NspFormalization.StandardWeakStarCompiler
