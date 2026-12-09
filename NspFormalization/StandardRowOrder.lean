import NspFormalization.StandardRowState

set_option maxHeartbeats 3000000

namespace NspFormalization.StandardRowOrder

open StandardIndexEncoding StandardRowQueries
open StandardRowState (BlockKey keys encBlockKey)
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime
open Cslib.Logic.PL hiding occurrences

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

abbrev Order := List BlockKey

def blockKey (a : Name) : BlockKey := (display a,child a)

def active (I : Packet A) : Order := (keys I).filter fun k => decide (k.1 ≠ 0)

def remaining (I : Packet A) (done : Order) : Order :=
  (active I).filter fun k => !(done.any fun l => decide (l = k))

/-- The scan uses actual occurrences, not the numerical range of a binary
    identifier. Repeated occurrences are harmless. -/
def targets (ks : Order) (centre : BlockKey) : List Nat :=
  (ks.filter fun k => decide (k.1 = centre.1) && !(decide (k.2 = centre.2))).map Prod.snd

theorem mem_keys (I : Packet A) (k : BlockKey) : k ∈ keys I ↔
    ∃ a ∈ occurrences I, blockKey a.2 = k := by
  simp [keys,blockKey]

theorem mem_active (I : Packet A) (k : BlockKey) : k ∈ active I ↔ k ∈ keys I ∧ k.1 ≠ 0 := by
  simp [active]

theorem mem_remaining (I : Packet A) (done : Order) (k : BlockKey) :
    k ∈ remaining I done ↔ k ∈ active I ∧ k ∉ done := by
  have ht : (done.any fun l => decide (l = k)) = true ↔ k ∈ done := by
    rw [List.any_eq_true]
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨l,hl,he⟩ => he ▸ hl,fun hk => ⟨k,hk,rfl⟩⟩
  have hm : (done.any fun l => decide (l = k)) = false ↔ k ∉ done := by
    constructor
    · intro hf hk
      have he := ht.mpr hk
      rw [hf] at he
      contradiction
    · intro hn
      exact Bool.eq_false_iff.mpr (fun he => hn (ht.mp he))
  simp only [remaining,List.mem_filter,Bool.not_eq_true',hm]

/-- Recording a block removes every occurrence of that block from the
    active scan, even if its label occurs repeatedly. -/
theorem remaining_record (I : Packet A) (done : Order) (k : BlockKey) :
    remaining I (done ++ [k]) = (remaining I done).filter fun l => decide (l ≠ k) := by
  unfold remaining
  rw [List.filter_filter]
  congr 1
  funext l
  simp [List.any_append,Bool.not_or,eq_comm,Bool.and_comm]

theorem remaining_decreases (I : Packet A) (done : Order) (k : BlockKey)
    (hk : k ∈ remaining I done) : (remaining I (done ++ [k])).length < (remaining I done).length := by
  rw [remaining_record]
  apply lt_of_le_of_ne (List.length_filter_le _ _)
  intro he
  have ht := List.length_filter_eq_length_iff.mp he k hk
  exact (of_decide_eq_true ht) rfl

theorem mem_targets (ks : Order) (centre : BlockKey) (c : Nat) : c ∈ targets ks centre ↔
    (centre.1,c) ∈ ks ∧ c ≠ centre.2 := by
  simp only [targets,List.mem_map,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · rintro ⟨k,⟨hk,he,hn⟩,rfl⟩
    exact ⟨by simpa only [← he,Prod.eta] using hk,hn⟩
  · rintro ⟨hk,hn⟩
    exact ⟨(centre.1,c),⟨hk,rfl,hn⟩,rfl⟩

theorem targets_available (I : Packet A) (done : Order) (centre : BlockKey) (c : Nat)
    (h : c ∈ targets (remaining I done) centre) :
    StandardRowState.available I centre.1 c = true ∧ c ≠ centre.2 := by
  obtain ⟨hm,hn⟩ := (mem_targets _ _ _).mp h
  have ha := (mem_active _ _).mp ((mem_remaining _ _ _).mp hm).1
  obtain ⟨a,ha',he⟩ := (mem_keys _ _).mp ha.1
  have hd := congrArg Prod.fst he
  have hc := congrArg Prod.snd he
  refine ⟨?_,hn⟩
  simp only [StandardRowState.available,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    List.any_eq_true,decide_eq_true_eq]
  exact ⟨ha.2,a,ha',hd,hc⟩

theorem active_bound (I : Packet A) : (active I).length ≤ (occurrences I).length := by
  calc
    (active I).length ≤ (keys I).length := List.length_filter_le _ _
    _ = (occurrences I).length := by simp [keys]

theorem remaining_bound (I : Packet A) (done : Order) : (remaining I done).length ≤ (occurrences I).length :=
  (List.length_filter_le _ _).trans (active_bound I)

theorem targets_bound (ks : Order) (centre : BlockKey) : (targets ks centre).length ≤ ks.length := by
  simp [targets,List.length_filter_le]

/-- The order must list precisely the active keys. First occurrences
    determine the order, so duplicate entries do not introduce new blocks. -/
def guard (I : Packet A) (xs : Order) : Bool :=
  xs.all (fun k => (active I).any fun l => decide (l = k)) &&
  (active I).all (fun k => xs.any fun l => decide (l = k))

theorem guard_iff (I : Packet A) (xs : Order) : guard I xs = true ↔
    (∀ k, k ∈ xs ↔ k ∈ active I) := by
  simp only [guard,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,h'⟩ k
    exact ⟨fun hk => by obtain ⟨l,hl,rfl⟩ := h k hk; exact hl,
      fun hk => by obtain ⟨l,hl,rfl⟩ := h' k hk; exact hl⟩
  · intro h
    exact ⟨fun k hk => ⟨k,(h k).mp hk,rfl⟩,fun k hk => ⟨k,(h k).mpr hk,rfl⟩⟩

/-- Inactive occurrences need no trial-order decision. Give them a fixed
    extension so that the index compiler is defined on every name. -/
def completeOrder (I : Packet A) (xs : Order) : Order :=
  xs ++ (keys I).filter fun k => decide (k.1 = 0)

theorem complete_covers (I : Packet A) (xs : Order) (h : guard I xs = true)
    (k : BlockKey) (hk : k ∈ keys I) : k ∈ completeOrder I xs := by
  by_cases he : k.1 = 0
  · exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hk,decide_eq_true he⟩))
  · exact List.mem_append.mpr (Or.inl ((guard_iff I xs).mp h k |>.mpr ((mem_active I k).mpr ⟨hk,he⟩)))

theorem complete_idx_active (I : Packet A) (xs : Order) (k : BlockKey) (hk : k ∈ xs) :
    (completeOrder I xs).idxOf k = xs.idxOf k := by
  induction xs with
  | nil => simp at hk
  | cons a xs ih =>
    by_cases h : a = k
    · simp [completeOrder,h]
    · have hmem := (List.mem_cons.mp hk).resolve_left (Ne.symm h)
      simp only [completeOrder,List.cons_append,List.idxOf_cons_ne _ h]
      exact congrArg Nat.succ (ih hmem)

/-- Native position lookup via an indexed occurrence scan. The default is
    the length of the list, as for idxOf. -/
def positionFrom (xs : Order) (k : BlockKey) (start : Nat) : Nat :=
  (((xs.zipIdx start).filter fun p => decide (p.1 = k)).headD (k,start+xs.length)).2

theorem positionFrom_eq (xs : Order) (k : BlockKey) (start : Nat) :
    positionFrom xs k start = start + xs.idxOf k := by
  induction xs generalizing start with
  | nil => simp [positionFrom]
  | cons a xs ih =>
    by_cases h : a = k
    · simp [positionFrom,List.zipIdx_cons,h]
    · rw [List.idxOf_cons_ne _ h]
      have hh := ih (start+1)
      simp only [positionFrom,List.zipIdx_cons,List.filter_cons,h,decide_false,Bool.false_eq_true,ite_false,List.length_cons]
      have he : start + (xs.length+1) = start+1+xs.length := by omega
      rw [he]
      change positionFrom xs k (start+1) = _
      rw [hh]
      omega

def position (xs : Order) (k : BlockKey) : Nat := positionFrom xs k 0

theorem position_eq (xs : Order) (k : BlockKey) : position xs k = xs.idxOf k := by
  simp [position,positionFrom_eq]

theorem position_inj (xs : Order) (k l : BlockKey) (hk : k ∈ xs) :
    position xs k = position xs l ↔ k = l := by
  rw [position_eq,position_eq,List.idxOf_inj hk]

def orderName (xs : Order) (a : Name) : Name :=
  StandardRowState.replaceChild (position xs (blockKey a)) a

@[simp] theorem orderName_id (xs : Order) (a : Name) : (orderName xs a).1 = a.1 := by
  simp [orderName]
@[simp] theorem orderName_display (xs : Order) (a : Name) : display (orderName xs a) = display a := by
  simp [orderName]
@[simp] theorem orderName_old (xs : Order) (a : Name) : old (orderName xs a) = old a := by
  simp [orderName]
@[simp] theorem orderName_length (xs : Order) (a : Name) : (orderName xs a).2.length = a.2.length := by
  simp [orderName]

theorem orderName_child (xs : Order) (a : Name) (h : a.2.tail ≠ []) :
    child (orderName xs a) = position xs (blockKey a) := StandardRowState.replaceChild_child _ _ h

def ordered (I : Packet A) (xs : Order) : Packet A :=
  StandardParentPartitionState.relabel (orderName (completeOrder I xs)) I

def finish (I : Packet A) : Packet A :=
  StandardParentPartitionState.relabel (StandardRowQueries.rename baseRow (occurrences I)) I

abbrev Request (A : Palette.{0,v,0} S X) := Order × Packet A

def compiled (p : Request A) : Packet A := finish (ordered p.2 p.1)

def query (p : Request A) : Input A := (compiled p).1 ++ (compiled p).2

def finalName (p : Request A) (a : Name) : Name :=
  StandardRowQueries.rename baseRow (occurrences (ordered p.2 p.1)) (orderName (completeOrder p.2 p.1) a)

def finalIndex (p : Request A) (a : Name) : Nat :=
  index baseRow (occurrences (ordered p.2 p.1)) (orderName (completeOrder p.2 p.1) a)

theorem compiled_relabel (p : Request A) : compiled p = StandardParentPartitionState.relabel (finalName p) p.2 := by
  simp [compiled,finish,ordered,finalName,StandardParentPartitionState.relabel,Constraint.relabel,List.map_map,Function.comp_def]

/-- No list is opened in the definitive trial-order query. -/
theorem compiled_relations (p : Request A) :
    (compiled p).1.map Constraint.rel = p.2.1.map Constraint.rel ∧
    (compiled p).2.map Constraint.rel = p.2.2.map Constraint.rel := by
  simp [compiled_relabel,StandardParentPartitionState.relabel,Constraint.relabel,List.map_map,Function.comp_def]

@[simp] theorem finalName_id (p : Request A) (a : Name) : (finalName p a).1 = a.1 := by
  simp [finalName]

theorem finalName_eq (p : Request A) (a : Name) (h : a.2 ≠ []) :
    finalName p a = (a.1,finalIndex p a :: old a) := by
  have hn : (orderName (completeOrder p.2 p.1) a).2 ≠ [] := by
    intro he
    have hl := orderName_length (completeOrder p.2 p.1) a
    rw [he] at hl
    exact h (List.length_eq_zero_iff.mp hl.symm)
  simp [finalName,finalIndex,rename_nonempty _ _ _ hn]

theorem tags_query (p : Request A) (h : (p.2.1 ++ p.2.2).WellFormed (StandardNetwork.arity A)) :
    tags (query p) = (occurrences p.2).map (fun a => (a.1,finalName p a.2)) := by
  change occurrences (compiled p) = _
  rw [compiled_relabel]
  exact StandardParentPartitionState.occurrences_relabel _ _ h

theorem ordered_valid [DecidableEq S] (n : Nat) (p : Request A)
    (h : valid (n+2) (p.2.1 ++ p.2.2) = true) :
    valid (n+2) ((ordered p.2 p.1).1 ++ (ordered p.2 p.1).2) = true := by
  apply StandardParentPartitionState.relabel_valid (orderName (completeOrder p.2 p.1)) (n+2) (n+2) _ h (orderName_id _)
  intro a ha
  rw [orderName_length]
  exact ((valid_iff _ _).mp h).2.1 a ha

theorem query_valid [DecidableEq S] (n : Nat) (p : Request A)
    (h : valid (n+2) (p.2.1 ++ p.2.2) = true) : valid (n+1) (query p) = true := by
  unfold query
  rw [compiled_relabel]
  apply StandardParentPartitionState.relabel_valid (finalName p) (n+2) (n+1) _ h (finalName_id p)
  intro a ha
  have hl := ((valid_iff _ _).mp h).2.1 a ha
  have hn : a.2.2 ≠ [] := by intro he; simp [he] at hl
  rw [finalName_eq p a.2 hn]
  simp only [old,List.length_cons,List.length_tail,hl]
  omega

theorem ordered_mem (p : Request A) (h : (p.2.1 ++ p.2.2).WellFormed (StandardNetwork.arity A))
    (a : Tag S) (ha : a ∈ occurrences p.2) :
    (a.1,orderName (completeOrder p.2 p.1) a.2) ∈ occurrences (ordered p.2 p.1) := by
  change (a.1,orderName (completeOrder p.2 p.1) a.2) ∈
    StandardParentQueries.occurrences (StandardParentPartitionState.relabel (orderName (completeOrder p.2 p.1)) p.2)
  rw [StandardParentPartitionState.occurrences_relabel _ _ h]
  exact List.mem_map.mpr ⟨a,ha,rfl⟩

theorem finalIndex_bound (p : Request A) (a : Name) :
    finalIndex p a ≤ (occurrences (ordered p.2 p.1)).length := index_bound _ _ _

theorem finalIndex_bound_original (p : Request A) (a : Name)
    (h : (p.2.1 ++ p.2.2).WellFormed (StandardNetwork.arity A)) :
    finalIndex p a ≤ (occurrences p.2).length := by
  have hh := finalIndex_bound p a
  have he : StandardParentQueries.occurrences (ordered p.2 p.1) =
      (occurrences p.2).map (fun b => (b.1,orderName (completeOrder p.2 p.1) b.2)) :=
    StandardParentPartitionState.occurrences_relabel _ _ h
  change finalIndex p a ≤ (StandardParentQueries.occurrences (ordered p.2 p.1)).length at hh
  simpa only [he,List.length_map] using hh

theorem finalIndex_eq [DecidableEq S] (n : Nat) (p : Request A) (hg : guard p.2 p.1 = true)
    (hv : valid (n+2) (p.2.1 ++ p.2.2) = true) (a b : Tag S)
    (ha : a ∈ occurrences p.2) (hb : b ∈ occurrences p.2) :
    finalIndex p a.2 = finalIndex p b.2 ↔ blockKey a.2 = blockKey b.2 := by
  have hw := ((valid_iff _ _).mp hv).1
  have hma := ordered_mem p hw a ha
  have hmb := ordered_mem p hw b hb
  unfold finalIndex
  rw [index_eq_blocks _ _ _ _ _ _ hma hmb,orderName_display,orderName_display,
    orderName_child _ _ (StandardRowState.tail_ne_nil_of_valid n _ hv a ha),
    orderName_child _ _ (StandardRowState.tail_ne_nil_of_valid n _ hv b hb),
    position_inj _ _ _ (complete_covers _ _ hg _ ((mem_keys _ _).mpr ⟨a,ha,rfl⟩))]
  exact ⟨And.right,fun h => ⟨congrArg Prod.fst h,h⟩⟩

theorem finalIndex_window (p : Request A) (h : (p.2.1 ++ p.2.2).WellFormed (StandardNetwork.arity A))
    (a b : Tag S) (ha : a ∈ occurrences p.2) (hd : display a.2 < display b.2) :
    finalIndex p a.2 < finalIndex p b.2 := by
  apply index_window _ _ _ _ a.1 (ordered_mem p h a ha)
  simpa only [orderName_display] using hd

theorem finalIndex_order [DecidableEq S] (n : Nat) (p : Request A) (hg : guard p.2 p.1 = true)
    (hv : valid (n+2) (p.2.1 ++ p.2.2) = true) (a b : Tag S)
    (ha : a ∈ occurrences p.2) (hb : b ∈ occurrences p.2)
    (hd : display a.2 = display b.2) (hp : display a.2 ≠ 0) :
    finalIndex p a.2 < finalIndex p b.2 ↔ p.1.idxOf (blockKey a.2) < p.1.idxOf (blockKey b.2) := by
  have hw := ((valid_iff _ _).mp hv).1
  have hma := ordered_mem p hw a ha
  have hmb := ordered_mem p hw b hb
  have hka : blockKey a.2 ∈ p.1 := (guard_iff _ _).mp hg _ |>.mpr ((mem_active _ _).mpr
    ⟨(mem_keys _ _).mpr ⟨a,ha,rfl⟩,hp⟩)
  have hkb : blockKey b.2 ∈ p.1 := (guard_iff _ _).mp hg _ |>.mpr ((mem_active _ _).mpr
    ⟨(mem_keys _ _).mpr ⟨b,hb,rfl⟩,by change display b.2 ≠ 0; rw [← hd]; exact hp⟩)
  unfold finalIndex
  rw [index_lt_iff _ _ _ _ _ _ hma hmb]
  simp only [keyLT_iff,key,centre,inDisplay,baseRow,decide_true,Bool.not_true,Bool.false_and,
    Bool.false_eq_true,ite_false,orderName_display,hd,true_and,
    orderName_child _ _ (StandardRowState.tail_ne_nil_of_valid n _ hv a ha),
    orderName_child _ _ (StandardRowState.tail_ne_nil_of_valid n _ hv b hb),position_eq,
    complete_idx_active _ _ _ hka,complete_idx_active _ _ _ hkb]
  simp

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

def encOrder : Order ↪ List Bool := encList encBlockKey

theorem blockKey_time : ComputableInPolyTime blockKey encName encBlockKey := display_time.prod child_time

theorem keys_time : ComputableInPolyTime (keys (A := A)) encPacket encOrder :=
  (map (blockKey_time.comp (snd (StandardCertificateTime.encSort (A := A)) encName))).comp occurrences_time

theorem active_time : ComputableInPolyTime (active (A := A)) encPacket encOrder :=
  (filter (bool_not.comp (decide_eq' (fst encNat encNat) (const 0)))).comp keys_time

theorem remaining_time : ComputableInPolyTime (fun p : Packet A × Order => remaining p.1 p.2)
    (encProd encPacket encOrder) encOrder := by
  let e := encProd (encPacket (A := A)) encOrder
  apply filterWithInput (active_time.comp (fst encPacket encOrder))
  let e' := encProd e encBlockKey
  have hm : ComputableInPolyTime (fun p : (Packet A × Order) × BlockKey => p.1.2.any (fun l => decide (l = p.2))) e' encBool := by
    apply anyWithInput (fst e encBlockKey).snd'
    exact decide_eq' (snd e' encBlockKey) (fst e' encBlockKey).snd'
  exact bool_not.comp hm

theorem targets_time : ComputableInPolyTime (fun p : Order × BlockKey => targets p.1 p.2)
    (encProd encOrder encBlockKey) (encList encNat) := by
  let e := encProd encOrder encBlockKey
  have hf : ComputableInPolyTime (fun p : Order × BlockKey => p.1.filter fun k =>
      decide (k.1 = p.2.1) && !(decide (k.2 = p.2.2))) e encOrder := by
    apply filterWithInput (fst encOrder encBlockKey)
    have hp := fst e encBlockKey
    have hk := snd e encBlockKey
    exact bool_and.comp ((decide_eq' hk.fst' hp.snd'.fst').prod
      (bool_not.comp (decide_eq' hk.snd' hp.snd'.snd')))
  exact (map (snd encNat encNat)).comp hf

theorem guard_time : ComputableInPolyTime (fun p : Order × Packet A => guard p.2 p.1)
    (encProd encOrder encPacket) encBool := by
  let e := encProd encOrder (encPacket (A := A))
  have hxs := fst encOrder (encPacket (A := A))
  have ha := active_time.comp (snd encOrder (encPacket (A := A)))
  let e' := encProd e encBlockKey
  have h₁ : ComputableInPolyTime (fun p : Order × Packet A => p.1.all (fun k => (active p.2).any fun l => decide (l = k))) e encBool := by
    apply allWithInput hxs
    apply anyWithInput (ha.comp (fst e encBlockKey))
    exact decide_eq' (snd e' encBlockKey) (fst e' encBlockKey).snd'
  have h₂ : ComputableInPolyTime (fun p : Order × Packet A => (active p.2).all (fun k => p.1.any fun l => decide (l = k))) e encBool := by
    apply allWithInput ha
    apply anyWithInput (hxs.comp (fst e encBlockKey))
    exact decide_eq' (snd e' encBlockKey) (fst e' encBlockKey).snd'
  exact bool_and.comp (h₁.prod h₂)

theorem completeOrder_time : ComputableInPolyTime (fun p : Order × Packet A => completeOrder p.2 p.1)
    (encProd encOrder encPacket) encOrder := by
  have hk := keys_time.comp (snd encOrder (encPacket (A := A)))
  exact listAppend' (fst encOrder (encPacket (A := A))) ((filter (decide_eq' (fst encNat encNat) (const 0))).comp hk)

theorem position_time : ComputableInPolyTime (fun p : Order × BlockKey => position p.1 p.2)
    (encProd encOrder encBlockKey) encNat := by
  let e := encProd encOrder encBlockKey
  let ep := encProd encBlockKey encUnary
  have hx := fst encOrder encBlockKey
  have hk := snd encOrder encBlockKey
  have hz : ComputableInPolyTime (fun p : Order × BlockKey => p.1.zipIdx) e (encList ep) := (zipIdx encBlockKey).comp hx
  have hf : ComputableInPolyTime (fun p : Order × BlockKey => (p.1.zipIdx).filter (fun q => decide (q.1 = p.2))) e (encList ep) := by
    apply filterWithInput hz
    exact decide_eq' (snd e ep).fst' (fst e ep).snd'
  have hd := hk.prod (length_list' hx)
  have hh := unary_to_binary.comp (listHeadDWithInput hf hd).snd'
  simpa only [position,positionFrom,Nat.zero_add,Function.comp_def] using hh

theorem orderName_time : ComputableInPolyTime (fun p : Order × Name => orderName p.1 p.2)
    (encProd encOrder encName) encName := by
  have ho := fst encOrder encName
  have hn := snd encOrder encName
  exact StandardRowState.replaceChild_time.comp ((position_time.comp (ho.prod (blockKey_time.comp hn))).prod hn)

theorem orderC_time : ComputableInPolyTime (fun p : Order × InConstraint A => p.2.relabel (orderName p.1))
    (encProd encOrder (encInC A)) (encInC A) := by
  have hp := fst encOrder (encInC A)
  have hc := snd encOrder (encInC A)
  exact encConstraint_mk_polyTime (encConstraint_rel_polyTime hc) (mapWith orderName_time hp (encConstraint_scope_polyTime hc))

theorem ordered_time : ComputableInPolyTime (fun p : Order × Packet A => ordered p.2 p.1)
    (encProd encOrder encPacket) encPacket := by
  have hi := snd encOrder (encPacket (A := A))
  exact (mapWith orderC_time completeOrder_time hi.fst').prod (mapWith orderC_time completeOrder_time hi.snd')

theorem finish_time : ComputableInPolyTime (finish (A := A)) encPacket encPacket := by
  have hp : ComputableInPolyTime (fun I : Packet A => (baseRow,occurrences I)) encPacket (encParams A) :=
    (const baseRow).prod occurrences_time
  have ht := (mapWith keepC_time hp (fst (encInput A) (encInput A))).prod
    (mapWith keepC_time hp (snd (encInput A) (encInput A)))
  change ComputableInPolyTime (fun I : Packet A =>
    (I.1.map (keepC baseRow (occurrences I)), I.2.map (keepC baseRow (occurrences I))))
    (encProd (encInput A) (encInput A)) (encProd (encInput A) (encInput A))
  exact ht

noncomputable def encRequest : Request A ↪ List Bool := encProd encOrder encPacket

theorem compiled_time : ComputableInPolyTime (compiled (A := A)) encRequest encPacket := finish_time.comp ordered_time

theorem query_time : ComputableInPolyTime (query (A := A)) encRequest (encInput A) :=
  listAppend' compiled_time.fst' compiled_time.snd'

variable [DecidableEq S]

def solve (n : Nat) (next : Packet A → Bool) (p : Request A) : Bool :=
  valid (n+2) (p.2.1 ++ p.2.2) && guard p.2 p.1 && next (compiled p)

def problem {n : Nat} (M : StandardIndexedCertificate.Mask A (n+1)) : Set (Request A) :=
  {p | valid (n+2) (p.2.1 ++ p.2.2) = true ∧ guard p.2 p.1 = true ∧ query p ∈ StandardIndexedCertificate.problem M}

omit [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem solve_correct {n : Nat} (M : StandardIndexedCertificate.Mask A (n+1)) (next : Packet A → Bool)
    (hn : ∀ I : Packet A, next I = true ↔ I.1 ++ I.2 ∈ StandardIndexedCertificate.problem M) (p : Request A) :
    solve n next p = true ↔ p ∈ problem M := by
  simp [solve,problem,query,hn,Bool.and_eq_true,and_assoc]

theorem solve_time (n : Nat) (next : Packet A → Bool) (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (solve n next) encRequest encBool := by
  have hi := snd encOrder (encPacket (A := A))
  have hv := (valid_time (A := A) (n+2)).comp (listAppend' hi.fst' hi.snd')
  exact bool_and.comp ((bool_and.comp (hv.prod guard_time)).prod (hn.comp compiled_time))

end Time
end NspFormalization.StandardRowOrder
