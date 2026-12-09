import NspFormalization.StandardRowQueries
import NspFormalization.StandardParentPartitionState

namespace NspFormalization.StandardRowState

open StandardIndexEncoding StandardRowQueries
open Cslib.Logic.PL hiding occurrences
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- The input already has its display header. Insert a singleton child block,
    using the original binary variable identifier. Empty malformed names
    remain empty. -/
def initName (a : Name) : Name :=
  if a.2 = [] then a else (a.1,display a :: a.1 :: a.2.tail)

def stripChild (a : Name) : Name :=
  if a.2.tail = [] then a else (a.1,display a :: old a)

def initial (I : Packet A) : Packet A := StandardParentPartitionState.relabel initName I

def saved (I : Packet A) : Packet A := StandardParentPartitionState.relabel stripChild I

@[simp] theorem initName_id (a : Name) : (initName a).1 = a.1 := by
  simp [initName]; split <;> rfl

@[simp] theorem initName_display (a : Name) : display (initName a) = display a := by
  simp [initName]; split <;> rfl

theorem initName_child (a : Name) (h : a.2 ≠ []) : child (initName a) = a.1 := by
  simp [initName,h,child]

@[simp] theorem stripChild_initName (a : Name) : stripChild (initName a) = a := by
  rcases a with ⟨i,l⟩
  cases l <;> simp [stripChild,initName,display,old]

theorem saved_initial (I : Packet A) : saved (initial I) = I := by
  simp [saved,initial,StandardParentPartitionState.relabel,Constraint.relabel,List.map_map,Function.comp_def]

/-- Replace only the second header. Malformed names with fewer than two
    header entries are left unchanged. -/
def replaceChild (c : Nat) (a : Name) : Name :=
  if a.2.tail = [] then a else (a.1,display a :: c :: old a)

@[simp] theorem replaceChild_id (c : Nat) (a : Name) : (replaceChild c a).1 = a.1 := by
  simp [replaceChild]; split <;> rfl

@[simp] theorem replaceChild_display (c : Nat) (a : Name) : display (replaceChild c a) = display a := by
  simp [replaceChild]; split <;> rfl

@[simp] theorem replaceChild_old (c : Nat) (a : Name) : old (replaceChild c a) = old a := by
  simp [replaceChild]; split <;> rfl

@[simp] theorem stripChild_replaceChild (c : Nat) (a : Name) : stripChild (replaceChild c a) = stripChild a := by
  rcases a with ⟨i,l⟩
  cases l with
  | nil => rfl
  | cons d t => cases t <;> simp [replaceChild,stripChild,display,old]

theorem replaceChild_child (c : Nat) (a : Name) (h : a.2.tail ≠ []) : child (replaceChild c a) = c := by
  simp [replaceChild,h,child]

@[simp] theorem replaceChild_length (c : Nat) (a : Name) : (replaceChild c a).2.length = a.2.length := by
  rcases a with ⟨i,l⟩
  cases l with
  | nil => rfl
  | cons d t => cases t <;> simp [replaceChild,display,old]

@[simp] theorem replaceChild_self (a : Name) : replaceChild (child a) a = a := by
  rcases a with ⟨i,l⟩
  cases l with
  | nil => rfl
  | cons d t => cases t <;> simp [replaceChild,display,child,old]

/-- Candidates must occur in the specified positive display. The input
    order of candidates is immaterial to the induced equivalence relation. -/
def available (I : Packet A) (d c : Nat) : Bool :=
  !(decide (d = 0)) && (occurrences I).any fun a =>
    decide (display a.2 = d) && decide (child a.2 = c)

def legal (I : Packet A) (d : Nat) (cs : List Nat) : List Nat := cs.filter (available I d)

theorem legal_iff (I : Packet A) (d : Nat) (cs : List Nat) (c : Nat) : c ∈ legal I d cs ↔
    c ∈ cs ∧ d ≠ 0 ∧ ∃ a ∈ occurrences I, display a.2 = d ∧ child a.2 = c := by
  simp [legal,available,List.any_eq_true]

/-- Collapse exactly the selected child labels within a positive display. -/
def redirect (d : Nat) (cs : List Nat) (e c : Nat) : Nat :=
  if d ≠ 0 ∧ e = d ∧ c ∈ cs then cs.headD c else c

theorem redirect_of_mem (d : Nat) (cs : List Nat) (e c : Nat)
    (hd : d ≠ 0) (he : e = d) (hc : c ∈ cs) : redirect d cs e c = cs.headD c := by
  simp [redirect,hd,he,hc]

theorem redirect_eq_iff (d : Nat) (cs : List Nat) (e c k : Nat) :
    redirect d cs e c = redirect d cs e k ↔ c = k ∨ (d ≠ 0 ∧ e = d ∧ c ∈ cs ∧ k ∈ cs) := by
  cases cs with
  | nil => simp [redirect]
  | cons r rs =>
    by_cases hd : d ≠ 0
    · by_cases he : e = d
      · by_cases hc : c ∈ r::rs <;> by_cases hk : k ∈ r::rs
        · simp [redirect,hd,he,hc,hk]
        · simp [redirect,hd,he,hc,hk]
          constructor
          · intro h; subst k; exact (hk (by simp)).elim
          · intro h; subst k; exact (hk hc).elim
        · simp [redirect,hd,he,hc,hk]
          constructor
          · intro h; subst c; exact (hc (by simp)).elim
          · intro h; subst c; exact (hc hk).elim
        · simp [redirect,hd,he,hc,hk]
      · simp [redirect,hd,he]
    · simp [redirect,hd]

theorem redirect_source (d : Nat) (cs : List Nat) (e c : Nat) :
    redirect d cs e c = c ∨ redirect d cs e c ∈ cs := by
  unfold redirect
  split
  · rename_i h
    cases cs with
    | nil => simp at h
    | cons r rs => simp
  · exact Or.inl rfl

def rename (d : Nat) (cs : List Nat) (a : Name) : Name :=
  replaceChild (redirect d cs (display a) (child a)) a

def merge (I : Packet A) (d : Nat) (cs : List Nat) : Packet A :=
  StandardParentPartitionState.relabel (rename d (legal I d cs)) I

@[simp] theorem rename_id (d : Nat) (cs : List Nat) (a : Name) : (rename d cs a).1 = a.1 := by
  simp [rename]

@[simp] theorem rename_display (d : Nat) (cs : List Nat) (a : Name) : display (rename d cs a) = display a := by
  simp [rename]

@[simp] theorem rename_old (d : Nat) (cs : List Nat) (a : Name) : old (rename d cs a) = old a := by
  simp [rename]

@[simp] theorem rename_length (d : Nat) (cs : List Nat) (a : Name) : (rename d cs a).2.length = a.2.length := by
  simp [rename]

@[simp] theorem stripChild_rename (d : Nat) (cs : List Nat) (a : Name) : stripChild (rename d cs a) = stripChild a := by
  simp [rename]

theorem rename_child (d : Nat) (cs : List Nat) (a : Name) (h : a.2.tail ≠ []) :
    child (rename d cs a) = redirect d cs (display a) (child a) := replaceChild_child _ _ h

theorem rename_other (d : Nat) (cs : List Nat) (a : Name) (h : display a ≠ d ∨ d = 0 ∨ child a ∉ cs) :
    rename d cs a = a := by
  rcases h with he | hd | hc
  · simp [rename,redirect,he]
  · simp [rename,redirect,hd]
  · simp [rename,redirect,hc]

theorem saved_merge (I : Packet A) (d : Nat) (cs : List Nat) : saved (merge I d cs) = saved I := by
  simp [saved,merge,StandardParentPartitionState.relabel,Constraint.relabel,List.map_map,Function.comp_def]

/-- Even the literal relation lists (including hard constraints) are fixed
    throughout child restarts, separately in both halves of the packet. -/
theorem relations_merge (I : Packet A) (d : Nat) (cs : List Nat) :
    (merge I d cs).1.map Constraint.rel = I.1.map Constraint.rel ∧
    (merge I d cs).2.map Constraint.rel = I.2.map Constraint.rel := by
  simp [merge,StandardParentPartitionState.relabel,Constraint.relabel,List.map_map,Function.comp_def]

theorem initial_valid [DecidableEq S] (n : Nat) (I : Packet A)
    (h : valid (n+1) (I.1 ++ I.2) = true) : valid (n+2) ((initial I).1 ++ (initial I).2) = true := by
  apply StandardParentPartitionState.relabel_valid initName (n+1) (n+2) I h initName_id
  intro a ha
  have hl := ((valid_iff _ _).mp h).2.1 a ha
  have hn : a.2.2 ≠ [] := by intro he; simp [he] at hl
  simp [initName,hn,List.length_tail,hl]

theorem merge_valid [DecidableEq S] (n : Nat) (I : Packet A) (d : Nat) (cs : List Nat)
    (h : valid (n+2) (I.1 ++ I.2) = true) : valid (n+2) ((merge I d cs).1 ++ (merge I d cs).2) = true := by
  apply StandardParentPartitionState.relabel_valid (rename d (legal I d cs)) (n+2) (n+2) I h (rename_id _ _)
  intro a ha
  rw [rename_length]
  exact ((valid_iff _ _).mp h).2.1 a ha

/-- On well-formed states the occurrences are the same, with changed headers
    only. This includes duplicate occurrences and unused display labels. -/
theorem occurrences_merge (I : Packet A) (d : Nat) (cs : List Nat)
    (h : (I.1 ++ I.2).WellFormed (StandardNetwork.arity A)) :
    occurrences (merge I d cs) = (occurrences I).map (fun a => (a.1,rename d (legal I d cs) a.2)) :=
  StandardParentPartitionState.occurrences_relabel _ _ h

theorem tail_ne_nil_of_valid [DecidableEq S] (n : Nat) (I : Packet A)
    (h : valid (n+2) (I.1 ++ I.2) = true) (a : Tag S) (ha : a ∈ occurrences I) : a.2.2.tail ≠ [] := by
  intro he
  have hl := ((valid_iff _ _).mp h).2.1 a ha
  have ht := (List.length_tail (l := a.2.2))
  simp only [he,List.length_nil,hl] at ht
  omega

/-- Every new child label is an existing label of the same display. -/
theorem merge_label_source [DecidableEq S] (n : Nat) (I : Packet A) (d : Nat) (cs : List Nat)
    (h : valid (n+2) (I.1 ++ I.2) = true) (a : Tag S) (ha : a ∈ occurrences (merge I d cs)) :
    ∃ b ∈ occurrences I, display a.2 = display b.2 ∧ child a.2 = child b.2 := by
  rw [occurrences_merge I d cs ((valid_iff _ _).mp h).1] at ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  simp only [rename_display,rename_child _ _ _ (tail_ne_nil_of_valid n I h x hx)]
  rcases redirect_source d (legal I d cs) (display x.2) (child x.2) with he | hm
  · exact ⟨x,hx,rfl,he⟩
  · obtain ⟨_,hd,b,hb,hb₁,hb₂⟩ := (legal_iff I d cs _).mp hm
    by_cases he : display x.2 = d
    · exact ⟨b,hb,he.trans hb₁.symm,hb₂.symm⟩
    · exact ⟨x,hx,rfl,by simp [redirect,hd,he]⟩

/-- Exactly the old child equalities and the requested legal merge are
    present in each display after a restart. -/
theorem merge_eq_iff [DecidableEq S] (n : Nat) (I : Packet A) (d : Nat) (cs : List Nat)
    (h : valid (n+2) (I.1 ++ I.2) = true) (a b : Tag S)
    (ha : a ∈ occurrences I) (hb : b ∈ occurrences I) (hd : display a.2 = display b.2) :
    child (rename d (legal I d cs) a.2) = child (rename d (legal I d cs) b.2) ↔
    child a.2 = child b.2 ∨ (d ≠ 0 ∧ display a.2 = d ∧ child a.2 ∈ legal I d cs ∧ child b.2 ∈ legal I d cs) := by
  rw [rename_child _ _ _ (tail_ne_nil_of_valid n I h a ha),
    rename_child _ _ _ (tail_ne_nil_of_valid n I h b hb), ← hd,redirect_eq_iff]

/-- In particular, all fine lists between newly identified children are
    restored by the very next base query, not left in a relaxed form. -/
theorem base_kept_after_merge [DecidableEq S] (n : Nat) (I : Packet A) (d : Nat) (cs : List Nat)
    (h : valid (n+2) (I.1 ++ I.2) = true) (a b : Tag S)
    (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (hd : display a.2 = d) (hd' : display b.2 = d)
    (h₁ : child a.2 ∈ legal I d cs) (h₂ : child b.2 ∈ legal I d cs) :
    opened baseRow (rename d (legal I d cs) a.2) (rename d (legal I d cs) b.2) = false := by
  have hne := ((legal_iff I d cs _).mp h₁).2.1
  have he := (merge_eq_iff n I d cs h a b ha hb (hd.trans hd'.symm)).mpr (Or.inr ⟨hne,hd,h₁,h₂⟩)
  rw [base_opened]
  simp [inter,he]


abbrev BlockKey := Nat × Nat

def keys (I : Packet A) : List BlockKey :=
  (occurrences I).map fun a => (display a.2,child a.2)

def moveKey (d : Nat) (cs : List Nat) (k : BlockKey) : BlockKey := (k.1,redirect d cs k.1 k.2)

theorem keys_merge [DecidableEq S] (n : Nat) (I : Packet A) (d : Nat) (cs : List Nat)
    (h : valid (n+2) (I.1 ++ I.2) = true) :
    keys (merge I d cs) = (keys I).map (moveKey d (legal I d cs)) := by
  unfold keys
  rw [occurrences_merge I d cs ((valid_iff _ _).mp h).1,List.map_map,List.map_map]
  apply List.map_congr_left
  intro a ha
  simp [moveKey,rename_child _ _ _ (tail_ne_nil_of_valid n I h a ha)]

private theorem classCount_map {B C : Type} (p : C → C → Bool) (f : B → C) (xs : List B) :
    ParentSearch.classCount p (xs.map f) = ParentSearch.classCount (fun x y => p (f x) (f y)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ParentSearch.classCount,List.any_map,Function.comp_def,ih]

/-- The progress measure may include inactive keys. These are never merged,
    and thus do not affect strict decrease at a genuine child restart. -/
def count (I : Packet A) : Nat := ParentSearch.classCount (fun x y => decide (x = y)) (keys I)

theorem count_bound (I : Packet A) : count I ≤ (occurrences I).length := by
  simpa [count,keys] using ParentSearch.classCount_bound (fun (x y : BlockKey) => decide (x = y)) (keys I)

theorem count_decreases [DecidableEq S] (n : Nat) (I : Packet A) (d : Nat) (cs : List Nat)
    (h : valid (n+2) (I.1 ++ I.2) = true) (c k : Nat) (hne : c ≠ k)
    (hc : c ∈ legal I d cs) (hk : k ∈ legal I d cs) : count (merge I d cs) < count I := by
  unfold count
  rw [keys_merge n I d cs h,classCount_map]
  let f := moveKey d (legal I d cs)
  change ParentSearch.classCount (fun x y => decide (f x = f y)) (keys I) < _
  apply ParentSearch.classCount_strict
  · exact ⟨fun _ => by simp,fun h => by simpa [eq_comm] using h,fun h h' => by simpa using (of_decide_eq_true h).trans (of_decide_eq_true h')⟩
  · exact ⟨fun _ => by simp,fun h => by simpa [eq_comm] using h,fun h h' => by simpa using (of_decide_eq_true h).trans (of_decide_eq_true h')⟩
  · intro x y he
    have he' : x = y := of_decide_eq_true he
    subst y
    simp
  · obtain ⟨_,hd,a,ha,ha₁,ha₂⟩ := (legal_iff I d cs c).mp hc
    obtain ⟨_,_,b,hb,hb₁,hb₂⟩ := (legal_iff I d cs k).mp hk
    have hm : (d,c) ∈ keys I := List.mem_map.mpr ⟨a,ha,by rw [ha₁,ha₂]⟩
    have hm' : (d,k) ∈ keys I := List.mem_map.mpr ⟨b,hb,by rw [hb₁,hb₂]⟩
    refine ⟨(d,c),hm,(d,k),hm',by simp [hne],?_⟩
    simp only [decide_eq_true_eq,f,moveKey,Prod.mk.injEq,true_and]
    exact (redirect_eq_iff d (legal I d cs) d c k).mpr (Or.inr ⟨hd,rfl,hc,hk⟩)

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

def encMove : (Nat × List Nat) ↪ List Bool := encProd encNat (encList encNat)
def encBlockKey : BlockKey ↪ List Bool := encProd encNat encNat

theorem initName_time : ComputableInPolyTime initName encName encName := by
  have hi := fst encNat (encList encNat)
  have hs := snd encNat (encList encNat)
  have ht := (listTail encNat).comp hs
  have hn := hi.prod ((cons encNat).comp (display_time.prod ((cons encNat).comp (hi.prod ht))))
  change ComputableInPolyTime initName (encProd encNat (encList encNat)) (encProd encNat (encList encNat))
  unfold initName
  simpa only [decide_eq_true_eq,Function.comp_def] using (ComputableInPolyTime.ite (decide_eq' hs (const [])) id' hn)

theorem stripChild_time : ComputableInPolyTime stripChild encName encName := by
  have hi := fst encNat (encList encNat)
  have ht := (listTail encNat).comp (snd encNat (encList encNat))
  have hn := hi.prod ((cons encNat).comp (display_time.prod old_time))
  change ComputableInPolyTime stripChild (encProd encNat (encList encNat)) (encProd encNat (encList encNat))
  unfold stripChild
  simpa only [decide_eq_true_eq,Function.comp_def] using (ComputableInPolyTime.ite (decide_eq' ht (const [])) id' hn)

private theorem relabel_time {f : Name → Name} (hf : ComputableInPolyTime f encName encName) :
    ComputableInPolyTime (StandardParentPartitionState.relabel (A := A) f) (encPacket (A := A)) (encPacket (A := A)) := by
  have hc : ComputableInPolyTime (Constraint.relabel f : InConstraint A → InConstraint A) (encInC A) (encInC A) :=
    encConstraint_mk_polyTime (encConstraint_rel_polyTime id') ((map hf).comp (encConstraint_scope_polyTime id'))
  exact ((map hc).comp (fst (encInput A) (encInput A))).prod ((map hc).comp (snd (encInput A) (encInput A)))

theorem initial_time : ComputableInPolyTime (initial (A := A)) (encPacket (A := A)) (encPacket (A := A)) :=
  relabel_time initName_time

theorem saved_time : ComputableInPolyTime (saved (A := A)) (encPacket (A := A)) (encPacket (A := A)) :=
  relabel_time stripChild_time

theorem replaceChild_time : ComputableInPolyTime (fun p : Nat × Name => replaceChild p.1 p.2)
    (encProd encNat encName) encName := by
  have hc := fst encNat encName
  have hn := snd encNat encName
  have ht := (listTail encNat).comp hn.snd'
  have hnew := hn.fst'.prod ((cons encNat).comp ((display_time.comp hn).prod
    ((cons encNat).comp (hc.prod (old_time.comp hn)))))
  unfold replaceChild
  simpa only [decide_eq_true_eq,Function.comp_def] using (ComputableInPolyTime.ite (decide_eq' ht (const [])) hn hnew)

theorem available_time : ComputableInPolyTime (fun p : (Packet A × Nat) × Nat => available p.1.1 p.1.2 p.2)
    (encProd (encProd (encPacket (A := A)) encNat) encNat) encBool := by
  let e := encProd (encProd (encPacket (A := A)) encNat) encNat
  have hp := fst (encProd (encPacket (A := A)) encNat) encNat
  have ha : ComputableInPolyTime (fun p : (Packet A × Nat) × Nat => (occurrences p.1.1).any fun a =>
      decide (display a.2 = p.1.2) && decide (child a.2 = p.2)) e encBool := by
    apply anyWithInput (occurrences_time.comp hp.fst')
    have hq := fst e (encTag A)
    have ht := snd e (encTag A)
    exact bool_and.comp ((decide_eq' (display_time.comp ht.snd') hq.fst'.snd').prod
      (decide_eq' (child_time.comp ht.snd') hq.snd'))
  exact bool_and.comp ((bool_not.comp (decide_eq' hp.snd' (const 0))).prod ha)

theorem legal_time : ComputableInPolyTime (fun p : Packet A × (Nat × List Nat) => legal p.1 p.2.1 p.2.2)
    (encProd (encPacket (A := A)) encMove) (encList encNat) := by
  let e := encProd (encPacket (A := A)) encMove
  apply filterWithInput (snd (encPacket (A := A)) encMove).snd'
  have hp := fst e encNat
  have hc := snd e encNat
  exact available_time.comp ((hp.fst'.prod hp.snd'.fst').prod hc)

theorem redirect_time : ComputableInPolyTime (fun p : (Nat × List Nat) × BlockKey => redirect p.1.1 p.1.2 p.2.1 p.2.2)
    (encProd encMove encBlockKey) encNat := by
  let e := encProd encMove encBlockKey
  have hp := fst encMove encBlockKey
  have hk := snd encMove encBlockKey
  have hm : ComputableInPolyTime (fun p : (Nat × List Nat) × BlockKey => p.1.2.any fun c => decide (c = p.2.2)) e encBool := by
    apply anyWithInput hp.snd'
    exact decide_eq' (snd e encNat) (fst e encNat).snd'.snd'
  have hg := bool_and.comp ((bool_not.comp (decide_eq' hp.fst' (const 0))).prod
    (bool_and.comp ((decide_eq' hk.fst' hp.fst').prod hm)))
  have ht := listHeadDWithInput hp.snd' hk.snd'
  have h := ComputableInPolyTime.ite hg ht hk.snd'
  convert h using 1
  funext p
  simp [redirect,List.any_eq_true]

theorem rename_time : ComputableInPolyTime (fun p : (Nat × List Nat) × Name => rename p.1.1 p.1.2 p.2)
    (encProd encMove encName) encName := by
  have hp := fst encMove encName
  have hn := snd encMove encName
  have hk := (display_time.comp hn).prod (child_time.comp hn)
  exact replaceChild_time.comp ((redirect_time.comp (hp.prod hk)).prod hn)

theorem renameC_time : ComputableInPolyTime (fun p : (Nat × List Nat) × InConstraint A => p.2.relabel (rename p.1.1 p.1.2))
    (encProd encMove (encInC A)) (encInC A) := by
  have hp := fst encMove (encInC A)
  have hc := snd encMove (encInC A)
  exact encConstraint_mk_polyTime (encConstraint_rel_polyTime hc) (mapWith rename_time hp (encConstraint_scope_polyTime hc))

theorem merge_time : ComputableInPolyTime (fun p : Packet A × (Nat × List Nat) => merge p.1 p.2.1 p.2.2)
    (encProd (encPacket (A := A)) encMove) (encPacket (A := A)) := by
  let e := encProd (encPacket (A := A)) encMove
  have hi := fst (encPacket (A := A)) encMove
  have hm : ComputableInPolyTime (fun p : Packet A × (Nat × List Nat) => (p.2.1,legal p.1 p.2.1 p.2.2)) e encMove :=
    (snd (encPacket (A := A)) encMove).fst'.prod legal_time
  have h₁ := mapWith renameC_time hm hi.fst'
  have h₂ := mapWith renameC_time hm hi.snd'
  exact h₁.prod h₂

end Time

end NspFormalization.StandardRowState
