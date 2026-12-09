import NspFormalization.StandardParentQueries

namespace NspFormalization.StandardRowQueries

open Cslib.Logic.PL Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime StandardIndexEncoding

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- The first two annotation entries name the display and tentative child
    block. Display zero denotes nonparticipation. Positive display names
    are in the prescribed window order. The tail contains old indices. -/
abbrev Packet (A : Palette.{0,v,0} S X) := Input A × Input A

/-- One tested row: display, centre child block, front orientation, targets.
    Display zero gives the base query. -/
abbrev Row := Nat × (Nat × (Bool × List Nat))

def baseRow : Row := (0,0,true,[])
def display (a : Name) : Nat := a.2.headD 0
def child (a : Name) : Nat := a.2.tail.headD 0
def old (a : Name) : List Nat := a.2.tail.tail

def inDisplay (q : Row) (a : Name) : Bool :=
  !(decide (q.1 = 0)) && decide (display a = q.1)

def centre (q : Row) (a : Name) : Bool := inDisplay q a && decide (child a = q.2.1)

def target (q : Row) (a : Name) : Bool := inDisplay q a && q.2.2.2.any (fun n => decide (n = child a))

def inter (a b : Name) : Bool :=
  !(decide (display a = 0)) && decide (display a = display b) && !(decide (child a = child b))

def selected (q : Row) (a b : Name) : Bool :=
  (centre q a && target q b) || (target q a && centre q b)

def opened (q : Row) (a b : Name) : Bool := inter a b && !(selected q a b)

abbrev Key := Nat × (Nat × Nat)

/-- A tested centre is placed first (or last); all other children retain
    their block order. The first key coordinate orders entire windows. -/
def key (q : Row) (a : Name) : Key :=
  (display a, (if centre q a = q.2.2.1 then 0 else 1, child a))

def keyLT (a b : Key) : Bool :=
  decide (a.1 < b.1) || (decide (a.1 = b.1) &&
    (decide (a.2.1 < b.2.1) || (decide (a.2.1 = b.2.1) && decide (a.2.2 < b.2.2))))

theorem keyLT_iff (a b : Key) : keyLT a b = true ↔
    a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2))) := by
  simp [keyLT]

@[simp] theorem keyLT_self (a : Key) : keyLT a a = false := by simp [keyLT]

theorem keyLT_trans {a b c : Key} (h : keyLT a b = true) (h' : keyLT b c = true) : keyLT a c = true := by
  rw [keyLT_iff] at h h' ⊢
  omega

theorem keyLT_total (a b : Key) : keyLT a b = true ∨ a = b ∨ keyLT b a = true := by
  rcases a with ⟨i,j,k⟩; rcases b with ⟨l,m,n⟩
  simp only [keyLT_iff,Prod.mk.injEq]
  omega

theorem key_window (q : Row) (a b : Name) (h : display a < display b) : keyLT (key q a) (key q b) = true :=
  (keyLT_iff _ _).mpr (Or.inl h)

theorem key_eq_of_blocks (q : Row) (a b : Name) (hd : display a = display b) (hc : child a = child b) :
    key q a = key q b := by
  simp only [key,centre,inDisplay,hd,hc]
  rfl

theorem key_ne_of_children (q : Row) (a b : Name) (h : child a ≠ child b) : key q a ≠ key q b :=
  fun he => h (congrArg (fun k : Key => k.2.2) he)

theorem key_row_front (q : Row) (a b : Name) (ha : centre q a = true)
    (hb : centre q b = false) (hf : q.2.2.1 = true) (hd : display a = display b) :
    keyLT (key q a) (key q b) = true := by
  simp [keyLT,key,ha,hb,hf,hd]

theorem key_row_back (q : Row) (a b : Name) (ha : centre q a = true)
    (hb : centre q b = false) (hf : q.2.2.1 = false) (hd : display a = display b) :
    keyLT (key q b) (key q a) = true := by
  simp [keyLT,key,ha,hb,hf,hd]

/-- Count occurrences strictly below the key. Duplicates are harmless and
    the label is at most the length of the actual input occurrence list. -/
def index (q : Row) (ts : List (Tag S)) (a : Name) : Nat :=
  (ts.filter fun p => keyLT (key q p.2) (key q a)).length

def rename (q : Row) (ts : List (Tag S)) (a : Name) : Name :=
  if a.2 = [] then a else (a.1,index q ts a :: old a)

theorem rename_nonempty (q : Row) (ts : List (Tag S)) (a : Name) (h : a.2 ≠ []) :
    rename q ts a = (a.1,index q ts a :: old a) := by simp [rename,h]

@[simp] theorem rename_name (q : Row) (ts : List (Tag S)) (a : Name) : (rename q ts a).1 = a.1 := by
  simp [rename]; split <;> rfl

def renameTag (q : Row) (ts : List (Tag S)) (a : Tag S) : Tag S := (a.1,rename q ts a.2)

theorem index_bound (q : Row) (ts : List (Tag S)) (a : Name) : index q ts a ≤ ts.length :=
  List.length_filter_le _ _

private theorem filter_len_le {α : Type} (l : List α) (p r : α → Bool)
    (h : ∀ a ∈ l, p a = true → r a = true) : (l.filter p).length ≤ (l.filter r).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a List.mem_cons_self
    cases hp : p a <;> cases hr : r a <;> simp [hp,hr] at ha ⊢ <;> omega

private theorem filter_len_lt {α : Type} (l : List α) (p r : α → Bool)
    (h : ∀ a ∈ l, p a = true → r a = true)
    (a : α) (ha : a ∈ l) (hp : p a = false) (hr : r a = true) :
    (l.filter p).length < (l.filter r).length := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have ht : ∀ z ∈ l, p z = true → r z = true := fun z hz => h z (List.mem_cons_of_mem _ hz)
    rcases List.mem_cons.mp ha with he | he
    · subst b
      have hl := filter_len_le l p r ht
      simp [hp,hr]; omega
    · have hl := ih ht he
      have hb := h b List.mem_cons_self
      cases hpb : p b <;> cases hrb : r b <;> simp [hpb,hrb] at hb ⊢ <;> omega

theorem index_lt (q : Row) (ts : List (Tag S)) (a b : Name) (s : S) (ha : (s,a) ∈ ts)
    (h : keyLT (key q a) (key q b) = true) : index q ts a < index q ts b := by
  exact filter_len_lt ts _ _ (fun _ _ hp => keyLT_trans hp h) (s,a) ha (keyLT_self _) h

theorem index_eq (q : Row) (ts : List (Tag S)) (a b : Name) (h : key q a = key q b) :
    index q ts a = index q ts b := by simp [index,h]

theorem index_lt_iff (q : Row) (ts : List (Tag S)) (a b : Name) (s t : S)
    (ha : (s,a) ∈ ts) (hb : (t,b) ∈ ts) : index q ts a < index q ts b ↔ keyLT (key q a) (key q b) = true := by
  constructor
  · intro h
    rcases keyLT_total (key q a) (key q b) with h' | h' | h'
    · exact h'
    · exact False.elim ((Nat.ne_of_lt h) (index_eq q ts a b h'))
    · exact False.elim (Nat.lt_asymm h (index_lt q ts b a t hb h'))
  · exact index_lt q ts a b s ha

theorem index_eq_iff (q : Row) (ts : List (Tag S)) (a b : Name) (s t : S)
    (ha : (s,a) ∈ ts) (hb : (t,b) ∈ ts) : index q ts a = index q ts b ↔ key q a = key q b := by
  constructor
  · intro h
    rcases keyLT_total (key q a) (key q b) with h' | h' | h'
    · exact False.elim (Nat.ne_of_lt (index_lt q ts a b s ha h') h)
    · exact h'
    · exact False.elim (Nat.ne_of_lt (index_lt q ts b a t hb h') h.symm)
  · exact index_eq q ts a b

theorem index_eq_blocks (q : Row) (ts : List (Tag S)) (a b : Name) (s t : S)
    (ha : (s,a) ∈ ts) (hb : (t,b) ∈ ts) :
    index q ts a = index q ts b ↔ display a = display b ∧ child a = child b := by
  rw [index_eq_iff q ts a b s t ha hb]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h,congrArg (fun k : Key => k.2.2) h⟩
  · rintro ⟨hd,hc⟩
    exact key_eq_of_blocks q a b hd hc

theorem index_window (q : Row) (ts : List (Tag S)) (a b : Name) (s : S)
    (ha : (s,a) ∈ ts) (h : display a < display b) : index q ts a < index q ts b :=
  index_lt q ts a b s ha (key_window q a b h)

/-- Relax only the binary list; sort guards and their occurrences remain. -/
def openRel (r : StandardNetwork.Rel A) : StandardNetwork.Rel A :=
  match r with
  | .inl s => .inl s
  | .inr ⟨s,t,_⟩ => .inr ⟨s,t,fun _ => true⟩

def chooseRel (b : Bool) (r : StandardNetwork.Rel A) : StandardNetwork.Rel A :=
  if b then openRel r else r

def rowC (q : Row) (ts : List (Tag S)) (c : InConstraint A) : InConstraint A :=
  ⟨chooseRel (opened q (c.scope.headD (0,[])) (c.scope.tail.headD (0,[]))) c.rel,
    c.scope.map (rename q ts)⟩

def keepC (q : Row) (ts : List (Tag S)) (c : InConstraint A) : InConstraint A := c.relabel (rename q ts)

def occurrences (I : Packet A) : List (Tag S) := tags (I.1 ++ I.2)

def compiled (q : Row) (I : Packet A) : Packet A :=
  (I.1.map (rowC q (occurrences I)), I.2.map (keepC q (occurrences I)))

def query (q : Row) (I : Packet A) : Input A := (compiled q I).1 ++ (compiled q I).2

def original (q : Row) (I : Packet A) : Input A := (I.1 ++ I.2).map (keepC q (occurrences I))

@[simp] theorem chooseRel_arity (b : Bool) (r : StandardNetwork.Rel A) :
    StandardNetwork.arity A (chooseRel b r) = StandardNetwork.arity A r := by
  cases b <;> cases r <;> rfl

@[simp] theorem chooseRel_slots (b : Bool) (r : StandardNetwork.Rel A) :
    StandardCertificateTime.slots (chooseRel b r) = StandardCertificateTime.slots r := by
  cases b <;> cases r <;> rfl

@[simp] theorem rowC_tags (q : Row) (ts : List (Tag S)) (c : InConstraint A) :
    tagsC (rowC q ts c) = (tagsC c).map (renameTag q ts) := by
  rcases c with ⟨r,l⟩
  cases l with
  | nil => simp [rowC,tagsC,renameTag,rename]
  | cons a rest => cases rest <;> simp [rowC,tagsC,renameTag,rename]

@[simp] theorem keepC_tags (q : Row) (ts : List (Tag S)) (c : InConstraint A) :
    tagsC (keepC q ts c) = (tagsC c).map (renameTag q ts) := by
  rcases c with ⟨r,l⟩
  cases l with
  | nil => simp [keepC,Constraint.relabel,tagsC,renameTag,rename]
  | cons a rest => cases rest <;> simp [keepC,Constraint.relabel,tagsC,renameTag,rename]

theorem tags_append (F G : Input A) : tags (F ++ G) = tags F ++ tags G := by
  simp [tags,List.flatMap_append]

theorem tags_rowMap (q : Row) (ts : List (Tag S)) (F : Input A) :
    tags (F.map (rowC q ts)) = (tags F).map (renameTag q ts) := by
  simp [tags,List.flatMap_map,List.map_flatMap]

theorem tags_keepMap (q : Row) (ts : List (Tag S)) (F : Input A) :
    tags (F.map (keepC q ts)) = (tags F).map (renameTag q ts) := by
  simp [tags,List.flatMap_map,List.map_flatMap]

theorem tags_query (q : Row) (I : Packet A) : tags (query q I) = (occurrences I).map (renameTag q (occurrences I)) := by
  simp [query,compiled,tags_append,tags_rowMap,tags_keepMap,occurrences,List.map_append]

theorem tags_original (q : Row) (I : Packet A) : tags (original q I) = tags (query q I) := by
  rw [original,tags_keepMap,tags_query]; rfl

@[simp] theorem rowC_arity (q : Row) (ts : List (Tag S)) (c : InConstraint A) :
    (rowC q ts c).scope.length = StandardNetwork.arity A (rowC q ts c).rel ↔
      c.scope.length = StandardNetwork.arity A c.rel := by simp [rowC]

@[simp] theorem keepC_arity (q : Row) (ts : List (Tag S)) (c : InConstraint A) :
    (keepC q ts c).scope.length = StandardNetwork.arity A (keepC q ts c).rel ↔
      c.scope.length = StandardNetwork.arity A c.rel := by simp [keepC,Constraint.relabel]

theorem query_wf (q : Row) (I : Packet A) (h : (I.1 ++ I.2).WellFormed (StandardNetwork.arity A)) :
    (query q I).WellFormed (StandardNetwork.arity A) := by
  intro c hc
  simp only [query,compiled,List.mem_append,List.mem_map] at hc
  rcases hc with ⟨e,he,rfl⟩ | ⟨e,he,rfl⟩
  · exact (rowC_arity q _ e).mpr (h e (List.mem_append_left _ he))
  · exact (keepC_arity q _ e).mpr (h e (List.mem_append_right _ he))

theorem query_valid [DecidableEq S] (d : Nat) (q : Row) (I : Packet A)
    (h : valid (d+2) (I.1 ++ I.2) = true) : valid (d+1) (query q I) = true := by
  obtain ⟨hw,hl,hc⟩ := (valid_iff _ _).mp h
  apply (valid_iff _ _).mpr
  refine ⟨query_wf q I hw,?_,?_⟩
  · intro a ha
    rw [tags_query] at ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    have hn : p.2.2 ≠ [] := by
      intro he
      have hh := hl p hp
      rw [he] at hh
      simp at hh
    change (rename q (occurrences I) p.2).2.length = d+1
    rw [rename_nonempty q _ _ hn]
    simp only [old,List.length_cons,List.length_tail,hl p hp]
    omega
  · intro a ha b hb he
    rw [tags_query] at ha hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    exact congrArg (renameTag q (occurrences I)) (hc p hp r hr (by simpa [renameTag] using he))

section Semantics

open StandardParentQueries (Values Holds All Annotated native_iff)

theorem inter_iff (a b : Name) : inter a b = true ↔
    display a ≠ 0 ∧ display a = display b ∧ child a ≠ child b := by
  simp [inter,and_assoc]

theorem selected_iff (q : Row) (a b : Name) : selected q a b = true ↔
    q.1 ≠ 0 ∧ display a = q.1 ∧ display b = q.1 ∧
      ((child a = q.2.1 ∧ child b ∈ q.2.2.2) ∨ (child b = q.2.1 ∧ child a ∈ q.2.2.2)) := by
  simp [selected,centre,target,inDisplay,List.any_eq_true]; tauto

theorem opened_iff (q : Row) (a b : Name) : opened q a b = true ↔
    inter a b = true ∧ selected q a b = false := by simp [opened]

@[simp] theorem base_opened (a b : Name) : opened baseRow a b = inter a b := by
  simp [opened,selected,centre,target,inDisplay,baseRow]

theorem opened_symm (q : Row) (a b : Name) : opened q a b = opened q b a := by
  have hi : inter a b = inter b a := by
    apply Bool.eq_iff_iff.mpr
    rw [inter_iff,inter_iff]
    constructor <;> rintro ⟨h,he,hn⟩ <;> exact ⟨by simpa only [← he] using h,he.symm,Ne.symm hn⟩
  simp [opened,selected,hi,Bool.or_comm,Bool.and_comm]

theorem rowC_holds_iff (q : Row) (ts : List (Tag S)) (g : Values X) (c : InConstraint A)
    (hw : c.scope.length = StandardNetwork.arity A c.rel) :
    Holds g (rowC q ts c) ↔ opened q (c.scope.headD (0,[])) (c.scope.tail.headD (0,[])) = true ∨
      Holds g (keepC q ts c) := by
  rcases c with ⟨r,l⟩
  cases r with
  | inl s =>
    cases l with
    | nil => simp [StandardNetwork.arity] at hw
    | cons a rest =>
      cases rest with
      | cons b rest => simp [StandardNetwork.arity] at hw
      | nil =>
        by_cases h : opened q a (0,[]) = true <;> simp [rowC,keepC,Constraint.relabel,Holds,chooseRel,openRel,h]
  | inr r =>
    rcases r with ⟨s,t,L⟩
    cases l with
    | nil => simp [StandardNetwork.arity] at hw
    | cons a rest =>
      cases rest with
      | nil => simp [StandardNetwork.arity] at hw
      | cons b rest =>
        cases rest with
        | cons z rest => simp [StandardNetwork.arity] at hw
        | nil =>
          by_cases h : opened q a b = true <;> simp [rowC,keepC,Constraint.relabel,Holds,chooseRel,openRel,h]

theorem all_query_iff (q : Row) (I : Packet A) (g : Values X)
    (hw : (I.1 ++ I.2).WellFormed (StandardNetwork.arity A)) :
    All g (query q I) ↔
      (∀ c ∈ I.1, opened q (c.scope.headD (0,[])) (c.scope.tail.headD (0,[])) = true ∨
        Holds g (keepC q (occurrences I) c)) ∧
      (∀ c ∈ I.2, Holds g (keepC q (occurrences I) c)) := by
  constructor
  · intro h
    constructor
    · intro c hc
      apply (rowC_holds_iff q _ g c (hw c (List.mem_append_left _ hc))).mp
      exact h _ (List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
    · intro c hc
      exact h _ (List.mem_append_right _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
  · rintro ⟨h₁,h₂⟩ c hc
    simp only [query,compiled,List.mem_append,List.mem_map] at hc
    rcases hc with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
    · exact (rowC_holds_iff q _ g a (hw a (List.mem_append_left _ ha))).mpr (h₁ a ha)
    · exact h₂ a ha

theorem annotated_query_iff {d : Nat} (M : StandardIndexedCertificate.Mask A d) (q : Row) (I : Packet A) (g : Values X) :
    Annotated M g (query q I) ↔ Annotated M g (original q I) := by
  simp only [Annotated,tags_original]

theorem native_query_iff [DecidableEq S] [∀ s, Nonempty (X s)] {d : Nat}
    (M : StandardIndexedCertificate.Mask A (d+1)) (q : Row) (I : Packet A)
    (h : valid (d+2) (I.1 ++ I.2) = true) :
    query q I ∈ StandardIndexedCertificate.problem M ↔
      Nonempty (Sigma X) ∧ ∃ g : Values X, Annotated M g (original q I) ∧
      (∀ c ∈ I.1, opened q (c.scope.headD (0,[])) (c.scope.tail.headD (0,[])) = true ∨
        Holds g (keepC q (occurrences I) c)) ∧
      (∀ c ∈ I.2, Holds g (keepC q (occurrences I) c)) := by
  rw [native_iff M _ (query_valid d q I h)]
  simp only [annotated_query_iff M q I,all_query_iff q I _ ((valid_iff _ _).mp h).1]

/-- The appended indices retain all previously chosen comparison letters. -/
theorem compare_old (d : Nat) (q : Row) (ts : List (Tag S)) (a b : Name)
    (ha : a.2 ≠ []) (hb : b.2 ≠ []) (k : Fin d) :
    compareIndices (d+1) (rename q ts a).2 (rename q ts b).2 k.succ = compareIndices d (old a) (old b) k := by
  simp [rename_nonempty q ts a ha,rename_nonempty q ts b hb,compareIndices]

theorem compare_new (d : Nat) (q : Row) (ts : List (Tag S)) (a b : Name)
    (ha : a.2 ≠ []) (hb : b.2 ≠ []) :
    compareIndices (d+1) (rename q ts a).2 (rename q ts b).2 0 = StandardIndexEncoding.cmp (index q ts a) (index q ts b) := by
  simp [rename_nonempty q ts a ha,rename_nonempty q ts b hb,compareIndices]

theorem row_indices (q : Row) (ts : List (Tag S)) (a b : Name) (s t : S)
    (ha : (s,a) ∈ ts) (hb : (t,b) ∈ ts) (hc : centre q a = true) (hc' : centre q b = false)
    (hd : display a = display b) :
    if q.2.2.1 then index q ts a < index q ts b else index q ts b < index q ts a := by
  cases h : q.2.2.1
  · simpa only [h, Bool.false_eq_true,ite_false] using index_lt q ts b a t hb (key_row_back q a b hc hc' h hd)
  · simpa only [h,ite_true] using index_lt q ts a b s ha (key_row_front q a b hc hc' h hd)

end Semantics

section Time

variable [Finite S] [∀ s t, Finite (A.Colour s t)]

def encRow : Row ↪ List Bool := encProd encNat (encProd encNat (encProd encBool (encList encNat)))
def encKey : Key ↪ List Bool := encProd encNat (encProd encNat encNat)
noncomputable def encPacket : Packet A ↪ List Bool := encProd (encInput A) (encInput A)
variable (A) in
noncomputable def encParams : (Row × List (Tag S)) ↪ List Bool :=
  encProd encRow (encList (encTag A))

theorem display_time : ComputableInPolyTime display encName encNat :=
  listHeadDWithInput (snd encNat (encList encNat)) (const 0)

theorem child_time : ComputableInPolyTime child encName encNat :=
  listHeadDWithInput ((listTail encNat).comp (snd encNat (encList encNat))) (const 0)

theorem old_time : ComputableInPolyTime old encName (encList encNat) :=
  (listTail encNat).comp ((listTail encNat).comp (snd encNat (encList encNat)))

theorem inDisplay_time : ComputableInPolyTime (fun p : Row × Name => inDisplay p.1 p.2)
    (encProd encRow encName) encBool := by
  have h₁ := fst encRow encName
  have h₂ := snd encRow encName
  exact bool_and.comp ((bool_not.comp (decide_eq' h₁.fst' (const 0))).prod
    (decide_eq' (display_time.comp h₂) h₁.fst'))

theorem centre_time : ComputableInPolyTime (fun p : Row × Name => centre p.1 p.2)
    (encProd encRow encName) encBool := by
  have h₁ := fst encRow encName
  have h₂ := snd encRow encName
  exact bool_and.comp (inDisplay_time.prod (decide_eq' (child_time.comp h₂) h₁.snd'.fst'))

theorem target_time : ComputableInPolyTime (fun p : Row × Name => target p.1 p.2)
    (encProd encRow encName) encBool := by
  have ht : ComputableInPolyTime (fun p : Row × Name => p.1.2.2.2.any (fun n => decide (n = child p.2)))
      (encProd encRow encName) encBool := by
    apply anyWithInput (fst encRow encName).snd'.snd'.snd'
    exact decide_eq' (snd (encProd encRow encName) encNat)
      (child_time.comp (fst (encProd encRow encName) encNat).snd')
  exact bool_and.comp (inDisplay_time.prod ht)

theorem inter_time : ComputableInPolyTime (fun p : Name × Name => inter p.1 p.2)
    (encProd encName encName) encBool := by
  have ha := fst encName encName
  have hb := snd encName encName
  have hd := display_time.comp ha
  have he := display_time.comp hb
  exact bool_and.comp ((bool_and.comp ((bool_not.comp (decide_eq' hd (const 0))).prod
    (decide_eq' hd he))).prod (bool_not.comp (decide_eq' (child_time.comp ha) (child_time.comp hb))))

theorem selected_time : ComputableInPolyTime (fun p : Row × (Name × Name) => selected p.1 p.2.1 p.2.2)
    (encProd encRow (encProd encName encName)) encBool := by
  have hq := fst encRow (encProd encName encName)
  have hp := snd encRow (encProd encName encName)
  have ha := hq.prod hp.fst'
  have hb := hq.prod hp.snd'
  exact bool_or.comp ((bool_and.comp ((centre_time.comp ha).prod (target_time.comp hb))).prod
    (bool_and.comp ((target_time.comp ha).prod (centre_time.comp hb))))

theorem opened_time : ComputableInPolyTime (fun p : Row × (Name × Name) => opened p.1 p.2.1 p.2.2)
    (encProd encRow (encProd encName encName)) encBool :=
  bool_and.comp ((inter_time.comp (snd encRow (encProd encName encName))).prod (bool_not.comp selected_time))

theorem key_time : ComputableInPolyTime (fun p : Row × Name => key p.1 p.2)
    (encProd encRow encName) encKey := by
  have hq := fst encRow encName
  have hn := snd encRow encName
  have hp : ComputableInPolyTime (fun p : Row × Name => if centre p.1 p.2 = p.1.2.2.1 then 0 else 1)
      (encProd encRow encName) encNat := by
    simpa only [decide_eq_true_eq] using (ComputableInPolyTime.ite (decide_eq' centre_time hq.snd'.snd'.fst') (const (encOut := encNat) 0) (const 1))
  exact (display_time.comp hn).prod (hp.prod (child_time.comp hn))

theorem keyLT_time : ComputableInPolyTime (fun p : Key × Key => keyLT p.1 p.2)
    (encProd encKey encKey) encBool := by
  have ha := fst encKey encKey
  have hb := snd encKey encKey
  exact bool_or.comp ((binary_lt' ha.fst' hb.fst').prod (bool_and.comp
    ((decide_eq' ha.fst' hb.fst').prod (bool_or.comp
      ((binary_lt' ha.snd'.fst' hb.snd'.fst').prod (bool_and.comp
        ((decide_eq' ha.snd'.fst' hb.snd'.fst').prod (binary_lt' ha.snd'.snd' hb.snd'.snd'))))))))

theorem index_time : ComputableInPolyTime (fun p : (Row × List (Tag S)) × Name => index p.1.1 p.1.2 p.2)
    (encProd (encParams A) encName) encNat := by
  let e := encProd (encParams A) encName
  have h : ComputableInPolyTime (fun p : (Row × List (Tag S)) × Name =>
      p.1.2.filter fun x => keyLT (key p.1.1 x.2) (key p.1.1 p.2)) e (encList (encTag A)) := by
    apply filterWithInput (fst (encParams A) encName).snd'
    have hp := fst e (encTag A)
    have hx := snd e (encTag A)
    have hq := hp.fst'.fst'
    exact keyLT_time.comp ((key_time.comp (hq.prod hx.snd')).prod (key_time.comp (hq.prod hp.snd')))
  exact unary_to_binary.comp (length_list' h)

theorem rename_time : ComputableInPolyTime (fun p : (Row × List (Tag S)) × Name => rename p.1.1 p.1.2 p.2)
    (encProd (encParams A) encName) encName := by
  have hn := snd (encParams A) encName
  unfold rename
  simpa only [decide_eq_true_eq,Function.comp_def] using (ComputableInPolyTime.ite (decide_eq' hn.snd' (const [])) hn
    (hn.fst'.prod ((cons encNat).comp (index_time.prod (old_time.comp hn)))))

theorem keepC_time : ComputableInPolyTime (fun p : (Row × List (Tag S)) × InConstraint A => keepC p.1.1 p.1.2 p.2)
    (encProd (encParams A) (encInC A)) (encInC A) := by
  have hp := fst (encParams A) (encInC A)
  have hc := snd (encParams A) (encInC A)
  unfold keepC Constraint.relabel
  exact encConstraint_mk_polyTime (encConstraint_rel_polyTime hc)
    (mapWith rename_time hp (encConstraint_scope_polyTime hc))

theorem rowC_time : ComputableInPolyTime (fun p : (Row × List (Tag S)) × InConstraint A => rowC p.1.1 p.1.2 p.2)
    (encProd (encParams A) (encInC A)) (encInC A) := by
  have hp := fst (encParams A) (encInC A)
  have hc := snd (encParams A) (encInC A)
  have ho := opened_time.comp (hp.fst'.prod ((name0_time.comp hc).prod (name1_time.comp hc)))
  unfold rowC
  exact encConstraint_mk_polyTime ((of_finite (fun q : Bool × StandardNetwork.Rel A => chooseRel q.1 q.2)).comp
    (ho.prod (encConstraint_rel_polyTime hc))) (mapWith rename_time hp (encConstraint_scope_polyTime hc))

theorem occurrences_time : ComputableInPolyTime (occurrences (A := A)) (encPacket (A := A)) (encList (encTag A)) :=
  tags_time.comp (listAppend' (fst (encInput A) (encInput A)) (snd (encInput A) (encInput A)))

theorem compiled_time : ComputableInPolyTime (fun p : Row × Packet A => compiled p.1 p.2)
    (encProd encRow (encPacket (A := A))) (encPacket (A := A)) := by
  let e := encProd encRow (encPacket (A := A))
  have hq := fst encRow (encPacket (A := A))
  have hi := snd encRow (encPacket (A := A))
  have hp : ComputableInPolyTime (fun p : Row × Packet A => (p.1,occurrences p.2)) e (encParams A) :=
    hq.prod (occurrences_time.comp hi)
  have hl : ComputableInPolyTime (fun p : Row × Packet A => p.2.1) e (encList (encInC A)) := hi.fst'
  have hr : ComputableInPolyTime (fun p : Row × Packet A => p.2.2) e (encList (encInC A)) := hi.snd'
  have h₁ := mapWith rowC_time hp hl
  have h₂ := mapWith keepC_time hp hr
  exact h₁.prod h₂

theorem query_time : ComputableInPolyTime (fun p : Row × Packet A => query p.1 p.2)
    (encProd encRow (encPacket (A := A))) (encInput A) :=
  listAppend' compiled_time.fst' compiled_time.snd'

theorem original_time : ComputableInPolyTime (fun p : Row × Packet A => original p.1 p.2)
    (encProd encRow (encPacket (A := A))) (encInput A) := by
  let e := encProd encRow (encPacket (A := A))
  have hq := fst encRow (encPacket (A := A))
  have hi := snd encRow (encPacket (A := A))
  have hp : ComputableInPolyTime (fun p : Row × Packet A => (p.1,occurrences p.2)) e (encParams A) :=
    hq.prod (occurrences_time.comp hi)
  have hl : ComputableInPolyTime (fun p : Row × Packet A => p.2.1) e (encList (encInC A)) := hi.fst'
  have hr : ComputableInPolyTime (fun p : Row × Packet A => p.2.2) e (encList (encInC A)) := hi.snd'
  have happ : ComputableInPolyTime (fun p : Row × Packet A => p.2.1 ++ p.2.2) e (encList (encInC A)) := listAppend' hl hr
  have h := mapWith keepC_time hp happ
  change ComputableInPolyTime (fun p : Row × Packet A => (p.2.1 ++ p.2.2).map (keepC p.1 (occurrences p.2))) e (encList (encInC A))
  exact h

variable [DecidableEq S]

/-- Invalid packets are rejected before the row query is interpreted. -/
def problem {d : Nat} (M : StandardIndexedCertificate.Mask A (d+1)) : Set (Row × Packet A) :=
  {p | valid (d+2) (p.2.1 ++ p.2.2) = true ∧ query p.1 p.2 ∈ StandardIndexedCertificate.problem M}

theorem guard_time (d : Nat) : ComputableInPolyTime
    (fun p : Row × Packet A => valid (d+2) (p.2.1 ++ p.2.2))
    (encProd encRow (encPacket (A := A))) encBool := by
  have hi := snd encRow (encPacket (A := A))
  exact (valid_time (A := A) (d+2)).comp (listAppend' hi.fst' hi.snd')

/-- One actual compiled query uses a polynomial decider at the next level.
    No feasibility equivalence with the unindexed row is assumed here. -/
theorem mem_P_of_next {d : Nat} (M : StandardIndexedCertificate.Mask A (d+1))
    (h : StandardIndexedCertificate.problem M ∈ P (encInput A)) :
    problem M ∈ P (encProd encRow (encPacket (A := A))) := by
  obtain ⟨f,hf,hs⟩ := h
  refine ⟨fun p => valid (d+2) (p.2.1 ++ p.2.2) && f (query p.1 p.2),
    bool_and.comp ((guard_time d).prod (hf.comp query_time)),?_⟩
  intro p
  change (valid (d+2) (p.2.1 ++ p.2.2) = true ∧ query p.1 p.2 ∈ StandardIndexedCertificate.problem M) ↔ _
  rw [hs (query p.1 p.2),Bool.and_eq_true]

end Time

end NspFormalization.StandardRowQueries
