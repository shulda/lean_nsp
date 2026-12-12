import NspFormalization.StandardRowOrder
import NspFormalization.StandardWeakStarCompiler
import NspFormalization.StandardRowStateSize
import NspFormalization.StandardDisplayPacket

namespace NspFormalization.StandardNativeOrientedQueries

open StandardIndexEncoding StandardRowQueries
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Logic.PL hiding occurrences

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- The saved packet still has its display header. Its identifiers survive
    every child contraction and all three index compilers. -/
def windowTable (J : Packet A) : StandardDisplayPacket.Table :=
  (occurrences J).map fun a => (a.2.1,display a.2)

def window (J : Packet A) (a : Name) : Nat :=
  StandardDisplayPacket.lookup (windowTable J) a.1

/-- A fixed table of directions on real sorts, looked up in the saved
    packet. Empty displays never impose a strict internal comparison. -/
def direction (D : S → Bool) (J : Packet A) (d : Nat) : Bool :=
  (((occurrences J).filter fun a => decide (display a.2 = d)).map fun a => D a.1).headD true

theorem window_of_occurrence [DecidableEq S] (n : Nat) (J : Packet A)
    (hv : valid n (J.1 ++ J.2) = true) (a : Tag S) (ha : a ∈ occurrences J) :
    window J a.2 = display a.2 := by
  have hm : (a.2.1,display a.2) ∈ (windowTable J).filter (fun x => decide (x.1 = a.2.1)) :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a,ha,rfl⟩,by simp⟩
  have he : ∀ b ∈ ((windowTable J).filter (fun x => decide (x.1 = a.2.1))).map Prod.snd,
      b = display a.2 := by
    intro b hb
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
    obtain ⟨hu,hu'⟩ := List.mem_filter.mp hu
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    have hh := ((valid_iff _ _).mp hv).2.2 x hx a ha (of_decide_eq_true hu')
    rw [hh]
  unfold window StandardDisplayPacket.lookup
  generalize hl : ((windowTable J).filter (fun x => decide (x.1 = a.2.1))).map Prod.snd = l at he ⊢
  have hmem : display a.2 ∈ l := hl ▸ List.mem_map.mpr ⟨(a.2.1,display a.2),hm,rfl⟩
  cases l with
  | nil => simp at hmem
  | cons b l => exact he b (by simp)

theorem direction_find (D : S → Bool) (J : Packet A) (d : Nat) :
    direction D J d = match (occurrences J).find? (fun a => decide (display a.2 = d)) with
      | some a => D a.1
      | none => true := by
  unfold direction
  induction occurrences J with
  | nil => rfl
  | cons a l ih =>
    by_cases h : display a.2 = d
    · simp [h]
    · simp [h]
      cases List.find? (fun a : Tag S => decide (display a.2 = d)) l <;> rfl

abbrev Key := Nat × Nat

def key (J : Packet A) (a : Name) : Key := (window J a,display a)

/-- Order windows as before; reverse only comparisons inside one window. -/
def before (D : Nat → Bool) (a b : Key) : Bool :=
  decide (a.1 < b.1) || (decide (a.1 = b.1) &&
    (if D a.1 then decide (a.2 < b.2) else decide (b.2 < a.2)))

theorem before_iff (D : Nat → Bool) (a b : Key) : before D a b = true ↔
    a.1 < b.1 ∨ (a.1 = b.1 ∧ if D a.1 then a.2 < b.2 else b.2 < a.2) := by
  cases h : D a.1 <;> simp [before,h]

@[simp] theorem before_self (D : Nat → Bool) (a : Key) : before D a a = false := by
  cases h : D a.1 <;> simp [before,h]

theorem before_trans (D : Nat → Bool) {a b c : Key} (h : before D a b = true)
    (h' : before D b c = true) : before D a c = true := by
  rw [before_iff] at h h' ⊢
  rcases h with h | ⟨h,hab⟩ <;> rcases h' with h' | ⟨h',hbc⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h' ▸ h)
  · exact Or.inl (h ▸ h')
  · refine Or.inr ⟨h.trans h',?_⟩
    rw [← h] at hbc
    cases hd : D a.1 <;> simp [hd] at hab hbc ⊢
    · exact hbc.trans hab
    · exact hab.trans hbc

theorem before_total (D : Nat → Bool) (a b : Key) :
    before D a b = true ∨ a = b ∨ before D b a = true := by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact Or.inl ((before_iff _ _ _).mpr (Or.inl h))
  · rcases lt_trichotomy a.2 b.2 with he | he | he
    · cases hd : D a.1
      · exact Or.inr (Or.inr ((before_iff _ _ _).mpr (Or.inr ⟨h.symm,by simpa [← h,hd] using he⟩)))
      · exact Or.inl ((before_iff _ _ _).mpr (Or.inr ⟨h,by simpa [hd] using he⟩))
    · exact Or.inr (Or.inl (Prod.ext h he))
    · cases hd : D a.1
      · exact Or.inl ((before_iff _ _ _).mpr (Or.inr ⟨h,by simpa [hd] using he⟩))
      · exact Or.inr (Or.inr ((before_iff _ _ _).mpr (Or.inr ⟨h.symm,by simpa [← h,hd] using he⟩)))
  · exact Or.inr (Or.inr ((before_iff _ _ _).mpr (Or.inl h)))

private theorem filter_le {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = true → q a = true) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a List.mem_cons_self
    cases hp : p a <;> cases hq : q a <;> simp [hp,hq] at ha ⊢ <;> omega

private theorem filter_lt {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = true → q a = true)
    (a : α) (ha : a ∈ l) (hp : p a = false) (hq : q a = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have ht : ∀ z ∈ l, p z = true → q z = true := fun z hz => h z (List.mem_cons_of_mem _ hz)
    rcases List.mem_cons.mp ha with he | he
    · subst b
      have hl := filter_le l p q ht
      simp [hp,hq]; omega
    · have hl := ih ht he
      have hb := h b List.mem_cons_self
      cases hpb : p b <;> cases hqb : q b <;> simp [hpb,hqb] at hb ⊢ <;> omega

/-- Rank among actual occurrences. No enumeration of numerical labels or
    subtraction from an assumed bound on an old label is needed. -/
def reflectedIndex (D : S → Bool) (J K : Packet A) (a : Name) : Nat :=
  ((occurrences K).filter fun b => before (direction D J) (key J b.2) (key J a)).length

theorem reflectedIndex_bound (D : S → Bool) (J K : Packet A) (a : Name) :
    reflectedIndex D J K a ≤ (occurrences K).length := List.length_filter_le _ _

theorem reflectedIndex_lt (D : S → Bool) (J K : Packet A) (a b : Tag S)
    (ha : a ∈ occurrences K) (h : before (direction D J) (key J a.2) (key J b.2) = true) :
    reflectedIndex D J K a.2 < reflectedIndex D J K b.2 := by
  exact filter_lt _ _ _ (fun _ _ hp => before_trans _ hp h) a ha (before_self _ _) h

theorem reflectedIndex_same (D : S → Bool) (J K : Packet A) (a b : Name) (h : key J a = key J b) :
    reflectedIndex D J K a = reflectedIndex D J K b := by simp [reflectedIndex,h]

theorem reflectedIndex_lt_iff (D : S → Bool) (J K : Packet A) (a b : Tag S)
    (ha : a ∈ occurrences K) (hb : b ∈ occurrences K) :
    reflectedIndex D J K a.2 < reflectedIndex D J K b.2 ↔ before (direction D J) (key J a.2) (key J b.2) = true := by
  constructor
  · intro h
    rcases before_total (direction D J) (key J a.2) (key J b.2) with h' | h' | h'
    · exact h'
    · exact False.elim ((ne_of_lt h) (reflectedIndex_same D J K _ _ h'))
    · exact False.elim (Nat.lt_asymm h (reflectedIndex_lt D J K b a hb h'))
  · exact reflectedIndex_lt D J K a b ha

theorem reflectedIndex_eq_iff (D : S → Bool) (J K : Packet A) (a b : Tag S)
    (ha : a ∈ occurrences K) (hb : b ∈ occurrences K) :
    reflectedIndex D J K a.2 = reflectedIndex D J K b.2 ↔ key J a.2 = key J b.2 := by
  constructor
  · intro h
    rcases before_total (direction D J) (key J a.2) (key J b.2) with h' | h' | h'
    · exact False.elim ((ne_of_lt (reflectedIndex_lt D J K a b ha h')) h)
    · exact h'
    · exact False.elim ((ne_of_lt (reflectedIndex_lt D J K b a hb h')) h.symm)
  · exact reflectedIndex_same D J K _ _

/-- Apply the orientation at the single boundary between the child solver
    and its next-rank oracle. The previous indices remain literally intact. -/
def reflectName (D : S → Bool) (J K : Packet A) (a : Name) : Name :=
  if a.2 = [] then a else (a.1,reflectedIndex D J K a :: a.2.tail)

def reflectPacket (D : S → Bool) (J K : Packet A) : Packet A :=
  StandardParentPartitionState.relabel (reflectName D J K) K

@[simp] theorem reflectName_id (D : S → Bool) (J K : Packet A) (a : Name) :
    (reflectName D J K a).1 = a.1 := by
  unfold reflectName; split <;> rfl

@[simp] theorem reflectName_tail (D : S → Bool) (J K : Packet A) (a : Name) :
    (reflectName D J K a).2.tail = a.2.tail := by
  unfold reflectName; split <;> rfl

@[simp] theorem reflectName_length (D : S → Bool) (J K : Packet A) (a : Name) :
    (reflectName D J K a).2.length = a.2.length := by
  rcases a with ⟨i,l⟩
  cases l <;> simp [reflectName]

theorem reflectName_head (D : S → Bool) (J K : Packet A) (a : Name) (ha : a.2 ≠ []) :
    display (reflectName D J K a) = reflectedIndex D J K a := by simp [reflectName,ha,display]

theorem reflect_valid [DecidableEq S] (D : S → Bool) (J K : Packet A) (n : Nat)
    (hv : valid n (K.1 ++ K.2) = true) :
    valid n ((reflectPacket D J K).1 ++ (reflectPacket D J K).2) = true := by
  apply StandardParentPartitionState.relabel_valid (reflectName D J K) n n K hv (reflectName_id D J K)
  intro a ha
  rw [reflectName_length]
  exact ((valid_iff _ _).mp hv).2.1 a ha

theorem reflect_relations (D : S → Bool) (J K : Packet A) :
    (reflectPacket D J K).1.map Constraint.rel = K.1.map Constraint.rel ∧
    (reflectPacket D J K).2.map Constraint.rel = K.2.map Constraint.rel := by
  simp [reflectPacket,StandardParentPartitionState.relabel,Constraint.relabel,List.map_map,Function.comp_def]

def orientedNext (D : S → Bool) (J : Packet A) (next : Packet A → Bool) (K : Packet A) : Bool :=
  next (reflectPacket D J K)


section Provenance
variable [DecidableEq S]

/-- The window table survives all child contractions, including repeated
    occurrences of the same original variable. -/
theorem state_window (n : Nat) (J I : Packet A) (hv : valid n (J.1 ++ J.2) = true)
    (hs : StandardRowStateSize.ChildState J I) (a : Tag S) (ha : a ∈ occurrences I) :
    window J a.2 = display a.2 := by
  obtain ⟨f,rfl,_⟩ := hs
  have ho : occurrences (StandardParentPartitionState.relabel (fun a => StandardRowStateSize.insertChild (f a) a) J) =
      (occurrences J).map (fun a => (a.1,StandardRowStateSize.insertChild (f a.2) a.2)) :=
    StandardParentPartitionState.occurrences_relabel _ _ ((valid_iff _ _).mp hv).1
  rw [ho] at ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  change StandardDisplayPacket.lookup (windowTable J) (StandardRowStateSize.insertChild (f b.2) b.2).1 = _
  rw [StandardRowStateSize.insertChild_id,StandardRowStateSize.insertChild_display]
  exact window_of_occurrence n J hv b hb

theorem state_direction (D : S → Bool) (n : Nat) (J I : Packet A)
    (hv : valid n (J.1 ++ J.2) = true) (hs : StandardRowStateSize.ChildState J I) (d : Nat) :
    direction D J d = direction D I d := by
  obtain ⟨f,rfl,_⟩ := hs
  unfold direction
  have ho : occurrences (StandardParentPartitionState.relabel (fun a => StandardRowStateSize.insertChild (f a) a) J) =
      (occurrences J).map (fun a => (a.1,StandardRowStateSize.insertChild (f a.2) a.2)) :=
    StandardParentPartitionState.occurrences_relabel _ _ ((valid_iff _ _).mp hv).1
  rw [ho,List.filter_map]
  simp only [Function.comp_def,StandardRowStateSize.insertChild_display,List.map_map]

/-- This covers any of the three literal compilers; the only requirements
    on its name map are the actual occurrence map and preservation of IDs. -/
theorem compiled_window (n : Nat) (J I : Packet A) (hv : valid n (J.1 ++ J.2) = true)
    (hs : StandardRowStateSize.ChildState J I) (f : Name → Name) (hf : ∀ a, (f a).1 = a.1)
    (a : Tag S) (ha : a ∈ occurrences I) : window J (f a.2) = display a.2 := by
  change StandardDisplayPacket.lookup (windowTable J) (f a.2).1 = _
  rw [hf]
  exact state_window n J I hv hs a ha

/- Every old comparison, including the zero case, is preserved at the
    tail of the literal new annotation. -/
omit [DecidableEq S] in
theorem reflected_old (D : S → Bool) (J K : Packet A) (a b : Name) (n : Nat) (i : Fin n) :
    compareIndices (n+1) (reflectName D J K a).2 (reflectName D J K b).2 i.succ =
      compareIndices (n+1) a.2 b.2 i.succ := by
  have h (c : Name) : (reflectName D J K c).2.getD (i.val+1) 0 = c.2.getD (i.val+1) 0 := by
    rcases c with ⟨j,l⟩
    cases l <;> rfl
  change StandardIndexEncoding.cmp ((reflectName D J K a).2.getD (i.val+1) 0) ((reflectName D J K b).2.getD (i.val+1) 0) = _
  rw [h a,h b]
  rfl

/-- Exact new index comparisons of the three compiled packets, on their
    original child occurrences. No assertion about real parents is used. -/
theorem compiled_comparisons (D : S → Bool) (n : Nat) (J I K : Packet A)
    (hv : valid n (J.1 ++ J.2) = true) (hs : StandardRowStateSize.ChildState J I)
    (f : Name → Name) (hf : ∀ a, (f a).1 = a.1)
    (hK : occurrences K = (occurrences I).map (fun a => (a.1,f a.2)))
    (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (hna : (f a.2).2 ≠ []) (hnb : (f b.2).2 ≠ []) :
    let x := display (reflectName D J K (f a.2))
    let y := display (reflectName D J K (f b.2))
    (x = y ↔ display a.2 = display b.2 ∧ display (f a.2) = display (f b.2)) ∧
    (x < y ↔ display a.2 < display b.2 ∨
      (display a.2 = display b.2 ∧ if direction D I (display a.2) then
        display (f a.2) < display (f b.2) else display (f b.2) < display (f a.2))) := by
  let u : Tag S := (a.1,f a.2)
  let w : Tag S := (b.1,f b.2)
  have hu : u ∈ occurrences K := hK ▸ List.mem_map.mpr ⟨a,ha,rfl⟩
  have hw : w ∈ occurrences K := hK ▸ List.mem_map.mpr ⟨b,hb,rfl⟩
  have hwa := compiled_window n J I hv hs f hf a ha
  have hwb := compiled_window n J I hv hs f hf b hb
  dsimp only
  rw [reflectName_head D J K _ hna,reflectName_head D J K _ hnb]
  refine ⟨?_,?_⟩
  · change reflectedIndex D J K u.2 = reflectedIndex D J K w.2 ↔ _
    rw [reflectedIndex_eq_iff D J K u w hu hw]
    simp [key,u,w,hwa,hwb]
  · change reflectedIndex D J K u.2 < reflectedIndex D J K w.2 ↔ _
    rw [reflectedIndex_lt_iff D J K u w hu hw,before_iff]
    simp [key,u,w,hwa,hwb,state_direction D n J I hv hs]

/- A base call carries every original display and all its old names. -/
omit [DecidableEq S] in
theorem base_provenance (I : Packet A) :
    occurrences (compiled baseRow I) = (occurrences I).map (fun a => (a.1,rename baseRow (occurrences I) a.2)) :=
  tags_query baseRow I

/- The star compiler contracts only child labels, not the saved display. -/
omit [DecidableEq S] in
theorem star_provenance (r : StandardWeakRowQuery.Request A) :
    occurrences (StandardWeakStarCompiler.compiled r) =
      (occurrences r.2).map (fun a => (a.1,StandardWeakRowQuery.finalName r a.2)) :=
  StandardWeakStarCompiler.tags_query r

omit [DecidableEq S] in
@[simp] theorem star_id (r : StandardWeakRowQuery.Request A) (a : Name) :
    (StandardWeakRowQuery.finalName r a).1 = a.1 := by
  simp [StandardWeakRowQuery.finalName]

/- The final order compiles by one relabelling of the actual child packet. -/
omit [DecidableEq S] in
theorem final_provenance (r : StandardRowOrder.Request A)
    (hw : (r.2.1 ++ r.2.2).WellFormed (StandardNetwork.arity A)) :
    occurrences (StandardRowOrder.compiled r) =
      (occurrences r.2).map (fun a => (a.1,StandardRowOrder.finalName r a.2)) :=
  StandardRowOrder.tags_query r hw

/-- The selected weak star has the required strict comparison in the
    component direction, without changing its original list selection. -/
theorem oriented_star_strict (D : S → Bool) (n : Nat) (J : Packet A)
    (r : StandardWeakRowQuery.Request A)
    (hj : valid (n+1) (J.1 ++ J.2) = true) (hs : StandardRowStateSize.ChildState J r.2)
    (hv : valid (n+2) (r.2.1 ++ r.2.2) = true) (hg : StandardWeakRowQuery.guard r = true)
    (hr : r.1.1.2.2.1 = true)
    (a b : Tag S) (ha : a ∈ occurrences r.2) (hb : b ∈ occurrences r.2)
    (hd : display a.2 = r.1.1.1) (he : display b.2 = r.1.1.1)
    (hc : child a.2 ∈ StandardWeakRowQuery.group r) (ht : child b.2 ∈ r.1.1.2.2.2) :
    let x := display (reflectName D J (StandardWeakStarCompiler.compiled r) (StandardWeakRowQuery.finalName r a.2))
    let y := display (reflectName D J (StandardWeakStarCompiler.compiled r) (StandardWeakRowQuery.finalName r b.2))
    if direction D r.2 r.1.1.1 then x < y else y < x := by
  have hna : (StandardWeakRowQuery.finalName r a.2).2 ≠ [] := by
    rw [StandardWeakRowQuery.finalName_eq n r hv a ha]; simp
  have hnb : (StandardWeakRowQuery.finalName r b.2).2 ≠ [] := by
    rw [StandardWeakRowQuery.finalName_eq n r hv b hb]; simp
  have h₁ := (compiled_comparisons D (n+1) J r.2 _ hj hs _ (star_id r)
    (star_provenance r) a b ha hb hna hnb).2
  have h₂ := (compiled_comparisons D (n+1) J r.2 _ hj hs _ (star_id r)
    (star_provenance r) b a hb ha hnb hna).2
  have hlt : StandardWeakRowQuery.newIndex r a.2 < StandardWeakRowQuery.newIndex r b.2 := by
    simpa [hr] using StandardWeakRowQuery.strict_indices n r hg hv a b ha hb hd he hc ht
  rw [StandardWeakRowQuery.finalName_eq n r hv a ha,StandardWeakRowQuery.finalName_eq n r hv b hb] at h₁ h₂ ⊢
  dsimp only at h₁ h₂ ⊢
  cases h : direction D r.2 r.1.1.1
  · simp only [Bool.false_eq_true, ite_false]
    apply h₂.mpr
    right
    refine ⟨he.trans hd.symm,?_⟩
    rw [he,h]
    exact hlt
  · simp only [ite_true]
    apply h₁.mpr
    right
    refine ⟨hd.trans he.symm,?_⟩
    rw [hd,h]
    exact hlt

end Provenance

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

noncomputable abbrev encPackets : (Packet A × Packet A) ↪ List Bool := encProd encPacket encPacket
abbrev encOrientedKey : Key ↪ List Bool := encProd encNat encNat

theorem windowTable_time : ComputableInPolyTime (windowTable (A := A)) encPacket StandardDisplayPacket.encTable := by
  have hn := snd (StandardCertificateTime.encSort (A := A)) encName
  exact (map (hn.fst'.prod (display_time.comp hn))).comp occurrences_time

theorem window_time : ComputableInPolyTime (fun p : Packet A × Name => window p.1 p.2)
    (encProd encPacket encName) encNat :=
  StandardDisplayPacket.lookup_time.comp ((windowTable_time.comp (fst encPacket encName)).prod (snd encPacket encName).fst')

theorem direction_time (D : S → Bool) : ComputableInPolyTime
    (fun p : Packet A × Nat => direction D p.1 p.2) (encProd encPacket encNat) encBool := by
  let e := encProd (encPacket (A := A)) encNat
  have hf : ComputableInPolyTime (fun p : Packet A × Nat => (occurrences p.1).filter (fun a => decide (display a.2 = p.2))) e (encList (encTag A)) := by
    apply filterWithInput (occurrences_time.comp (fst encPacket encNat))
    exact decide_eq' (display_time.comp (snd e (encTag A)).snd') (fst e (encTag A)).snd'
  unfold direction
  have hD : ComputableInPolyTime D (StandardCertificateTime.encSort (A := A)) encBool := of_finite D
  exact listHeadDWithInput ((map (hD.comp (fst (StandardCertificateTime.encSort (A := A)) encName))).comp hf) (const true)

theorem orientedKey_time : ComputableInPolyTime (fun p : Packet A × Name => key p.1 p.2)
    (encProd encPacket encName) encOrientedKey :=
  window_time.prod (display_time.comp (snd encPacket encName))

theorem before_time (D : S → Bool) : ComputableInPolyTime
    (fun p : Packet A × (Key × Key) => before (direction D p.1) p.2.1 p.2.2)
    (encProd encPacket (encProd encOrientedKey encOrientedKey)) encBool := by
  have hj := fst (encPacket (A := A)) (encProd encOrientedKey encOrientedKey)
  have hk := snd (encPacket (A := A)) (encProd encOrientedKey encOrientedKey)
  have ha := hk.fst'
  have hb := hk.snd'
  have hd := (direction_time D).comp (hj.prod ha.fst')
  unfold before
  exact bool_or.comp ((binary_lt' ha.fst' hb.fst').prod (bool_and.comp
    ((decide_eq' ha.fst' hb.fst').prod (ComputableInPolyTime.ite hd
      (binary_lt' ha.snd' hb.snd') (binary_lt' hb.snd' ha.snd')))))

theorem reflectedIndex_time (D : S → Bool) : ComputableInPolyTime
    (fun p : (Packet A × Packet A) × Name => reflectedIndex D p.1.1 p.1.2 p.2)
    (encProd encPackets encName) encNat := by
  let e := encProd (encPackets (A := A)) encName
  have hf : ComputableInPolyTime
      (fun p : (Packet A × Packet A) × Name => (occurrences p.1.2).filter (fun b => before (direction D p.1.1) (key p.1.1 b.2) (key p.1.1 p.2))) e (encList (encTag A)) := by
    apply filterWithInput (occurrences_time.comp (fst encPackets encName).snd')
    have hp := fst e (encTag A)
    have hx := snd e (encTag A)
    have hj := hp.fst'.fst'
    exact (before_time D).comp (hj.prod ((orientedKey_time.comp (hj.prod hx.snd')).prod
      (orientedKey_time.comp (hj.prod hp.snd'))))
  exact unary_to_binary.comp (length_list' hf)

theorem reflectName_time (D : S → Bool) : ComputableInPolyTime
    (fun p : (Packet A × Packet A) × Name => reflectName D p.1.1 p.1.2 p.2)
    (encProd encPackets encName) encName := by
  have hn := snd (encPackets (A := A)) encName
  unfold reflectName
  simpa only [decide_eq_true_eq,Function.comp_def] using (ComputableInPolyTime.ite
    (decide_eq' hn.snd' (const [])) hn
    (hn.fst'.prod ((cons encNat).comp ((reflectedIndex_time D).prod ((listTail encNat).comp hn.snd')))))

theorem reflectC_time (D : S → Bool) : ComputableInPolyTime
    (fun p : (Packet A × Packet A) × InConstraint A => p.2.relabel (reflectName D p.1.1 p.1.2))
    (encProd encPackets (encInC A)) (encInC A) := by
  have hp := fst (encPackets (A := A)) (encInC A)
  have hc := snd (encPackets (A := A)) (encInC A)
  exact encConstraint_mk_polyTime (encConstraint_rel_polyTime hc)
    (mapWith (reflectName_time D) hp (encConstraint_scope_polyTime hc))

/-- The original packet is an input, not a constant hidden in the runtime. -/
theorem reflectPacket_time (D : S → Bool) : ComputableInPolyTime
    (fun p : Packet A × Packet A => reflectPacket D p.1 p.2) (encPackets (A := A)) (encPacket (A := A)) := by
  have hk := snd (encPacket (A := A)) (encPacket (A := A))
  exact (mapWith (reflectC_time (A := A) D) id' hk.fst').prod (mapWith (reflectC_time (A := A) D) id' hk.snd')

theorem orientedNext_time (D : S → Bool) (next : Packet A → Bool)
    (hn : ComputableInPolyTime next encPacket encBool) : ComputableInPolyTime
    (fun p : Packet A × Packet A => orientedNext D p.1 next p.2) (encPackets (A := A)) encBool :=
  hn.comp (reflectPacket_time D)

end Time

end NspFormalization.StandardNativeOrientedQueries
