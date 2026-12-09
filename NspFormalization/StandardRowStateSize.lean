import NspFormalization.StandardRowState
import NspFormalization.StandardParentStateSize

namespace NspFormalization.StandardRowStateSize

open StandardIndexEncoding StandardRowQueries StandardRowState
open StandardParentStateSize
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Logic.PL hiding occurrences

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- Insert one child header into the fixed display-header syntax. -/
def insertChild (c : Nat) (a : Name) : Name :=
  if a.2 = [] then a else (a.1,display a :: c :: a.2.tail)

@[simp] theorem insertChild_id (c : Nat) (a : Name) : (insertChild c a).1 = a.1 := by
  rcases a with ⟨i,l⟩
  cases l <;> simp [insertChild]

@[simp] theorem insertChild_display (c : Nat) (a : Name) : display (insertChild c a) = display a := by
  rcases a with ⟨i,l⟩
  cases l <;> simp [insertChild,display]

@[simp] theorem insertChild_replace (c k : Nat) (a : Name) :
    replaceChild k (insertChild c a) = insertChild k a := by
  rcases a with ⟨i,l⟩
  cases l <;> simp [insertChild,replaceChild,display,old]

@[simp] theorem insertChild_strip (c : Nat) (a : Name) : stripChild (insertChild c a) = a := by
  rcases a with ⟨i,l⟩
  cases l <;> simp [insertChild,stripChild,display,old]

theorem insertChild_child (c : Nat) (a : Name) :
    child (insertChild c a) = if a.2 = [] then 0 else c := by
  rcases a with ⟨i,l⟩
  cases l <;> simp [insertChild,child]

theorem rawNames_relabel (f : Name → Name) (I : Packet A) :
    rawNames (StandardParentPartitionState.relabel f I) = (rawNames I).map f := by
  unfold rawNames StandardParentPartitionState.relabel
  rw [← List.map_append]
  simp only [List.flatMap_map,Constraint.relabel]
  rw [List.map_flatMap]

/-- The state invariant is about the literal native packet, including the
    malformed-input branches, and not only its well-formed occurrences. -/
def ChildState (J I : Packet A) : Prop :=
  ∃ f : Name → Nat, I = StandardParentPartitionState.relabel (fun a => insertChild (f a) a) J ∧
    ∀ a ∈ rawNames J, f a = 0 ∨ ∃ b ∈ rawNames J, f a = b.1

theorem initial_state (J : Packet A) : ChildState J (initial J) :=
  ⟨Prod.fst,rfl,fun a ha => Or.inr ⟨a,ha,rfl⟩⟩

theorem child_source_of_state (J I : Packet A) (h : ChildState J I) (a : Tag S)
    (ha : a ∈ occurrences I) : child a.2 = 0 ∨ ∃ b ∈ rawNames J, child a.2 = b.1 := by
  obtain ⟨f,rfl,hf⟩ := h
  rcases tag_name_raw_or_default _ a ha with hz | hm
  · left
    simp [hz,child]
  · rw [rawNames_relabel] at hm
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    rw [← he,insertChild_child]
    split
    · exact Or.inl rfl
    · exact hf b hb

theorem merge_state (J I : Packet A) (h : ChildState J I) (d : Nat) (cs : List Nat) :
    ChildState J (merge I d cs) := by
  obtain ⟨f,rfl,hf⟩ := h
  let I := StandardParentPartitionState.relabel (fun a => insertChild (f a) a) J
  let C := legal I d cs
  let g := fun a : Name => redirect d C (display a) (child (insertChild (f a) a))
  refine ⟨g,?_,?_⟩
  · change StandardParentPartitionState.relabel (StandardRowState.rename d C) I = _
    simp [I,StandardParentPartitionState.relabel,Constraint.relabel,List.map_map,Function.comp_def,
      StandardRowState.rename,g]
  · intro a ha
    rcases redirect_source d C (display a) (child (insertChild (f a) a)) with he | hm
    · change g a = child (insertChild (f a) a) at he
      rw [he,insertChild_child]
      split
      · exact Or.inl rfl
      · exact hf a ha
    · obtain ⟨_,_,b,hb,_,hc⟩ := (legal_iff I d cs _).mp hm
      have hs : ChildState J I := ⟨f,rfl,hf⟩
      rcases child_source_of_state J I hs b hb with hz | ⟨c,hc',he⟩
      · exact Or.inl (hc.symm.trans hz)
      · exact Or.inr ⟨c,hc',hc.symm.trans he⟩

theorem saved_state (J I : Packet A) (h : ChildState J I) : saved I = J := by
  obtain ⟨f,rfl,_⟩ := h
  simp [saved,StandardParentPartitionState.relabel,Constraint.relabel,List.map_map,Function.comp_def]

/-- Arbitrarily many restarts preserve the same bound source. -/
def replay (J : Packet A) (moves : List (Nat × List Nat)) : Packet A :=
  moves.foldl (fun I m => merge I m.1 m.2) (initial J)

theorem fold_state (J I : Packet A) (h : ChildState J I) (moves : List (Nat × List Nat)) :
    ChildState J (moves.foldl (fun I m => merge I m.1 m.2) I) := by
  induction moves generalizing I with
  | nil => exact h
  | cons m ms ih => exact ih _ (merge_state J I h m.1 m.2)

theorem replay_state (J : Packet A) (moves : List (Nat × List Nat)) : ChildState J (replay J moves) :=
  fold_state J _ (initial_state J) moves

section Size

/-- Inserting the second entry costs the same delimiter overhead as inserting
    a first entry (or costs zero on a malformed empty annotation). -/
theorem insertChild_length (c : Nat) (a : Name) :
    (encName (insertChild c a)).length ≤ (encName a).length + (2*(encNat c).length+1) := by
  rcases a with ⟨i,l⟩
  cases l with
  | nil => simp [insertChild]
  | cons d t =>
    simp only [insertChild,List.cons_ne_nil,ite_false,display,List.headD_cons,List.tail_cons,
      encName,prod_length,list_cons_length]
    omega

theorem insertChild_scale (n c : Nat) (a : Name) (hc : (encNat c).length ≤ n) :
    (encName (insertChild c a)).length ≤ (2*n+2) * (encName a).length := by
  have h := insertChild_length c a
  have hp := name_length_pos a
  calc
    (encName (insertChild c a)).length ≤ (encName a).length + (2*n+1) := by omega
    _ ≤ (encName a).length + (2*n+1)*(encName a).length := by
      apply Nat.add_le_add_left
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*n+1) hp
    _ = (2*n+2)*(encName a).length := by ring

variable [Finite S] [∀ s t, Finite (A.Colour s t)]

theorem constraint_child_scale (f : Name → Nat) (n : Nat) (c : InConstraint A)
    (h : ∀ a ∈ c.scope, (encNat (f a)).length ≤ n) :
    (encInC A (c.relabel (fun a => insertChild (f a) a))).length ≤ (2*n+2)*(encInC A c).length := by
  rw [constraint_length,constraint_length]
  change 2 * (StandardNetwork.encRel A c.rel).length + 1 +
    (encList encName (c.scope.map (fun a => insertChild (f a) a))).length ≤ _
  rw [Nat.mul_add]
  apply Nat.add_le_add
  · exact Nat.le_mul_of_pos_left _ (by omega)
  · exact list_map_length_le encName encName _ _ _ (by omega) (fun a ha => insertChild_scale n _ a (h a ha))

theorem input_child_scale (f : Name → Nat) (n : Nat) (F : Input A)
    (h : ∀ c ∈ F, ∀ a ∈ c.scope, (encNat (f a)).length ≤ n) :
    (encInput A (F.map (Constraint.relabel (fun a => insertChild (f a) a)))).length ≤
      (2*n+2)*(encInput A F).length :=
  list_map_length_le (encInC A) (encInC A) _ _ _ (by omega)
    (fun c hc => constraint_child_scale f n c (h c hc))

/-- Actual binary-encoded packet size is uniformly quadratic in the fixed
    display packet, even when an arbitrary sequence of merges is requested. -/
theorem child_packet_bound (J I : Packet A) (h : ChildState J I) :
    (encPacket I).length ≤ (2*(encPacket J).length+2)*(encPacket J).length := by
  obtain ⟨f,rfl,hf⟩ := h
  let n := (encPacket J).length
  have hb : ∀ a ∈ rawNames J, (encNat (f a)).length ≤ n := by
    intro a ha
    rcases hf a ha with hz | ⟨b,hb,he⟩
    · rw [hz]; change 0 ≤ n; omega
    · rw [he]; exact name_in_packet_le J b hb
  have h1 := input_child_scale f n J.1 (fun c hc a ha =>
    hb a ((mem_rawNames J a).mpr ⟨c,List.mem_append_left _ hc,ha⟩))
  have h2 := input_child_scale f n J.2 (fun c hc a ha =>
    hb a ((mem_rawNames J a).mpr ⟨c,List.mem_append_right _ hc,ha⟩))
  change (encProd (encInput A) (encInput A)
    (StandardParentPartitionState.relabel (fun a => insertChild (f a) a) J)).length ≤
      (2*n+2)*(encProd (encInput A) (encInput A) J).length
  rw [prod_length,prod_length,Nat.mul_add]
  exact Nat.add_le_add (scale_delimit _ _ _ (by omega) h1) h2

theorem replay_bound (J : Packet A) (moves : List (Nat × List Nat)) :
    (encPacket (replay J moves)).length ≤ (2*(encPacket J).length+2)*(encPacket J).length :=
  child_packet_bound J _ (replay_state J moves)

end Size


theorem display_source_of_state (J I : Packet A) (h : ChildState J I) (a : Tag S)
    (ha : a ∈ occurrences I) : display a.2 = 0 ∨ ∃ b ∈ rawNames J, display a.2 = display b := by
  obtain ⟨f,rfl,_⟩ := h
  rcases tag_name_raw_or_default _ a ha with hz | hm
  · left
    simp [hz,display]
  · rw [rawNames_relabel] at hm
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    exact Or.inr ⟨b,hb,by rw [← he,insertChild_display]⟩

/-- Even on malformed packets the number of parsed occurrences depends only
    on the fixed relation list, not the current child labels. -/
theorem tags_relabel_length (f : Name → Name) (F : Input A) :
    (tags (F.map (Constraint.relabel f))).length = (tags F).length := by
  induction F with
  | nil => rfl
  | cons c F ih => simp [tags,List.flatMap_cons,Constraint.relabel,tagsC] at ih ⊢; omega

theorem occurrences_state_length (J I : Packet A) (h : ChildState J I) :
    (occurrences I).length = (occurrences J).length := by
  obtain ⟨f,rfl,_⟩ := h
  unfold occurrences StandardParentPartitionState.relabel
  rw [← List.map_append,tags_relabel_length]

theorem tags_length_bound (F : Input A) : (tags F).length ≤ 2*F.length := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    have hc : (tagsC c).length ≤ 2 := by
      cases h : c.rel <;> simp [tagsC,h,StandardCertificateTime.slots]
    change ((tagsC c) ++ tags F).length ≤ 2*(F.length+1)
    rw [List.length_append]
    omega

theorem display_length_le (a : Name) : (encNat (display a)).length ≤ (encName a).length := by
  rcases a with ⟨i,l⟩
  cases l with
  | nil => change 0 ≤ _; omega
  | cons d t =>
    simp only [display,List.headD_cons,encName,prod_length,list_cons_length]
    omega

section KeySize
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

theorem raw_name_length_le (J : Packet A) (a : Name) (ha : a ∈ rawNames J) :
    (encName a).length ≤ (encPacket J).length := by
  obtain ⟨c,hc,ha⟩ := (mem_rawNames J a).mp ha
  have hn := mem_length_le encName c.scope a ha
  have hl := constraint_length c
  change (encName a).length ≤ (encProd (encInput A) (encInput A) J).length
  rw [prod_length]
  rcases List.mem_append.mp hc with hc | hc
  · have hc' := mem_length_le (encInC A) J.1 c hc
    change (encInC A c).length ≤ (encInput A J.1).length at hc'
    omega
  · have hc' := mem_length_le (encInC A) J.2 c hc
    change (encInC A c).length ≤ (encInput A J.2).length at hc'
    omega

theorem occurrence_bound (J : Packet A) : (occurrences J).length ≤ 2*(encPacket J).length := by
  have h := tags_length_bound (J.1 ++ J.2)
  have h1 := list_card_le_length (encInC A) J.1
  have h2 := list_card_le_length (encInC A) J.2
  change J.1.length ≤ (encInput A J.1).length at h1
  change J.2.length ≤ (encInput A J.2).length at h2
  change (tags (J.1 ++ J.2)).length ≤ 2*(encProd (encInput A) (encInput A) J).length
  rw [prod_length]
  rw [List.length_append] at h
  omega

theorem state_key_bound (J I : Packet A) (h : ChildState J I) (k : BlockKey) (hk : k ∈ keys I) :
    (encBlockKey k).length ≤ 3*(encPacket J).length+1 := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
  have hd : (encNat (display a.2)).length ≤ (encPacket J).length := by
    rcases display_source_of_state J I h a ha with hz | ⟨b,hb,he⟩
    · rw [hz]; change 0 ≤ _; omega
    · rw [he]; exact (display_length_le b).trans (raw_name_length_le J b hb)
  have hc : (encNat (child a.2)).length ≤ (encPacket J).length := by
    rcases child_source_of_state J I h a ha with hz | ⟨b,hb,he⟩
    · rw [hz]; change 0 ≤ _; omega
    · rw [he]; exact name_in_packet_le J b hb
  rw [encBlockKey,prod_length]
  change 2*(encNat (display a.2)).length+1+(encNat (child a.2)).length ≤ _
  omega

theorem list_length_bound {B : Type} (e : B ↪ List Bool) (l : List B) (n : Nat)
    (h : ∀ b ∈ l, (e b).length ≤ n) : (encList e l).length ≤ (2*n+1)*l.length := by
  induction l with
  | nil => change 0 ≤ _; omega
  | cons b l ih =>
    rw [list_cons_length,List.length_cons,Nat.mul_succ]
    have h₁ := h b List.mem_cons_self
    have h₂ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    omega

/-- A list of actual keys (e.g. active targets or the accumulated trial
    order) of occurrence-bounded length has uniformly quadratic encoding. -/
theorem key_list_bound (J I : Packet A) (h : ChildState J I) (ks : List BlockKey)
    (hs : ∀ k ∈ ks, k ∈ keys I) (hl : ks.length ≤ (occurrences I).length) :
    (encList encBlockKey ks).length ≤ (6*(encPacket J).length+3)*(2*(encPacket J).length) := by
  have h₁ := list_length_bound encBlockKey ks (3*(encPacket J).length+1)
    (fun k hk => state_key_bound J I h k (hs k hk))
  have h₂ := hl.trans ((occurrences_state_length J I h).le.trans (occurrence_bound J))
  calc
    (encList encBlockKey ks).length ≤ (2*(3*(encPacket J).length+1)+1)*ks.length := h₁
    _ = (6*(encPacket J).length+3)*ks.length := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂

theorem keys_bound (J I : Packet A) (h : ChildState J I) :
    (encList encBlockKey (keys I)).length ≤ (6*(encPacket J).length+3)*(2*(encPacket J).length) :=
  key_list_bound J I h (keys I) (fun _ hk => hk) (by simp [keys])

end KeySize

end NspFormalization.StandardRowStateSize
