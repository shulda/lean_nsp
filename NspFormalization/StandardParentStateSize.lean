import NspFormalization.StandardParentPartitionState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

namespace NspFormalization.StandardParentStateSize

open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open StandardIndexEncoding StandardParentQueries
open Cslib.Logic.PL hiding occurrences

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- Names in the actual syntax, before any parser fallback. -/
def rawNames (I : Packet A) : List Name := (I.1 ++ I.2).flatMap fun c => c.scope

def withHeader (h : Nat) (a : Name) : Name := (a.1,h :: a.2)

def headerRelabel (f : Name → Nat) (I : Packet A) : Packet A :=
  (I.1.map (Constraint.relabel (fun a => withHeader (f a) a)),
    I.2.map (Constraint.relabel (fun a => withHeader (f a) a)))

theorem mem_rawNames (I : Packet A) (a : Name) :
    a ∈ rawNames I ↔ ∃ c ∈ I.1 ++ I.2, a ∈ c.scope := List.mem_flatMap


theorem rawNames_headerRelabel (f : Name → Nat) (I : Packet A) :
    rawNames (headerRelabel f I) =
      (rawNames I).map (fun a => withHeader (f a) a) := by
  unfold rawNames headerRelabel
  rw [← List.map_append]
  simp only [List.flatMap_map,Constraint.relabel]
  rw [List.map_flatMap]

theorem tag_name_raw_or_default (I : Packet A) (a : Tag S) (ha : a ∈ occurrences I) :
    a.2 = (0,[]) ∨ a.2 ∈ rawNames I := by
  obtain ⟨c,hc,ht⟩ := List.mem_flatMap.mp ha
  obtain ⟨sb,_,he⟩ := List.mem_map.mp ht
  have hn : (if sb.2 then c.scope.tail.headD (0,[]) else c.scope.headD (0,[])) = a.2 :=
    congrArg Prod.snd he
  rw [← hn]
  cases h : c.scope with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil =>
      cases hb : sb.2
      · right
        apply (mem_rawNames I _).mpr
        exact ⟨c,hc,by simp [h]⟩
      · simp
    | cons y ys =>
      cases hb : sb.2 <;> right <;>
        apply (mem_rawNames I _).mpr <;> exact ⟨c,hc,by simp [h]⟩

theorem header_tag_id_source (f : Name → Nat) (I : Packet A) (a : Tag S)
    (ha : a ∈ occurrences (headerRelabel f I)) :
    a.2.1 = 0 ∨ ∃ b ∈ rawNames I, a.2.1 = b.1 := by
  rcases tag_name_raw_or_default _ a ha with h | h
  · exact Or.inl (congrArg Prod.fst h)
  · rw [rawNames_headerRelabel] at h
    obtain ⟨b,hb,he⟩ := List.mem_map.mp h
    exact Or.inr ⟨b,hb,(congrArg Prod.fst he).symm⟩

section Size

theorem prod_length {U V : Type} (e : U ↪ List Bool) (f : V ↪ List Bool) (p : U × V) :
    (encProd e f p).length = 2 * (e p.1).length + 1 + (f p.2).length := by
  change (delimit (e p.1) ++ f p.2).length = _
  rw [List.length_append,length_delimit]

theorem list_cons_length {U : Type} (e : U ↪ List Bool) (a : U) (l : List U) :
    (encList e (a :: l)).length = 2 * (e a).length + 1 + (encList e l).length := by
  change (delimit (e a) ++ encList e l).length = _
  rw [List.length_append,length_delimit]

theorem mem_length_le {U : Type} (e : U ↪ List Bool) (l : List U) (a : U)
    (ha : a ∈ l) : (e a).length ≤ (encList e l).length := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [list_cons_length]
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · have h := ih ha
      omega

theorem list_card_le_length {U : Type} (e : U ↪ List Bool) (l : List U) :
    l.length ≤ (encList e l).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [list_cons_length,List.length_cons]
    omega

theorem scale_delimit (k a b : Nat) (hk : 1 ≤ k) (h : b ≤ k * a) :
    2*b+1 ≤ k*(2*a+1) := by
  calc
    2*b+1 ≤ 2*(k*a)+k := Nat.add_le_add (Nat.mul_le_mul_left 2 h) hk
    _ = k*(2*a+1) := by ring

theorem list_map_length_le {U V : Type} (e : U ↪ List Bool) (e' : V ↪ List Bool)
    (f : U → V) (l : List U) (k : Nat) (hk : 1 ≤ k)
    (h : ∀ a ∈ l, (e' (f a)).length ≤ k * (e a).length) :
    (encList e' (l.map f)).length ≤ k * (encList e l).length := by
  induction l with
  | nil => change 0 ≤ k * 0; omega
  | cons a l ih =>
    rw [List.map_cons,list_cons_length,list_cons_length,Nat.mul_add]
    exact Nat.add_le_add (scale_delimit k _ _ hk (h a List.mem_cons_self))
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem name_length_pos (a : Name) : 1 ≤ (encName a).length := by
  rw [encName,prod_length]
  omega

theorem header_length (h : Nat) (a : Name) :
    (encName (withHeader h a)).length = (encName a).length + (2 * (encNat h).length + 1) := by
  simp only [encName,prod_length,withHeader,list_cons_length]
  omega

theorem name_id_le (a : Name) : (encNat a.1).length ≤ (encName a).length := by
  rw [encName,prod_length]
  omega

theorem header_scale (n h : Nat) (a : Name) (hh : (encNat h).length ≤ n) :
    (encName (withHeader h a)).length ≤ (2*n+2) * (encName a).length := by
  rw [header_length]
  have hpos := name_length_pos a
  calc
    (encName a).length + (2 * (encNat h).length + 1) ≤
        (encName a).length + ((2*n+1) * (encName a).length) := by
      apply Nat.add_le_add_left
      calc
        2 * (encNat h).length + 1 ≤ 2*n+1 := by omega
        _ = (2*n+1)*1 := by simp
        _ ≤ (2*n+1)*(encName a).length := Nat.mul_le_mul_left _ hpos
    _ = (2*n+2) * (encName a).length := by ring

variable [Finite S] [∀ s t, Finite (A.Colour s t)]

theorem constraint_length (c : InConstraint A) :
    (encInC A c).length =
      2 * (StandardNetwork.encRel A c.rel).length + 1 + (encList encName c.scope).length := by
  change (encProd (StandardNetwork.encRel A) (encList encName) (c.rel,c.scope)).length = _
  exact prod_length _ _ _

theorem name_in_constraint_le (c : InConstraint A) (a : Name) (ha : a ∈ c.scope) :
    (encNat a.1).length ≤ (encInC A c).length := by
  have hn := name_id_le a
  have hl := mem_length_le encName c.scope a ha
  rw [constraint_length]
  omega

theorem name_in_packet_le (I : Packet A) (a : Name) (ha : a ∈ rawNames I) :
    (encNat a.1).length ≤ (encPacket I).length := by
  obtain ⟨c,hc,ha⟩ := (mem_rawNames I a).mp ha
  have hn := name_in_constraint_le c a ha
  change (encNat a.1).length ≤ (encProd (encInput A) (encInput A) I).length
  rw [prod_length]
  rcases List.mem_append.mp hc with hc | hc
  · have hl := mem_length_le (encInC A) I.1 c hc
    change (encInC A c).length ≤ (encInput A I.1).length at hl
    omega
  · have hl := mem_length_le (encInC A) I.2 c hc
    change (encInC A c).length ≤ (encInput A I.2).length at hl
    omega

theorem constraint_header_scale (f : Name → Nat) (n : Nat) (c : InConstraint A)
    (h : ∀ a ∈ c.scope, (encNat (f a)).length ≤ n) :
    (encInC A (c.relabel (fun a => withHeader (f a) a))).length ≤
      (2*n+2) * (encInC A c).length := by
  rw [constraint_length,constraint_length]
  change 2 * (StandardNetwork.encRel A c.rel).length + 1 +
    (encList encName (c.scope.map (fun a => withHeader (f a) a))).length ≤ _
  rw [Nat.mul_add]
  have hk : 1 ≤ 2*n+2 := by omega
  apply Nat.add_le_add
  · exact Nat.le_mul_of_pos_left _ (by omega)
  · exact list_map_length_le encName encName _ _ _ hk (fun a ha => header_scale n _ a (h a ha))

theorem input_header_scale (f : Name → Nat) (n : Nat) (F : Input A)
    (h : ∀ c ∈ F, ∀ a ∈ c.scope, (encNat (f a)).length ≤ n) :
    (encInput A (F.map (Constraint.relabel (fun a => withHeader (f a) a)))).length ≤
      (2*n+2) * (encInput A F).length :=
  list_map_length_le (encInC A) (encInC A) _ _ _ (by omega)
    (fun c hc => constraint_header_scale f n c (h c hc))

/-- The actual binary packet encoding has a uniform quadratic bound, independent
    of the number of relabelling rounds. -/
theorem header_packet_bound (f : Name → Nat) (I : Packet A)
    (h : ∀ a ∈ rawNames I, (encNat (f a)).length ≤ (encPacket I).length) :
    (encPacket (headerRelabel f I)).length ≤
      (2*(encPacket I).length+2) * (encPacket I).length := by
  let n := (encPacket I).length
  have h1 := input_header_scale f n I.1 (fun c hc a ha =>
    h a ((mem_rawNames I a).mpr ⟨c,List.mem_append_left _ hc,ha⟩))
  have h2 := input_header_scale f n I.2 (fun c hc a ha =>
    h a ((mem_rawNames I a).mpr ⟨c,List.mem_append_right _ hc,ha⟩))
  change (encProd (encInput A) (encInput A) (headerRelabel f I)).length ≤
    (2*n+2)*(encProd (encInput A) (encInput A) I).length
  rw [prod_length,prod_length,Nat.mul_add]
  exact Nat.add_le_add (scale_delimit _ _ _ (by omega) h1) h2

theorem header_packet_bound_of_source (f : Name → Nat) (I : Packet A)
    (h : ∀ a ∈ rawNames I, f a = 0 ∨ ∃ b ∈ rawNames I, f a = b.1) :
    (encPacket (headerRelabel f I)).length ≤
      (2*(encPacket I).length+2) * (encPacket I).length := by
  apply header_packet_bound
  intro a ha
  rcases h a ha with h0 | ⟨b,hb,he⟩
  · rw [h0]
    change 0 ≤ _
    omega
  · rw [he]
    exact name_in_packet_le I b hb

theorem packet_bound_poly :
    PolyBounded (fun I : Packet A => (encPacket I).length)
      (fun I => (2*(encPacket I).length+2) * (encPacket I).length) := by
  refine ⟨fun n => (2*n+2)*n, ?_, fun _ => le_rfl⟩
  exact ((Cslib.PolynomiallyBounded.const 2).mul Cslib.PolynomiallyBounded.id |>.add
    (Cslib.PolynomiallyBounded.const 2)).mul Cslib.PolynomiallyBounded.id

end Size


section Iteration
open StandardParentPartitionState
open ComputableInPolyTime

universe p
variable {P : Type p} (R : ParentSearch.Scope A P)

def HeaderState (J I : Packet A) : Prop :=
  ∃ f : Name → Nat, I = headerRelabel f J ∧
    ∀ a ∈ rawNames J, f a = 0 ∨ ∃ b ∈ rawNames J, f a = b.1

theorem initial_header (J : Packet A) : HeaderState J (initial J) :=
  ⟨Prod.fst,rfl,fun a ha => Or.inr ⟨a,ha,rfl⟩⟩

theorem next_header (solve : Input A → Bool) (J I : Packet A)
    (h : HeaderState J I) : HeaderState J (next R solve I) := by
  obtain ⟨f,rfl,_⟩ := h
  let I := headerRelabel f J
  let C := failures R solve I
  let ns := names R I
  let g := fun a : Name => label C ns (withHeader (f a) a)
  refine ⟨g,?_,?_⟩
  · change StandardParentPartitionState.relabel (rename C ns) (headerRelabel f J) = headerRelabel g J
    simp [StandardParentPartitionState.relabel,headerRelabel,Constraint.relabel,List.map_map,Function.comp_def,rename,withHeader,g]
  · intro a ha
    rcases label_source C ns (withHeader (f a) a) with h₁ | ⟨b,hb,h₁⟩
    · exact Or.inr ⟨a,ha,h₁⟩
    · obtain ⟨t,ht⟩ := (names_iff R I b).mp hb
      rcases header_tag_id_source f J (t,b) ((selected_iff R I _).mp ht).1 with hz | ⟨c,hc,he⟩
      · exact Or.inl (h₁.trans hz)
      · exact Or.inr ⟨c,hc,h₁.trans he⟩

/-- Two flags: active and accepted. Once inactive, a state is absorbing. -/
abbrev State (A : Palette.{0,v,0} S X) := Bool × Bool × Packet A

def start (J : Packet A) : State A := (true,false,initial J)

noncomputable def step (solve : Input A → Bool) (s : State A) : State A :=
  if s.1 then
    if solve (relaxed R s.2.2) then
      if stable R solve s.2.2 then (false,true,s.2.2)
      else (true,false,next R solve s.2.2)
    else (false,false,s.2.2)
  else s

theorem step_header (solve : Input A → Bool) (J : Packet A) (s : State A)
    (h : HeaderState J s.2.2) : HeaderState J (step R solve s).2.2 := by
  unfold step
  split
  · split
    · split
      · exact h
      · exact next_header R solve J _ h
    · exact h
  · exact h

theorem step_inactive (solve : Input A → Bool) (b : Bool) (I : Packet A) :
    step R solve (false,b,I) = (false,b,I) := rfl

theorem iterate_inactive (solve : Input A → Bool) (b : Bool) (I : Packet A) (n : Nat) :
    (step R solve)^[n] (false,b,I) = (false,b,I) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,step_inactive]

theorem iterate_run (solve : Input A → Bool) (n : Nat) (I : Packet A) :
    ((step R solve)^[n] (true,false,I)).2.1 = run R solve n I := by
  induction n generalizing I with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : solve (relaxed R I) = true
    · by_cases ht : stable R solve I = true
      · rw [show step R solve (true,false,I) = (false,true,I) by simp [step,h,ht],iterate_inactive]
        simp [run,h,ht]
      · rw [show step R solve (true,false,I) = (true,false,next R solve I) by simp [step,h,ht],ih]
        simp [run,h,ht]
    · rw [show step R solve (true,false,I) = (false,false,I) by simp [step,h],iterate_inactive]
      simp [run,h]

variable [Finite S] [∀ s t, Finite (A.Colour s t)]

noncomputable def encState : State A ↪ List Bool :=
  encProd encBool (encProd encBool encPacket)

theorem state_length (s : State A) : (encState s).length = 6 + (encPacket s.2.2).length := by
  rcases s with ⟨a,b,I⟩
  have hf : (encBool false).length = 1 := rfl
  have ht : (encBool true).length = 1 := rfl
  cases a <;> cases b <;> simp only [encState,prod_length,hf,ht] <;> omega

theorem state_bound (J : Packet A) (s : State A) (h : HeaderState J s.2.2) :
    (encState s).length ≤ 6 + (2*(encPacket J).length+2)*(encPacket J).length := by
  obtain ⟨f,hI,hf⟩ := h
  rw [state_length,hI]
  exact Nat.add_le_add_left (header_packet_bound_of_source f J hf) _

theorem state_bound_poly :
    PolyBounded (fun J : Packet A => (encPacket J).length)
      (fun J => 6 + (2*(encPacket J).length+2)*(encPacket J).length) := by
  refine ⟨fun n => 6+(2*n+2)*n, ?_, fun _ => le_rfl⟩
  exact (Cslib.PolynomiallyBounded.const 6).add
    (((Cslib.PolynomiallyBounded.const 2).mul Cslib.PolynomiallyBounded.id |>.add
      (Cslib.PolynomiallyBounded.const 2)).mul Cslib.PolynomiallyBounded.id)

theorem start_time : ComputableInPolyTime (start (A := A)) encPacket encState :=
  (const true).prod ((const false).prod initial_time)

theorem step_time (solve : Input A → Bool) (hs : ComputableInPolyTime solve (encInput A) encBool) :
    ComputableInPolyTime (step R solve) encState encState := by
  let e := encPacket (A := A)
  let p := snd encBool (encProd encBool e)
  have hI := p.snd'
  have ha := fst encBool (encProd encBool e)
  have hsol := hs.comp ((relaxed_time R).comp hI)
  have hst := (stable_time R solve hs).comp hI
  have hn := (next_time R solve hs).comp hI
  have mk (b c : Bool) {f : State A → Packet A}
      (hf : ComputableInPolyTime f encState e) :
      ComputableInPolyTime (fun x => (b,c,f x)) encState encState :=
    (const b).prod ((const c).prod hf)
  exact ite ha (ite hsol (ite hst (mk false true hI) (mk true false hn))
    (mk false false hI)) id'

theorem fuel_time : ComputableInPolyTime
    (fun J : Packet A => (selected R (initial J)).length+1) encPacket encUnary := by
  have h := (length_list' ((selected_time R).comp initial_time))
  exact unary_succ.comp h

theorem runParent_time (solve : Input A → Bool) (hs : ComputableInPolyTime solve (encInput A) encBool) :
    ComputableInPolyTime (fun J : Packet A => run R solve ((selected R (initial J)).length+1) (initial J)) encPacket encBool := by
  have hi := (iterate_spec (fuel_time R) start_time (step_time R solve hs)
    (fun J _ (s : State A) => HeaderState J s.2.2)
    (fun J => initial_header J)
    (fun J _ s _ h => step_header R solve J s h)
    state_bound_poly (fun J _ s _ h => state_bound J s h)).1
  have hout := (snd encBool (encProd encBool (encPacket (A := A)))).fst'.comp hi
  apply hout.of_enc_eq
  intro J
  change _ = encBool (((step R solve)^[(selected R (initial J)).length+1] (true,false,initial J)).2.1)
  rw [iterate_run]

variable [DecidableEq S]
theorem solveParent_time (d : Nat) (solve : Input A → Bool) (hs : ComputableInPolyTime solve (encInput A) encBool) :
    ComputableInPolyTime (solveParent R d solve) encPacket encBool := by
  have ha := listAppend' (fst (encInput A) (encInput A)) (snd (encInput A) (encInput A))
  have hv := (valid_time d).comp ha
  exact ite hv (runParent_time R solve hs) (const false)

end Iteration

end NspFormalization.StandardParentStateSize
