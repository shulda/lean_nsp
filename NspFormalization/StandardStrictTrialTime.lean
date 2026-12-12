import NspFormalization.StandardStrictRowTrial
import NspFormalization.StandardWeakRowScan

namespace NspFormalization.StandardStrictTrialTime

open RowSearch.Family
open StandardParentStateSize (prod_length list_cons_length mem_length_le)
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

section SavedParameter

variable {J U T : Type} {ej : J ↪ List Bool} {eu : U ↪ List Bool} {et : T ↪ List Bool}

private theorem iterate_saved (step : J → T → T) (j : J) (t : T) (n : Nat) :
    ((fun x : J × T => (x.1,step x.1 x.2))^[n]) (j,t) = (j, (step j)^[n] t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih _

/-- Carry unchanged data through a bounded loop while reusing its existing state invariant. -/
theorem iterate_saved_time {count : U → Nat} {start : U → T} {step : J → T → T}
    (hf : ComputableInPolyTime count eu encUnary) (hs : ComputableInPolyTime start eu et)
    (ht : ComputableInPolyTime (fun x : J × T => step x.1 x.2) (encProd ej et) et)
    (inv : U → T → Prop) (hstart : ∀ x, inv x (start x))
    (hstep : ∀ j x s, inv x s → inv x (step j s))
    (size : Nat → Nat) (hpoly : Cslib.PolynomiallyBounded size) (hmono : Monotone size)
    (hbound : ∀ x s, inv x s → (et s).length ≤ size (eu x).length) :
    ComputableInPolyTime (fun x : J × U => (step x.1)^[count x.2] (start x.2)) (encProd ej eu) et := by
  let bound := fun x : J × U => (encProd ej eu x).length + size (encProd ej eu x).length
  have hb : PolyBounded (fun x : J × U => (encProd ej eu x).length) bound :=
    ⟨fun n => n + size n, Cslib.PolynomiallyBounded.id.add hpoly, fun _ => le_rfl⟩
  have h := (iterate_spec (hf.comp (snd ej eu)) ((fst ej eu).prod (hs.comp (snd ej eu)))
    ((fst ej et).prod ht) (fun x _ s => s.1 = x.1 ∧ inv x.2 s.2)
    (fun x => ⟨rfl,hstart x.2⟩) (fun x _ s _ h => ⟨h.1,hstep s.1 x.2 s.2 h.2⟩)
    hb (fun x _ s _ h => by
      have hx : (eu x.2).length ≤ (encProd ej eu x).length := by rw [prod_length]; omega
      have hz := (hbound x.2 s.2 h.2).trans (hmono hx)
      rw [prod_length, h.1]
      change _ ≤ (encProd ej eu x).length + size (encProd ej eu x).length
      rw [prod_length] at hz ⊢
      omega)).1
  apply h.snd'.of_enc_eq
  rintro ⟨j,x⟩
  exact congrArg (fun s : J × T => et s.2) (iterate_saved step j (start x) (count x)).symm

end SavedParameter

abbrev Ids := List Nat
abbrev encIds : Ids ↪ List Bool := encList encNat
abbrev Request := Nat × Ids
abbrev encRequest : Request ↪ List Bool := encProd encNat encIds

private theorem idCode_nil : (encIds ([] : Ids)).length = 0 := rfl

private theorem idCode_cons (x : Nat) (xs : Ids) :
    (encIds (x::xs)).length = 2*(encNat x).length+1+(encIds xs).length :=
  list_cons_length encNat x xs

private theorem listCode_append (xs ys : Ids) :
    (encIds (xs ++ ys)).length = (encIds xs).length + (encIds ys).length := by
  induction xs with
  | nil => simp only [List.nil_append, idCode_nil, Nat.zero_add]
  | cons x xs ih => simp only [List.cons_append, idCode_cons, ih, Nat.add_assoc]

private theorem drop_code (x : Nat) (D : Ids) :
    (encIds (RowSearch.drop x D)).length + (if x ∈ D then (encIds [x]).length else 0) ≤
      (encIds D).length := by
  induction D with
  | nil => simp [RowSearch.drop]
  | cons y ys ih =>
    by_cases h : y = x
    · subst y
      have hd : RowSearch.drop x (x::ys) = RowSearch.drop x ys := by simp [RowSearch.drop]
      have ht : (encIds (RowSearch.drop x ys)).length ≤ (encIds ys).length :=
        StandardWeakRowScan.drop_length x ys
      simp only [hd, List.mem_cons_self, ite_true, idCode_cons, idCode_nil, Nat.add_zero]
      omega
    · have hd : RowSearch.drop x (y::ys) = y :: RowSearch.drop x ys := by simp [RowSearch.drop,h]
      simp only [hd, List.mem_cons, Ne.symm h, false_or, idCode_cons] at ih ⊢
      omega

private theorem drop_code_le (x : Nat) (D : Ids) :
    (encIds (RowSearch.drop x D)).length ≤ (encIds D).length := by
  have h := drop_code x D
  omega

/-- Pending blocks, status, last blocked centre, and accumulated order or stalled set.
    Statuses zero and one are active. Two and three mark a completed search. -/
abbrev SearchState := Ids × (Nat × Request)
private def encSearch : SearchState ↪ List Bool := encProd encIds (encProd encNat encRequest)

private def stepSearch (oracle : StrictOracle Nat) (s : SearchState) : SearchState :=
  if s.2.1 = 0 ∨ s.2.1 = 1 then
    if s.1 = [] then ([],s.2.1+2,s.2.2)
    else
      match s.1.find? (fun y => oracle y (RowSearch.drop y s.1)) with
      | some y => (RowSearch.drop y s.1,s.2.1,s.2.2.1,
          if s.2.1 = 0 then s.2.2.2 ++ [y] else s.2.2.2)
      | none => (RowSearch.drop (s.1.headD 0) s.1,1,s.1.headD 0,s.1)
  else s

private def projectSearch (s : SearchState) : StrictSearch Nat :=
  if s.2.1 = 2 then .order s.2.2.2
  else if s.2.1 = 3 then .pivot s.2.2.1 s.2.2.2
  else .exhausted

private def prefixOutcome (p : Nat × Request) : StrictSearch Nat → StrictSearch Nat
  | .order xs => if p.1 = 0 then .order (p.2.2 ++ xs) else .pivot p.2.1 p.2.2
  | .pivot x D => .pivot x D
  | .exhausted => .exhausted

private theorem stepSearch_terminal (oracle : StrictOracle Nat) (s : SearchState)
    (h : ¬ (s.2.1 = 0 ∨ s.2.1 = 1)) (n : Nat) :
    ((stepSearch oracle)^[n]) s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, stepSearch, ite_eq_right h]

private theorem stepSearch_agrees (oracle : StrictOracle Nat) (n : Nat) (D : Ids) (p : Nat × Request)
    (h : p.1 = 0 ∨ p.1 = 1) :
    projectSearch (((stepSearch oracle)^[n]) (D,p)) =
      prefixOutcome p (searchStrict oracle n D).outcome := by
  induction n generalizing D p with
  | zero =>
    rcases p with ⟨k,x,E⟩
    rcases h with hk | hk <;> simp [hk,projectSearch,searchStrict,prefixOutcome]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases D with
    | nil =>
      rcases p with ⟨k,x,E⟩
      change k = 0 ∨ k = 1 at h
      rcases h with rfl | rfl
      · have hs : stepSearch oracle ([],0,x,E) = ([],2,x,E) := by simp [stepSearch]
        have ht : ¬ (2 = 0 ∨ 2 = 1) := by decide
        rw [hs,stepSearch_terminal oracle ([],2,x,E) ht]
        simp [projectSearch,prefixOutcome,searchStrict]
      · have hs : stepSearch oracle ([],1,x,E) = ([],3,x,E) := by simp [stepSearch]
        have ht : ¬ (3 = 0 ∨ 3 = 1) := by decide
        rw [hs,stepSearch_terminal oracle ([],3,x,E) ht]
        simp [projectSearch,prefixOutcome,searchStrict]
    | cons x xs =>
      rw [stepSearch, ite_eq_left h, ite_eq_right (List.cons_ne_nil _ _)]
      cases hf : (x::xs).find? (fun y => oracle y (RowSearch.drop y (x::xs))) with
      | none =>
        simp only [hf,List.headD_cons,searchStrict]
        rw [ih _ _ (Or.inr rfl)]
        cases (searchStrict oracle n (RowSearch.drop x (x::xs))).outcome <;> simp [prefixOutcome]
      | some y =>
        simp only [hf,searchStrict]
        let p' : Nat × Request := (p.1,p.2.1,if p.1 = 0 then p.2.2 ++ [y] else p.2.2)
        have hp' : p'.1 = 0 ∨ p'.1 = 1 := h
        rw [ih _ p' hp']
        cases (searchStrict oracle n (RowSearch.drop y (x::xs))).outcome <;>
          by_cases h0 : p.1 = 0 <;> simp [prefixOutcome,p',h0,List.append_assoc]

private def search (oracle : StrictOracle Nat) (D : Ids) : SearchState :=
  ((stepSearch oracle)^[D.length+1]) (D,0,0,[])

private theorem search_agrees (oracle : StrictOracle Nat) (D : Ids) :
    projectSearch (search oracle D) = (searchStrict oracle (D.length+1) D).outcome := by
  rw [search, stepSearch_agrees oracle _ _ _ (Or.inl rfl)]
  cases (searchStrict oracle (D.length+1) D).outcome <;> simp [prefixOutcome]

private def SearchBound (D : Ids) (s : SearchState) : Prop :=
  s.2.1 ≤ 3 ∧ (encNat s.2.2.1).length ≤ (encIds D).length + (encNat 0).length ∧
  (encIds s.1).length ≤ (encIds D).length ∧
  (encIds s.1).length + (encIds s.2.2.2).length ≤ 2*(encIds D).length

private theorem stepSearch_bound (oracle : StrictOracle Nat) (D : Ids) (s : SearchState)
    (hs : SearchBound D s) : SearchBound D (stepSearch oracle s) := by
  rcases hs with ⟨htag,hp,ht,hs⟩
  rw [stepSearch]
  split
  next h =>
    split
    next he =>
      simp only [SearchBound,he] at *
      exact ⟨by omega,hp,ht,hs⟩
    next he =>
      split
      next y hy =>
        have hym : y ∈ s.1 := List.mem_of_find?_eq_some hy
        have hd := drop_code y s.1
        rw [ite_eq_left hym] at hd
        have hh := drop_code_le y s.1
        simp only [SearchBound]
        refine ⟨htag,hp,hh.trans ht,?_⟩
        split
        · rw [listCode_append]
          omega
        · omega
      next =>
        have hm : s.1.headD 0 ∈ s.1 := by
          cases hh : s.1 with
          | nil => exact (he hh).elim
          | cons a as => simp
        have hp' := (mem_length_le encNat s.1 _ hm).trans ht
        have hh := drop_code_le (s.1.headD 0) s.1
        change 1 ≤ 3 ∧ (encNat (s.1.headD 0)).length ≤ (encIds D).length + (encNat 0).length ∧
          (encIds (RowSearch.drop (s.1.headD 0) s.1)).length ≤ (encIds D).length ∧
          (encIds (RowSearch.drop (s.1.headD 0) s.1)).length + (encIds s.1).length ≤ 2*(encIds D).length
        exact ⟨by decide,by omega,hh.trans ht,by omega⟩
  next => exact ⟨htag,hp,ht,hs⟩

section Time

variable {J : Type} {ej : J ↪ List Bool} (oracle : J → StrictOracle Nat)
variable (hOracle : ComputableInPolyTime (fun x : J × Request => oracle x.1 x.2.1 x.2.2)
  (encProd ej encRequest) encBool)

set_option maxHeartbeats 1500000 in
include hOracle in
private theorem stepSearch_time : ComputableInPolyTime
    (fun p : J × SearchState => stepSearch (oracle p.1) p.2)
    (encProd ej encSearch) encSearch := by
  let e := encProd ej encSearch
  let hs := snd ej encSearch
  have hD := hs.fst'
  have hk := hs.snd'.fst'
  have hx := hs.snd'.snd'.fst'
  have hE := hs.snd'.snd'.snd'
  have hhead := listHeadDWithInput hD (const 0)
  have hfind : ComputableInPolyTime (fun p : J × SearchState =>
      p.2.1.find? (fun y => oracle p.1 y (RowSearch.drop y p.2.1))) e (Turing.MultiTapeTM.encOption encNat) := by
    apply findWithInput hD
    let hp := fst e encNat
    let hy := snd e encNat
    exact hOracle.comp (hp.fst'.prod (hy.prod (StandardWeakRowScan.drop_time.comp (hy.prod hp.snd'.fst'))))
  have hsome := optionIsSome hfind
  have hy := (optionGetD encNat).comp (hfind.prod (const 0))
  have hk0 := decide_eq' hk (const 0)
  have hk1 := decide_eq' hk (const 1)
  have hsaved := ite hk0 (listAppend' hE ((cons encNat).comp (hy.prod (const [])))) hE
  have hu := (StandardWeakRowScan.drop_time.comp (hy.prod hD)).prod (hk.prod (hx.prod hsaved))
  have hstall := (StandardWeakRowScan.drop_time.comp (hhead.prod hD)).prod ((const (encOut := encNat) 1).prod (hhead.prod hD))
  have hdone := (const (encOut := encIds) []).prod ((ite hk0 (const (encOut := encNat) 2)
    (const (encOut := encNat) 3)).prod hs.snd'.snd')
  apply (ite (bool_or.comp (hk0.prod hk1)) (ite (decide_eq' hD (const [])) hdone
    (ite hsome hu hstall)) hs).of_enc_eq
  rintro ⟨j,s⟩
  apply congrArg encSearch
  by_cases hk' : s.2.1 = 0 ∨ s.2.1 = 1
  · by_cases h0 : s.2.1 = 0
    · by_cases he : s.1 = []
      · simp [stepSearch,h0,he]
      · cases hf : s.1.find? (fun y => oracle j y (RowSearch.drop y s.1)) <;>
          simp [stepSearch,h0,he,hf]
    · have h1 : s.2.1 = 1 := hk'.resolve_left h0
      by_cases he : s.1 = []
      · simp [stepSearch,h1,he]
      · cases hf : s.1.find? (fun y => oracle j y (RowSearch.drop y s.1)) <;>
          simp [stepSearch,h1,he,hf]
  · have h0 : s.2.1 ≠ 0 := fun h => hk' (.inl h)
    have h1 : s.2.1 ≠ 1 := fun h => hk' (.inr h)
    simp [stepSearch,h0,h1]

include hOracle in
private theorem search_time : ComputableInPolyTime (fun p : J × Ids => search (oracle p.1) p.2)
    (encProd ej encIds) encSearch := by
  let c := 2 * (encNat 3).length + 2 * (encNat 0).length + 3
  have hsize : Cslib.PolynomiallyBounded (fun n => 5*n+c) :=
    ((Cslib.PolynomiallyBounded.const 5).mul Cslib.PolynomiallyBounded.id).add
      (Cslib.PolynomiallyBounded.const c)
  have hstart : ComputableInPolyTime (fun D : Ids => (D,0,0,[]) : Ids → SearchState) encIds encSearch :=
    id'.prod ((const 0).prod ((const 0).prod (const [])))
  have hstartBound (D : Ids) : SearchBound D (D,0,0,[]) := by
    change 0 ≤ 3 ∧ (encNat 0).length ≤ (encIds D).length + (encNat 0).length ∧
      (encIds D).length ≤ (encIds D).length ∧ (encIds D).length + (encIds []).length ≤ 2*(encIds D).length
    rw [idCode_nil]
    omega
  refine iterate_saved_time (unary_succ.comp (length_list' id')) hstart
    (stepSearch_time oracle hOracle) SearchBound hstartBound (fun j => stepSearch_bound (oracle j))
    (fun n => 5*n+c) hsize (by intro x y h; dsimp only; omega) ?_
  rintro D ⟨todo,k,x,E⟩ ⟨hk,hx,ht,hE⟩
  change k ≤ 3 at hk
  change (encNat x).length ≤ (encIds D).length + (encNat 0).length at hx
  change (encIds todo).length ≤ (encIds D).length at ht
  change (encIds todo).length + (encIds E).length ≤ 2*(encIds D).length at hE
  have hk' : (encNat k).length ≤ (encNat 3).length := by
    have hh : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hh with rfl | rfl | rfl | rfl <;> decide
  simp only [encSearch,encRequest,prod_length]
  change 2*(encIds todo).length+1+(2*(encNat k).length+1+(2*(encNat x).length+1+(encIds E).length)) ≤
    5*(encIds D).length+c
  dsimp only [c]
  omega

end Time

abbrev Decision := Nat × Ids
abbrev encDecision : Decision ↪ List Bool := encRequest

def project : TrialOutcome Nat → Decision
  | .order xs => (2,xs)
  | .merge xs => (3,xs)
  | .reject => (1,[])

/-- The scan retains pending targets, the tested reversed prefix, and any failed target. -/
private abbrev PrefixState := Ids × (Ids × (Bool × Nat))
private def encPrefix : PrefixState ↪ List Bool := encProd encIds (encProd encIds (encProd encBool encNat))

private def stepPrefix (oracle : StrictOracle Nat) (x : Nat) (s : PrefixState) : PrefixState :=
  if s.2.2.1 ∨ s.1 = [] then s
  else
    let y := s.1.headD 0
    if oracle x (y::s.2.1) then (s.1.tail,y::s.2.1,false,0)
    else (s.1,s.2.1,true,y)

private theorem stepPrefix_terminal (oracle : StrictOracle Nat) (x : Nat) (s : PrefixState)
    (h : s.2.2.1 ∨ s.1 = []) (n : Nat) : ((stepPrefix oracle x)^[n]) s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, stepPrefix, ite_eq_left h]

private def projectPrefix (x : Nat) (s : PrefixState) : Decision :=
  if s.2.2.1 then (3,[x,s.2.2.2]) else (1,[])

private theorem stepPrefix_agrees (oracle : StrictOracle Nat) (x n : Nat) (C R : Ids) (hn : R.length ≤ n) :
    projectPrefix x (((stepPrefix oracle x)^[n]) (R,C,false,0)) =
      match firstFailedPrefix oracle x C R with
      | some (_,y) => (3,[x,y])
      | none => (1,[]) := by
  induction n generalizing C R with
  | zero =>
    have he : R = [] := List.length_eq_zero_iff.mp (by omega)
    simp [he,projectPrefix,firstFailedPrefix]
  | succ n ih =>
    cases R with
    | nil => rw [stepPrefix_terminal oracle x ([],C,false,0) (Or.inr rfl)] <;> rfl
    | cons y ys =>
      rw [Function.iterate_succ_apply]
      by_cases h : oracle x (y::C) = true
      · have hs : stepPrefix oracle x (y::ys,C,false,0) = (ys,y::C,false,0) := by
          simp [stepPrefix,h]
        rw [hs]
        simpa [firstFailedPrefix,h] using ih (y::C) ys (by simpa using hn)
      · have hs : stepPrefix oracle x (y::ys,C,false,0) = (y::ys,C,true,y) := by
          simp [stepPrefix,h]
        rw [hs,stepPrefix_terminal oracle x (y::ys,C,true,y) (Or.inl rfl)]
        simp [projectPrefix,firstFailedPrefix,h]

private def failedDecision (oracle : StrictOracle Nat) (x : Nat) (R : Ids) : Decision :=
  projectPrefix x (((stepPrefix oracle x)^[R.length]) (R,[],false,0))

private def PrefixBound (R : Ids) (s : PrefixState) : Prop :=
  (encIds s.1).length + (encIds s.2.1).length ≤ (encIds R).length ∧
  (encNat s.2.2.2).length ≤ (encIds R).length + (encNat 0).length

private theorem stepPrefix_bound (oracle : StrictOracle Nat) (x : Nat)
    (R : Ids) (s : PrefixState) (hs : PrefixBound R s) : PrefixBound R (stepPrefix oracle x s) := by
  rcases hs with ⟨hl,hy⟩
  rw [stepPrefix]
  split
  next => exact ⟨hl,hy⟩
  next h =>
    have he : ∃ y ys, s.1 = y::ys := by
      cases hd : s.1 with
      | nil => exact (h (Or.inr hd)).elim
      | cons y ys => exact ⟨y,ys,rfl⟩
    obtain ⟨y,ys,hys⟩ := he
    simp only [hys,List.headD_cons,List.tail_cons,idCode_cons] at hl ⊢
    split
    · simp only [PrefixBound,idCode_cons]
      omega
    · simp only [PrefixBound,idCode_cons]
      omega

section PrefixTime

variable {J : Type} {ej : J ↪ List Bool} (oracle : J → StrictOracle Nat)
variable (hOracle : ComputableInPolyTime (fun x : J × Request => oracle x.1 x.2.1 x.2.2)
  (encProd ej encRequest) encBool)

include hOracle in
private theorem stepPrefix_time : ComputableInPolyTime (fun p : (J × Nat) × PrefixState =>
    stepPrefix (oracle p.1.1) p.1.2 p.2) (encProd (encProd ej encNat) encPrefix) encPrefix := by
  let eJ := encProd ej encNat
  have hJ := fst eJ encPrefix
  have hs := snd eJ encPrefix
  have htodo := hs.fst'
  have hchecked := hs.snd'.fst'
  have hflag := hs.snd'.snd'.fst'
  have hstop := bool_or.comp (hflag.prod (decide_eq' htodo (const [])))
  have hy := listHeadDWithInput htodo (const 0)
  have hc := (cons encNat).comp (hy.prod hchecked)
  have ht := hOracle.comp (hJ.fst'.prod (hJ.snd'.prod hc))
  apply (ite hstop hs (ite ht (((listTail encNat).comp htodo).prod (hc.prod (const (false,0))))
    (htodo.prod (hchecked.prod ((const true).prod hy))))).of_enc_eq
  rintro ⟨⟨j,x⟩,todo,checked,b,y⟩
  cases b <;> cases todo <;> simp [stepPrefix]

include hOracle in
private theorem failedDecision_time : ComputableInPolyTime
    (fun p : (J × Nat) × Ids => failedDecision (oracle p.1.1) p.1.2 p.2)
    (encProd (encProd ej encNat) encIds) encDecision := by
  let eJ := encProd ej encNat
  let c := 2*(encBool true).length + (encNat 0).length + 3
  have hsize : Cslib.PolynomiallyBounded (fun n => 3*n+c) :=
    ((Cslib.PolynomiallyBounded.const 3).mul Cslib.PolynomiallyBounded.id).add
      (Cslib.PolynomiallyBounded.const c)
  have hstart : ComputableInPolyTime (fun R : Ids => (R,[],false,0) : Ids → PrefixState) encIds encPrefix :=
    id'.prod ((const []).prod ((const false).prod (const 0)))
  have hloop := iterate_saved_time (length_list' id') hstart (stepPrefix_time oracle hOracle) PrefixBound
    (by intro R; simp [PrefixBound])
    (fun (j : J × Nat) => stepPrefix_bound (oracle j.1) j.2)
    (fun n => 3*n+c) hsize (by intro s t h; dsimp only; omega) (by
      rintro R ⟨todo,checked,b,y⟩ ⟨hL,hY⟩
      change (encIds todo).length + (encIds checked).length ≤ (encIds R).length at hL
      change (encNat y).length ≤ (encIds R).length + (encNat 0).length at hY
      have hbits : (encBool b).length = (encBool true).length := by cases b <;> rfl
      simp only [encPrefix,prod_length]
      change 2*(encIds todo).length+1+(2*(encIds checked).length+1+(2*(encBool b).length+1+(encNat y).length)) ≤
        3*(encIds R).length+c
      dsimp only [c]
      omega)
  have hx := (fst eJ encIds).snd'
  have hy := hloop.snd'.snd'.snd'
  have htail := (cons encNat).comp (hy.prod (const []))
  have hp := (cons encNat).comp (hx.prod htail)
  exact ite hloop.snd'.snd'.fst' ((const 3).prod hp) (const (1,[]))

set_option maxHeartbeats 1500000 in
include hOracle in
/-- Polynomial time for the decision made by the strict trial, with a saved oracle parameter. -/
theorem trial_time : ComputableInPolyTime
    (fun p : J × Ids => project (strictTrial (oracle p.1) p.2).outcome)
    (encProd ej encIds) encDecision := by
  have hs := search_time oracle hOracle
  have hk := hs.snd'.fst'
  have hx := hs.snd'.snd'.fst'
  have hD := hs.snd'.snd'.snd'
  have hdrop := StandardWeakRowScan.drop_time.comp (hx.prod hD)
  have hfail := (failedDecision_time oracle hOracle).comp (((fst ej encIds).prod hx).prod hdrop)
  apply (ite (decide_eq' hk (const 2)) ((const 2).prod hD)
    (ite (decide_eq' hk (const 3)) hfail (const (1,[])))).of_enc_eq
  rintro ⟨j,D⟩
  apply congrArg encDecision
  let s := search (oracle j) D
  have he := search_agrees (oracle j) D
  change projectSearch s = (searchStrict (oracle j) (D.length+1) D).outcome at he
  have hre : project (strictTrial (oracle j) D).outcome =
      match (searchStrict (oracle j) (D.length+1) D).outcome with
      | .order xs => (2,xs)
      | .exhausted => (1,[])
      | .pivot x E => failedDecision (oracle j) x (RowSearch.drop x E) := by
    cases hout : (searchStrict (oracle j) (D.length+1) D).outcome with
    | order xs => simp only [strictTrial,hout,project]
    | exhausted => simp only [strictTrial,hout,project]
    | pivot x E =>
      have hfail := stepPrefix_agrees (oracle j) x (RowSearch.drop x E).length [] (RowSearch.drop x E) le_rfl
      simp only [strictTrial,hout,failedDecision,hfail]
      cases firstFailedPrefix (oracle j) x [] (RowSearch.drop x E) <;> rfl
  rw [hre,← he]
  change _ = (if decide (s.2.1 = 2) then (2,s.2.2.2) else if decide (s.2.1 = 3) then
      failedDecision (oracle j) s.2.2.1 (RowSearch.drop s.2.2.1 s.2.2.2) else (1,[]))
  by_cases h2 : s.2.1 = 2 <;> by_cases h3 : s.2.1 = 3 <;> simp [projectSearch,h2,h3]

end PrefixTime
end NspFormalization.StandardStrictTrialTime
