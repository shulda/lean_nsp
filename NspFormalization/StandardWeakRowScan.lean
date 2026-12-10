import NspFormalization.StandardWeakStarCompiler
import NspFormalization.StandardRowOrder
import NspFormalization.StandardRowStateSize
import NspFormalization.WeakRowOracle

namespace NspFormalization.StandardWeakRowScan

open StandardIndexEncoding StandardRowQueries
open StandardParentStateSize
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

abbrev Request (A : Palette.{0,v,0} S X) := StandardWeakRowQuery.Request A
abbrev Targets := List Nat

/-- The packet, centre, direction and temporary ties do not change during
    one deletion scan. Only the tested strict targets are replaced. -/
def withTargets (p : Request A) (ts : Targets) : Request A :=
  (((p.1.1.1,p.1.1.2.1,p.1.1.2.2.1,ts),p.1.2),p.2)

def targetList (p : Request A) : Targets := p.1.1.2.2.2

@[simp] theorem withTargets_self (p : Request A) : withTargets p (targetList p) = p := by
  rcases p with ⟨⟨⟨d,c,b,ts⟩,ties⟩,I⟩
  rfl

@[simp] theorem targetList_withTargets (p : Request A) (ts : Targets) :
    targetList (withTargets p ts) = ts := rfl

@[simp] theorem withTargets_withTargets (p : Request A) (ts us : Targets) :
    withTargets (withTargets p ts) us = withTargets p us := rfl

open StandardRowState (BlockKey encBlockKey keys)
open StandardRowOrder (Order encOrder remaining targets)

/-- A centre with temporary ties, the completed trial-order prefix, and
    the actual child-state packet. Only the remaining blocks of this
    display are targets; the temporary ties are removed from the test. -/
abbrev RowInput (A : Palette.{0,v,0} S X) := (BlockKey × Targets) × (Order × Packet A)

def allTargets (q : RowInput A) : Targets := targets (remaining q.2.2 q.2.1) q.1.1

def pending (q : RowInput A) : Targets := (allTargets q).filter fun c => decide (c ∉ q.1.2)

def request (q : RowInput A) : Request A := (((q.1.1.1,q.1.1.2,true,pending q),q.1.2),q.2.2)

theorem mem_allTargets (q : RowInput A) (c : Nat) : c ∈ allTargets q ↔
    (q.1.1.1,c) ∈ remaining q.2.2 q.2.1 ∧ c ≠ q.1.1.2 :=
  StandardRowOrder.mem_targets _ _ _

theorem mem_pending (q : RowInput A) (c : Nat) : c ∈ pending q ↔ c ∈ allTargets q ∧ c ∉ q.1.2 := by
  simp [pending]

theorem allTargets_bound (q : RowInput A) : (allTargets q).length ≤ (occurrences q.2.2).length :=
  (StandardRowOrder.targets_bound _ _).trans (StandardRowOrder.remaining_bound _ _)

theorem pending_bound (q : RowInput A) : (pending q).length ≤ (occurrences q.2.2).length :=
  (List.length_filter_le _ _).trans (allTargets_bound q)

theorem centre_available (q : RowInput A) (h : q.1.1 ∈ remaining q.2.2 q.2.1) :
    StandardRowState.available q.2.2 q.1.1.1 q.1.1.2 = true := by
  have ha := (StandardRowOrder.mem_active _ _).mp ((StandardRowOrder.mem_remaining _ _ _).mp h).1
  obtain ⟨a,ha',he⟩ := (StandardRowOrder.mem_keys _ _).mp ha.1
  have hd := congrArg Prod.fst he
  have hc := congrArg Prod.snd he
  simp only [StandardRowState.available,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    List.any_eq_true,decide_eq_true_eq]
  exact ⟨ha.2,a,ha',hd,hc⟩

theorem guard_request (q : RowInput A) (h : q.1.1 ∈ remaining q.2.2 q.2.1)
    (hc : q.1.2 ⊆ allTargets q) : StandardWeakRowQuery.guard (request q) = true := by
  apply (StandardWeakRowQuery.guard_iff _).mpr
  have ha (c : Nat) (hm : c ∈ allTargets q) := StandardRowOrder.targets_available _ _ _ _ hm
  refine ⟨?_,?_,?_,?_⟩
  · intro c hm
    change c ∈ q.1.1.2 :: q.1.2 at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact centre_available q h
    · exact (ha c (hc hm)).1
  · intro hm
    exact (ha _ (hc hm)).2 rfl
  · intro c hm
    exact (ha c ((mem_pending q c).mp hm).1).1
  · intro c hm hm'
    have hp := (mem_pending q c).mp hm
    change c ∈ q.1.1.2 :: q.1.2 at hm'
    exact (List.mem_cons.mp hm').elim (ha c hp.1).2 hp.2

@[simp] theorem targetList_request (q : RowInput A) : targetList (request q) = pending q := rfl

theorem pending_of_row {W : Type*} (R : RowSearch.Row Nat W) (q : RowInput A)
    (h : R.targets = allTargets q) : R.pending q.1.2 = pending q := by
  simp [RowSearch.Row.pending,pending,h]

variable [DecidableEq S]

def test (n : Nat) (next : Packet A → Bool) (p : Request A) (ts : Targets) : Bool :=
  StandardWeakStarCompiler.solve n next (withTargets p ts)

/-- A fixed native request, the unscanned original targets, and the
    current failed strict set. Repeated target labels are removed together. -/
abbrev State (A : Palette.{0,v,0} S X) := Request A × (Targets × Targets)

def start (p : Request A) : State A := (p,targetList p,targetList p)

def trial (s : State A) : Targets := RowSearch.drop (s.2.1.headD 0) s.2.2

def step (n : Nat) (next : Packet A → Bool) (s : State A) : State A :=
  if decide (s.2.1 = []) then s else
    (s.1,s.2.1.tail,if test n next s.1 (trial s) then s.2.2 else trial s)

theorem iterate_scan (n : Nat) (next : Packet A → Bool) (p : Request A)
    (todo current : Targets) :
    ((step n next)^[todo.length] (p,todo,current)) =
      (p,[],RowSearch.shrinkScan (test n next p) todo current) := by
  induction todo generalizing current with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    by_cases h : test n next p (RowSearch.drop x current) = true
    · simpa [step,trial,RowSearch.shrinkScan,h] using ih current
    · simpa [step,trial,RowSearch.shrinkScan,h] using ih (RowSearch.drop x current)

/-- Executable deletion scan, with fuel given by the literal target list. -/
def minimize (n : Nat) (next : Packet A → Bool) (p : Request A) : Targets :=
  (((step n next)^[(targetList p).length]) (start p)).2.2

theorem minimize_eq (n : Nat) (next : Packet A → Bool) (p : Request A) :
    minimize n next p = RowSearch.minimalFailed (test n next p) (targetList p) := by
  simp [minimize,start,iterate_scan,RowSearch.minimalFailed]

theorem minimize_subset (n : Nat) (next : Packet A → Bool) (p : Request A) :
    minimize n next p ⊆ targetList p := by
  rw [minimize_eq]
  exact RowSearch.shrink_subset _ _ _

/-- This is minimal failure under the exact local downward-monotonicity
    contract, not a claim that arbitrary Boolean oracle answers are sound. -/
theorem minimize_spec (n : Nat) (next : Packet A → Bool) (p : Request A)
    (mono : ∀ {xs ys : Targets}, xs ⊆ ys → test n next p ys = true → test n next p xs = true)
    (hfail : StandardWeakStarCompiler.solve n next p = false) :
    minimize n next p ⊆ targetList p ∧ test n next p (minimize n next p) = false ∧
      ∀ x ∈ minimize n next p, test n next p (RowSearch.drop x (minimize n next p)) = true := by
  rw [minimize_eq]
  apply RowSearch.minimalFailed_spec _ mono
  simpa [test] using hfail

/-- Transfer to the existing semantic weak-row theorem. Geometry and the
    identification of the native strict test with the witness predicate
    are explicit premises. -/
theorem minimize_forced {W : Type*} (R : RowSearch.Row Nat W)
    (n : Nat) (next : Packet A → Bool) (p : Request A)
    (exactTest : ∀ ts : Targets, test n next p ts = true ↔ R.Sat p.1.2 ts)
    (hc : p.1.2 ⊆ R.targets) (hf : R.Forced p.1.2)
    (ht : targetList p ⊆ R.pending p.1.2)
    (place : R.Placement) (combine : R.Combination)
    (hfail : StandardWeakStarCompiler.solve n next p = false) :
    R.Forced (minimize n next p) := by
  have mono : ∀ {xs ys : Targets}, xs ⊆ ys → test n next p ys = true → test n next p xs = true :=
    fun h hp => (exactTest _).mpr (R.sat_mono h ((exactTest _).mp hp))
  obtain ⟨hs,hb,hm⟩ := minimize_spec n next p mono hfail
  have hlegal : R.Legal p.1.2 (minimize n next p) :=
    ⟨hc,fun x hx => ((R.mem_pending _ _).mp (ht (hs hx))).1,
      fun x hx => ((R.mem_pending _ _).mp (ht (hs hx))).2⟩
  apply R.minimal_forces_ties place combine _ _ hlegal hf
  · intro h
    have he := (exactTest _).mpr h
    rw [hb] at he
    contradiction
  · intro y hy
    exact (exactTest _).mp (hm y hy)

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

abbrev encTargets := encList encNat
noncomputable def encRequest : Request A ↪ List Bool := StandardWeakRowQuery.encRequest
noncomputable def encState : State A ↪ List Bool := encProd encRequest (encProd encTargets encTargets)

omit [DecidableEq S] in
theorem targetList_time : ComputableInPolyTime (targetList (A := A)) encRequest encTargets :=
  (fst StandardWeakRowQuery.encTest (encPacket (A := A))).fst'.snd'.snd'.snd'

omit [DecidableEq S] in
theorem withTargets_time : ComputableInPolyTime (fun q : Request A × Targets => withTargets q.1 q.2)
    (encProd encRequest encTargets) encRequest := by
  have hp := fst (encRequest (A := A)) encTargets
  have ht := snd (encRequest (A := A)) encTargets
  have hr := hp.fst'.fst'
  exact ((hr.fst'.prod (hr.snd'.fst'.prod (hr.snd'.snd'.fst'.prod ht))).prod hp.fst'.snd').prod hp.snd'

theorem test_time (n : Nat) (next : Packet A → Bool) (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (fun q : Request A × Targets => test n next q.1 q.2)
      (encProd encRequest encTargets) encBool :=
  (StandardWeakStarCompiler.solve_time n next hn).comp withTargets_time

theorem drop_time : ComputableInPolyTime (fun q : Nat × Targets => RowSearch.drop q.1 q.2)
    (encProd encNat encTargets) encTargets := by
  apply filterWithInput (snd encNat encTargets)
  exact bool_not.comp (decide_eq' (snd (encProd encNat encTargets) encNat)
    (fst (encProd encNat encTargets) encNat).fst')

omit [DecidableEq S] in
theorem trial_time : ComputableInPolyTime (trial (A := A)) encState encTargets := by
  have hs := snd (encRequest (A := A)) (encProd encTargets encTargets)
  have hh := listHeadDWithInput hs.fst' (const 0)
  exact drop_time.comp (hh.prod hs.snd')

omit [DecidableEq S] in
theorem start_time : ComputableInPolyTime (start (A := A)) encRequest encState :=
  id'.prod (targetList_time.prod targetList_time)

theorem step_time (n : Nat) (next : Packet A → Bool) (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (step n next) encState encState := by
  have hp := fst (encRequest (A := A)) (encProd encTargets encTargets)
  have hs := snd (encRequest (A := A)) (encProd encTargets encTargets)
  have hnil := decide_eq' hs.fst' (const [])
  have ht := (listTail encNat).comp hs.fst'
  have hb := (test_time n next hn).comp (hp.prod trial_time)
  exact ite hnil id' (hp.prod (ht.prod (ite hb hs.snd' trial_time)))

theorem drop_length (x : Nat) (xs : Targets) :
    (encTargets (RowSearch.drop x xs)).length ≤ (encTargets xs).length := by
  change (encList encNat (RowSearch.drop x xs)).length ≤ (encList encNat xs).length
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [list_cons_length]
    by_cases h : a = x
    · have he : RowSearch.drop x (a::xs) = RowSearch.drop x xs := by simp [RowSearch.drop,h]
      rw [he]
      omega
    · have he : RowSearch.drop x (a::xs) = a :: RowSearch.drop x xs := by simp [RowSearch.drop,h]
      rw [he,list_cons_length]
      omega

theorem tail_length (xs : Targets) : (encTargets xs.tail).length ≤ (encTargets xs).length := by
  change (encList encNat xs.tail).length ≤ (encList encNat xs).length
  cases xs with
  | nil => rfl
  | cons a xs => rw [List.tail_cons,list_cons_length]; omega

omit [DecidableEq S] in
theorem targets_le_request (p : Request A) :
    (encTargets (targetList p)).length ≤ (encRequest p).length := by
  rcases p with ⟨⟨⟨d,c,b,ts⟩,C⟩,I⟩
  change (encList encNat ts).length ≤ (encRequest (((d,c,b,ts),C),I)).length
  simp only [encRequest,StandardWeakRowQuery.encRequest,StandardWeakRowQuery.encTest,encRow,prod_length]
  omega

/-- Uniform encoded-state bound for arbitrary answers of the recursive
    oracle, even on malformed requests. -/
def Bounded (p : Request A) (s : State A) : Prop := s.1 = p ∧
  (encTargets s.2.1).length ≤ (encTargets (targetList p)).length ∧
  (encTargets s.2.2).length ≤ (encTargets (targetList p)).length

omit [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem start_bounded (p : Request A) : Bounded p (start p) := ⟨rfl,le_rfl,le_rfl⟩

omit [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem step_bounded (n : Nat) (next : Packet A → Bool) (p : Request A) (s : State A)
    (h : Bounded p s) : Bounded p (step n next s) := by
  by_cases he : s.2.1 = []
  · simpa [step,he] using h
  · simp only [step,he,decide_false,Bool.false_eq_true,↓reduceIte,Bounded]
    refine ⟨h.1,(tail_length _).trans h.2.1,?_⟩
    split
    · exact h.2.2
    · exact (drop_length _ _).trans h.2.2

omit [DecidableEq S] in
theorem state_bound (p : Request A) (s : State A) (h : Bounded p s) :
    (encState s).length ≤ 5*(encRequest p).length+2 := by
  have h₁ := h.2.1.trans (targets_le_request p)
  have h₂ := h.2.2.trans (targets_le_request p)
  simp only [encState,prod_length,h.1]
  omega

omit [DecidableEq S] in
theorem state_bound_poly : PolyBounded (fun p : Request A => (encRequest p).length)
    (fun p => 5*(encRequest p).length+2) := by
  refine ⟨fun n => 5*n+2,?_,fun _ => le_rfl⟩
  exact ((Cslib.PolynomiallyBounded.const 5).mul Cslib.PolynomiallyBounded.id).add
    (Cslib.PolynomiallyBounded.const 2)

theorem minimize_time (n : Nat) (next : Packet A → Bool) (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (minimize n next) encRequest encTargets := by
  have hi := (iterate_spec (length_list' targetList_time) start_time (step_time n next hn)
    (fun p _ (s : State A) => Bounded p s) start_bounded
    (fun p _ s _ h => step_bounded n next p s h)
    state_bound_poly (fun p _ s _ h => state_bound p s h)).1
  exact (snd (encRequest (A := A)) (encProd encTargets encTargets)).snd'.comp hi


noncomputable def encRowInput : RowInput A ↪ List Bool :=
  encProd (encProd encBlockKey encTargets) (encProd encOrder encPacket)

omit [DecidableEq S] in
theorem allTargets_time : ComputableInPolyTime (allTargets (A := A)) encRowInput encTargets := by
  have hk := fst (encProd encBlockKey encTargets) (encProd encOrder (encPacket (A := A)))
  have hp := snd (encProd encBlockKey encTargets) (encProd encOrder (encPacket (A := A)))
  exact StandardRowOrder.targets_time.comp ((StandardRowOrder.remaining_time.comp (hp.snd'.prod hp.fst')).prod hk.fst')

omit [DecidableEq S] in
theorem pending_time : ComputableInPolyTime (pending (A := A)) encRowInput encTargets := by
  let e := encRowInput (A := A)
  apply filterWithInput allTargets_time
  let e' := encProd e encNat
  have hC := (fst (encProd encBlockKey encTargets) (encProd encOrder (encPacket (A := A)))).snd'
  have hm : ComputableInPolyTime (fun p : RowInput A × Nat => p.1.1.2.any (fun c => decide (c = p.2))) e' encBool := by
    apply anyWithInput (hC.comp (fst e encNat))
    exact decide_eq' (snd e' encNat) (fst e' encNat).snd'
  apply (bool_not.comp hm).of_enc_eq
  intro p
  have he : decide (p.2 ∈ p.1.1.2) = p.1.1.2.any (fun c => decide (c = p.2)) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true]
  simp [Function.comp_apply,← he]

omit [DecidableEq S] in
theorem request_time : ComputableInPolyTime (request (A := A)) encRowInput encRequest := by
  have hk := fst (encProd encBlockKey encTargets) (encProd encOrder (encPacket (A := A)))
  have hp := snd (encProd encBlockKey encTargets) (encProd encOrder (encPacket (A := A)))
  exact ((hk.fst'.fst'.prod (hk.fst'.snd'.prod ((const true).prod pending_time))).prod hk.snd').prod hp.snd'

theorem minimize_request_time (n : Nat) (next : Packet A → Bool) (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (fun q : RowInput A => minimize n next (request q)) encRowInput encTargets :=
  (minimize_time n next hn).comp request_time

omit [DecidableEq S] in
theorem allTargets_encoding_bound (J : Packet A) (q : RowInput A)
    (h : StandardRowStateSize.ChildState J q.2.2) :
    (encTargets (allTargets q)).length ≤ (6*(encPacket J).length+3)*(2*(encPacket J).length) := by
  have hb (c : Nat) (hc : c ∈ allTargets q) : (encNat c).length ≤ 3*(encPacket J).length+1 := by
    have hk := (StandardRowOrder.mem_active _ _).mp ((StandardRowOrder.mem_remaining _ _ _).mp
      ((mem_allTargets q c).mp hc).1).1 |>.1
    have ht := StandardRowStateSize.state_key_bound J q.2.2 h _ hk
    rw [encBlockKey,prod_length] at ht
    change 2*(encNat q.1.1.1).length+1+(encNat c).length ≤ _ at ht
    omega
  have hlen := (allTargets_bound q).trans ((StandardRowStateSize.occurrences_state_length J q.2.2 h).le.trans
    (StandardRowStateSize.occurrence_bound J))
  calc
    (encTargets (allTargets q)).length ≤ (2*(3*(encPacket J).length+1)+1)*(allTargets q).length :=
      StandardRowStateSize.list_length_bound encNat _ _ hb
    _ = (6*(encPacket J).length+3)*(allTargets q).length := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hlen

end Time

end NspFormalization.StandardWeakRowScan
