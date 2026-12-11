import NspFormalization.StandardWeakRowScan

namespace NspFormalization.StandardWeakRowRestart

open StandardIndexEncoding StandardRowQueries StandardWeakRowScan
open StandardRowState (BlockKey encBlockKey)
open StandardRowOrder (Order encOrder)
open StandardParentStateSize
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

abbrev Input (A : Palette.{0,v,0} S X) := BlockKey × (Order × Packet A)
abbrev Seed (A : Palette.{0,v,0} S X) := Input A × Targets
abbrev State (A : Palette.{0,v,0} S X) := Seed A × (Nat × Targets)
abbrev Answer := Bool × Targets

def rowInput (p : Input A) (C : Targets) : RowInput A := ((p.1,C),p.2)
def seed (p : Input A) : Seed A := (p,allTargets (rowInput p []))
@[simp] theorem seed_fst (p : Input A) : (seed p).1 = p := rfl

def start (p : Seed A) : State A := (p,0,[])
def current (s : State A) : RowInput A := rowInput s.1.1 s.2.2

def unite (xs C B : Targets) : Targets := xs.filter fun x => decide (x ∈ C ∨ x ∈ B)

theorem mem_unite (xs C B : Targets) (x : Nat) : x ∈ unite xs C B ↔ x ∈ xs ∧ (x ∈ C ∨ x ∈ B) := by
  simp [unite]

@[simp] theorem allTargets_rowInput (p : Input A) (C : Targets) :
    allTargets (rowInput p C) = (seed p).2 := rfl

variable [DecidableEq S]

def step (n : Nat) (next : Packet A → Bool) (s : State A) : State A :=
  if s.2.1 ≠ 0 then s else
    let p := request (current s)
    if StandardWeakStarCompiler.solve n next p then (s.1,1,s.2.2) else
      let bad := minimize n next p
      if bad.isEmpty then (s.1,2,s.2.2) else
        (s.1,0,unite s.1.2 s.2.2 bad)

def run (n : Nat) (next : Packet A → Bool) (p : Seed A) : State A :=
  ((step n next)^[p.2.length+1]) (start p)

def answer (s : State A) : Answer := (decide (s.2.1 = 1),s.2.2)

def solve (n : Nat) (next : Packet A → Bool) (p : Input A) : Answer := answer (run n next (seed p))

theorem step_terminal (n : Nat) (next : Packet A → Bool) (s : State A) (h : s.2.1 ≠ 0) :
    step n next s = s := by simp [step,h]

theorem iterate_terminal (n : Nat) (next : Packet A → Bool) (s : State A) (h : s.2.1 ≠ 0) (k : Nat) :
    ((step n next)^[k]) s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply,step_terminal n next s h,ih]

omit [DecidableEq S] in
theorem pending_after_unite (p : Input A) (C B : Targets) :
    pending (rowInput p (unite (seed p).2 C B)) =
      (pending (rowInput p C)).filter (fun x => decide (x ∉ B)) := by
  simp only [pending,allTargets_rowInput,List.filter_filter]
  apply List.filter_congr
  intro x hx
  by_cases hc : x ∈ C <;> by_cases hb : x ∈ B <;> simp [rowInput,mem_unite,hx,hc,hb]

omit [DecidableEq S] in
theorem pending_decreases (p : Input A) (C B : Targets)
    (hb : B ⊆ pending (rowInput p C)) (hne : B ≠ []) :
    (pending (rowInput p (unite (seed p).2 C B))).length < (pending (rowInput p C)).length := by
  rw [pending_after_unite]
  apply lt_of_le_of_ne (List.length_filter_le _ _)
  intro he
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil B hne
  have ht := List.length_filter_eq_length_iff.mp he x (hb hx)
  exact (of_decide_eq_true ht) hx

/-- Even arbitrary oracle answers cannot exhaust the fuel in a running state. -/
theorem iterate_finished (n : Nat) (next : Packet A → Bool) (p : Input A)
    (fuel : Nat) (C : Targets) (hm : (pending (rowInput p C)).length < fuel) :
    (((step n next)^[fuel]) (seed p,0,C)).2.1 ≠ 0 := by
  induction fuel generalizing C with
  | zero => omega
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    let q := request (rowInput p C)
    by_cases h : StandardWeakStarCompiler.solve n next q = true
    · have h' : StandardWeakStarCompiler.solve n next (request (rowInput p C)) = true := h
      have hs : step n next (seed p,0,C) = (seed p,1,C) := by simp [step,current,h']
      rw [hs,iterate_terminal n next _ (by change 1 ≠ 0; decide)]
      change 1 ≠ 0
      decide
    · have h' : StandardWeakStarCompiler.solve n next (request (rowInput p C)) = false := Bool.eq_false_iff.mpr h
      let B := minimize n next q
      by_cases hemp : B = []
      · have hb' : minimize n next (request (rowInput p C)) = [] := hemp
        have hs : step n next (seed p,0,C) = (seed p,2,C) := by simp [step,current,h',hb']
        rw [hs,iterate_terminal n next _ (by change 2 ≠ 0; decide)]
        change 2 ≠ 0
        decide
      · have hb' : minimize n next (request (rowInput p C)) ≠ [] := hemp
        have hs : step n next (seed p,0,C) = (seed p,0,unite (seed p).2 C B) := by
          simp [step,current,h',hb',B,q]
        rw [hs]
        apply ih
        have hb : B ⊆ pending (rowInput p C) := minimize_subset n next q
        have hd := pending_decreases p C B hb hemp
        omega

theorem run_finished (n : Nat) (next : Packet A → Bool) (p : Input A) :
    (run n next (seed p)).2.1 ≠ 0 := by
  apply iterate_finished
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

section Correctness
variable {W : Type*} (R : RowSearch.Row Nat W)

def CertifiedAnswer (a : Answer) : Prop := if a.1 then R.Certified a.2 else ¬ ∃ w, R.Weak w

/-- The strict oracle contract refers to the same original row throughout
    all temporary contractions. -/
def Exact (n : Nat) (next : Packet A → Bool) (p : Input A) : Prop :=
  ∀ C T : Targets, C ⊆ R.targets → T ⊆ R.pending C →
    (test n next (request (rowInput p C)) T = true ↔ R.Sat C T)

omit [DecidableEq S] in
theorem pending_eq (p : Input A) (C : Targets) (h : R.targets = (seed p).2) :
    pending (rowInput p C) = R.pending C := by
  apply (pending_of_row R _ _).symm
  exact h

theorem pending_unite (C B : Targets) : R.pending (unite R.targets C B) = R.pending (C ++ B) := by
  unfold RowSearch.Row.pending
  apply List.filter_congr
  intro x hx
  simp [mem_unite,hx]

theorem unite_forced (C B : Targets) (hC : R.Forced C) (hB : R.Forced B) :
    R.Forced (unite R.targets C B) := by
  intro a ha x hx
  exact ((mem_unite _ _ _ _).mp hx).2.elim (hC a ha x) (hB a ha x)

/-- The deletion scan only tests subsets of its initial targets. Its
    semantic contract need not say anything about other requests. -/
theorem minimize_spec_local (n : Nat) (next : Packet A → Bool) (p : Request A)
    (mono : ∀ {xs ys : Targets}, ys ⊆ targetList p → xs ⊆ ys →
      test n next p ys = true → test n next p xs = true)
    (hfail : StandardWeakStarCompiler.solve n next p = false) :
    minimize n next p ⊆ targetList p ∧ test n next p (minimize n next p) = false ∧
      ∀ x ∈ minimize n next p, test n next p (RowSearch.drop x (minimize n next p)) = true := by
  classical
  let oracle : Targets → Bool := fun ts => if ts ⊆ targetList p then test n next p ts else false
  have agree (ts : Targets) (ht : ts ⊆ targetList p) : oracle ts = test n next p ts := by
    simp [oracle,ht]
  have omono : ∀ {xs ys : Targets}, xs ⊆ ys → oracle ys = true → oracle xs = true := by
    intro xs ys hsub hp
    by_cases hy : ys ⊆ targetList p
    · have hx : xs ⊆ targetList p := fun x hx => hy (hsub hx)
      rw [agree ys hy] at hp
      rw [agree xs hx]
      exact mono hy hsub hp
    · simp [oracle,hy] at hp
  have scan_agree (todo cur : Targets) (hc : cur ⊆ targetList p) :
      RowSearch.shrinkScan oracle todo cur = RowSearch.shrinkScan (test n next p) todo cur := by
    induction todo generalizing cur with
    | nil => rfl
    | cons x xs ih =>
      have hd : RowSearch.drop x cur ⊆ targetList p := fun y hy => hc (RowSearch.drop_subset _ _ hy)
      simp only [RowSearch.shrinkScan,agree _ hd]
      split
      · exact ih cur hc
      · exact ih _ hd
  have hor : oracle (targetList p) = false := by
    rw [agree _ (fun _ hx => hx)]
    simpa [test] using hfail
  obtain ⟨hsub,hb,hm⟩ := RowSearch.minimalFailed_spec oracle omono (targetList p) hor
  have he : RowSearch.minimalFailed oracle (targetList p) = minimize n next p := by
    rw [minimize_eq,RowSearch.minimalFailed,RowSearch.minimalFailed,scan_agree _ _ (fun _ hx => hx)]
  rw [he] at hsub hb hm
  refine ⟨hsub,?_,?_⟩
  · rwa [agree _ hsub] at hb
  · intro x hx
    have hh := hm x hx
    rwa [agree _ (fun y hy => hsub (RowSearch.drop_subset _ _ hy))] at hh

theorem iterate_correct (n : Nat) (next : Packet A → Bool) (p : Input A)
    (ht : R.targets = (seed p).2) (he : Exact R n next p)
    (place : R.Placement) (combine : R.Combination)
    (fuel : Nat) (C : Targets) (hC : C ⊆ R.targets) (hf : R.Forced C)
    (hm : (R.pending C).length < fuel) :
    CertifiedAnswer R (answer (((step n next)^[fuel]) (seed p,0,C))) := by
  induction fuel generalizing C with
  | zero => omega
  | succ fuel ih =>
    let q := request (rowInput p C)
    have hp : targetList q = R.pending C := pending_eq R p C ht
    have ex (T : Targets) (hT : T ⊆ R.pending C) : test n next q T = true ↔ R.Sat C T := he C T hC hT
    rw [Function.iterate_succ_apply]
    by_cases h : StandardWeakStarCompiler.solve n next q = true
    · have hpass : R.Sat C (R.pending C) := (ex _ (fun _ hx => hx)).mp (by simpa [test,← hp] using h)
      have hs : step n next (seed p,0,C) = (seed p,1,C) := by
        have h' : StandardWeakStarCompiler.solve n next (request (rowInput p C)) = true := h
        simp [step,current,h']
      rw [hs,iterate_terminal n next _ (by change 1 ≠ 0; decide)]
      simpa [CertifiedAnswer,answer] using R.certified_of_pending C hf hpass
    · have hfalse := Bool.eq_false_iff.mpr h
      let B := minimize n next q
      have mono : ∀ {xs ys : Targets}, ys ⊆ targetList q → xs ⊆ ys → test n next q ys = true → test n next q xs = true := by
        intro xs ys hy hsub hpass
        have hyp : ys ⊆ R.pending C := hp ▸ hy
        exact (ex _ (fun x hx => hyp (hsub hx))).mpr (R.sat_mono hsub ((ex _ hyp).mp hpass))
      obtain ⟨hb,hbad,hmin⟩ := minimize_spec_local n next q mono hfalse
      have hsub : B ⊆ R.pending C := by simpa [B,hp] using hb
      have hfail : ¬ R.Sat C B := by
        intro hsat
        have hh := (ex B hsub).mpr hsat
        rw [show test n next q B = false from hbad] at hh
        contradiction
      by_cases hemp : B = []
      · have hs : step n next (seed p,0,C) = (seed p,2,C) := by
          have h' : StandardWeakStarCompiler.solve n next (request (rowInput p C)) = false := hfalse
          have hb' : minimize n next (request (rowInput p C)) = [] := hemp
          simp [step,current,h',hb']
        rw [hs,iterate_terminal n next _ (by change 2 ≠ 0; decide)]
        apply (show (¬ ∃ a : W, R.Weak a) → CertifiedAnswer R (answer (seed p,2,C)) from by simp [CertifiedAnswer,answer])
        rintro ⟨a,ha⟩
        exact hfail (hemp ▸ R.weak_test_empty C hC hf ha)
      · have hlegal : R.Legal C B := ⟨hC,fun x hx => ((R.mem_pending C x).mp (hsub hx)).1,
          fun x hx => ((R.mem_pending C x).mp (hsub hx)).2⟩
        have hforced : R.Forced B := R.minimal_forces_ties place combine C B hlegal hf hfail
          (fun y hy => (ex _ (fun x hx => hsub (RowSearch.drop_subset _ _ hx))).mp (hmin y hy))
        have hs : step n next (seed p,0,C) = (seed p,0,unite R.targets C B) := by
          have h' : StandardWeakStarCompiler.solve n next (request (rowInput p C)) = false := hfalse
          have hb' : minimize n next (request (rowInput p C)) ≠ [] := hemp
          simp [step,current,h',hb',← ht,B,q]
        rw [hs]
        apply ih _ (fun x hx => ((mem_unite _ _ _ _).mp hx).1) (unite_forced R C B hf hforced)
        rw [pending_unite]
        have hd := R.pending_decreases C B hsub hemp
        omega

theorem solve_correct (n : Nat) (next : Packet A → Bool) (p : Input A)
    (ht : R.targets = (seed p).2) (he : Exact R n next p)
    (place : R.Placement) (combine : R.Combination) : CertifiedAnswer R (solve n next p) := by
  apply iterate_correct R n next p ht he place combine _ [] (by simp) (by intro a ha x hx; simp at hx)
  rw [← ht]
  exact Nat.lt_succ_of_le (R.pending_bound [])

end Correctness

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

noncomputable def encInput : Input A ↪ List Bool := encProd encBlockKey (encProd encOrder encPacket)
noncomputable def encSeed : Seed A ↪ List Bool := encProd encInput encTargets
noncomputable def encState : State A ↪ List Bool := encProd encSeed (encProd encNat encTargets)
def encAnswer : Answer ↪ List Bool := encProd encBool encTargets

omit [DecidableEq S] in
theorem rowInput_time : ComputableInPolyTime (fun q : Input A × Targets => rowInput q.1 q.2)
    (encProd encInput encTargets) encRowInput := by
  have hp := fst (encInput (A := A)) encTargets
  have hc := snd (encInput (A := A)) encTargets
  exact (hp.fst'.prod hc).prod hp.snd'

omit [DecidableEq S] in
theorem seed_time : ComputableInPolyTime (seed (A := A)) encInput encSeed :=
  id'.prod (allTargets_time.comp (rowInput_time.comp (id'.prod (const []))))

omit [DecidableEq S] in
theorem start_time : ComputableInPolyTime (start (A := A)) encSeed encState :=
  id'.prod ((const 0).prod (const []))

omit [DecidableEq S] in
theorem current_time : ComputableInPolyTime (current (A := A)) encState encRowInput := by
  have hp := fst (encSeed (A := A)) (encProd encNat encTargets)
  have hs := snd (encSeed (A := A)) (encProd encNat encTargets)
  exact rowInput_time.comp (hp.fst'.prod hs.snd')

theorem unite_time : ComputableInPolyTime (fun q : Targets × (Targets × Targets) => unite q.1 q.2.1 q.2.2)
    (encProd encTargets (encProd encTargets encTargets)) encTargets := by
  let e := encProd encTargets (encProd encTargets encTargets)
  let e' := encProd e encNat
  have hc := (fst e encNat).snd'.fst'
  have hb := (fst e encNat).snd'.snd'
  have h₁ : ComputableInPolyTime (fun p : (Targets × (Targets × Targets)) × Nat =>
      p.1.2.1.any (fun c => decide (c = p.2))) e' encBool := by
    apply anyWithInput hc
    exact decide_eq' (snd e' encNat) (fst e' encNat).snd'
  have h₂ : ComputableInPolyTime (fun p : (Targets × (Targets × Targets)) × Nat =>
      p.1.2.2.any (fun c => decide (c = p.2))) e' encBool := by
    apply anyWithInput hb
    exact decide_eq' (snd e' encNat) (fst e' encNat).snd'
  apply filterWithInput (fst encTargets (encProd encTargets encTargets))
  apply (bool_or.comp (h₁.prod h₂)).of_enc_eq
  intro p
  have he : (p.1.2.1.any (fun c => decide (c = p.2)) || p.1.2.2.any (fun c => decide (c = p.2))) =
      decide (p.2 ∈ p.1.2.1 ∨ p.2 ∈ p.1.2.2) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true]
  exact congrArg encBool he.symm

theorem step_time (n : Nat) (next : Packet A → Bool) (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (step n next) encState encState := by
  have hp := fst (encSeed (A := A)) (encProd encNat encTargets)
  have hs := snd (encSeed (A := A)) (encProd encNat encTargets)
  have hq : ComputableInPolyTime (fun s : State A => request (current s)) encState (StandardWeakRowScan.encRequest (A := A)) :=
    request_time.comp current_time
  have hb := (StandardWeakStarCompiler.solve_time n next hn).comp hq
  have hbad := (minimize_time n next hn).comp hq
  have hem := decide_eq' hbad (const [])
  have hu := unite_time.comp (hp.snd'.prod (hs.snd'.prod hbad))
  have hzero := decide_eq' hs.fst' (const 0)
  have h := ComputableInPolyTime.ite hzero
    (ite hb (hp.prod ((const 1).prod hs.snd'))
      (ite hem (hp.prod ((const 2).prod hs.snd')) (hp.prod ((const 0).prod hu)))) id'
  apply h.of_enc_eq
  intro s
  by_cases hz : s.2.1 = 0 <;> simp [step,hz,Function.comp_apply,encState]

theorem filter_length (f : Nat → Bool) (xs : Targets) :
    (encTargets (xs.filter f)).length ≤ (encTargets xs).length := by
  change (encList encNat (xs.filter f)).length ≤ (encList encNat xs).length
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [list_cons_length]
    cases h : f x with
    | false => simp only [List.filter_cons,h,Bool.false_eq_true,ite_false]; omega
    | true => rw [List.filter_cons,h,ite_eq_left rfl,list_cons_length]; omega

def Bounded (p : Seed A) (s : State A) : Prop := s.1 = p ∧ s.2.1 ≤ 2 ∧
  (encTargets s.2.2).length ≤ (encTargets p.2).length

omit [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem start_bounded (p : Seed A) : Bounded p (start p) := by
  refine ⟨rfl,by change 0 ≤ 2; decide,?_⟩
  change 0 ≤ _
  exact Nat.zero_le _

omit [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem step_bounded (n : Nat) (next : Packet A → Bool) (p : Seed A) (s : State A)
    (h : Bounded p s) : Bounded p (step n next s) := by
  by_cases hz : s.2.1 ≠ 0
  · simpa [step,hz] using h
  · by_cases hp : StandardWeakStarCompiler.solve n next (request (current s)) = true
    · have he : step n next s = (s.1,1,s.2.2) := by simp [step,hz,hp]
      rw [he]
      exact ⟨h.1,by change 1 ≤ 2; decide,h.2.2⟩
    · by_cases hb : minimize n next (request (current s)) = []
      · have he : step n next s = (s.1,2,s.2.2) := by simp [step,hz,hp,hb]
        rw [he]
        exact ⟨h.1,by change 2 ≤ 2; decide,h.2.2⟩
      · have he : step n next s = (s.1,0,unite s.1.2 s.2.2 (minimize n next (request (current s)))) := by
          simp [step,hz,hp,hb]
        rw [he]
        refine ⟨h.1,by change 0 ≤ 2; decide,?_⟩
        exact (filter_length _ _).trans (by rw [h.1])

def statusBound : Nat := (encNat 0).length+(encNat 1).length+(encNat 2).length

theorem status_length (i : Nat) (h : i ≤ 2) : (encNat i).length ≤ statusBound := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> unfold statusBound <;> omega

omit [DecidableEq S] in
theorem state_bound (p : Seed A) (s : State A) (h : Bounded p s) :
    (encState s).length ≤ 3*(encSeed p).length+2*statusBound+2 := by
  have ht : (encTargets p.2).length ≤ (encSeed p).length := by
    rw [encSeed,prod_length]
    omega
  have hu := h.2.2.trans ht
  have hi := status_length _ h.2.1
  simp only [encState,prod_length,h.1]
  omega

omit [DecidableEq S] in
theorem state_bound_poly : PolyBounded (fun p : Seed A => (encSeed p).length)
    (fun p => 3*(encSeed p).length+2*statusBound+2) := by
  refine ⟨fun n => 3*n+2*statusBound+2,?_,fun _ => le_rfl⟩
  exact (((Cslib.PolynomiallyBounded.const 3).mul Cslib.PolynomiallyBounded.id).add
    (Cslib.PolynomiallyBounded.const (2*statusBound))).add (Cslib.PolynomiallyBounded.const 2)

omit [DecidableEq S] in
theorem fuel_time : ComputableInPolyTime (fun p : Seed A => p.2.length+1) encSeed encUnary :=
  unary_succ.comp (length_list' (snd (encInput (A := A)) encTargets))

theorem run_time (n : Nat) (next : Packet A → Bool) (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (run n next) encSeed encState :=
  (iterate_spec fuel_time start_time (step_time n next hn)
    (fun p _ (s : State A) => Bounded p s) start_bounded
    (fun p _ s _ h => step_bounded n next p s h)
    state_bound_poly (fun p _ s _ h => state_bound p s h)).1

omit [DecidableEq S] in
theorem answer_time : ComputableInPolyTime (answer (A := A)) encState encAnswer := by
  have hs := snd (encSeed (A := A)) (encProd encNat encTargets)
  exact (decide_eq' hs.fst' (const 1)).prod hs.snd'

theorem solve_time (n : Nat) (next : Packet A → Bool) (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (solve n next) encInput encAnswer :=
  answer_time.comp ((run_time n next hn).comp seed_time)

end Time
end NspFormalization.StandardWeakRowRestart
