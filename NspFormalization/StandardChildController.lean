import NspFormalization.StandardWeakRowRestart
import NspFormalization.StandardRowTable
import NspFormalization.StandardChildRound

namespace NspFormalization.StandardChildController

open StandardIndexEncoding StandardRowQueries
open StandardRowOrder (Order encOrder)
open StandardRowState (BlockKey encBlockKey)
open StandardRowStateSize (ChildState)
open StandardParentStateSize (prod_length)
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime

universe v w
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- The native fixed-packet round returns the packet, prefix, status and component. -/
abbrev RoundResult (A : Palette.{0,v,0} S X) := Packet A × (Order × (Nat × Order))
abbrev State (A : Palette.{0,v,0} S X) := Bool × (Bool × Packet A)

abbrev moveDisplay := StandardChildRound.mergeDisplay
abbrev moveLabels := StandardChildRound.mergeLabels

def twoDistinct (xs : List Nat) : Bool := xs.any fun x => decide (x ≠ xs.headD 0)

theorem twoDistinct_iff (xs : List Nat) : twoDistinct xs = true ↔ ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y := by
  cases xs with
  | nil => simp [twoDistinct]
  | cons a xs =>
    simp only [twoDistinct,List.any_eq_true,List.headD_cons]
    constructor
    · rintro ⟨x,hx,hne⟩
      exact ⟨x,hx,a,List.mem_cons_self,of_decide_eq_true hne⟩
    · rintro ⟨x,hx,y,hy,hne⟩
      by_cases h : x = a
      · exact ⟨y,hy,decide_eq_true (fun e => hne (h.trans e.symm))⟩
      · exact ⟨x,hx,decide_eq_true h⟩

/-- Test the actual legal labels, including the positive-display condition.
    Repeated occurrences cannot fake a strict merger. -/
def mergeGuard (I : Packet A) (C : Order) : Bool :=
  twoDistinct (StandardRowState.legal I (moveDisplay C) (moveLabels C))

def merged (I : Packet A) (C : Order) : Packet A :=
  StandardRowState.merge I (moveDisplay C) (moveLabels C)

theorem mergeGuard_iff (I : Packet A) (C : Order) : mergeGuard I C = true ↔
    ∃ x ∈ StandardRowState.legal I (moveDisplay C) (moveLabels C),
    ∃ y ∈ StandardRowState.legal I (moveDisplay C) (moveLabels C), x ≠ y :=
  twoDistinct_iff _

theorem merge_guard_of_legal (I : Packet A) (C : Order) (x y : Nat)
    (hx : x ∈ StandardRowState.legal I (moveDisplay C) (moveLabels C))
    (hy : y ∈ StandardRowState.legal I (moveDisplay C) (moveLabels C)) (hne : x ≠ y) :
    mergeGuard I C = true := (mergeGuard_iff I C).mpr ⟨x,hx,y,hy,hne⟩

theorem merged_state (J I : Packet A) (h : ChildState J I) (C : Order) : ChildState J (merged I C) :=
  StandardRowStateSize.merge_state J I h _ _

theorem merged_saved (I : Packet A) (C : Order) :
    StandardRowState.saved (merged I C) = StandardRowState.saved I :=
  StandardRowState.saved_merge _ _ _

variable [DecidableEq S]

theorem merged_valid (n : Nat) (I : Packet A) (C : Order) (h : valid (n+2) (I.1 ++ I.2) = true) :
    valid (n+2) ((merged I C).1 ++ (merged I C).2) = true :=
  StandardRowState.merge_valid n I _ _ h

theorem merged_decreases (n : Nat) (I : Packet A) (C : Order)
    (hv : valid (n+2) (I.1 ++ I.2) = true) (hg : mergeGuard I C = true) :
    StandardRowState.count (merged I C) < StandardRowState.count I := by
  obtain ⟨x,hx,y,hy,hne⟩ := (mergeGuard_iff I C).mp hg
  exact StandardRowState.count_decreases n I _ _ hv x y hne hx hy

/-- The base query is needed even if there are no positive displays. -/
def baseTest (n : Nat) (next : Packet A → Bool) (I : Packet A) : Bool :=
  valid (n+2) (I.1 ++ I.2) && next (compiled baseRow I)

def start (J : Packet A) : State A := (true,false,StandardRowState.initial J)

def dispatch (n : Nat) (next : Packet A → Bool) (I : Packet A) (r : RoundResult A) : State A :=
  if r.2.2.1 = 2 then (false,StandardRowOrder.solve n next (r.2.1,I),I)
  else if r.2.2.1 = 3 && mergeGuard I r.2.2.2 then (true,false,merged I r.2.2.2)
  else (false,false,I)

/-- Restart from the changed packet alone. No previous trial prefix is retained. -/
def step (n : Nat) (next : Packet A → Bool) (round : Packet A → RoundResult A) (s : State A) : State A :=
  if s.1 then
    if baseTest n next s.2.2 then dispatch n next s.2.2 (round s.2.2)
    else (false,false,s.2.2)
  else s

def run (n : Nat) (next : Packet A → Bool) (round : Packet A → RoundResult A) (J : Packet A) : State A :=
  (step n next round)^[(occurrences J).length+1] (start J)

def solve (n : Nat) (next : Packet A → Bool) (round : Packet A → RoundResult A) (J : Packet A) : Bool :=
  valid (n+1) (J.1 ++ J.2) && (run n next round J).2.1

theorem step_terminal (n : Nat) (next : Packet A → Bool) (round : Packet A → RoundResult A)
    (s : State A) (h : s.1 = false) : step n next round s = s := by simp [step,h]

theorem iterate_terminal (n : Nat) (next : Packet A → Bool) (round : Packet A → RoundResult A)
    (s : State A) (h : s.1 = false) (k : Nat) : (step n next round)^[k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply,step_terminal _ _ _ _ h,ih]

theorem step_state (n : Nat) (next : Packet A → Bool) (round : Packet A → RoundResult A)
    (J : Packet A) (s : State A) (h : ChildState J s.2.2) : ChildState J (step n next round s).2.2 := by
  unfold step
  split
  · split
    · unfold dispatch
      split
      · exact h
      · split
        · exact merged_state J _ h _
        · exact h
    · exact h
  · exact h

theorem step_valid (n : Nat) (next : Packet A → Bool) (round : Packet A → RoundResult A)
    (s : State A) (h : valid (n+2) (s.2.2.1 ++ s.2.2.2) = true) :
    valid (n+2) ((step n next round s).2.2.1 ++ (step n next round s).2.2.2) = true := by
  unfold step
  split
  · split
    · unfold dispatch
      split
      · exact h
      · split
        · exact merged_valid n _ _ h
        · exact h
    · exact h
  · exact h

theorem step_running (n : Nat) (next : Packet A → Bool) (round : Packet A → RoundResult A)
    (s : State A) (h : s.1 = true) (hr : (step n next round s).1 = true) :
    StandardRowState.count (step n next round s).2.2 < StandardRowState.count s.2.2 := by
  let I := s.2.2
  let r := round I
  by_cases hb : baseTest n next I = true
  · have hv : valid (n+2) (I.1 ++ I.2) = true := by
      unfold baseTest at hb
      simp only [Bool.and_eq_true] at hb
      exact hb.1
    have he : step n next round s = dispatch n next I r := by unfold step; rw [ite_eq_left h]; change (if baseTest n next I = true then dispatch n next I r else _) = _; rw [ite_eq_left hb]
    rw [he] at hr ⊢
    by_cases h2 : r.2.2.1 = 2
    · simp [dispatch,h2] at hr
    · by_cases hg : (decide (r.2.2.1 = 3) && mergeGuard I r.2.2.2) = true
      · simp only [dispatch,h2,ite_false,hg,ite_true]
        have hh : mergeGuard I r.2.2.2 = true := by
          simp only [Bool.and_eq_true] at hg
          exact hg.2
        exact merged_decreases n I _ hv hh
      · simp [dispatch,h2,hg] at hr
  · unfold step at hr
    rw [ite_eq_left h] at hr
    change (if baseTest n next I = true then dispatch n next I r else _).1 = true at hr
    rw [ite_eq_right hb] at hr
    contradiction

theorem iterate_finished (n : Nat) (next : Packet A → Bool) (round : Packet A → RoundResult A)
    (s : State A) (k : Nat) (hk : StandardRowState.count s.2.2 < k) :
    ((step n next round)^[k] s).1 = false := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    by_cases h : s.1 = true
    · rw [Function.iterate_succ_apply]
      by_cases hr : (step n next round s).1 = true
      · apply ih
        have hd := step_running n next round s h hr
        omega
      · have hf := Bool.eq_false_iff.mpr hr
        rw [iterate_terminal _ _ _ _ hf]
        exact hf
    · have hf := Bool.eq_false_iff.mpr h
      rw [iterate_terminal _ _ _ _ hf]
      exact hf

theorem run_finished (n : Nat) (next : Packet A → Bool) (round : Packet A → RoundResult A)
    (J : Packet A) : (run n next round J).1 = false := by
  apply iterate_finished
  have h := StandardRowState.count_bound (StandardRowState.initial J)
  rw [StandardRowStateSize.occurrences_state_length J _ (StandardRowStateSize.initial_state J)] at h
  exact Nat.lt_succ_of_le h

/-- The actual native row oracle and fixed-packet round, with no supplied
    higher-level decision function. Only the next-rank test is a parameter. -/
def nativeRound (n : Nat) (next : Packet A → Bool) : Packet A → RoundResult A :=
  StandardChildRound.run (StandardWeakRowRestart.solve n next)

def solveNative (n : Nat) (next : Packet A → Bool) (J : Packet A) : Bool :=
  solve n next (nativeRound n next) J

section Semantics

/-- The contracts refer only to reachable child packets with valid annotation
    lengths. The final test uses the actual compiled trial order. -/
def Contracts (n : Nat) (next : Packet A → Bool) (round : Packet A → RoundResult A)
    (J : Packet A) (F : Packet A → Prop) : Prop :=
  ∀ I, ChildState J I → valid (n+2) (I.1 ++ I.2) = true →
    (baseTest n next I = false → ¬ F I) ∧
    (baseTest n next I = true →
      let r := round I
      if r.2.2.1 = 1 then ¬ F I
      else if r.2.2.1 = 2 then (StandardRowOrder.solve n next (r.2.1,I) = true ↔ F I)
      else r.2.2.1 = 3 ∧ mergeGuard I r.2.2.2 = true ∧ (F (merged I r.2.2.2) ↔ F I))

theorem iterate_correct (n : Nat) (next : Packet A → Bool) (round : Packet A → RoundResult A)
    (J : Packet A) (F : Packet A → Prop) (h : Contracts n next round J F)
    (s : State A) (k : Nat) (hs : ChildState J s.2.2)
    (hv : valid (n+2) (s.2.2.1 ++ s.2.2.2) = true) (hr : s.1 = true)
    (hk : StandardRowState.count s.2.2 < k) :
    (((step n next round)^[k] s).2.1 = true ↔ F s.2.2) := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hb,hc⟩ := h s.2.2 hs hv
    let I := s.2.2
    let r := round I
    by_cases ht : baseTest n next I = true
    · have he : step n next round s = dispatch n next I r := by unfold step; rw [ite_eq_left hr]; change (if baseTest n next I = true then dispatch n next I r else _) = _; rw [ite_eq_left ht]
      have hc' := hc ht
      change (if r.2.2.1 = 1 then ¬ F I else if r.2.2.1 = 2 then _ else _) at hc'
      by_cases h1 : r.2.2.1 = 1
      · have hf : ¬ F I := by simpa only [h1,ite_true] using hc'
        have hd : dispatch n next I r = (false,false,I) := by
          simp [dispatch,h1]
        rw [he,hd,iterate_terminal _ _ _ _ rfl]
        simp only [Bool.false_eq_true, false_iff]
        exact hf
      · by_cases h2 : r.2.2.1 = 2
        · have hf : StandardRowOrder.solve n next (r.2.1,I) = true ↔ F I := by
            rw [ite_eq_right h1,ite_eq_left h2] at hc'
            exact hc'
          have hd : dispatch n next I r = (false,StandardRowOrder.solve n next (r.2.1,I),I) := by simp [dispatch,h2]
          rw [he,hd,iterate_terminal _ _ _ _ rfl]
          exact hf
        · have hf : r.2.2.1 = 3 ∧ mergeGuard I r.2.2.2 = true ∧ (F (merged I r.2.2.2) ↔ F I) := by
            rw [ite_eq_right h1,ite_eq_right h2] at hc'
            exact hc'
          have hd : dispatch n next I r = (true,false,merged I r.2.2.2) := by simp [dispatch,hf.1,hf.2.1]
          rw [he,hd]
          have hp := merged_decreases n I r.2.2.2 hv hf.2.1
          change StandardRowState.count I < k+1 at hk
          exact (ih _ (merged_state J I hs _) (merged_valid n I _ hv) rfl (by change StandardRowState.count (merged I r.2.2.2) < k; omega)).trans hf.2.2
    · have hf := hb (Bool.eq_false_iff.mpr ht)
      have he : step n next round s = (false,false,I) := by unfold step; rw [ite_eq_left hr]; change (if baseTest n next I = true then dispatch n next I r else _) = _; rw [ite_eq_right ht]
      rw [he,iterate_terminal _ _ _ _ rfl]
      simp [hf]

theorem solve_correct (n : Nat) (next : Packet A → Bool) (round : Packet A → RoundResult A)
    (J : Packet A) (F : Packet A → Prop) (h : Contracts n next round J F)
    (hv : valid (n+1) (J.1 ++ J.2) = true) :
    solve n next round J = true ↔ F (StandardRowState.initial J) := by
  simp only [solve,hv,Bool.true_and]
  apply iterate_correct n next round J F h _ _ (StandardRowStateSize.initial_state J)
    (StandardRowState.initial_valid n J hv) rfl
  have hh := StandardRowState.count_bound (StandardRowState.initial J)
  rw [StandardRowStateSize.occurrences_state_length J _ (StandardRowStateSize.initial_state J)] at hh
  exact Nat.lt_succ_of_le hh

/-- Actual base compilation is the base-row problem on the next mask. -/
theorem baseTest_correct {n : Nat} (M : StandardIndexedCertificate.Mask A (n+1))
    (next : Packet A → Bool)
    (hn : ∀ I : Packet A, next I = true ↔ I.1 ++ I.2 ∈ StandardIndexedCertificate.problem M)
    (I : Packet A) : baseTest n next I = true ↔ (baseRow,I) ∈ StandardRowQueries.problem M := by
  simp [baseTest,StandardRowQueries.problem,StandardRowQueries.query,hn,Bool.and_eq_true]

/-- The actual weak-row restarts produce the native table's exact answers. -/
theorem rowOracle_correct {W : Type w} (F : RowSearch.Family Nat W) (q : StandardRowTable.Input A)
    (n : Nat) (next : Packet A → Bool) (ha : F.active = StandardRowTable.centres q)
    (ht : ∀ c ∈ StandardRowTable.centres q, (F.row c).targets =
      (StandardWeakRowRestart.seed (StandardRowTable.request q c)).2)
    (he : ∀ c ∈ StandardRowTable.centres q,
      StandardWeakRowRestart.Exact (F.row c) n next (StandardRowTable.request q c))
    (hp : ∀ c ∈ StandardRowTable.centres q, (F.row c).Placement)
    (hc : ∀ c ∈ StandardRowTable.centres q, (F.row c).Combination) :
    F.TableCorrect (StandardRowTable.semantic (StandardRowTable.tabulate
      (StandardWeakRowRestart.solve n next) q)) := by
  apply StandardRowTable.table_correct F _ _ ha
  intro c hm
  have h := StandardWeakRowRestart.solve_correct (F.row c) n next (StandardRowTable.request q c)
    (ht c hm) (he c hm) (hp c hm) (hc c hm)
  cases hb : (StandardWeakRowRestart.solve n next (StandardRowTable.request q c)).1 <;>
    simpa [StandardWeakRowRestart.CertifiedAnswer,StandardRowTable.asOption,hb] using h

/-- The remaining semantic strict-query premise is needed only for selected
    centres and legal temporary contractions in the actual native round. -/
def LegalExact {W : Type w} (G : RowSearch.Assembly Nat Nat W) (I : Packet A)
    (n : Nat) (next : Packet A → Bool) (hm : StandardChildRound.Matches G I) : Prop :=
  ∀ s (hb : StandardChildRound.Bounded I s) (hp : StandardChildRound.pending s ≠ []),
    ∀ c ∈ StandardRowTable.centres (StandardChildRound.rowInput s),
      let F := (G.family (StandardChildRound.rowInput s).1).restrict
        (StandardRowTable.centres (StandardChildRound.rowInput s))
        (StandardChildRound.restricted_subset G I s hm hb.1 hp)
      StandardWeakRowRestart.Exact (F.row c) n next
        (StandardRowTable.request (StandardChildRound.rowInput s) c)

theorem nativeAnswersCorrect {W : Type w} (G : RowSearch.Assembly Nat Nat W) (I : Packet A)
    (n : Nat) (next : Packet A → Bool) (hm : StandardChildRound.Matches G I)
    (he : LegalExact G I n next hm)
    (place : ∀ d ∈ G.displays, ∀ c ∈ (G.family d).active, ((G.family d).row c).Placement)
    (combine : ∀ d ∈ G.displays, ∀ c ∈ (G.family d).active, ((G.family d).row c).Combination) :
    StandardChildRound.AnswersCorrect G I (StandardWeakRowRestart.solve n next) hm := by
  intro s hb hp c hc
  let q := StandardChildRound.rowInput s
  let F := G.family q.1
  have hd := StandardChildRound.selected_display G I s hm hb.1 hp
  have hsub := StandardChildRound.restricted_subset G I s hm hb.1 hp
  let R := F.restrict (StandardRowTable.centres q) hsub
  have ht : (R.row c).targets = (StandardWeakRowRestart.seed (StandardRowTable.request q c)).2 := by
    change RowSearch.drop c (StandardRowTable.centres q) =
      StandardRowOrder.targets (StandardChildRound.pending s) (q.1,c)
    exact (StandardChildRound.target_list s q.1 c).symm
  have hh := StandardWeakRowRestart.solve_correct (R.row c) n next (StandardRowTable.request q c)
    ht (he s hb hp c hc) (F.restrict_placement _ hsub c hc (place q.1 hd c (hsub hc)))
    (F.restrict_combination _ hsub c hc (combine q.1 hd c (hsub hc)))
  change (match StandardRowTable.asOption (StandardWeakRowRestart.solve n next (StandardRowTable.request q c)) with
    | none => ¬ ∃ a : W, (R.row c).Weak a
    | some C => (R.row c).Certified C)
  cases h : (StandardWeakRowRestart.solve n next (StandardRowTable.request q c)).1 <;>
    simpa [StandardWeakRowRestart.CertifiedAnswer,StandardRowTable.asOption,h] using hh

theorem nativeRound_correct {W : Type w} (G : RowSearch.Assembly Nat Nat W) (I : Packet A)
    (n : Nat) (next : Packet A → Bool) (hm : StandardChildRound.Matches G I)
    (he : LegalExact G I n next hm) (scope : G.Scoped)
    (place : ∀ d ∈ G.displays, ∀ c ∈ (G.family d).active, ((G.family d).row c).Placement)
    (combine : ∀ d ∈ G.displays, ∀ c ∈ (G.family d).active, ((G.family d).row c).Combination) :
    StandardChildRound.Correct G (nativeRound n next I) :=
  StandardChildRound.run_correct G I _ hm (nativeAnswersCorrect G I n next hm he place combine) scope combine

omit [DecidableEq S] in
/-- The outer guard accepts every genuine certified component. -/
theorem certified_guard {W : Type w} (G : RowSearch.Assembly Nat Nat W) (I : Packet A)
    (hm : StandardChildRound.Matches G I) (C : Order)
    (hd : moveDisplay C ∈ G.displays) (hc : G.MergeCertificate (moveDisplay C) (moveLabels C)) :
    mergeGuard I C = true := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hc.2.1
  have hk (z : Nat) (hz : z ∈ moveLabels C) : (moveDisplay C,z) ∈ StandardRowOrder.active I :=
    (StandardChildRound.centres_initial I _ z).mp (hm.2 _ hd ▸ hc.1 hz)
  exact merge_guard_of_legal I C x y
    (StandardChildRound.merge_legal_of_active I _ _ _ hx (hk x hx))
    (StandardChildRound.merge_legal_of_active I _ _ _ hy (hk y hy)) hxy

/-- Semantic inputs for a fixed literal child packet. The local geometry
    and query equivalences are separated from the actual control flow. -/
structure LocalContracts {W : Type w} (G : Packet A → RowSearch.Assembly Nat Nat W)
    (I : Packet A) (n : Nat) (next : Packet A → Bool) : Prop where
  matchKeys : StandardChildRound.Matches (G I) I
  scope : (G I).Scoped
  place : ∀ d ∈ (G I).displays, ∀ c ∈ ((G I).family d).active, (((G I).family d).row c).Placement
  combine : ∀ d ∈ (G I).displays, ∀ c ∈ ((G I).family d).active, (((G I).family d).row c).Combination
  exactTest : LegalExact (G I) I n next matchKeys
  base : baseTest n next I = true ↔ ∃ a, (G I).base a
  final : ∀ os : Order, StandardRowOrder.guard I os = true → (G I).Valid (StandardChildRound.orderAt os) →
    (∀ d ∈ (G I).displays, ((G I).family d).StrictRows (StandardChildRound.orderAt os d)) →
    (next (StandardRowOrder.compiled (os,I)) = true ↔ ∃ a, (G I).Full a)
  merge : ∀ C : Order, moveDisplay C ∈ (G I).displays →
    (G I).MergeCertificate (moveDisplay C) (moveLabels C) →
    ((∃ a, (G (merged I C)).Full a) ↔ ∃ a, (G I).Full a)

theorem contracts_of_local {W : Type w} (G : Packet A → RowSearch.Assembly Nat Nat W)
    (n : Nat) (next : Packet A → Bool) (J : Packet A)
    (h : ∀ I, ChildState J I → valid (n+2) (I.1 ++ I.2) = true → LocalContracts G I n next) :
    Contracts n next (nativeRound n next) J (fun I => ∃ a, (G I).Full a) := by
  intro I hs hv
  have L := h I hs hv
  refine ⟨?_,?_⟩
  · intro hn ⟨a,ha⟩
    have ht := L.base.mpr ⟨a,ha.1⟩
    rw [hn] at ht
    contradiction
  · intro _
    let r := nativeRound n next I
    have hc := nativeRound_correct (G I) I n next L.matchKeys L.exactTest L.scope L.place L.combine
    have hr := StandardChildRound.run_finished (StandardWeakRowRestart.solve n next) I
    have hb := StandardChildRound.run_bounded (StandardWeakRowRestart.solve n next) I
    change r.2.2.1 ≠ 0 at hr
    change StandardChildRound.Bounded I r at hb
    change StandardChildRound.Correct (G I) r at hc
    change (if r.2.2.1 = 1 then ¬ ∃ a, (G I).Full a else if r.2.2.1 = 2 then _ else _)
    by_cases h1 : r.2.2.1 = 1
    · simp only [h1,ite_true]
      simpa only [StandardChildRound.Correct,h1] using hc
    · by_cases h2 : r.2.2.1 = 2
      · have ho : (G I).Valid (StandardChildRound.orderAt r.2.1) ∧
            ∀ d ∈ (G I).displays, ((G I).family d).StrictRows (StandardChildRound.orderAt r.2.1 d) := by
          simpa only [StandardChildRound.Correct,h2] using hc
        have hg := StandardChildRound.run_done_guard (StandardWeakRowRestart.solve n next) I h2
        change StandardRowOrder.guard I r.2.1 = true at hg
        have hf := L.final r.2.1 hg ho.1 ho.2
        rw [ite_eq_right h1,ite_eq_left h2]
        change (StandardRowOrder.solve n next (r.2.1,I) = true ↔ ∃ a, (G I).Full a)
        simpa [StandardRowOrder.solve,hv,hg] using hf
      · have hle := hb.2.2.2.2.1
        have h3 : r.2.2.1 = 3 := by omega
        have hmer : moveDisplay r.2.2.2 ∈ (G I).displays ∧
            (G I).MergeCertificate (moveDisplay r.2.2.2) (moveLabels r.2.2.2) := by
          simpa only [StandardChildRound.Correct,h3] using hc
        rw [ite_eq_right h1,ite_eq_right h2]
        exact ⟨h3,certified_guard (G I) I L.matchKeys _ hmer.1 hmer.2,L.merge _ hmer.1 hmer.2⟩

theorem solveNative_correct {W : Type w} (G : Packet A → RowSearch.Assembly Nat Nat W)
    (n : Nat) (next : Packet A → Bool) (J : Packet A)
    (h : ∀ I, ChildState J I → valid (n+2) (I.1 ++ I.2) = true → LocalContracts G I n next)
    (hv : valid (n+1) (J.1 ++ J.2) = true) :
    solveNative n next J = true ↔ ∃ a, (G (StandardRowState.initial J)).Full a :=
  solve_correct n next (nativeRound n next) J _ (contracts_of_local G n next J h) hv

end Semantics

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

noncomputable def encResult : RoundResult A ↪ List Bool :=
  encProd encPacket (encProd encOrder (encProd encNat encOrder))
noncomputable def encState : State A ↪ List Bool := encProd encBool (encProd encBool encPacket)

omit [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem moveDisplay_time : ComputableInPolyTime moveDisplay encOrder encNat :=
  (listHeadDWithInput id' (const (encOut := encBlockKey) (0,0))).fst'

omit [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem moveLabels_time : ComputableInPolyTime moveLabels encOrder StandardRowTable.encIds :=
  map (snd encNat encNat)

omit [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem twoDistinct_time : ComputableInPolyTime twoDistinct StandardRowTable.encIds encBool := by
  let e := StandardRowTable.encIds
  apply anyWithInput (id' : ComputableInPolyTime (id : List Nat → List Nat) e e)
  exact bool_not.comp (decide_eq' (snd e encNat) (listHeadDWithInput (fst e encNat) (const 0)))

omit [DecidableEq S] in
theorem mergeGuard_time : ComputableInPolyTime (fun p : Packet A × Order => mergeGuard p.1 p.2)
    (encProd encPacket encOrder) encBool := by
  have ho := snd (encPacket (A := A)) encOrder
  exact twoDistinct_time.comp (StandardRowState.legal_time.comp
    ((fst encPacket encOrder).prod ((moveDisplay_time.comp ho).prod (moveLabels_time.comp ho))))

omit [DecidableEq S] in
theorem merged_time : ComputableInPolyTime (fun p : Packet A × Order => merged p.1 p.2)
    (encProd encPacket encOrder) encPacket := by
  have ho := snd (encPacket (A := A)) encOrder
  exact StandardRowState.merge_time.comp
    ((fst encPacket encOrder).prod ((moveDisplay_time.comp ho).prod (moveLabels_time.comp ho)))

theorem baseTest_time (n : Nat) (next : Packet A → Bool) (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (baseTest n next) encPacket encBool := by
  have ha := listAppend' (fst (encInput A) (encInput A)) (snd (encInput A) (encInput A))
  have hv := (valid_time (A := A) (n+2)).comp ha
  have hc := (StandardRowQueries.compiled_time (A := A)).comp ((const (encOut := encRow) baseRow).prod id')
  exact bool_and.comp (hv.prod (hn.comp hc))

omit [DecidableEq S] in
theorem start_time : ComputableInPolyTime (start (A := A)) encPacket encState :=
  (const true).prod ((const false).prod StandardRowState.initial_time)

theorem dispatch_time (n : Nat) (next : Packet A → Bool) (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (fun p : Packet A × RoundResult A => dispatch n next p.1 p.2)
      (encProd encPacket encResult) encState := by
  let e := encProd (encPacket (A := A)) (encResult (A := A))
  have hI := fst (encPacket (A := A)) (encResult (A := A))
  have hr := snd (encPacket (A := A)) (encResult (A := A))
  have ht := hr.snd'.snd'.fst'
  have hC := hr.snd'.snd'.snd'
  have hg := mergeGuard_time.comp (hI.prod hC)
  have hm := merged_time.comp (hI.prod hC)
  have hf := (StandardRowOrder.solve_time n next hn).comp (hr.snd'.fst'.prod hI)
  have hfinal : ComputableInPolyTime (fun p : Packet A × RoundResult A => (false,StandardRowOrder.solve n next (p.2.2.1,p.1),p.1)) e encState :=
    (const false).prod (hf.prod hI)
  have hmerge : ComputableInPolyTime (fun p : Packet A × RoundResult A => (true,false,merged p.1 p.2.2.2.2)) e encState :=
    (const true).prod ((const false).prod hm)
  have hreject : ComputableInPolyTime (fun p : Packet A × RoundResult A => (false,false,p.1)) e encState :=
    (const false).prod ((const false).prod hI)
  have h := ComputableInPolyTime.ite (decide_eq' ht (const 2)) hfinal
    (ComputableInPolyTime.ite (bool_and.comp ((decide_eq' ht (const 3)).prod hg)) hmerge hreject)
  apply h.of_enc_eq
  intro p
  simp [dispatch]

theorem step_time (n : Nat) (next : Packet A → Bool) (round : Packet A → RoundResult A)
    (hn : ComputableInPolyTime next encPacket encBool) (hr : ComputableInPolyTime round encPacket encResult) :
    ComputableInPolyTime (step n next round) encState encState := by
  let e := encPacket (A := A)
  have hs := snd encBool (encProd encBool e)
  have hI := hs.snd'
  have ha := fst encBool (encProd encBool e)
  have hb := (baseTest_time n next hn).comp hI
  have hd := (dispatch_time n next hn).comp (hI.prod (hr.comp hI))
  have hreject : ComputableInPolyTime (fun s : State A => (false,false,s.2.2)) encState encState :=
    (const false).prod ((const false).prod hI)
  exact ite ha (ite hb hd hreject) id'

omit [DecidableEq S] in
theorem state_length (s : State A) : (encState s).length = 6 + (encPacket s.2.2).length := by
  rcases s with ⟨a,b,I⟩
  have hf : (encBool false).length = 1 := rfl
  have ht : (encBool true).length = 1 := rfl
  cases a <;> cases b <;> simp only [encState,prod_length,hf,ht] <;> omega

omit [DecidableEq S] in
theorem state_bound (J : Packet A) (s : State A) (h : ChildState J s.2.2) :
    (encState s).length ≤ 6 + (2*(encPacket J).length+2)*(encPacket J).length := by
  rw [state_length]
  exact Nat.add_le_add_left (StandardRowStateSize.child_packet_bound J _ h) _

omit [DecidableEq S] in
theorem state_bound_poly : PolyBounded (fun J : Packet A => (encPacket J).length)
    (fun J => 6+(2*(encPacket J).length+2)*(encPacket J).length) :=
  StandardParentStateSize.state_bound_poly (A := A)

omit [DecidableEq S] in
theorem fuel_time : ComputableInPolyTime (fun J : Packet A => (occurrences J).length+1) encPacket encUnary :=
  unary_succ.comp (length_list' (occurrences_time (A := A)))

theorem run_time (n : Nat) (next : Packet A → Bool) (round : Packet A → RoundResult A)
    (hn : ComputableInPolyTime next encPacket encBool) (hr : ComputableInPolyTime round encPacket encResult) :
    ComputableInPolyTime (run n next round) encPacket encState :=
  (iterate_spec fuel_time start_time (step_time n next round hn hr)
    (fun J _ (s : State A) => ChildState J s.2.2) StandardRowStateSize.initial_state
    (fun J _ s _ h => step_state n next round J s h)
    state_bound_poly (fun J _ s _ h => state_bound J s h)).1

theorem solve_time (n : Nat) (next : Packet A → Bool) (round : Packet A → RoundResult A)
    (hn : ComputableInPolyTime next encPacket encBool) (hr : ComputableInPolyTime round encPacket encResult) :
    ComputableInPolyTime (solve n next round) encPacket encBool := by
  have ha := listAppend' (fst (encInput A) (encInput A)) (snd (encInput A) (encInput A))
  have hv := (valid_time (A := A) (n+1)).comp ha
  have hout := (snd encBool (encProd encBool (encPacket (A := A)))).fst'.comp (run_time n next round hn hr)
  exact bool_and.comp (hv.prod hout)

/-- The actual row oracle has precisely the input and output encodings
    consumed by the native row-answer table. -/
theorem rowOracle_time (n : Nat) (next : Packet A → Bool) (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (StandardWeakRowRestart.solve n next)
      StandardRowTable.encRequest StandardRowTable.encAnswer :=
  StandardWeakRowRestart.solve_time n next hn

theorem nativeRound_time (n : Nat) (next : Packet A → Bool) (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (nativeRound n next) encPacket encResult :=
  StandardChildRound.run_time (StandardWeakRowRestart.solve n next) (rowOracle_time n next hn)

theorem solveNative_time (n : Nat) (next : Packet A → Bool) (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (solveNative n next) encPacket encBool :=
  solve_time n next (nativeRound n next) hn (nativeRound_time n next hn)

end Time

end NspFormalization.StandardChildController
