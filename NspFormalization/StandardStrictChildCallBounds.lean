import NspFormalization.StandardStrictChildController

namespace NspFormalization.StandardStrictChildController

open StandardChildController (State)
open StandardRowQueries (Packet)
open RowSearch

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [DecidableEq S]

/-- Count a scan using the charges recorded by each strict trial. -/
def scanCalls (n : Nat) (next : Packet A → Bool) (I : Packet A) : List Nat → Nat
  | [] => 0
  | d::ds =>
    let t := Family.strictTrial (test n next I d) (blocks I d)
    t.calls + match t.outcome with
    | .order _ => scanCalls n next I ds
    | _ => 0

def trialBudget (b : Nat) : Nat := (b+1)*b+b

theorem trialBudget_mono {a b : Nat} (h : a ≤ b) : trialBudget a ≤ trialBudget b :=
  Nat.add_le_add (Nat.mul_le_mul (Nat.succ_le_succ h) h) h

theorem trialBudget_add (a b : Nat) : trialBudget a + trialBudget b ≤ trialBudget (a+b) := by
  simp only [trialBudget,Nat.add_mul,Nat.mul_add]
  omega

def blockKeys (I : Packet A) (ds : List Nat) : List (Nat × Nat) :=
  ds.flatMap fun d => (blocks I d).map (fun x => (d,x))

theorem scanCalls_bound (n : Nat) (next : Packet A → Bool) (I : Packet A) (ds : List Nat) :
    scanCalls n next I ds ≤ trialBudget (blockKeys I ds).length := by
  induction ds with
  | nil => simp [scanCalls,trialBudget,blockKeys]
  | cons d ds ih =>
    let t := Family.strictTrial (test n next I d) (blocks I d)
    have ht : t.calls ≤ trialBudget (blocks I d).length :=
      Family.strictTrial_calls _ _
    have hsum : trialBudget (blocks I d).length + trialBudget (blockKeys I ds).length ≤
        trialBudget (blockKeys I (d::ds)).length := by
      simpa only [blockKeys,List.flatMap_cons,List.length_append,List.length_map] using
        trialBudget_add (blocks I d).length (blockKeys I ds).length
    cases he : t.outcome with
    | reject =>
      have h : t.calls ≤ trialBudget (blocks I d).length + trialBudget (blockKeys I ds).length := by
        omega
      dsimp only [t] at he
      simpa [scanCalls,he] using h.trans hsum
    | order xs =>
      dsimp only [t] at he
      simpa [scanCalls,he] using (Nat.add_le_add ht ih).trans hsum
    | merge C =>
      have h : t.calls ≤ trialBudget (blocks I d).length + trialBudget (blockKeys I ds).length := by
        omega
      dsimp only [t] at he
      simpa [scanCalls,he] using h.trans hsum

private theorem fixed_display_nodup (d : Nat) (xs : List Nat) (hn : xs.Nodup) :
    (xs.map (fun x => (d,x))).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h,hs⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hs⟩
    intro habs
    obtain ⟨y,hy,he⟩ := List.mem_map.mp habs
    exact h ((congrArg Prod.snd he) ▸ hy)

private theorem mem_blockKeys (I : Packet A) (ds : List Nat) (k : Nat × Nat) :
    k ∈ blockKeys I ds ↔ k.1 ∈ ds ∧ k ∈ StandardRowOrder.active I := by
  simp only [blockKeys,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨d,hd,x,hx,rfl⟩
    exact ⟨hd,(StandardChildRound.centres_initial I d x).mp (List.mem_dedup.mp hx)⟩
  · rintro ⟨hd,ha⟩
    exact ⟨k.1,hd,k.2,List.mem_dedup.mpr ((StandardChildRound.centres_initial I _ _).mpr ha),rfl⟩

private theorem blockKeys_nodup (I : Packet A) (ds : List Nat) (hn : ds.Nodup) :
    (blockKeys I ds).Nodup := by
  induction ds with
  | nil => simp [blockKeys]
  | cons d ds ih =>
    obtain ⟨hd,hds⟩ := List.nodup_cons.mp hn
    simp only [blockKeys,List.flatMap_cons,List.nodup_append]
    refine ⟨fixed_display_nodup d _ (List.nodup_dedup _),ih hds,?_⟩
    intro k hk t ht hkt
    subst t
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hk
    exact hd ((mem_blockKeys I ds _).mp ht).1

theorem length_le_of_nodup_subset {B : Type*} [DecidableEq B] (L M : List B)
    (hn : L.Nodup) (hs : L ⊆ M) : L.length ≤ M.length := by
  induction L generalizing M with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hn
    have hm : x ∈ M := hs List.mem_cons_self
    have hdrop := Family.drop_decreases M x hm
    have hh := ih (drop x M) hxs (by
      intro y hy
      exact (mem_drop x y M).mpr ⟨hs (List.mem_cons_of_mem _ hy),fun e => hx (e ▸ hy)⟩)
    simp only [List.length_cons]
    omega

theorem classCount_dedup {B : Type*} [DecidableEq B] (xs : List B) :
    ParentSearch.classCount (fun x y => decide (x = y)) xs = xs.dedup.length := by
  induction xs with
  | nil => simp [ParentSearch.classCount]
  | cons x xs ih =>
    have h (u : B) : xs.any (fun y => decide (u = y)) = true ↔ u ∈ xs := by
      simp only [List.any_eq_true,decide_eq_true_eq]
      exact ⟨fun ⟨y,hy,he⟩ => he.symm ▸ hy,fun hy => ⟨u,hy,rfl⟩⟩
    by_cases hm : x ∈ xs
    · simp [ParentSearch.classCount,(h x).mpr hm,List.dedup_cons,hm,ih]
    · have hh := Bool.eq_false_iff.mpr (mt (h x).mp hm)
      simp [ParentSearch.classCount,hh,List.dedup_cons,hm,ih,Nat.add_comm]

/-- The scan counts each distinct positive block once, even when it
    appears in many constraints. The controller's measure also counts
    the inactive keys and is therefore a valid bound for this scan. -/
theorem round_calls_bound (n : Nat) (next : Packet A → Bool) (I : Packet A) :
    scanCalls n next I (displays I) ≤ trialBudget (StandardRowState.count I) := by
  apply (scanCalls_bound n next I _).trans
  apply trialBudget_mono
  rw [StandardRowState.count,classCount_dedup]
  apply length_le_of_nodup_subset _ _ (blockKeys_nodup _ _ (List.nodup_dedup _))
  intro k hk
  exact List.mem_dedup.mpr ((StandardRowOrder.mem_active I k).mp ((mem_blockKeys I _ k).mp hk).2).1

/-- Count the base decision, the scan and the final-order decision only
    when the current packet reaches those tests. -/
def stepCalls (n : Nat) (next : Packet A → Bool) (s : State A) : Nat :=
  if s.1 then
    if StandardChildController.baseTest n next s.2.2 then
      1 + scanCalls n next s.2.2 (displays s.2.2) +
        if (round n next s.2.2).2.2.1 = 2 then 1 else 0
    else 1
  else 0

def runCalls (n : Nat) (next : Packet A → Bool) : Nat → State A → Nat
  | 0, _ => 0
  | k+1, s => stepCalls n next s +
      runCalls n next k (StandardChildController.step n next (round n next) s)

private theorem stepCalls_bound (n : Nat) (next : Packet A → Bool) (s : State A)
    (C : Nat) (hC : StandardRowState.count s.2.2 ≤ C) :
    stepCalls n next s ≤ trialBudget C + 2 := by
  have hb := (round_calls_bound n next s.2.2).trans (trialBudget_mono hC)
  unfold stepCalls
  split
  · split
    · split <;> omega
    · omega
  · omega

private theorem runCalls_stopped (n : Nat) (next : Packet A → Bool) (k : Nat)
    (s : State A) (h : s.1 = false) : runCalls n next k s = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [runCalls,stepCalls,h,StandardChildController.step_terminal _ _ _ _ h,ih]

theorem runCalls_bound (n : Nat) (next : Packet A → Bool) (k : Nat)
    (s : State A) (C : Nat) (hC : StandardRowState.count s.2.2 ≤ C) :
    runCalls n next k s ≤ (StandardRowState.count s.2.2+1) * (trialBudget C+2) := by
  induction k generalizing s with
  | zero => simp [runCalls]
  | succ k ih =>
    let t := StandardChildController.step n next (round n next) s
    by_cases hs : s.1 = true
    · have hc := stepCalls_bound n next s C hC
      change stepCalls n next s + runCalls n next k t ≤ _
      by_cases ht : t.1 = true
      · have hp : StandardRowState.count t.2.2 < StandardRowState.count s.2.2 :=
          StandardChildController.step_running n next (round n next) s hs ht
        have hrec := ih t (hp.le.trans hC)
        have hrec' := hrec.trans (Nat.mul_le_mul_right _ (show StandardRowState.count t.2.2+1 ≤
          StandardRowState.count s.2.2 by omega))
        rw [Nat.add_mul]
        simp only [Nat.one_mul]
        omega
      · rw [runCalls_stopped n next k t (Bool.eq_false_iff.mpr ht),Nat.add_zero,Nat.add_mul]
        simp only [Nat.one_mul]
        omega
    · simp [runCalls_stopped n next (k+1) s (Bool.eq_false_iff.mpr hs)]

/-- Cubic next-level call budget in the number of initial child keys.
    The actual implementation may have longer fuel because the packet
    records occurrences, but terminal iterations incur no calls. -/
theorem solve_calls_bound (n : Nat) (next : Packet A → Bool) (J : Packet A) :
    let b := StandardRowState.count (StandardRowState.initial J)
    runCalls n next ((occurrences J).length+1) (StandardChildController.start J)
      ≤ (b+1) * (trialBudget b+2) :=
  runCalls_bound n next _ _ _ le_rfl

end NspFormalization.StandardStrictChildController
