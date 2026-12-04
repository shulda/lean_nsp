import NspFormalization.StrictAssembly

namespace NspFormalization.RowSearch

universe b w d

namespace Assembly
variable {D : Type d} {B : Type b} {W : Type w} (A : Assembly D B W) [DecidableEq D] [DecidableEq B]

abbrev Oracles (D : Type d) (B : Type b) := D → Family.RowOracles B

def Scoped : Prop := ∀ d ∈ A.displays, ∀ a, (A.family d).full a ↔ A.Full a

def RowContracts (O : Oracles D B) : Prop := ∀ d ∈ A.displays,
  (A.family d).OraclesCorrect (O d) ∧
  (∀ x ∈ (A.family d).active, ((A.family d).row x).Placement) ∧
  (∀ x ∈ (A.family d).active, ((A.family d).row x).Combination)

def Geometry : Prop := A.BasePlacement ∧ A.RowPlacement ∧
  ∀ o : Orders D B, A.Valid o → A.PrependRule o ∧ A.ProductRule o

inductive RoundOutcome (D : Type d) (B : Type b) where
  | complete (orders : List (D × List B))
  | merge (d : D) (blocks : List B)
  | reject
  deriving Repr

structure RoundResult (D : Type d) (B : Type b) where
  outcome : RoundOutcome D B
  calls : Nat

/-- Read the recorded order, without re-running any row oracle. -/
def orderLookup (os : List (D × List B)) (d : D) : List B :=
  match os with
  | [] => []
  | (e,xs)::rest => if d = e then xs else orderLookup rest d

/-- A merger discards the whole trial prefix, including completed displays. -/
def displayScan (O : Oracles D B) : List D → RoundResult D B
  | [] => ⟨.complete [],0⟩
  | d::ds =>
    let t := (A.family d).trial (O d)
    match t.outcome with
    | .reject => ⟨.reject,t.calls⟩
    | .merge d' => ⟨.merge d d',t.calls⟩
    | .order xs =>
      let r := displayScan O ds
      ⟨match r.outcome with
        | .complete os => .complete ((d,xs)::os)
        | .merge e ys => .merge e ys
        | .reject => .reject,
        t.calls+r.calls⟩

def MergeCertificate (d : D) (C : List B) : Prop := C ⊆ (A.family d).active ∧
  (∃ x ∈ C, ∃ y ∈ C, x ≠ y) ∧
  ∀ a, A.Full a → ∀ x ∈ C, ∀ y ∈ C, ((A.family d).row x).sign a y = .eq

def DisplayCorrect (ds : List D) (r : RoundResult D B) : Prop := match r.outcome with
  | .complete os => ∀ d ∈ ds, (orderLookup os d).Nodup ∧
      (∀ x, x ∈ orderLookup os d ↔ x ∈ (A.family d).active) ∧ (A.family d).StrictRows (orderLookup os d)
  | .merge d C => d ∈ ds ∧ A.MergeCertificate d C
  | .reject => ¬ ∃ a, A.Full a

theorem display_correct (O : Oracles D B) (scope : A.Scoped) (contract : A.RowContracts O)
    (ds : List D) (hds : ds ⊆ A.displays) : A.DisplayCorrect ds (A.displayScan O ds) := by
  induction ds with
  | nil => simp [displayScan,DisplayCorrect]
  | cons d ds ih =>
    have hd := hds (List.mem_cons_self (a:=d) (l:=ds))
    have htail : ds ⊆ A.displays := fun _ h => hds (List.mem_cons_of_mem _ h)
    obtain ⟨ho,hp,hc⟩ := contract d hd
    let t := (A.family d).trial (O d)
    have ht := (A.family d).trial_spec (O d) ho hp hc
    change (A.family d).TrialCorrect (A.family d).active t at ht
    cases he : t.outcome with
    | reject =>
      have hn : ¬ ∃ a, (A.family d).full a := by simpa [Family.TrialCorrect,he] using ht
      have hno : ¬ ∃ a, A.Full a := by
        rintro ⟨a,ha⟩
        exact hn ⟨a,(scope d hd a).mpr ha⟩
      dsimp [t] at he
      simpa only [displayScan,he,DisplayCorrect] using hno
    | merge C =>
      have hh : C ⊆ (A.family d).active ∧ (∃ x ∈ C, ∃ y ∈ C, x ≠ y) ∧
          ∀ a, (A.family d).full a → ∀ x ∈ C, ∀ y ∈ C, ((A.family d).row x).sign a y = .eq := by
        simpa [Family.TrialCorrect,he] using ht
      have hm : d ∈ d::ds ∧ A.MergeCertificate d C :=
        ⟨List.mem_cons_self,hh.1,hh.2.1,fun a ha => hh.2.2 a ((scope d hd a).mpr ha)⟩
      dsimp [t] at he
      simpa only [displayScan,he,DisplayCorrect] using hm
    | order xs =>
      have hx : xs.Nodup ∧ (∀ x, x ∈ xs ↔ x ∈ (A.family d).active) ∧ (A.family d).StrictRows xs := by
        simpa [Family.TrialCorrect,he] using ht
      have hir := ih htail
      cases hr : (A.displayScan O ds).outcome with
      | reject =>
        have hn : ¬ ∃ a, A.Full a := by simpa [DisplayCorrect,hr] using hir
        dsimp [t] at he
        simpa only [displayScan,he,hr,DisplayCorrect] using hn
      | merge e C =>
        have hc' : e ∈ ds ∧ A.MergeCertificate e C := by simpa [DisplayCorrect,hr] using hir
        have hm : e ∈ d::ds ∧ A.MergeCertificate e C := ⟨List.mem_cons_of_mem _ hc'.1,hc'.2⟩
        dsimp [t] at he
        simpa only [displayScan,he,hr,DisplayCorrect] using hm
      | complete os =>
        have hh : ∀ e ∈ ds, (orderLookup os e).Nodup ∧ (∀ x, x ∈ orderLookup os e ↔ x ∈ (A.family e).active) ∧
            (A.family e).StrictRows (orderLookup os e) := by simpa [DisplayCorrect,hr] using hir
        dsimp [t] at he
        simp only [displayScan,he,hr,DisplayCorrect]
        intro e hmem
        by_cases h : e = d
        · subst e
          simpa [orderLookup] using hx
        · simpa [orderLookup,h] using hh e ((List.mem_cons.mp hmem).resolve_left h)

/-- The extra base call matters in particular for empty displays. -/
def round (baseOracle : Bool) (O : Oracles D B) : RoundResult D B :=
  if baseOracle then
    let r := A.displayScan O A.displays
    ⟨r.outcome,1+r.calls⟩
  else ⟨.reject,1⟩

def RoundCorrect (r : RoundResult D B) : Prop := match r.outcome with
  | .complete _ => ∃ a, A.Full a
  | .merge d C => d ∈ A.displays ∧ A.MergeCertificate d C
  | .reject => ¬ ∃ a, A.Full a

theorem round_correct (baseOracle : Bool) (O : Oracles D B) (hb : baseOracle = true ↔ ∃ a, A.base a)
    (scope : A.Scoped) (contract : A.RowContracts O) (geo : A.Geometry) : A.RoundCorrect (A.round baseOracle O) := by
  cases baseOracle with
  | false =>
    simp only [round,Bool.false_eq_true,↓reduceIte,RoundCorrect]
    rintro ⟨a,ha⟩
    have := hb.mpr ⟨a,ha.1⟩
    contradiction
  | true =>
    have hbase := hb.mp rfl
    have hc := A.display_correct O scope contract A.displays (fun _ h => h)
    cases he : (A.displayScan O A.displays).outcome with
    | reject => simpa [round,RoundCorrect,DisplayCorrect,he] using hc
    | merge d C => simpa [round,RoundCorrect,DisplayCorrect,he] using hc
    | complete os =>
      have hh : ∀ d ∈ A.displays, (orderLookup os d).Nodup ∧
          (∀ x, x ∈ orderLookup os d ↔ x ∈ (A.family d).active) ∧ (A.family d).StrictRows (orderLookup os d) := by
        simpa [DisplayCorrect,he] using hc
      let o := orderLookup os
      have hv : A.Valid o := fun d hd => ⟨(hh d hd).1,(hh d hd).2.1⟩
      obtain ⟨a,ha,_⟩ := A.assemble o hv hbase geo.1 geo.2.1 (geo.2.2 o hv).1 (geo.2.2 o hv).2
        (fun d hd => (hh d hd).2.2)
      simp only [round,RoundCorrect,↓reduceIte,he]
      exact ⟨a,ha⟩

def blockCount (ds : List D) : Nat := (ds.map fun d => (A.family d).active.length).sum

omit [DecidableEq D] [DecidableEq B] in
theorem member_le_count (ds : List D) (d : D) (hd : d ∈ ds) : (A.family d).active.length ≤ A.blockCount ds := by
  induction ds with
  | nil => simp at hd
  | cons e ds ih =>
    rcases List.mem_cons.mp hd with h | h
    · subst e; simp [blockCount]
    · have h' := ih h
      simp only [blockCount,List.map_cons,List.sum_cons]
      change _ ≤ (A.family e).active.length + A.blockCount ds
      omega

omit [DecidableEq D] in
theorem display_bound (O : Oracles D B) (ds : List D) (n : Nat)
    (h : ∀ d ∈ ds, (A.family d).active.length ≤ n) :
    (A.displayScan O ds).calls ≤ A.blockCount ds * (n+1)^3 := by
  induction ds with
  | nil => simp [displayScan,blockCount]
  | cons d ds ih =>
    let m := (A.family d).active.length
    have hm : m ≤ n := h d List.mem_cons_self
    have ht := ((A.family d).trial_bound (O d)).1
    have hcost : ((A.family d).trial (O d)).calls ≤ m*(n+1)^3 := by
      change _ ≤ (m+1)*(m*(m+1)^2) at ht
      rw [show (m+1)*(m*(m+1)^2) = m*(m+1)^3 by
        simp [Nat.pow_succ,Nat.mul_left_comm,Nat.mul_comm]] at ht
      exact Nat.le_trans ht (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hrest := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    have hcount : A.blockCount (d::ds) = m + A.blockCount ds := rfl
    cases he : ((A.family d).trial (O d)).outcome with
    | reject | merge _ =>
      simp only [displayScan,he,hcount,Nat.add_mul]
      omega
    | order xs =>
      simp only [displayScan,he,hcount,Nat.add_mul]
      omega

omit [DecidableEq D] in
theorem round_bound (baseOracle : Bool) (O : Oracles D B) :
    (A.round baseOracle O).calls ≤ 1+A.blockCount A.displays*(A.blockCount A.displays+1)^3 := by
  have h := A.display_bound O A.displays _ (fun d hd => A.member_le_count A.displays d hd)
  cases baseOracle <;> simp [round]; exact h

end Assembly
end NspFormalization.RowSearch
