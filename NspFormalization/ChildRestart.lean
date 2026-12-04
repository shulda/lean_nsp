import NspFormalization.ChildRound

namespace NspFormalization.RowSearch

universe p b w d

/-- A state records the current child partition and its problem. A certified
    merger must rebuild the problem from the saved input, not a trial prefix. -/
structure System (P : Type p) (D : Type d) (B : Type b) (W : Type w) where
  problem : P → Assembly D B W
  merge : P → D → List B → P

namespace System
variable {P : Type p} {D : Type d} {B : Type b} {W : Type w} (T : System P D B W)
variable [DecidableEq D] [DecidableEq B]

def size (p : P) : Nat := (T.problem p).blockCount (T.problem p).displays

def MergeCorrect : Prop := ∀ p d C, d ∈ (T.problem p).displays →
  (T.problem p).MergeCertificate d C →
  T.size (T.merge p d C) < T.size p ∧
  ∀ a, (T.problem p).Full a ↔ (T.problem (T.merge p d C)).Full a

abbrev BaseOracle (P : Type p) := P → Bool
abbrev RowOracles (P : Type p) (D : Type d) (B : Type b) := P → Assembly.Oracles D B

def Contracts (base : BaseOracle P) (rows : RowOracles P D B) : Prop := ∀ p,
  (base p = true ↔ ∃ a, (T.problem p).base a) ∧
  (T.problem p).Scoped ∧ (T.problem p).RowContracts (rows p) ∧ (T.problem p).Geometry

structure Result where
  answer : Bool
  calls : Nat
  rounds : Nat

/-- On merger restart the entire display scan at the new partition. -/
def run (base : BaseOracle P) (rows : RowOracles P D B) : Nat → P → Result
  | 0, _ => ⟨false,0,0⟩
  | fuel+1, p =>
    let r := (T.problem p).round (base p) (rows p)
    match r.outcome with
    | .complete _ => ⟨true,r.calls,1⟩
    | .reject => ⟨false,r.calls,1⟩
    | .merge d C =>
      let s := run base rows fuel (T.merge p d C)
      ⟨s.answer,r.calls+s.calls,1+s.rounds⟩

theorem run_correct (base : BaseOracle P) (rows : RowOracles P D B)
    (hc : T.Contracts base rows) (hm : T.MergeCorrect) (fuel : Nat) (p : P)
    (hf : T.size p < fuel) : (T.run base rows fuel p).answer = true ↔ ∃ a, (T.problem p).Full a := by
  induction fuel generalizing p with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨hb,hs,hr,hg⟩ := hc p
    have h := (T.problem p).round_correct (base p) (rows p) hb hs hr hg
    cases he : ((T.problem p).round (base p) (rows p)).outcome with
    | complete os =>
      have hf' : ∃ a, (T.problem p).Full a := by simpa [Assembly.RoundCorrect,he] using h
      simp [run,he,hf']
    | reject =>
      have hn : ¬ ∃ a, (T.problem p).Full a := by simpa [Assembly.RoundCorrect,he] using h
      simp [run,he,hn]
    | merge d C =>
      have hcert : d ∈ (T.problem p).displays ∧ (T.problem p).MergeCertificate d C := by
        simpa [Assembly.RoundCorrect,he] using h
      obtain ⟨hdec,hpres⟩ := hm p d C hcert.1 hcert.2
      have hf' : T.size (T.merge p d C) < fuel := by omega
      have hir := ih (T.merge p d C) hf'
      simp only [run,he]
      exact hir.trans ⟨fun ⟨a,ha⟩ => ⟨a,(hpres a).mpr ha⟩,fun ⟨a,ha⟩ => ⟨a,(hpres a).mp ha⟩⟩

def solve (base : BaseOracle P) (rows : RowOracles P D B) (p : P) : Result :=
  T.run base rows (T.size p+1) p

theorem solve_correct (base : BaseOracle P) (rows : RowOracles P D B)
    (hc : T.Contracts base rows) (hm : T.MergeCorrect) (p : P) :
    (T.solve base rows p).answer = true ↔ ∃ a, (T.problem p).Full a :=
  T.run_correct base rows hc hm _ _ (Nat.lt_succ_self _)

/-- Query budget, independent of the actual answers of the correct oracles.
    Only the strict progress part of the merger contract is needed here. -/
theorem run_bound (base : BaseOracle P) (rows : RowOracles P D B)
    (hc : T.Contracts base rows) (hm : T.MergeCorrect) (fuel n : Nat) (p : P)
    (hn : T.size p ≤ n) : (T.run base rows fuel p).calls ≤ fuel*(1+n*(n+1)^3) ∧
      (T.run base rows fuel p).rounds ≤ fuel := by
  induction fuel generalizing p with
  | zero => simp [run]
  | succ fuel ih =>
    have hb := (T.problem p).round_bound (base p) (rows p)
    change _ ≤ 1+T.size p*(T.size p+1)^3 at hb
    have hp : T.size p*(T.size p+1)^3 ≤ n*(n+1)^3 :=
      Nat.mul_le_mul hn (Nat.pow_le_pow_left (by omega) _)
    have hcost : ((T.problem p).round (base p) (rows p)).calls ≤ 1+n*(n+1)^3 := by omega
    cases he : ((T.problem p).round (base p) (rows p)).outcome with
    | complete os | reject =>
      simp only [run,he,Nat.succ_mul]
      omega
    | merge d C =>
      obtain ⟨hbase,hs,hr,hg⟩ := hc p
      have h := (T.problem p).round_correct (base p) (rows p) hbase hs hr hg
      have hcert : d ∈ (T.problem p).displays ∧ (T.problem p).MergeCertificate d C := by
        simpa [Assembly.RoundCorrect,he] using h
      have hdec := (hm p d C hcert.1 hcert.2).1
      obtain ⟨h1,h2⟩ := ih (T.merge p d C) (by omega)
      simp only [run,he,Nat.succ_mul]
      omega

theorem solve_bound (base : BaseOracle P) (rows : RowOracles P D B)
    (hc : T.Contracts base rows) (hm : T.MergeCorrect) (p : P) :
    (T.solve base rows p).calls ≤ (T.size p+1)*(1+T.size p*(T.size p+1)^3) ∧
      (T.solve base rows p).rounds ≤ T.size p+1 :=
  T.run_bound base rows hc hm _ _ _ (Nat.le_refl _)

end System
end NspFormalization.RowSearch
