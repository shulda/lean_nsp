import NspFormalization.PartitionProgress

namespace NspFormalization.ParentSearch

universe u v w p
variable {S : Type u} {X : S → Type v} {A : Palette S X}

/-- Read a cached Boolean response table. The first entry wins. -/
def readTable {D : Type*} [DecidableEq D] (key : D) : List (D × Bool) → Bool
  | [] => false
  | (x,b)::xs => if x = key then b else readTable key xs

theorem readTable_map {D : Type*} [DecidableEq D] (key : D) (xs : List D) (f : D → Bool)
    (hk : key ∈ xs) : readTable key (xs.map fun x => (x,f x)) = f key := by
  induction xs with
  | nil => simp at hk
  | cons x xs ih =>
    by_cases h : x = key
    · subst x; simp [readTable]
    · simp [readTable,h,ih (List.mem_cons.mp hk |>.resolve_left (Ne.symm h))]

namespace Scope
variable {P : Type p} (R : Scope A P) (N : Input A)

def Valid (pi : R.Matrix N) : Prop := Equivalence (fun x y => pi x y = true)

def LeastAttained (pi : R.Matrix N) : Prop :=
  ∃ a : Assignment N.base.Var X, (∀ c ∈ (R.relaxed N pi).constraints, c.Holds a) ∧
    ∀ x y, R.parent N a x = R.parent N a y ↔
      ∀ b : Assignment N.base.Var X, (∀ c ∈ (R.relaxed N pi).constraints, c.Holds b) →
        R.parent N b x = R.parent N b y

/-- The oracle receives a finite partition matrix and an optional extra separation.
    This keeps the data of the query available even if its semantic interpretation
    uses propositions, which are erased by Lean's executable code generator. -/
abbrev Oracle := R.Matrix N → Option (R.Selected N × R.Selected N) → Bool

def queryNetwork (pi : R.Matrix N) (test : Option (R.Selected N × R.Selected N)) : FiniteListNetwork A :=
  match test with
  | none => R.relaxed N pi
  | some (x,y) => R.separated N pi x y

/-- Only legal provisional partitions and the relaxation/separation queries
    used by the search are required to be correctly answered. -/
def OracleCorrect (oracle : R.Oracle N) : Prop :=
  ∀ pi, R.Valid N pi →
    (oracle pi none = true ↔ (R.relaxed N pi).Sat) ∧
    ∀ x y, oracle pi (some (x,y)) = true ↔ (R.separated N pi x y).Sat

/-- Materialize all responses once; the next provisional matrix reads this table. -/
def queryTable (oracle : R.Oracle N) (pi : R.Matrix N) :
    List ((R.Selected N × R.Selected N) × Bool) :=
  (R.pairs N).map fun q => (q, !(oracle pi (some q)))

variable [DecidableEq (Sigma N.base.Var)]

def nextMatrix (oracle : R.Oracle N) (pi : R.Matrix N) : R.Matrix N :=
  let entries := R.queryTable N oracle pi
  fun x y => readTable (x,y) entries

theorem next_apply (oracle : R.Oracle N) (pi : R.Matrix N) (x y : R.Selected N) :
    R.nextMatrix N oracle pi x y = !(oracle pi (some (x,y))) :=
  readTable_map (x,y) (R.pairs N) (fun q => !(oracle pi (some q))) (R.pairs_cover N (x,y))

theorem next_iff (oracle : R.Oracle N) (hc : R.OracleCorrect N oracle)
    (pi : R.Matrix N) (hv : R.Valid N pi) (x y : R.Selected N) :
    R.nextMatrix N oracle pi x y = true ↔
      ∀ b : Assignment N.base.Var X, (∀ c ∈ (R.relaxed N pi).constraints, c.Holds b) →
        R.parent N b x = R.parent N b y := by
  rw [R.next_apply]
  constructor
  · intro hn b hb
    by_contra he
    have hs := (R.separated_sat N pi x y).mpr ⟨b,hb,he⟩
    have ht := ((hc pi hv).2 x y).mpr hs
    simp [ht] at hn
  · intro h
    cases he : oracle pi (some (x,y))
    · rfl
    · obtain ⟨b,hb,hn⟩ := (R.separated_sat N pi x y).mp (((hc pi hv).2 x y).mp he)
      exact (hn (h b hb)).elim

theorem next_valid_forced (oracle : R.Oracle N) (hc : R.OracleCorrect N oracle)
    (pi : R.Matrix N) (hv : R.Valid N pi) (hp : R.Forced N pi) (hl : R.LeastAttained N pi) :
    R.Valid N (R.nextMatrix N oracle pi) ∧ R.Forced N (R.nextMatrix N oracle pi) ∧
      (∀ x y, pi x y = true → R.nextMatrix N oracle pi x y = true) ∧
      ∃ a : Assignment N.base.Var X, (∀ c ∈ (R.relaxed N pi).constraints, c.Holds a) ∧
        R.Exact N (R.nextMatrix N oracle pi) a := by
  obtain ⟨a,ha,hleast⟩ := hl
  have hex : R.Exact N (R.nextMatrix N oracle pi) a := fun x y =>
    (R.next_iff N oracle hc pi hv x y).trans (hleast x y).symm
  refine ⟨⟨?_,?_,?_⟩, ?_, ?_, ⟨a,ha,hex⟩⟩
  · intro x; exact (hex x x).mpr rfl
  · intro x y he; exact (hex y x).mpr ((hex x y).mp he).symm
  · intro x y z hxy hyz; exact (hex x z).mpr (((hex x y).mp hxy).trans ((hex y z).mp hyz))
  · intro b hb x y hxy
    exact (R.next_iff N oracle hc pi hv x y).mp hxy b (R.original_to_relaxed N pi hp hb)
  · intro x y hxy
    exact (R.next_iff N oracle hc pi hv x y).mpr (fun b hb => ((R.relaxed_holds N pi b).mp hb).2.2 x y hxy)

def sameMatrix (pi rho : R.Matrix N) : Bool := (R.pairs N).all fun q => pi q.1 q.2 == rho q.1 q.2

omit [DecidableEq (Sigma N.base.Var)] in
theorem same_iff (pi rho : R.Matrix N) : R.sameMatrix N pi rho = true ↔ pi = rho := by
  constructor
  · intro h
    funext x y
    have he := List.all_eq_true.mp h (x,y) (R.pairs_cover N (x,y))
    exact beq_iff_eq.mp he
  · intro h; subst rho; simp [sameMatrix]

def remaining (pi : R.Matrix N) : Nat := classCount pi (R.selectedEnum N)

omit [DecidableEq (Sigma N.base.Var)] in
theorem remaining_bound (pi : R.Matrix N) : R.remaining N pi ≤ (R.selectedEnum N).length :=
  classCount_bound pi (R.selectedEnum N)

omit [DecidableEq (Sigma N.base.Var)] in
theorem remaining_decreases (pi rho : R.Matrix N) (hp : R.Valid N pi) (hr : R.Valid N rho)
    (h : ∀ x y, pi x y = true → rho x y = true) (hn : R.sameMatrix N pi rho = false) :
    R.remaining N rho < R.remaining N pi := by
  have strict : ∃ x ∈ R.selectedEnum N, ∃ y ∈ R.selectedEnum N, pi x y = false ∧ rho x y = true := by
    by_contra hh
    have he : pi = rho := by
      funext x y
      cases hpx : pi x y
      · cases hrx : rho x y
        · rfl
        · exact (hh ⟨x,R.selected_covers N x,y,R.selected_covers N y,hpx,hrx⟩).elim
      · exact (h x y hpx).symm
    have ht := (R.same_iff N pi rho).mpr he
    simp [ht] at hn
  exact classCount_strict pi rho (R.selectedEnum N) hp hr h strict

/-- The diagonal partition starts with no forced identifications. -/
def singleton : R.Matrix N := fun x y => decide (x = y)

theorem singleton_valid : R.Valid N (R.singleton N) := by
  refine ⟨fun x => by simp [singleton], ?_, ?_⟩
  · intro x y h; simp [singleton] at *; exact h.symm
  · intro x y z hxy hyz; simp [singleton] at *; exact hxy.trans hyz

theorem singleton_forced : R.Forced N (R.singleton N) := by
  intro a _ x y h
  have he : x = y := of_decide_eq_true h
  rw [he]

end Scope

/-- The counters record the number of feasibility queries and visited stages. -/
structure Result where
  answer : Bool
  calls : Nat
  rounds : Nat

namespace Scope
variable {P : Type p} (R : Scope A P) (N : Input A) [DecidableEq (Sigma N.base.Var)]

/-- Every restart rebuilds the relaxation from the original input and background.
    The next matrix captures a materialized response table. The fuel can be
    bounded a priori by the number of selected variables plus one. -/
def run (oracle : R.Oracle N) : Nat → R.Matrix N → Result
  | 0, _ => ⟨false,0,0⟩
  | fuel+1, pi =>
    if oracle pi none then
      let rho := R.nextMatrix N oracle pi
      let cost := 1 + (R.pairs N).length
      if R.sameMatrix N pi rho then ⟨true,cost,1⟩
      else
        let recResult := run oracle fuel rho
        ⟨recResult.answer,cost + recResult.calls,1+recResult.rounds⟩
    else ⟨false,1,1⟩

theorem run_correct (oracle : R.Oracle N) (hc : R.OracleCorrect N oracle)
    (hl : ∀ pi, R.Valid N pi → (R.relaxed N pi).Sat → R.LeastAttained N pi)
    (fuel : Nat) (pi : R.Matrix N) (hv : R.Valid N pi) (hp : R.Forced N pi)
    (hf : R.remaining N pi < fuel) : (R.run N oracle fuel pi).answer = true ↔ N.original.Sat := by
  induction fuel generalizing pi with
  | zero => omega
  | succ fuel ih =>
    have hb := (hc pi hv).1
    by_cases h : oracle pi none = true
    · have hs := hb.mp h
      obtain ⟨hv',hp',he,a,ha,hex⟩ := R.next_valid_forced N oracle hc pi hv hp (hl pi hv hs)
      let rho := R.nextMatrix N oracle pi
      by_cases hsame : R.sameMatrix N pi rho = true
      · have heq : pi = rho := (R.same_iff N pi rho).mp hsame
        have hsOrig : N.original.Sat := ⟨a,R.relaxed_exact_to_original N pi ha (heq ▸ hex)⟩
        simp [run,h,rho,hsame,hsOrig]
      · have hfalse : R.sameMatrix N pi rho = false := Bool.eq_false_iff.mpr hsame
        have hd := R.remaining_decreases N pi rho hv hv' he hfalse
        have hrec : R.remaining N rho < fuel := by omega
        have hir := ih rho hv' hp' hrec
        simpa [run,h,rho,hfalse] using hir
    · have hfalse : oracle pi none = false := Bool.eq_false_iff.mpr h
      have hn : ¬ N.original.Sat := by
        rintro ⟨a,ha⟩
        exact h (hb.mpr ⟨a,R.original_to_relaxed N pi hp ha⟩)
      simp [run,hfalse,hn]

theorem run_bounds (oracle : R.Oracle N) (fuel : Nat) (pi : R.Matrix N) :
    (R.run N oracle fuel pi).calls ≤ fuel * (1+(R.pairs N).length) ∧
      (R.run N oracle fuel pi).rounds ≤ fuel := by
  induction fuel generalizing pi with
  | zero => simp [run]
  | succ fuel ih =>
    by_cases h : oracle pi none = true
    · by_cases hs : R.sameMatrix N pi (R.nextMatrix N oracle pi) = true
      · simp [run,h,hs,Nat.succ_mul]
      · have ⟨hc,hr⟩ := ih (R.nextMatrix N oracle pi)
        simp [run,h,hs,Nat.succ_mul]
        omega
    · simp [run,h,Nat.succ_mul]; omega

def solve (oracle : R.Oracle N) : Result :=
  R.run N oracle ((R.selectedEnum N).length+1) (R.singleton N)

theorem solve_correct (oracle : R.Oracle N) (hc : R.OracleCorrect N oracle)
    (hl : ∀ pi, R.Valid N pi → (R.relaxed N pi).Sat → R.LeastAttained N pi) :
    (R.solve N oracle).answer = true ↔ N.original.Sat :=
  R.run_correct N oracle hc hl _ _ (R.singleton_valid N) (R.singleton_forced N)
    (Nat.lt_succ_of_le (R.remaining_bound N _))

/-- A coarse polynomial query bound, valid with duplicate enumerated variables.
    Each query uses the original variables and adds at most r^2+1 constraints. -/
theorem solve_query_bound (oracle : R.Oracle N) :
    (R.solve N oracle).calls ≤ ((R.selectedEnum N).length+1) * (1+(R.selectedEnum N).length * (R.selectedEnum N).length) := by
  have h := (R.run_bounds N oracle ((R.selectedEnum N).length+1) (R.singleton N)).1
  unfold solve
  rw [← R.pairs_length N]
  exact h

end Scope
end NspFormalization.ParentSearch
