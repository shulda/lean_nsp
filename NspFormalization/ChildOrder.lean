import NspFormalization.ChildScan

namespace NspFormalization.RowSearch

universe b w

namespace Family
variable {B : Type b} {W : Type w} (F : Family B W) [DecidableEq B]

/-- The active set affects only row targets. The base, source lists, signs
    and full witness space do not change when a block is recorded. -/
def restrict (I : List B) (hI : I ⊆ F.active) : Family B W where
  active := I
  row x := { F.row x with targets := drop x I }
  full := F.full
  le := F.le
  le_refl := F.le_refl
  le_trans := F.le_trans
  le_total := F.le_total
  targets_iff := fun x _ y => mem_drop x y I
  sign_weak := F.sign_weak
  sign_tie := F.sign_tie
  full_base := fun a ha x hx => F.full_base a ha x (hI hx)
  full_list := fun a ha x hx y hy => F.full_list a ha x (hI hx) y
    ((F.targets_iff x (hI hx) y).mpr ⟨hI ((mem_drop x y I).mp hy).1,((mem_drop x y I).mp hy).2⟩)

theorem restrict_targets (I : List B) (hI : I ⊆ F.active) (x : B) (hx : x ∈ I) :
    ((F.restrict I hI).row x).targets ⊆ (F.row x).targets := by
  intro y hy
  obtain ⟨h,hn⟩ := (mem_drop x y I).mp hy
  exact (F.targets_iff x (hI hx) y).mpr ⟨hI h,hn⟩

theorem restrict_placement (I : List B) (hI : I ⊆ F.active) (x : B) (hx : x ∈ I)
    (hp : (F.row x).Placement) : ((F.restrict I hI).row x).Placement := by
  intro C S a hl ht y hy hC hS
  have sub := F.restrict_targets I hI x hx
  exact hp C S a ⟨fun _ h => sub (hl.1 h),fun _ h => sub (hl.2.1 h),hl.2.2⟩ ht y (sub hy) hC hS

theorem restrict_combination (I : List B) (hI : I ⊆ F.active) (x : B) (hx : x ∈ I)
    (hc : (F.row x).Combination) : ((F.restrict I hI).row x).Combination := by
  intro a d ha hd
  obtain ⟨z,hz,h⟩ := hc a d ha hd
  exact ⟨z,hz,fun y hy => h y (F.restrict_targets I hI x hx hy)⟩

abbrev RowOracles (B : Type b) := B → List B → List B → Bool

def OraclesCorrect (O : RowOracles B) : Prop := ∀ x ∈ F.active, (F.row x).OracleCorrect (O x)

/-- Invalid restricted queries return false without making a feasibility
    call. Valid queries have exactly the original semantic test. -/
def restrictOracle (O : RowOracles B) (I : List B) (x : B) : List B → List B → Bool := fun C S =>
  if C.all (fun y => decide (y ∈ drop x I)) && S.all (fun y => decide (y ∈ drop x I)) then O x C S else false

theorem restrict_oracle_correct (O : RowOracles B) (ho : F.OraclesCorrect O)
    (I : List B) (hI : I ⊆ F.active) (x : B) (hx : x ∈ I) :
    ((F.restrict I hI).row x).OracleCorrect (restrictOracle O I x) := by
  intro C S
  let R := (F.restrict I hI).row x
  have check : (C.all (fun y => decide (y ∈ drop x I)) && S.all (fun y => decide (y ∈ drop x I))) = true ↔
      C ⊆ R.targets ∧ S ⊆ R.targets := by
    change _ ↔ (∀ y ∈ C, y ∈ drop x I) ∧ (∀ y ∈ S, y ∈ drop x I)
    simp [Bool.and_eq_true,List.all_eq_true]
  by_cases h : (C.all (fun y => decide (y ∈ drop x I)) && S.all (fun y => decide (y ∈ drop x I))) = true
  · simp only [restrictOracle,h,↓reduceIte]
    rw [ho x (hI hx) C S]
    constructor
    · rintro ⟨hl,ha⟩
      exact ⟨⟨(check.mp h).1,(check.mp h).2,hl.2.2⟩,ha⟩
    · rintro ⟨hl,ha⟩
      have sub := F.restrict_targets I hI x hx
      exact ⟨⟨fun _ hh => sub (hl.1 hh),fun _ hh => sub (hl.2.1 hh),hl.2.2⟩,ha⟩
  · simp [restrictOracle,h]
    rintro ⟨hl,_⟩
    exact h (check.mpr ⟨hl.1,hl.2.1⟩)

/-- Store row answers, rather than reevaluating an oracle along graph arcs. -/
def rowCache (O : RowOracles B) (I : List B) (hI : I ⊆ F.active) : List (B × RowResult B) :=
  I.map fun x => (x,((F.restrict I hI).row x).solve (restrictOracle O I x))

def lookupTies (rows : List (B × RowResult B)) (x : B) : Option (List B) :=
  match rows with
  | [] => none
  | (y,r)::ys => if x = y then r.ties else lookupTies ys x

theorem lookup_map (g : B → RowResult B) (I : List B) (x : B) (hx : x ∈ I) :
    lookupTies (I.map fun y => (y,g y)) x = (g x).ties := by
  induction I with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases h : x = y
    · simp [lookupTies,h]
    · have hmem : x ∈ ys := (List.mem_cons.mp hx).resolve_left h
      simp [lookupTies,h,ih hmem]

theorem rowCache_correct (O : RowOracles B) (ho : F.OraclesCorrect O) (I : List B) (hI : I ⊆ F.active)
    (place : ∀ x ∈ F.active, (F.row x).Placement) (combine : ∀ x ∈ F.active, (F.row x).Combination) :
    (F.restrict I hI).TableCorrect (lookupTies (F.rowCache O I hI)) := by
  intro x hx
  have hx' : x ∈ I := hx
  rw [rowCache,lookup_map _ I x hx']
  exact ((F.restrict I hI).row x).solve_correct _ (F.restrict_oracle_correct O ho I hI x hx')
    (F.restrict_placement I hI x hx' (place x (hI hx')))
    (F.restrict_combination I hI x hx' (combine x (hI hx')))

def cacheCalls (rows : List (B × RowResult B)) : Nat := (rows.map fun p => p.2.calls).sum

theorem sum_map_bound {D : Type*} (g : D → Nat) (xs : List D) (k : Nat)
    (h : ∀ x ∈ xs, g x ≤ k) : (xs.map g).sum ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem rowCache_bound (O : RowOracles B) (I : List B) (hI : I ⊆ F.active) :
    cacheCalls (F.rowCache O I hI) ≤ I.length * (I.length+1)^2 := by
  unfold cacheCalls rowCache
  rw [List.map_map]
  apply sum_map_bound
  intro x _
  have h := ((F.restrict I hI).row x).solve_bound (restrictOracle O I x)
  have hn : ((F.restrict I hI).row x).targets.length ≤ I.length := List.length_filter_le _ _
  exact Nat.le_trans h.1 (Nat.pow_le_pow_left (by omega) _)

/-- A completed trial order has a strict-row certificate for every block
    against all later blocks; it need not be the order of any one witness yet. -/
def StrictRows : List B → Prop
  | [] => True
  | x::xs => (∃ a : W, (F.row x).base a ∧ ∀ y ∈ xs, (F.row x).rowList y a ∧ (F.row x).sign a y = .lt) ∧ StrictRows xs

inductive TrialOutcome (B : Type b) where
  | order (xs : List B)
  | merge (D : List B)
  | reject
  deriving Repr

structure TrialResult (B : Type b) where
  outcome : TrialOutcome B
  calls : Nat
  scans : Nat

def TrialCorrect (I : List B) (r : TrialResult B) : Prop := match r.outcome with
  | .order xs => xs.Nodup ∧ (∀ x, x ∈ xs ↔ x ∈ I) ∧ F.StrictRows xs
  | .merge D => D ⊆ I ∧ (∃ x ∈ D, ∃ y ∈ D, x ≠ y) ∧
      ∀ a : W, F.full a → ∀ x ∈ D, ∀ y ∈ D, (F.row x).sign a y = .eq
  | .reject => ¬ ∃ a : W, F.full a

/-- A whole scan run at a fixed global partition. A merge returns immediately
    to the caller, which must rebuild the global problem and restart the trial. -/
def trialRun (O : RowOracles B) : (fuel : Nat) → (I : List B) → (hI : I ⊆ F.active) → TrialResult B
  | 0,_,_ => ⟨.reject,0,0⟩
  | n+1,I,hI =>
    let rows := F.rowCache O I hI
    let cost := cacheCalls rows
    match (F.restrict I hI).scan (lookupTies rows) with
    | .done => ⟨.order [],cost,1⟩
    | .reject => ⟨.reject,cost,1⟩
    | .merge D => ⟨.merge D,cost,1⟩
    | .remove x =>
      let r := trialRun O n (drop x I) (fun _ hx => hI (drop_subset x I hx))
      ⟨match r.outcome with
        | .order xs => .order (x::xs)
        | .merge D => .merge D
        | .reject => .reject,
        cost+r.calls,1+r.scans⟩

theorem drop_decreases (I : List B) (x : B) (hx : x ∈ I) : (drop x I).length < I.length := by
  apply lt_of_le_of_ne (List.length_filter_le _ _)
  intro he
  have hf := List.length_filter_eq_length_iff.mp he x hx
  simp at hf

theorem trial_correct (O : RowOracles B) (ho : F.OraclesCorrect O)
    (place : ∀ x ∈ F.active, (F.row x).Placement) (combine : ∀ x ∈ F.active, (F.row x).Combination)
    (fuel : Nat) (I : List B) (hI : I ⊆ F.active) (hn : I.length < fuel) : F.TrialCorrect I (F.trialRun O fuel I hI) := by
  induction fuel generalizing I with
  | zero => omega
  | succ n ih =>
    let R := F.restrict I hI
    let rows := F.rowCache O I hI
    let scan := R.scan (lookupTies rows)
    have hc : R.ScanCorrect scan := R.scan_correct _ (F.rowCache_correct O ho I hI place combine)
      (fun x hx => F.restrict_combination I hI x hx (combine x (hI hx)))
    cases he : scan with
    | done =>
      have hnil : I = [] := by simpa [he,ScanCorrect,R,restrict] using hc
      dsimp [scan,R,rows] at he
      simp only [trialRun,he,TrialCorrect]
      simp [hnil,StrictRows]
    | reject =>
      have hr : ¬ ∃ a : W, F.full a := by simpa [he,ScanCorrect,R,restrict] using hc
      dsimp [scan,R,rows] at he
      simpa only [trialRun,he,TrialCorrect] using hr
    | merge D =>
      have hr : D ⊆ I ∧ (∃ x ∈ D, ∃ y ∈ D, x ≠ y) ∧
          ∀ a : W, F.full a → ∀ x ∈ D, ∀ y ∈ D, (F.row x).sign a y = .eq := by
        simpa [he,ScanCorrect,R,restrict] using hc
      dsimp [scan,R,rows] at he
      simpa only [trialRun,he,TrialCorrect] using hr
    | remove x =>
      have h : x ∈ I ∧ (R.row x).Certified [] := by simpa [he,ScanCorrect,R,restrict] using hc
      have hd := drop_decreases I x h.1
      let r := F.trialRun O n (drop x I) (fun _ hx => hI (drop_subset x I hx))
      have hir : F.TrialCorrect (drop x I) r := ih _ _ (by omega)
      cases hr : r.outcome with
      | reject =>
        have hno : ¬ ∃ a : W, F.full a := by simpa [TrialCorrect,hr] using hir
        dsimp [scan,R,rows] at he
        dsimp [r] at hr
        simpa only [trialRun,he,hr,TrialCorrect] using hno
      | merge D =>
        have hD : D ⊆ drop x I ∧ (∃ x ∈ D, ∃ y ∈ D, x ≠ y) ∧
            ∀ a : W, F.full a → ∀ x ∈ D, ∀ y ∈ D, (F.row x).sign a y = .eq := by simpa [TrialCorrect,hr] using hir
        have hout : D ⊆ I ∧ (∃ x ∈ D, ∃ y ∈ D, x ≠ y) ∧
            ∀ a : W, F.full a → ∀ x ∈ D, ∀ y ∈ D, (F.row x).sign a y = .eq :=
          ⟨fun _ hx => drop_subset x I (hD.1 hx),hD.2⟩
        dsimp [scan,R,rows] at he
        dsimp [r] at hr
        simpa only [trialRun,he,hr,TrialCorrect] using hout
      | order xs =>
        have hxs : xs.Nodup ∧ (∀ y, y ∈ xs ↔ y ∈ drop x I) ∧ F.StrictRows xs := by simpa [TrialCorrect,hr] using hir
        have hxn : x ∉ xs := fun hx => ((mem_drop x x I).mp ((hxs.2.1 x).mp hx)).2 rfl
        have hm : ∀ y, y ∈ x::xs ↔ y ∈ I := by
          intro y
          simp only [List.mem_cons,hxs.2.1,mem_drop]
          by_cases h' : y = x <;> simp_all
        obtain ⟨a,ha,hex⟩ := h.2.2.2
        have hstrict : ∃ a : W, (F.row x).base a ∧ ∀ y ∈ xs, (F.row x).rowList y a ∧ (F.row x).sign a y = .lt := by
          refine ⟨a,ha.1,?_⟩
          intro y hy
          have ht : y ∈ (R.row x).targets := (hxs.2.1 y).mp hy
          have hs := ha.2 y ht
          have hne : (R.row x).sign a y ≠ .eq := fun h' => by have := (hex y ht).mp h'; simp at this
          have hlt : (R.row x).sign a y = .lt := by cases h' : (R.row x).sign a y <;> simp_all
          exact ⟨hs.1,hlt⟩
        have hout : (x::xs).Nodup ∧ (∀ y, y ∈ x::xs ↔ y ∈ I) ∧ F.StrictRows (x::xs) :=
          ⟨List.nodup_cons.mpr ⟨hxn,hxs.1⟩,hm,hstrict,hxs.2.2⟩
        dsimp [scan,R,rows] at he
        dsimp [r] at hr
        simpa only [trialRun,he,hr,TrialCorrect] using hout

def trial (O : RowOracles B) : TrialResult B := F.trialRun O (F.active.length+1) F.active (fun _ h => h)

theorem trial_spec (O : RowOracles B) (ho : F.OraclesCorrect O)
    (place : ∀ x ∈ F.active, (F.row x).Placement) (combine : ∀ x ∈ F.active, (F.row x).Combination) :
    F.TrialCorrect F.active (F.trial O) := F.trial_correct O ho place combine _ _ _ (Nat.lt_succ_self _)

/-- Upper bounds on scans and oracle calls, independent of feasibility.
    Count each row test as one call even if legality rejects it first. -/
theorem trial_run_bound (O : RowOracles B) (fuel : Nat) (I : List B) (hI : I ⊆ F.active)
    (k : Nat) (hk : I.length ≤ k) :
    (F.trialRun O fuel I hI).calls ≤ fuel * (k*(k+1)^2) ∧
    (F.trialRun O fuel I hI).scans ≤ fuel := by
  induction fuel generalizing I with
  | zero => simp [trialRun]
  | succ n ih =>
    let rows := F.rowCache O I hI
    let scan := (F.restrict I hI).scan (lookupTies rows)
    have hb : cacheCalls rows ≤ k*(k+1)^2 := Nat.le_trans (F.rowCache_bound O I hI)
      (Nat.mul_le_mul hk (Nat.pow_le_pow_left (by omega) _))
    dsimp [rows] at hb
    cases he : scan with
    | done | reject | merge _ =>
      dsimp [scan,rows] at he
      simp only [trialRun,he,Nat.succ_mul]
      omega
    | remove x =>
      have hn : (drop x I).length ≤ k := Nat.le_trans (List.length_filter_le _ _) hk
      have ⟨hc,hs⟩ := ih (drop x I) (fun _ hx => hI (drop_subset x I hx)) hn
      dsimp [scan,rows] at he
      simp only [trialRun,he,Nat.succ_mul]
      omega

theorem trial_bound (O : RowOracles B) :
    (F.trial O).calls ≤ (F.active.length+1) * (F.active.length*(F.active.length+1)^2) ∧
    (F.trial O).scans ≤ F.active.length+1 := F.trial_run_bound O _ _ _ _ (Nat.le_refl _)

end Family
end NspFormalization.RowSearch
