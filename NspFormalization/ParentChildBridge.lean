import NspFormalization.EncodedChildSolver

namespace NspFormalization.ParentSearch

universe u v p d
variable {S : Type u} {X : S → Type v} {A : Palette S X}

namespace EncodedScope
variable {P : Type p} (R : EncodedScope A P) (E : PaletteEnumeration A) (N : EncodedInput A)

/-- Parent equalities and optional separation tests are protected in the child
    solver. They are never among the source lists opened by a child partition. -/
abbrev protectedQuery (pi : R.Matrix N) (test : Option (R.Selected N × R.Selected N)) : EncodedInput A where
  base := {N.base with constraints := N.base.constraints.map (R.relaxConstraint E N pi)}
  background := N.background ++ R.imposed E N pi ++
    match test with
    | none => []
    | some (x,y) => [R.equalityConstraint E N x y false]

theorem protected_sat (pi : R.Matrix N) (test : Option (R.Selected N × R.Selected N)) :
    (R.protectedQuery E N pi test).original.decode.Sat ↔ (R.query E N pi test).decode.Sat := by
  cases test with
  | none =>
    simp [protectedQuery,EncodedInput.original,query,queryConstraints,relaxed,List.append_assoc]
  | some q =>
    rcases q with ⟨x,y⟩
    change (∃ a : Assignment N.base.Var X, ∀ c ∈
      ((N.base.constraints.map (R.relaxConstraint E N pi)) ++
        (N.background ++ R.imposed E N pi ++ [R.equalityConstraint E N x y false])).map EncodedConstraint.decode,
        c.Holds a) ↔
      (∃ a : Assignment N.base.Var X, ∀ c ∈
        (R.equalityConstraint E N x y false ::
          ((N.base.constraints.map (R.relaxConstraint E N pi) ++ N.background) ++ R.imposed E N pi)).map EncodedConstraint.decode,
        c.Holds a)
    simp only [List.map_append,List.map_cons,List.map_nil,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true, and_true]
    exact exists_congr (fun _ => by tauto)

/-- Window constraints are additional protected lists on the same variables. -/
abbrev windowInput (pi : R.Matrix N) (test : Option (R.Selected N × R.Selected N))
    (windows : List (EncodedConstraint A N.base.Var)) : EncodedInput A :=
  {R.protectedQuery E N pi test with background := (R.protectedQuery E N pi test).background ++ windows}

theorem windowInput_length (pi : R.Matrix N) (test : Option (R.Selected N × R.Selected N))
    (windows : List (EncodedConstraint A N.base.Var)) :
    (R.windowInput E N pi test windows).base.constraints.length = N.base.constraints.length ∧
    (R.windowInput E N pi test windows).background.length ≤ N.background.length + (R.decode.pairs N.decode).length + 1 + windows.length := by
  have hi : (R.imposed E N pi).length ≤ (R.decode.pairs N.decode).length := by
    simp only [imposed,List.length_map]; exact List.length_filter_le _ _
  cases test with
  | none => simp [windowInput,protectedQuery]; omega
  | some q => rcases q with ⟨x,y⟩; simp [windowInput,protectedQuery]; omega

variable [DecidableEq (Sigma N.base.Var)]

/-- Data for a windowed child problem at each parent query. Validity is
    needed for correctness but not to construct the finite query data. -/
structure WindowFamily (D : Type d) where
  windows : R.Matrix N → Option (R.Selected N × R.Selected N) → List (EncodedConstraint A N.base.Var)
  child : ∀ pi test, RowSearch.ChildEncoding (R.windowInput E N pi test (windows pi test)) D

namespace WindowFamily
variable {R E N}
variable {D : Type d} [DecidableEq D] (F : R.WindowFamily E N D)

abbrev Lower := ∀ pi test, RowSearch.ChildEncoding.LowerOracle (R.windowInput E N pi test (F.windows pi test))

def oracle (lower : F.Lower) : R.decode.Oracle N.decode := fun pi test =>
  ((F.child pi test).solve E (lower pi test)).answer

/-- Only geometric window existence and the already isolated geometric
    child contracts are required; the lower solver sees annotated queries. -/
structure Correct (lower : F.Lower) : Prop where
  windows : ∀ pi, R.decode.Valid N.decode pi → ∀ test,
    (R.query E N pi test).decode.Sat → (R.windowInput E N pi test (F.windows pi test)).original.decode.Sat
  child : ∀ pi, R.decode.Valid N.decode pi → ∀ test, (F.child pi test).GeometryContract
  lower : ∀ pi, R.decode.Valid N.decode pi → ∀ test, (F.child pi test).LowerCorrect E (lower pi test)

omit [DecidableEq (Sigma N.base.Var)] [DecidableEq D] in
theorem window_sound (pi : R.Matrix N) (test : Option (R.Selected N × R.Selected N)) :
    (R.windowInput E N pi test (F.windows pi test)).original.decode.Sat → (R.query E N pi test).decode.Sat := by
  rw [← R.protected_sat E N pi test]
  rintro ⟨a,ha⟩
  refine ⟨a,?_⟩
  intro c hc
  change c ∈ ((R.protectedQuery E N pi test).base.constraints ++ (R.protectedQuery E N pi test).background).map EncodedConstraint.decode at hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  apply ha
  apply List.mem_map.mpr
  refine ⟨q,?_,rfl⟩
  change q ∈ (R.protectedQuery E N pi test).base.constraints ++ ((R.protectedQuery E N pi test).background ++ F.windows pi test)
  exact (List.mem_append.mp hq).elim (fun h => List.mem_append.mpr (Or.inl h))
    (fun h => List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl h))))

theorem oracle_correct (lower : F.Lower) (hc : F.Correct lower) : R.decode.OracleCorrect N.decode (F.oracle lower) := by
  intro pi hv
  have h (test : Option (R.Selected N × R.Selected N)) : F.oracle lower pi test = true ↔ (R.query E N pi test).decode.Sat := by
    unfold oracle
    rw [(F.child pi test).solve_correct E _ (hc.lower pi hv test) (hc.child pi hv test)]
    exact ⟨F.window_sound pi test,hc.windows pi hv test⟩
  constructor
  · simpa only [R.decode_query,Scope.queryNetwork] using h none
  · intro x y
    simpa only [R.decode_query,Scope.queryNetwork] using h (some (x,y))

def solve (lower : F.Lower) : Result := R.decode.solve N.decode (F.oracle lower)

theorem solve_correct (lower : F.Lower) (hc : F.Correct lower)
    (least : ∀ pi, R.decode.Valid N.decode pi → (R.decode.relaxed N.decode pi).Sat → R.decode.LeastAttained N.decode pi) :
    (F.solve lower).answer = true ↔ N.original.decode.Sat := by
  rw [EncodedInput.decode_original]
  exact R.decode.solve_correct N.decode _ (F.oracle_correct lower hc) least

/-- Cache the actual child results, not just their Boolean answers. This
    records the number of lower-level queries without running any child twice. -/
def childResult (lower : F.Lower) (pi : R.Matrix N) (test : Option (R.Selected N × R.Selected N)) : RowSearch.System.Result :=
  (F.child pi test).solve E (lower pi test)

def pairResults (lower : F.Lower) (pi : R.Matrix N) :=
  (R.decode.pairs N.decode).map fun q => (q, F.childResult lower pi (some q))

def cachedNext (lower : F.Lower) (pi : R.Matrix N) : R.Matrix N :=
  let entries := (F.pairResults lower pi).map fun (q,r) => (q,!r.answer)
  fun x y => readTable (x,y) entries

theorem cachedNext_eq (lower : F.Lower) (pi : R.Matrix N) :
    F.cachedNext lower pi = R.decode.nextMatrix N.decode (F.oracle lower) pi := by
  unfold cachedNext Scope.nextMatrix Scope.queryTable pairResults oracle childResult
  rw [List.map_map]
  rfl

/-- The answer is the parent algorithm's answer. The call counter instead
    counts lower-level calls inside the child solvers. -/
def runLower (lower : F.Lower) : Nat → R.Matrix N → Result
  | 0, _ => ⟨false,0,0⟩
  | fuel+1, pi =>
    let a := F.childResult lower pi none
    if a.answer then
      let rs := F.pairResults lower pi
      let entries := rs.map fun (q,r) => (q,!r.answer)
      let rho : R.Matrix N := fun x y => readTable (x,y) entries
      let cost := a.calls + (rs.map fun q => q.2.calls).sum
      if R.decode.sameMatrix N.decode pi rho then ⟨true,cost,1⟩
      else
        let b := runLower lower fuel rho
        ⟨b.answer,cost + b.calls,1+b.rounds⟩
    else ⟨false,a.calls,1⟩

theorem runLower_answer (lower : F.Lower) (fuel : Nat) (pi : R.Matrix N) :
    (F.runLower lower fuel pi).answer = (R.decode.run N.decode (F.oracle lower) fuel pi).answer := by
  induction fuel generalizing pi with
  | zero => rfl
  | succ fuel ih =>
    rw [runLower,Scope.run]
    change Result.answer (if F.oracle lower pi none then _ else _) = _
    by_cases h : F.oracle lower pi none = true
    · have he := F.cachedNext_eq lower pi
      simp only [h,↓reduceIte]
      change Result.answer (if R.decode.sameMatrix N.decode pi (F.cachedNext lower pi) then _ else _) = _
      rw [he]
      by_cases hs : R.decode.sameMatrix N.decode pi (R.decode.nextMatrix N.decode (F.oracle lower) pi) = true
      · simp [hs]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        change (F.runLower lower fuel (F.cachedNext lower pi)).answer = _
        rw [he]
        exact ih _
    · simp [h]

def solveLower (lower : F.Lower) : Result :=
  F.runLower lower ((R.decode.selectedEnum N.decode).length+1) (R.decode.singleton N.decode)

theorem solveLower_correct (lower : F.Lower) (hc : F.Correct lower)
    (least : ∀ pi, R.decode.Valid N.decode pi → (R.decode.relaxed N.decode pi).Sat → R.decode.LeastAttained N.decode pi) :
    (F.solveLower lower).answer = true ↔ N.original.decode.Sat := by
  rw [solveLower,F.runLower_answer]
  exact F.solve_correct lower hc least

def childBound (n : Nat) : Nat := (n+1)*(1+n*(n+1)^3)

theorem childResult_bound (lower : F.Lower) (hc : F.Correct lower)
    (nodup : ∀ pi test, (F.child pi test).displays.Nodup)
    (pi : R.Matrix N) (hv : R.decode.Valid N.decode pi) (test : Option (R.Selected N × R.Selected N)) :
    (F.childResult lower pi test).calls ≤ childBound N.base.varEnum.length :=
  (F.child pi test).solve_calls E _ (hc.lower pi hv test) (hc.child pi hv test) (nodup pi test)

private theorem sum_bound {α : Type*} (xs : List α) (f : α → Nat) (k : Nat)
    (h : ∀ x ∈ xs, f x ≤ k) : (xs.map f).sum ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hr := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem pairResults_bound (lower : F.Lower) (hc : F.Correct lower)
    (nodup : ∀ pi test, (F.child pi test).displays.Nodup)
    (pi : R.Matrix N) (hv : R.decode.Valid N.decode pi) :
    ((F.pairResults lower pi).map fun q => q.2.calls).sum ≤
      (R.decode.pairs N.decode).length * childBound N.base.varEnum.length := by
  unfold pairResults
  rw [List.map_map]
  exact sum_bound _ _ _ (fun q _ => F.childResult_bound lower hc nodup pi hv (some q))

theorem runLower_bound (lower : F.Lower) (hc : F.Correct lower)
    (least : ∀ pi, R.decode.Valid N.decode pi → (R.decode.relaxed N.decode pi).Sat → R.decode.LeastAttained N.decode pi)
    (nodup : ∀ pi test, (F.child pi test).displays.Nodup)
    (fuel : Nat) (pi : R.Matrix N) (hv : R.decode.Valid N.decode pi) (hp : R.decode.Forced N.decode pi) :
    (F.runLower lower fuel pi).calls ≤ fuel * ((1+(R.decode.pairs N.decode).length)*childBound N.base.varEnum.length) := by
  let k := childBound N.base.varEnum.length
  induction fuel generalizing pi with
  | zero => simp [runLower]
  | succ fuel ih =>
    have hbase := F.childResult_bound lower hc nodup pi hv none
    have hb : (F.childResult lower pi none).calls ≤ (1+(R.decode.pairs N.decode).length)*k := by
      apply Nat.le_trans hbase
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [runLower]
    by_cases h : F.oracle lower pi none = true
    · have hq : (F.childResult lower pi none).answer = true := h
      simp only [hq, ↓reduceIte]
      have he := F.cachedNext_eq lower pi
      have hs := ((F.oracle_correct lower hc) pi hv).1.mp h
      obtain ⟨hv',hp',_,_⟩ := R.decode.next_valid_forced N.decode _ (F.oracle_correct lower hc) pi hv hp (least pi hv hs)
      have hsum := F.pairResults_bound lower hc nodup pi hv
      have hcost : (F.childResult lower pi none).calls + ((F.pairResults lower pi).map fun q => q.2.calls).sum ≤
        (1+(R.decode.pairs N.decode).length)*k := by
        rw [Nat.add_mul,Nat.one_mul]
        exact Nat.add_le_add hbase hsum
      change Result.calls (if R.decode.sameMatrix N.decode pi (F.cachedNext lower pi) then _ else _) ≤ _
      rw [he]
      by_cases hsame : R.decode.sameMatrix N.decode pi (R.decode.nextMatrix N.decode (F.oracle lower) pi) = true
      · simp only [hsame, ↓reduceIte,Nat.succ_mul]
        exact Nat.le_trans hcost (Nat.le_add_left _ _)
      · simp only [hsame, Bool.false_eq_true, ↓reduceIte,Nat.succ_mul]
        change (F.childResult lower pi none).calls + ((F.pairResults lower pi).map fun q => q.2.calls).sum + (F.runLower lower fuel (F.cachedNext lower pi)).calls ≤ _
        rw [he]
        have hr := ih _ hv' hp'
        exact Nat.le_trans (Nat.add_le_add hcost hr) (Nat.le_of_eq (Nat.add_comm _ _))
    · have hq : (F.childResult lower pi none).answer ≠ true := h
      simp only [hq, Nat.succ_mul]
      exact Nat.le_trans hb (Nat.le_add_left _ _)

/-- The actual accumulated lower-level call counter has degree eight in the
    number of variables. This is a query-count theorem, not a time theorem. -/
theorem solveLower_bound (lower : F.Lower) (hc : F.Correct lower)
    (least : ∀ pi, R.decode.Valid N.decode pi → (R.decode.relaxed N.decode pi).Sat → R.decode.LeastAttained N.decode pi)
    (nodup : ∀ pi test, (F.child pi test).displays.Nodup) :
    (F.solveLower lower).calls ≤
      (N.base.varEnum.length+1)*(1+N.base.varEnum.length*N.base.varEnum.length)*childBound N.base.varEnum.length := by
  have h := F.runLower_bound lower hc least nodup ((R.decode.selectedEnum N.decode).length+1) _ (R.decode.singleton_valid N.decode) (R.decode.singleton_forced N.decode)
  unfold solveLower
  rw [R.decode.pairs_length N.decode] at h
  have hr : (R.decode.selectedEnum N.decode).length ≤ N.base.varEnum.length := List.length_filterMap_le _ _
  apply Nat.le_trans h
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.add_le_add_right hr 1) (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul hr hr) 1) (Nat.le_refl _))

end WindowFamily
end EncodedScope
end NspFormalization.ParentSearch
