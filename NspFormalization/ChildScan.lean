import NspFormalization.ChildContraction

namespace NspFormalization.RowSearch

universe b w

namespace Family
variable {B : Type b} {W : Type w} (F : Family B W) [DecidableEq B]

def missing (D : List B) : List B := F.active.filter fun x => decide (x ∉ D)

theorem mem_missing (D : List B) (x : B) : x ∈ F.missing D ↔ x ∈ F.active ∧ x ∉ D := by
  simp [missing,List.mem_filter]

theorem missing_eq_filter {E D : List B} (h : E ⊆ D) :
    F.missing D = (F.missing E).filter (fun x => decide (x ∉ D)) := by
  unfold missing
  rw [List.filter_filter]
  congr 1
  funext x
  by_cases he : x ∈ E <;> by_cases hd : x ∈ D <;> simp_all
  exact (hd (h he)).elim

theorem missing_mono {E D : List B} (h : E ⊆ D) : (F.missing D).length ≤ (F.missing E).length := by
  rw [F.missing_eq_filter h]
  exact List.length_filter_le _ _

theorem missing_strict {E D : List B} (h : E ⊆ D) (x : B) (hx : x ∈ F.active) (hd : x ∈ D) (he : x ∉ E) :
    (F.missing D).length < (F.missing E).length := by
  have hm := F.missing_mono h
  apply lt_of_le_of_ne hm
  intro heq
  rw [F.missing_eq_filter h] at heq
  have hp := List.length_filter_eq_length_iff.mp heq x ((F.mem_missing E x).mpr ⟨hx,he⟩)
  exact (of_decide_eq_true hp) hd

/-- One step of graph exploration, using only the already computed rows. -/
def extra (T : Table B) (D : List B) : List B := (F.missing D).filter fun y =>
  D.any fun x => decide (y ∈ (T x).getD [])

theorem mem_extra (T : Table B) (D : List B) (y : B) : y ∈ F.extra T D ↔
    (y ∈ F.active ∧ y ∉ D) ∧ ∃ x ∈ D, y ∈ (T x).getD [] := by
  simp [extra,List.mem_filter,F.mem_missing,List.any_eq_true]

def successorsClosed (_F : Family B W) (T : Table B) (D : List B) : Prop := ∀ x ∈ D, (T x).getD [] ⊆ D

omit [DecidableEq B] in
theorem successor_active (T : Table B) (ht : F.TableCorrect T) (x : B) (hx : x ∈ F.active) :
    (T x).getD [] ⊆ F.active := by
  have h := ht x hx
  cases he : T x with
  | none => simp
  | some C =>
    rw [he] at h
    intro y hy
    exact ((F.targets_iff x hx y).mp (h.1 (by simpa [he] using hy))).1

theorem extra_empty_closed (T : Table B) (ht : F.TableCorrect T) (D : List B)
    (hD : D ⊆ F.active) (he : F.extra T D = []) : F.successorsClosed T D := by
  intro x hx y hy
  by_contra hn
  have hh := (F.mem_extra T D y).mpr ⟨⟨F.successor_active T ht x (hD hx) hy,hn⟩,x,hx,hy⟩
  simp [he] at hh

theorem extra_subset (T : Table B) {D E : List B} (h : D ⊆ E) (he : F.successorsClosed T E) : F.extra T D ⊆ E := by
  intro y hy
  obtain ⟨_,x,hx,hy'⟩ := (F.mem_extra T D y).mp hy
  exact he x (h hx) hy'

theorem append_extra_active (T : Table B) {D : List B} (hD : D ⊆ F.active) : D++F.extra T D ⊆ F.active := by
  intro x hx
  exact (List.mem_append.mp hx).elim (fun h => hD h) (fun h => ((F.mem_extra T D x).mp h).1.1)

/-- A bounded forward-closure computation. Each nonempty expansion strictly
    decreases the number of unvisited entries in the active enumeration. -/
def close (T : Table B) : Nat → List B → List B
  | 0,D => D
  | n+1,D => let E := F.extra T D
    if E.isEmpty then D else close T n (D++E)

theorem close_contains (T : Table B) (n : Nat) (D : List B) : D ⊆ F.close T n D := by
  induction n generalizing D with
  | zero => exact fun _ h => h
  | succ n ih =>
    by_cases h : (F.extra T D).isEmpty = true
    · simp [close,h]
    · simp only [close,h]
      exact fun _ hx => ih _ (List.mem_append.mpr (Or.inl hx))

theorem close_active (T : Table B) (n : Nat) (D : List B) (hD : D ⊆ F.active) : F.close T n D ⊆ F.active := by
  induction n generalizing D with
  | zero => exact hD
  | succ n ih =>
    by_cases h : (F.extra T D).isEmpty = true
    · simpa [close,h] using hD
    · simpa [close,h] using ih _ (F.append_extra_active T hD)

theorem close_minimal (T : Table B) (n : Nat) (D E : List B) (h : D ⊆ E)
    (he : F.successorsClosed T E) : F.close T n D ⊆ E := by
  induction n generalizing D with
  | zero => exact h
  | succ n ih =>
    by_cases hh : (F.extra T D).isEmpty = true
    · simpa [close,hh] using h
    · simp only [close,hh]
      apply ih
      intro x hx
      exact (List.mem_append.mp hx).elim (fun h' => h h') (fun h' => F.extra_subset T h he h')

theorem close_stable (T : Table B) (ht : F.TableCorrect T) (n : Nat) (D : List B)
    (hD : D ⊆ F.active) (hn : (F.missing D).length < n) : F.successorsClosed T (F.close T n D) := by
  induction n generalizing D with
  | zero => omega
  | succ n ih =>
    by_cases h : (F.extra T D).isEmpty = true
    · simpa [close,h] using F.extra_empty_closed T ht D hD (List.isEmpty_iff.mp h)
    · have hne : F.extra T D ≠ [] := fun he => h (List.isEmpty_iff.mpr he)
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
      have hm := (F.mem_extra T D x).mp hx
      have hd := F.missing_strict (E:=D) (D:=D++F.extra T D) (fun _ hz => List.mem_append.mpr (Or.inl hz))
        x hm.1.1 (List.mem_append.mpr (Or.inr hx)) hm.1.2
      have hn' : (F.missing (D++F.extra T D)).length < n := by omega
      simpa [close,h] using ih _ (F.append_extra_active T hD) hn'

def reach (T : Table B) (x : B) : List B := F.close T (F.active.length+1) [x]

theorem reach_spec (T : Table B) (ht : F.TableCorrect T) (x : B) (hx : x ∈ F.active) :
    x ∈ F.reach T x ∧ F.reach T x ⊆ F.active ∧ F.successorsClosed T (F.reach T x) := by
  have h : [x] ⊆ F.active := by simpa using hx
  exact ⟨F.close_contains T _ [x] (by simp),F.close_active T _ [x] h,
    F.close_stable T ht _ [x] h (Nat.lt_succ_of_le (List.length_filter_le _ _))⟩

omit [DecidableEq B] in
theorem closed_successors {T : Table B} {D : List B} (h : F.Closed T D) : F.successorsClosed T D := by
  intro x hx y hy
  obtain ⟨C,hC,hsub⟩ := h.2 x hx
  exact hsub (by simpa [hC] using hy)

def candidates (T : Table B) : List (List B) := F.active.filterMap fun x =>
  let D := F.reach T x
  if D.all (fun y => (T y).isSome) then some D else none

theorem candidate_closed (T : Table B) (ht : F.TableCorrect T) {D : List B} (h : D ∈ F.candidates T) :
    D ≠ [] ∧ F.Closed T D := by
  obtain ⟨x,hx,hD⟩ := List.mem_filterMap.mp h
  dsimp only at hD
  split at hD
  next hall =>
    obtain rfl := Option.some.inj hD
    obtain ⟨hx',ha,hc⟩ := F.reach_spec T ht x hx
    refine ⟨(by intro he; simp [he] at hx'),⟨ha,?_⟩⟩
    intro y hy
    have hp := List.all_eq_true.mp hall y hy
    cases he : T y with
    | none => simp [he] at hp
    | some C => exact ⟨C,rfl,by simpa [he] using hc y hy⟩
  next => contradiction

theorem candidate_inside (T : Table B) {D : List B} (hD : F.Closed T D) (hne : D ≠ []) :
    ∃ C ∈ F.candidates T, C ⊆ D := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
  have hsub : F.reach T x ⊆ D := F.close_minimal T _ [x] D (by simpa using hx) (F.closed_successors hD)
  have hall : (F.reach T x).all (fun y => (T y).isSome) = true := by
    apply List.all_eq_true.mpr
    intro y hy
    obtain ⟨C,hC,_⟩ := hD.2 y (hsub hy)
    simp [hC]
  exact ⟨F.reach T x,List.mem_filterMap.mpr ⟨x,hD.1 hx,by simp [hall]⟩,hsub⟩

/-- Select the closed passing candidate with maximal number of unvisited
    vertices, i.e. minimal covered size (even with repeated enumeration). -/
def best : List (List B) → Option (List B)
  | [] => none
  | D::Ds => match best Ds with
    | none => some D
    | some E => if (F.missing E).length ≤ (F.missing D).length then some D else some E

theorem best_spec (Ds : List (List B)) : match F.best Ds with
    | none => Ds = []
    | some D => D ∈ Ds ∧ ∀ E ∈ Ds, (F.missing E).length ≤ (F.missing D).length := by
  induction Ds with
  | nil => rfl
  | cons D Ds ih =>
    cases he : F.best Ds with
    | none =>
      rw [he] at ih
      subst Ds
      simp [best]
    | some E =>
      rw [he] at ih
      by_cases hh : (F.missing E).length ≤ (F.missing D).length
      · simp only [best,he,hh,↓reduceIte]
        exact ⟨List.mem_cons_self,fun C hc => (List.mem_cons.mp hc).elim (fun h => h ▸ Nat.le_refl _) (fun h => Nat.le_trans (ih.2 C h) hh)⟩
      · simp only [best,he,hh]
        exact ⟨List.mem_cons_of_mem _ ih.1,fun C hc => (List.mem_cons.mp hc).elim
          (fun h => h ▸ Nat.le_of_lt (Nat.lt_of_not_ge hh)) (fun h => ih.2 C h)⟩

theorem best_minimal (T : Table B) (ht : F.TableCorrect T) {D : List B} (h : F.best (F.candidates T) = some D) :
    D ≠ [] ∧ F.Closed T D ∧ ∀ E : List B, E ≠ [] → F.Closed T E → E ⊆ D → D ⊆ E := by
  have hs := F.best_spec (F.candidates T)
  rw [h] at hs
  obtain ⟨hne,hD⟩ := F.candidate_closed T ht hs.1
  refine ⟨hne,hD,?_⟩
  intro E he hec hsub x hx
  by_contra hn
  obtain ⟨C,hC,hCE⟩ := F.candidate_inside T hec he
  have hm := F.missing_mono hCE
  have hh := F.missing_strict hsub x (hD.1 hx) hx hn
  have hb := hs.2 C hC
  omega

inductive ScanResult (B : Type b) where
  | done
  | reject
  | remove (x : B)
  | merge (D : List B)
  deriving Repr

def scan (T : Table B) : ScanResult B :=
  if F.active.isEmpty then .done else
  match F.active.find? (fun x => decide (T x = some [])) with
  | some x => .remove x
  | none => match F.best (F.candidates T) with
    | none => .reject
    | some D => .merge D

def ScanCorrect (r : ScanResult B) : Prop := match r with
  | .done => F.active = []
  | .reject => ¬ ∃ a : W, F.full a
  | .remove x => x ∈ F.active ∧ (F.row x).Certified []
  | .merge D => D ⊆ F.active ∧ (∃ x ∈ D, ∃ y ∈ D, x ≠ y) ∧
      ∀ a : W, F.full a → ∀ x ∈ D, ∀ y ∈ D, (F.row x).sign a y = .eq

theorem scan_correct (T : Table B) (ht : F.TableCorrect T)
    (combine : ∀ x ∈ F.active, (F.row x).Combination) : F.ScanCorrect (F.scan T) := by
  by_cases h : F.active.isEmpty = true
  · simpa [scan,h,ScanCorrect] using List.isEmpty_iff.mp h
  · cases he : F.active.find? (fun x => decide (T x = some [])) with
    | some x =>
      have hx := List.mem_of_find?_eq_some he
      have hT : T x = some [] := of_decide_eq_true (List.find?_some (p:=fun z : B => decide (T z = some [])) he)
      have hc := ht x hx
      rw [hT] at hc
      simpa [scan,h,he,ScanCorrect] using And.intro hx hc
    | none =>
      have hnone : ∀ x ∈ F.active, T x ≠ some [] := by
        intro x hx hT
        have hn := List.find?_eq_none.mp he x hx
        simp [hT] at hn
      cases hb : F.best (F.candidates T) with
      | none =>
        have hs := F.best_spec (F.candidates T)
        rw [hb] at hs
        have hn : ∀ D : List B, D ≠ [] → ¬ F.Closed T D := by
          intro D hD hcl
          obtain ⟨C,hC,_⟩ := F.candidate_inside T hcl hD
          simp [hs] at hC
        simpa [scan,h,he,hb,ScanCorrect] using F.no_closed_unsat T ht (fun h' => h (List.isEmpty_iff.mpr h')) hn
      | some D =>
        obtain ⟨hne,hD,hmin⟩ := F.best_minimal T ht hb
        obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨C,hC,hsub⟩ := hD.2 x hx
        have hneC : C ≠ [] := fun hh => hnone x (hD.1 hx) (hh ▸ hC)
        obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ hneC
        have hc := ht x (hD.1 hx)
        rw [hC] at hc
        have hxy := ((F.targets_iff x (hD.1 hx) y).mp (hc.1 hy)).2.symm
        have hres : D ⊆ F.active ∧ (∃ x ∈ D, ∃ y ∈ D, x ≠ y) ∧
          ∀ a : W, F.full a → ∀ x ∈ D, ∀ y ∈ D, (F.row x).sign a y = .eq :=
          ⟨hD.1,⟨x,hx,y,hsub hy,hxy⟩,fun _ ha => F.minimal_closed_tied T ht combine hD hne hmin ha⟩
        simpa [scan,h,he,hb,ScanCorrect] using hres

end Family
end NspFormalization.RowSearch
