import NspFormalization.WeakRowOracle

namespace NspFormalization.RowSearch

universe b w

/-- The scan works with a fixed global child partition and a fixed active
    set of blocks. The actual values in a full witness form a total preorder. -/
structure Family (B : Type b) (W : Type w) where
  active : List B
  row : B → Row B W
  full : W → Prop
  le : W → B → B → Prop
  le_refl : ∀ a x, le a x x
  le_trans : ∀ a x y z, le a x y → le a y z → le a x z
  le_total : ∀ a x y, le a x y ∨ le a y x
  targets_iff : ∀ x ∈ active, ∀ y, y ∈ (row x).targets ↔ y ∈ active ∧ y ≠ x
  sign_weak : ∀ x a y, (row x).sign a y ≠ .gt ↔ le a x y
  sign_tie : ∀ x a y, (row x).sign a y = .eq ↔ le a x y ∧ le a y x
  full_base : ∀ a, full a → ∀ x ∈ active, (row x).base a
  full_list : ∀ a, full a → ∀ x ∈ active, ∀ y ∈ (row x).targets, (row x).rowList y a

namespace Family
variable {B : Type b} {W : Type w} (F : Family B W)

abbrev Table (B : Type b) := B → Option (List B)

def TableCorrect (T : Table B) : Prop := ∀ x ∈ F.active,
  match T x with
  | none => ¬ ∃ a : W, (F.row x).Weak a
  | some C => (F.row x).Certified C

/-- Every block has a passing row and all its certified ties stay in the set. -/
def Closed (T : Table B) (D : List B) : Prop := D ⊆ F.active ∧
  ∀ x ∈ D, ∃ C, T x = some C ∧ C ⊆ D

def Minimum (a : W) (D : List B) (x : B) : Prop := x ∈ D ∧ ∀ y ∈ D, F.le a x y

theorem exists_minimum (a : W) (D : List B) (hne : D ≠ []) : ∃ x, F.Minimum a D x := by
  induction D with
  | nil => contradiction
  | cons x xs ih =>
    by_cases he : xs = []
    · subst xs
      exact ⟨x,by simp [Minimum,F.le_refl]⟩
    · obtain ⟨y,hy,hmin⟩ := ih he
      rcases F.le_total a x y with hxy | hyx
      · refine ⟨x,List.mem_cons_self,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact F.le_refl _ _
        · exact F.le_trans _ _ _ _ hxy (hmin z hz)
      · refine ⟨y,List.mem_cons_of_mem _ hy,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hyx
        · exact hmin z hz

/-- In a full witness, a minimal active block has a weak row, and every
    certified tie of that row is again minimal. -/
theorem full_minimum_closed (T : Table B) (ht : F.TableCorrect T)
    {a : W} (ha : F.full a) {x : B} (hx : F.Minimum a F.active x) :
    ∃ C, T x = some C ∧ ∀ y ∈ C, F.Minimum a F.active y := by
  have hw : (F.row x).Weak a := ⟨F.full_base a ha x hx.1,by
    intro y hy
    exact ⟨F.full_list a ha x hx.1 y hy,(F.sign_weak x a y).mpr (hx.2 y ((F.targets_iff x hx.1 y).mp hy).1)⟩⟩
  have h := ht x hx.1
  cases he : T x with
  | none => rw [he] at h; exact (h ⟨a,hw⟩).elim
  | some C =>
    rw [he] at h
    refine ⟨C,rfl,?_⟩
    intro y hy
    exact ⟨((F.targets_iff x hx.1 y).mp (h.1 hy)).1,fun z hz =>
      F.le_trans _ _ _ _ ((F.sign_tie x a y).mp (h.2.1 a hw y hy)).2 (hx.2 z hz)⟩

/-- This is the actual contraction argument. At a minimum of any closed
    passing set in a full witness, the exact weak row can be combined with
    that witness. If a certified tie were strict, the combined witness would
    contradict the forced-tie certificate. -/
theorem closed_minimum_closed (T : Table B) (ht : F.TableCorrect T)
    (combine : ∀ x ∈ F.active, (F.row x).Combination)
    {D : List B} (hD : F.Closed T D) {a : W} (ha : F.full a)
    {x : B} (hx : F.Minimum a D x) :
    ∃ C, T x = some C ∧ ∀ y ∈ C, F.Minimum a D y := by
  have hxa := hD.1 hx.1
  obtain ⟨C,hC,hsub⟩ := hD.2 x hx.1
  have hc := ht x hxa
  rw [hC] at hc
  obtain ⟨d,hd,hexact⟩ := hc.2.2
  obtain ⟨z,hz,hcombine⟩ := combine x hxa d a hd.1 (F.full_base a ha x hxa)
  have hw : (F.row x).Weak z := by
    refine ⟨hz,?_⟩
    intro y hy
    have h := hcombine y hy
    refine ⟨h.2 (Or.inl ⟨(hd.2 y hy).1,F.full_list a ha x hxa y hy⟩),?_⟩
    rw [h.1]
    by_cases he : (F.row x).sign d y = .eq
    · simp only [he,↓reduceIte]
      exact (F.sign_weak x a y).mpr (hx.2 y (hsub ((hexact y hy).mp he)))
    · simpa [he] using (hd.2 y hy).2
  refine ⟨C,hC,?_⟩
  intro y hy
  have h := (hcombine y (hc.1 hy)).1
  simp only [(hexact y (hc.1 hy)).mpr hy,↓reduceIte,hc.2.1 z hw y hy] at h
  have hyx := ((F.sign_tie x a y).mp h.symm).2
  exact ⟨hsub hy,fun t ht' => F.le_trans _ _ _ _ hyx (hx.2 t ht')⟩

/-- A minimal nonempty closed passing set must be tied in every full witness.
    We use the set of its minima instead of a separate path induction. -/
theorem minimal_closed_tied (T : Table B) (ht : F.TableCorrect T)
    (combine : ∀ x ∈ F.active, (F.row x).Combination)
    {D : List B} (hD : F.Closed T D) (hne : D ≠ [])
    (hmin : ∀ E : List B, E ≠ [] → F.Closed T E → E ⊆ D → D ⊆ E)
    {a : W} (ha : F.full a) : ∀ x ∈ D, ∀ y ∈ D, (F.row x).sign a y = .eq := by
  classical
  let E := D.filter (fun x => decide (∀ y ∈ D, F.le a x y))
  have hE (x : B) : x ∈ E ↔ F.Minimum a D x := by simp [E,Minimum]
  obtain ⟨x,hx⟩ := F.exists_minimum a D hne
  have hneE : E ≠ [] := by intro h; have := (hE x).mpr hx; simp [h] at this
  have hsub : E ⊆ D := fun _ h => ((hE _).mp h).1
  have hclosed : F.Closed T E := by
    refine ⟨fun _ h => hD.1 (hsub h),?_⟩
    intro y hy
    obtain ⟨C,hC,hprop⟩ := F.closed_minimum_closed T ht combine hD ha ((hE y).mp hy)
    exact ⟨C,hC,fun t ht' => (hE t).mpr (hprop t ht')⟩
  have hall := hmin E hneE hclosed hsub
  intro y hy z hz
  exact (F.sign_tie y a z).mpr ⟨((hE y).mp (hall hy)).2 z hz,((hE z).mp (hall hz)).2 y hy⟩

/-- Failure to find a nonempty closed passing set rules out a full witness. -/
theorem no_closed_unsat (T : Table B) (ht : F.TableCorrect T) (hne : F.active ≠ [])
    (hno : ∀ D : List B, D ≠ [] → ¬ F.Closed T D) : ¬ ∃ a : W, F.full a := by
  classical
  rintro ⟨a,ha⟩
  let D := F.active.filter (fun x => decide (∀ y ∈ F.active, F.le a x y))
  have hD (x : B) : x ∈ D ↔ F.Minimum a F.active x := by simp [D,Minimum]
  obtain ⟨x,hx⟩ := F.exists_minimum a F.active hne
  apply hno D (by intro h; have := (hD x).mpr hx; simp [h] at this)
  refine ⟨fun x hx => ((hD x).mp hx).1,?_⟩
  intro y hy
  obtain ⟨C,hC,hprop⟩ := F.full_minimum_closed T ht ha ((hD y).mp hy)
  exact ⟨C,hC,fun z hz => (hD z).mpr (hprop z hz)⟩

end Family
end NspFormalization.RowSearch
