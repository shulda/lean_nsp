import NspFormalization.FiniteCSPPackedTables

namespace NspFormalization.FiniteCSPPackedLists

open FiniteCSPThreeMinimal

universe u v w
variable {A : Type u} {V : Type v} {K : Type w}

/-- An explicit row lists the variable-value entries of its assignment. -/
abbrev Row (V : Type v) (A : Type u) := List (V × A)

/-- Retain the scope even when support deletion empties the table. -/
abbrev Entry (V : Type v) (A : Type u) := List V × List (Row V A)

abbrev Bank (V : Type v) (A : Type u) := List (Entry V A)

variable [DecidableEq V] [DecidableEq A] {scope : K → Finset V}

def compatible (x y : V × A) : Bool := if decide (x.1 = y.1) then decide (x.2 = y.2) else true

def agree (r s : Row V A) : Bool := r.all fun x => s.all (compatible x)

def supported (bank : Bank V A) (r : Row V A) : Bool :=
  bank.all fun t => t.2.any (agree r)

/-- A list representation of the simultaneous packed table pass. -/
def pass (bank : Bank V A) : Bank V A :=
  bank.map fun t => (t.1, t.2.filter (supported bank))

def run (fuel : Nat) (bank : Bank V A) : Bank V A := pass^[fuel] bank

/-- The deletion budget counts the explicit rows in the materialized bank. -/
def mass (bank : Bank V A) : Nat := (bank.flatMap Prod.snd).length

omit [DecidableEq V] [DecidableEq A] in
@[simp] theorem mass_cons (e : Entry V A) (bank : Bank V A) :
    mass (e :: bank) = e.2.length + mass bank := by
  simp [mass]

omit [DecidableEq V] [DecidableEq A] in
private theorem filter_eq_or_mass_lt (keep : Row V A → Bool) (bank : Bank V A) :
    bank.map (fun t => (t.1, t.2.filter keep)) = bank ∨
    mass (bank.map (fun t => (t.1, t.2.filter keep))) < mass bank := by
  induction bank with
  | nil => exact Or.inl rfl
  | cons e bank ih =>
      have hn := List.length_filter_le keep e.2
      obtain hf | hl := ih
      · by_cases he : (e.2.filter keep).length = e.2.length
        · left
          simp [hf, List.Sublist.eq_of_length List.filter_sublist he]
        · right
          simp only [List.map_cons, mass_cons, hf]
          omega
      · right
        simp only [List.map_cons, mass_cons]
        omega

theorem pass_eq_or_mass_lt (bank : Bank V A) :
    pass bank = bank ∨ mass (pass bank) < mass bank :=
  filter_eq_or_mass_lt (supported bank) bank

theorem run_of_fixed {bank : Bank V A} (hbank : pass bank = bank) (fuel : Nat) : run fuel bank = bank := by
  unfold run
  induction fuel with
  | zero => rfl
  | succ fuel ih => rw [Function.iterate_succ_apply, hbank, ih]

theorem run_fixed (fuel : Nat) (bank : Bank V A) (h : mass bank ≤ fuel) :
    pass (run fuel bank) = run fuel bank := by
  induction fuel generalizing bank with
  | zero =>
      obtain hf | hl := pass_eq_or_mass_lt bank
      · exact hf
      · omega
  | succ fuel ih =>
      obtain hf | hl := pass_eq_or_mass_lt bank
      · simpa only [run_of_fixed hf] using hf
      · change pass (pass^[fuel + 1] bank) = pass^[fuel + 1] bank
        rw [Function.iterate_succ_apply]
        exact ih (pass bank) (by omega)

/-- The input already contains the unrestricted small-scope tables. -/
def normalize (bank : Bank V A) : Bank V A := run (mass bank) bank

/-- A concrete row contains precisely the graph of its sorted tuple. -/
def RowModels {s : Finset V} (a : Tuple A s) (r : Row V A) : Prop :=
  ∀ x y, (x, y) ∈ r ↔ ∃ h : x ∈ s, a ⟨x, h⟩ = y

def TableModels {s : Finset V} (rows : Finset (Tuple A s)) (e : Entry V A) : Prop :=
  e.1.toFinset = s ∧
  (∀ a ∈ rows, ∃ r ∈ e.2, RowModels a r) ∧
  (∀ r ∈ e.2, ∃ a ∈ rows, RowModels a r)

/-- Match every table of the specification and every concrete table.
Duplicate scopes need not have the same tables before support closure. -/
def BankModels (rows : Tables A scope) (bank : Bank V A) : Prop :=
  (∀ k, ∃ t ∈ bank, TableModels (rows k) t) ∧
  (∀ t ∈ bank, ∃ k, TableModels (rows k) t)

/-- The sorted comparison and the raw comparison inspect the same shared variables. -/
theorem agree_iff {s t : Finset V} {a : Tuple A s} {b : Tuple A t} {r q : Row V A}
    (hr : RowModels a r) (hq : RowModels b q) :
    agree r q = true ↔ Agrees a b := by
  simp only [agree, List.all_eq_true, compatible]
  constructor
  · intro h x
    have hs := (Finset.mem_inter.mp x.property).1
    have ht := (Finset.mem_inter.mp x.property).2
    have h' := h _ ((hr x.val (a ⟨x.val, hs⟩)).2 ⟨hs, rfl⟩)
      _ ((hq x.val (b ⟨x.val, ht⟩)).2 ⟨ht, rfl⟩)
    simpa using h'
  · intro h x hx y hy
    obtain ⟨v, av⟩ := x
    obtain ⟨w, bv⟩ := y
    by_cases hEq : v = w
    · subst w
      obtain ⟨hs, ha⟩ := (hr v av).1 hx
      obtain ⟨ht, hb⟩ := (hq v bv).1 hy
      simpa [← ha, ← hb] using h.eq_on hs ht
    · simp [hEq]

theorem supported_iff {rows : Tables A scope} {bank : Bank V A} {s : Finset V}
    {a : Tuple A s} {r : Row V A} (hbank : BankModels rows bank) (hr : RowModels a r) :
    supported bank r = true ↔ Partial rows a := by
  simp only [supported, List.all_eq_true, List.any_eq_true]
  constructor
  · intro h k
    obtain ⟨e, he, hm⟩ := hbank.1 k
    obtain ⟨q, hq, hag⟩ := h e he
    obtain ⟨b, hb, hmq⟩ := hm.2.2 q hq
    exact ⟨b, hb, (agree_iff hr hmq).1 hag⟩
  · intro h e he
    obtain ⟨k, hm⟩ := hbank.2 e he
    obtain ⟨b, hb, hag⟩ := h k
    obtain ⟨q, hq, hmq⟩ := hm.2.1 b hb
    exact ⟨q, hq, (agree_iff hr hmq).2 hag⟩

variable [DecidableEq K] [Fintype K]

private theorem filter_models {rows : Tables A scope} {bank : Bank V A} {k : K} {e : Entry V A}
    (hbank : BankModels rows bank) (hm : TableModels (rows k) e) :
    TableModels (FiniteCSPThreeMinimal.pass rows k) (e.1, e.2.filter (supported bank)) := by
  refine ⟨hm.1, ?_, ?_⟩
  · intro a ha
    obtain ⟨ha', hap⟩ := mem_pass.mp ha
    obtain ⟨r, hr, hmr⟩ := hm.2.1 a ha'
    exact ⟨r, List.mem_filter.mpr ⟨hr, (supported_iff hbank hmr).2 hap⟩, hmr⟩
  · intro r hr
    obtain ⟨hr', hsup⟩ := List.mem_filter.mp hr
    obtain ⟨a, ha, hmr⟩ := hm.2.2 r hr'
    exact ⟨a, mem_pass.mpr ⟨ha, (supported_iff hbank hmr).1 hsup⟩, hmr⟩

theorem pass_models {rows : Tables A scope} {bank : Bank V A} (hbank : BankModels rows bank) :
    BankModels (FiniteCSPThreeMinimal.pass rows) (pass bank) := by
  constructor
  · intro k
    obtain ⟨e, he, hm⟩ := hbank.1 k
    exact ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, filter_models hbank hm⟩
  · intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    obtain ⟨k, hm⟩ := hbank.2 t ht
    exact ⟨k, filter_models hbank hm⟩

theorem pass_refines {bank : Bank V A} {packed : FiniteCSPPackedTables.Bank A scope}
    (hbank : BankModels (FiniteCSPPackedTables.tables packed) bank) :
    BankModels (FiniteCSPPackedTables.tables (FiniteCSPPackedTables.pass packed)) (pass bank) := by
  rw [FiniteCSPPackedTables.tables_pass]
  exact pass_models hbank

theorem run_refines (fuel : Nat) {bank : Bank V A} {packed : FiniteCSPPackedTables.Bank A scope}
    (hbank : BankModels (FiniteCSPPackedTables.tables packed) bank) :
    BankModels (FiniteCSPPackedTables.tables (FiniteCSPPackedTables.run fuel packed)) (run fuel bank) := by
  induction fuel generalizing bank packed with
  | zero => exact hbank
  | succ n ih =>
      rw [run, Function.iterate_succ_apply, FiniteCSPPackedTables.run]
      exact ih (pass_refines hbank)

omit [DecidableEq K] [Fintype K] in
private theorem supported_of_fixed {rows : Tables A scope} {bank : Bank V A}
    (hbank : BankModels rows bank) (hf : pass bank = bank) : Supported rows := by
  have hmap : bank.map (fun t => (t.1, t.2.filter (supported bank))) = bank.map id := by
    simpa [pass] using hf
  intro k a ha
  obtain ⟨e, he, hm⟩ := hbank.1 k
  obtain ⟨r, hr, hmr⟩ := hm.2.1 a ha
  have he' : (e.1, e.2.filter (supported bank)) = e := List.map_inj_left.mp hmap e he
  have hfil : e.2.filter (supported bank) = e.2 := congrArg Prod.snd he'
  exact (supported_iff hbank hmr).1 (List.filter_eq_self.mp hfil r hr)

private theorem propagate_add (n m : Nat) (rows : Tables A scope) :
    propagate (n + m) rows = propagate m (propagate n rows) := by
  induction n generalizing rows with
  | zero => simp only [Nat.zero_add, propagate]
  | succ n ih => rw [Nat.succ_add, propagate, propagate, ih]

private theorem propagate_eq_of_fixed (m n : Nat) (rows : Tables A scope)
    (hm : FiniteCSPThreeMinimal.pass (propagate m rows) = propagate m rows)
    (hn : FiniteCSPThreeMinimal.pass (propagate n rows) = propagate n rows) :
    propagate m rows = propagate n rows := by
  by_cases h : m ≤ n
  · calc
      propagate m rows = propagate (n - m) (propagate m rows) := (propagate_of_fixed hm _).symm
      _ = propagate (m + (n - m)) rows := (propagate_add _ _ _).symm
      _ = propagate n rows := by rw [Nat.add_sub_of_le h]
  · calc
      propagate m rows = propagate (n + (m - n)) rows := by rw [Nat.add_sub_of_le (by omega : n ≤ m)]
      _ = propagate (m - n) (propagate n rows) := propagate_add _ _ _
      _ = propagate n rows := propagate_of_fixed hn _

variable [Fintype A] [Fintype V]

/-- The explicit row count need not coincide with the dependent table mass.
Even with duplicate rows, the two runs have the same stabilized table semantics. -/
theorem normalize_refines {rows : Tables A scope} {bank : Bank V A}
    (hbank : BankModels (addSmall rows) bank) :
    BankModels (FiniteCSPPackedTables.tables (FiniteCSPPackedTables.normalize rows)) (normalize bank) := by
  let init := addSmall rows
  let final := normalize bank
  have hp : BankModels (FiniteCSPPackedTables.tables (FiniteCSPPackedTables.pack init)) bank := by
    rw [FiniteCSPPackedTables.tables_pack]
    exact hbank
  have hs := run_refines (mass bank) hp
  rw [FiniteCSPPackedTables.tables_run, FiniteCSPPackedTables.tables_pack] at hs
  change BankModels (propagate (mass bank) init) final at hs
  have hf : pass final = final := run_fixed (mass bank) bank (Nat.le_refl _)
  have hfixed := (pass_eq_iff _).2 (supported_of_fixed hs hf)
  have hcorrect := propagate_eq_of_fixed (mass bank) (FiniteCSPThreeMinimal.mass init) init hfixed
    (propagate_fixed _ _ (Nat.le_refl _))
  rw [hcorrect] at hs
  rw [FiniteCSPPackedTables.tables_normalize]
  exact hs

end NspFormalization.FiniteCSPPackedLists
