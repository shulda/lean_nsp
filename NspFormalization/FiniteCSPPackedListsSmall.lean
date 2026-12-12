import NspFormalization.FiniteCSPPackedLists

namespace NspFormalization.FiniteCSPPackedLists

open FiniteCSPThreeMinimal

universe u v w
variable {A : Type u} {V : Type v} {K : Type w}

def optionVars (vars : List V) : List (Option V) := none :: vars.map some

def indices (vars : List V) : List (SmallIndex V) :=
  (optionVars vars).product ((optionVars vars).product (optionVars vars))

def smallVars (i : SmallIndex V) : List V :=
  i.1.toList ++ i.2.1.toList ++ i.2.2.toList

def tagged (x : Option V) (a : A) : Row V A := x.toList.map fun v => (v, a)

def smallRow (i : SmallIndex V) (a : A × A × A) : Row V A :=
  tagged i.1 a.1 ++ tagged i.2.1 a.2.1 ++ tagged i.2.2 a.2.2

variable [DecidableEq V] [DecidableEq A] {scope : K → Finset V}

/-- Enumerate the unrestricted assignments, identifying repetitions of the same variable. -/
def smallEntry (alphabet : List A) (i : SmallIndex V) : Entry V A :=
  (smallVars i, ((alphabet.product (alphabet.product alphabet)).map (smallRow i)).filter fun r => agree r r)

def augment (alphabet : List A) (vars : List V) (bank : Bank V A) : Bank V A :=
  bank ++ (indices vars).map (smallEntry alphabet)

def normalizeWithSmall (alphabet : List A) (vars : List V) (bank : Bank V A) : Bank V A :=
  normalize (augment alphabet vars bank)

omit [DecidableEq V] [DecidableEq A] in
private theorem index_mem {vars : List V} (hvars : ∀ v, v ∈ vars) (i : SmallIndex V) :
    i ∈ indices vars := by
  have h (x : Option V) : x ∈ optionVars vars := by
    cases x <;> simp [optionVars, hvars]
  exact List.mem_product.mpr ⟨h i.1, List.mem_product.mpr ⟨h i.2.1, h i.2.2⟩⟩

omit [DecidableEq A] in
private theorem mem_smallScope_iff {i : SmallIndex V} {x : V} :
    x ∈ smallScope i ↔ x ∈ smallVars i := List.mem_toFinset

omit [DecidableEq V] [DecidableEq A] in
private theorem mem_smallRow_iff {i : SmallIndex V} {t : A × A × A} {x : V} {a : A} :
    (x, a) ∈ smallRow i t ↔ (x ∈ i.1.toList ∧ a = t.1) ∨ (x ∈ i.2.1.toList ∧ a = t.2.1) ∨
      (x ∈ i.2.2.toList ∧ a = t.2.2) := by
  have h (o : Option V) (b : A) : (x, a) ∈ tagged o b ↔ x ∈ o.toList ∧ a = b := by
    cases o <;> simp [tagged]
  simp only [smallRow, List.mem_append, h, or_assoc]

omit [DecidableEq V] [DecidableEq A] in
private theorem smallRow_assign (i : SmallIndex V) (d : A) (a : V → A) :
    smallRow i (i.1.elim d a, i.2.1.elim d a, i.2.2.elim d a) = (smallVars i).map (fun v => (v, a v)) := by
  have h (o : Option V) : tagged o (o.elim d a) = o.toList.map (fun v => (v, a v)) := by
    cases o <;> rfl
  simp [smallRow, smallVars, h]

omit [DecidableEq A] in
private theorem smallRow_models_of_assign (d : A) (i : SmallIndex V) (a : Tuple A (smallScope i)) :
    let g (x : V) := if hx : x ∈ smallScope i then a ⟨x, hx⟩ else d
    RowModels a (smallRow i (i.1.elim d g, i.2.1.elim d g, i.2.2.elim d g)) := by
  dsimp only
  rw [smallRow_assign]
  intro x y
  constructor
  · intro hm
    obtain ⟨v, hv, he⟩ := List.mem_map.mp hm
    obtain rfl : v = x := congrArg Prod.fst he
    have hs := mem_smallScope_iff.mpr hv
    exact ⟨hs, by simpa [hs] using congrArg Prod.snd he⟩
  · rintro ⟨hs, rfl⟩
    exact List.mem_map.mpr ⟨x, mem_smallScope_iff.mp hs, by simp [hs]⟩

private theorem smallRow_models_of_agree {i : SmallIndex V} {t : A × A × A}
    (h : agree (smallRow i t) (smallRow i t) = true) :
    ∃ a : Tuple A (smallScope i), RowModels a (smallRow i t) := by
  have hall (x : smallScope i) : ∃ a, (x.val, a) ∈ smallRow i t := by
    have hx := mem_smallScope_iff.mp x.property
    simp only [smallVars, List.mem_append, or_assoc] at hx
    rcases hx with hx | hx | hx
    · exact ⟨t.1, mem_smallRow_iff.mpr (Or.inl ⟨hx, rfl⟩)⟩
    · exact ⟨t.2.1, mem_smallRow_iff.mpr (Or.inr (Or.inl ⟨hx, rfl⟩))⟩
    · exact ⟨t.2.2, mem_smallRow_iff.mpr (Or.inr (Or.inr ⟨hx, rfl⟩))⟩
  choose a ha using hall
  refine ⟨a, fun x y => ⟨?_, ?_⟩⟩
  · intro hm
    have hs : x ∈ smallScope i := by
      apply mem_smallScope_iff.mpr
      rcases mem_smallRow_iff.mp hm with hm | hm | hm <;> simp [smallVars, hm.1]
    have he := (List.all_eq_true.mp (List.all_eq_true.mp h _ (ha ⟨x, hs⟩))) _ hm
    exact ⟨hs, by simpa [compatible] using he⟩
  · rintro ⟨hs, rfl⟩
    exact ha ⟨x, hs⟩

variable [Fintype A] [Inhabited A]

private theorem smallEntry_models (alphabet : List A) (hA : ∀ a, a ∈ alphabet) (i : SmallIndex V) :
    TableModels (Finset.univ : Finset (Tuple A (smallScope i))) (smallEntry alphabet i) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a _
    let g (x : V) := if hx : x ∈ smallScope i then a ⟨x, hx⟩ else default
    let t := (i.1.elim default g, i.2.1.elim default g, i.2.2.elim default g)
    have hm : RowModels a (smallRow i t) := smallRow_models_of_assign default i a
    refine ⟨smallRow i t, List.mem_filter.mpr ⟨?_, (agree_iff hm hm).2 (fun _ => rfl)⟩, hm⟩
    exact List.mem_map.mpr ⟨t, List.mem_product.mpr ⟨hA _, List.mem_product.mpr ⟨hA _, hA _⟩⟩, rfl⟩
  · intro r hr
    obtain ⟨hr', h⟩ := List.mem_filter.mp hr
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨a, hm⟩ := smallRow_models_of_agree h
    exact ⟨a, Finset.mem_univ _, hm⟩

theorem augment_models (alphabet : List A) (hA : ∀ a, a ∈ alphabet)
    {vars : List V} (hvars : ∀ v, v ∈ vars) {rows : Tables A scope} {bank : Bank V A}
    (hbank : BankModels rows bank) : BankModels (addSmall rows) (augment alphabet vars bank) := by
  constructor
  · intro j
    cases j with
    | inl k =>
        obtain ⟨t, ht, hm⟩ := hbank.1 k
        exact ⟨t, List.mem_append.mpr (Or.inl ht), hm⟩
    | inr i =>
        exact ⟨smallEntry alphabet i,
          List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i, index_mem hvars i, rfl⟩)),
          smallEntry_models alphabet hA i⟩
  · intro t ht
    obtain ht | ht := List.mem_append.mp ht
    · obtain ⟨k, hm⟩ := hbank.2 t ht
      exact ⟨Sum.inl k, hm⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      exact ⟨Sum.inr i, smallEntry_models alphabet hA i⟩

variable [DecidableEq K] [Fintype K] [Fintype V]

/-- Full small-scope augmentation and propagation refine the dependent packed normalizer. -/
theorem normalizeWithSmall_refines (alphabet : List A) (hA : ∀ a, a ∈ alphabet)
    {vars : List V} (hvars : ∀ v, v ∈ vars) {rows : Tables A scope} {bank : Bank V A}
    (hbank : BankModels rows bank) :
    BankModels (FiniteCSPPackedTables.tables (FiniteCSPPackedTables.normalize rows))
      (normalizeWithSmall alphabet vars bank) :=
  normalize_refines (augment_models alphabet hA hvars hbank)

end NspFormalization.FiniteCSPPackedLists
