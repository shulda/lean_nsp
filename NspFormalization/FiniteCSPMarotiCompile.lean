import NspFormalization.FiniteCSPMarotiRows

namespace NspFormalization.FiniteCSPMarotiCompile

open Cslib.Logic FiniteCSPThreeMinimal FiniteCSPRetraction FiniteCSPMarotiRows
open scoped BigOperators

universe u v w i
variable {A : Type u} {V : Type v} {K : Type w} {scope : K → Finset V}
variable [DecidableEq A]
variable (D : V → Finset A) (rows : Tables A scope)

/-- Each row test is indexed by a row in the current domains. -/
abbrev RowKey := (k : K) × (restrictValues D rows k)

private theorem row_mem (key : RowKey D rows) : key.2.val ∈ rows key.1 :=
  (Finset.mem_filter.mp key.2.property).1

private theorem row_domain (key : RowKey D rows) (y : scope key.1) : key.2.val y ∈ D y.val :=
  (Finset.mem_filter.mp key.2.property).2 y

def rowEmbedding (key : RowKey D rows) : scope key.1 ↪ Expanded D where
  toFun y := ⟨y.val,⟨key.2.val y,row_domain D rows key y⟩⟩
  inj' _ _ h := Subtype.ext (congrArg Sigma.fst h)

def rowScope (key : RowKey D rows) : Finset (Expanded D) :=
  (scope key.1).attach.map (rowEmbedding D rows key)

private def originalIndex (key : RowKey D rows) (z : rowScope D rows key) : scope key.1 :=
  ⟨z.val.1,by
    obtain ⟨y,_,he⟩ := Finset.mem_map.mp z.property
    exact congrArg Sigma.fst he ▸ y.property⟩

private theorem rowEmbedding_originalIndex (key : RowKey D rows) (z : rowScope D rows key) :
    rowEmbedding D rows key (originalIndex D rows key z) = z.val := by
  obtain ⟨y,_,he⟩ := Finset.mem_map.mp z.property
  have hy : originalIndex D rows key z = y := Subtype.ext (congrArg Sigma.fst he).symm
  exact hy ▸ he

private def embedTuple (key : RowKey D rows) (a : Tuple A (scope key.1)) :
    Tuple A (rowScope D rows key) := fun z => a (originalIndex D rows key z)

variable (f : A → A → A)

def rowTable (key : RowKey D rows) : Finset (Tuple A (rowScope D rows key)) :=
  (rowImage f (rows key.1) key.2.val).image (embedTuple D rows key)

theorem rowTable_iff (key : RowKey D rows) (g : Expanded D → A) :
    (fun z : rowScope D rows key => g z.val) ∈ rowTable D rows f key ↔
      (fun y : scope key.1 => g (rowEmbedding D rows key y)) ∈
        rowImage f (rows key.1) key.2.val := by
  constructor
  · intro hm
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hm
    suffices h : (fun y : scope key.1 => g (rowEmbedding D rows key y)) = a by rwa [h]
    funext y
    let z : rowScope D rows key :=
      ⟨rowEmbedding D rows key y,Finset.mem_map.mpr ⟨y,Finset.mem_attach _ _,rfl⟩⟩
    have hz : originalIndex D rows key z = y := Subtype.ext rfl
    exact (congrFun he z).symm.trans (congrArg a hz)
  · intro ha
    apply Finset.mem_image.mpr
    refine ⟨_,ha,?_⟩
    funext z
    exact congrArg g (rowEmbedding_originalIndex D rows key z)

/-- Each pin is an ordinary unary constraint on an expanded variable. -/
abbrev Key (x : V) := RowKey D rows ⊕ D x

def pinScope (x : V) (b : D x) : Finset (Expanded D) := {⟨x,b⟩}

def pinnedScope (x : V) : Key D rows x → Finset (Expanded D)
  | .inl key => rowScope D rows key
  | .inr b => pinScope D x b

/-- Compile the row-only auxiliary test and its pins into explicit tables. -/
def pinnedTables (x : V) (d : D x) : Tables A (pinnedScope D rows x) := fun key =>
  match key with
  | .inl key => rowTable D rows f key
  | .inr b => {fun _ => f b.val d.val}

private theorem pinTable_iff (x : V) (d b : D x) (g : Expanded D → A) :
    (fun z : pinnedScope D rows x (.inr b) => g z.val) ∈ pinnedTables D rows f x d (.inr b) ↔
      g ⟨x,b⟩ = f b.val d.val := by
  change (fun z : pinScope D x b => g z.val) ∈ ({fun _ => f b.val d.val} : Finset _) ↔ _
  rw [Finset.mem_singleton]
  constructor
  · intro h
    exact congrFun h (⟨⟨x,b⟩,Finset.mem_singleton_self _⟩ : pinScope D x b)
  · intro h
    funext z
    have hz : z.val = ⟨x,b⟩ := Finset.mem_singleton.mp z.property
    exact (congrArg g hz).trans h

/-- Exact, assignmentwise compilation into the table solver's representation. -/
theorem pinnedTables_solution_iff (x : V) (d : D x) (g : Expanded D → A) :
    DomainSolution (expandedDomains f D) (pinnedTables D rows f x d) g ↔
      AuxiliarySolution f D rows g ∧ Pinned f D g x d := by
  constructor
  · rintro ⟨ht,hd⟩
    refine ⟨⟨hd,?_⟩,fun b => (pinTable_iff D rows f x d b g).mp (ht (.inr b))⟩
    intro k a ha hdom
    let key : RowKey D rows := ⟨k,⟨a,Finset.mem_filter.mpr ⟨ha,hdom⟩⟩⟩
    exact (rowTable_iff D rows f key g).mp (ht (.inl key))
  · rintro ⟨⟨hd,hr⟩,hp⟩
    refine ⟨?_,hd⟩
    rintro (key | b)
    · exact (rowTable_iff D rows f key g).mpr (hr key.1 key.2.val (row_mem D rows key) (row_domain D rows key))
    · exact (pinTable_iff D rows f x d b g).mpr (hp b)

/-- A successful compiled test gives the consistent maps needed for strict domain reduction. -/
theorem pinnedTables_extracts_nonsurjective (hf : Closed f D) (hc : rowCompatible f rows)
    (x : V) (d : D x) (h : ¬ Function.Surjective (rightTranslation f D hf x d))
    {g : Expanded D → A} (hg : DomainSolution (expandedDomains f D) (pinnedTables D rows f x d) g) :
    ∃ p : (x : V) → D x → D x, Consistent D p rows ∧ ¬ Function.Surjective (p x) := by
  obtain ⟨ha,hp⟩ := (pinnedTables_solution_iff D rows f x d g).mp hg
  exact extracts_nonsurjective f D rows hf hc x d h ha hp

/-- Every solution survives the direct restriction or yields a successful compiled test. -/
theorem solution_has_compiled_branch (hf : Closed f D) {a : V → A} (ha : DomainSolution D rows a) :
    DomainSolution (permutationalValues f D) (restrictValues (permutationalValues f D) rows) a ∨
      ∃ (x : V) (d : D x), ¬ Function.Surjective (rightTranslation f D hf x d) ∧
        ∃ g, DomainSolution (expandedDomains f D) (pinnedTables D rows f x d) g := by
  rcases solution_has_branch f D rows hf ha with hd | ⟨x,d,ht,g,hg,hp⟩
  · exact Or.inl hd
  · exact Or.inr ⟨x,d,ht,g,(pinnedTables_solution_iff D rows f x d g).mpr ⟨hg,hp⟩⟩

/-- The row tests inherit conservative polymorphisms and the pins are unary. -/
theorem pinnedTables_preserves {I : Type i} {op : (I → A) → A}
    (hi : ∀ a b, f a (f a b) = f a b) (hf : rowCompatible f rows)
    (hop : ∀ k, IsPolymorphism op (rows k : Set (Tuple A (scope k))))
    (hc : ∀ xs, ∃ j, op xs = xs j) (x : V) (d : D x) (key : Key D rows x) :
    IsPolymorphism op (pinnedTables D rows f x d key : Set (Tuple A (pinnedScope D rows x key))) := by
  cases key with
  | inl key =>
    intro a ha
    change (fun z => op (fun j => a j z)) ∈ rowTable D rows f key
    choose b hb he using fun j => Finset.mem_image.mp (ha j)
    have hp := rowImage_preserves f hi (fun a ha b hb => hf key.1 a b ha hb)
      (row_mem D rows key) (hop key.1) hc
    refine Finset.mem_image.mpr ⟨fun y => op (fun j => b j y),hp b hb,?_⟩
    funext z
    exact congrArg op (funext fun j => congrFun (he j) z)
  | inr b =>
    intro a ha
    change (fun z => op (fun j => a j z)) ∈ ({fun _ => f b.val d.val} : Finset _)
    apply Finset.mem_singleton.mpr
    funext z
    obtain ⟨j,hj⟩ := hc (fun j => a j z)
    exact hj.trans (congrFun (Finset.mem_singleton.mp (ha j)) z)

/-- Rows stay in the declared expanded domains whenever the source rows stay in their domains. -/
theorem pinnedTables_respects
    (hdom : ∀ k a, a ∈ rows k → ∀ y : scope k, a y ∈ D y.val)
    (x : V) (d : D x) (key : Key D rows x) (a : Tuple A (pinnedScope D rows x key))
    (ha : a ∈ pinnedTables D rows f x d key) (z : pinnedScope D rows x key) :
    a z ∈ expandedDomains f D z.val := by
  cases key with
  | inl key =>
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hp
    let y := originalIndex D rows key z
    change f (key.2.val y) (b y) ∈ expandedDomains f D z.val
    rw [← rowEmbedding_originalIndex D rows key z]
    exact Finset.mem_image.mpr ⟨b y,hdom key.1 b hb y,rfl⟩
  | inr b =>
    change a ∈ ({fun _ => f b.val d.val} : Finset _) at ha
    rw [Finset.mem_singleton.mp ha]
    have hz : z.val = ⟨x,b⟩ := Finset.mem_singleton.mp z.property
    rw [hz]
    exact Finset.mem_image.mpr ⟨d.val,d.property,rfl⟩

theorem rowScope_card (key : RowKey D rows) : (rowScope D rows key).card = (scope key.1).card := by
  rw [rowScope,Finset.card_map,Finset.card_attach]

theorem pinnedScope_card_le (n : Nat) (hs : ∀ k, (scope k).card ≤ n) (x : V)
    (key : Key D rows x) : (pinnedScope D rows x key).card ≤ max 1 n := by
  cases key with
  | inl key =>
    change (rowScope D rows key).card ≤ max 1 n
    rw [rowScope_card]
    exact (hs key.1).trans (le_max_right _ _)
  | inr b =>
    change ({(⟨x,b⟩ : Expanded D)} : Finset (Expanded D)).card ≤ max 1 n
    simp

theorem pinnedTables_card_le (m : Nat) (hm : ∀ k, (rows k).card ≤ m) (x : V) (d : D x)
    (key : Key D rows x) : (pinnedTables D rows f x d key).card ≤ max 1 m := by
  cases key with
  | inl key =>
    change (rowTable D rows f key).card ≤ max 1 m
    exact Finset.card_image_le.trans (Finset.card_image_le.trans ((hm key.1).trans (le_max_right _ _)))
  | inr b =>
    change ({fun _ => f b.val d.val} : Finset (Tuple A (pinScope D x b))).card ≤ max 1 m
    simp

omit [DecidableEq A] in
theorem expanded_card [Fintype V] : Fintype.card (Expanded D) = ∑ x, (D x).card := by
  simp [Expanded,Fintype.card_sigma]

theorem key_card_le [Fintype K] (x : V) : Fintype.card (Key D rows x) ≤ mass rows + (D x).card := by
  simp only [Key,RowKey,Fintype.card_sum,Fintype.card_sigma,Fintype.card_coe,mass]
  exact Nat.add_le_add_right (Finset.sum_le_sum fun k _ => Finset.card_filter_le _ _) _

end NspFormalization.FiniteCSPMarotiCompile
