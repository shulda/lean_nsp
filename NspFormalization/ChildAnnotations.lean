import NspFormalization.ChildQueries

namespace NspFormalization.RowSearch

universe u v w d
variable {S : Type u} {X : S → Type v} {A : Palette S X}

namespace ChildEncoding
variable {N : ParentSearch.EncodedInput A} {D : Type d} (Q : ChildEncoding N D)
variable [DecidableEq (Variables N)] [DecidableEq D]

abbrev Indices (N : ParentSearch.EncodedInput A) := Variables N → Nat

/-- The selected indices are numerical labels, not actual child values. A
    gap in their enumeration has no semantic effect. -/
def baseIndex (p : Q.Partition) : Indices N := fun x =>
  (Q.data.active p (Q.display x)).idxOf (p.rep x)

theorem rep_active (p : Q.Partition) (x : Variables N) : p.rep x ∈ Q.data.active p (Q.display x) :=
  (Q.data.mem_active p _ _).mpr ⟨p.sameDisplay x,p.idem x⟩

theorem baseIndex_eq (p : Q.Partition) (x y : Variables N) (hd : Q.display x = Q.display y) :
    Q.baseIndex p x = Q.baseIndex p y ↔ p.rep x = p.rep y := by
  unfold baseIndex
  rw [← hd]
  exact List.idxOf_inj (Q.rep_active p x)

/-- The temporary centre has index zero. Every other block of its display
    is assigned a positive index; other displays retain the base indices.
    Only the annotations change here, never the saved source-list lookup. -/
def testIndex (p : Q.Partition) (d : D) (x : Variables N) (C : List (Variables N)) : Indices N := fun y =>
  if Q.display y = d then
    if p.rep y ∈ x::C then 0 else 1 + Q.baseIndex p y
  else Q.baseIndex p y

theorem testIndex_eq_zero (p : Q.Partition) (d : D) (x y : Variables N) (C : List (Variables N))
    (hd : Q.display y = d) : Q.testIndex p d x C y = 0 ↔ p.rep y ∈ x::C := by
  by_cases h : p.rep y ∈ x::C <;> simp [testIndex,hd,h]

theorem testIndex_eq (p : Q.Partition) (d : D) (x y z : Variables N) (C : List (Variables N))
    (hd : Q.display y = Q.display z) : Q.testIndex p d x C y = Q.testIndex p d x C z ↔
    p.rep y = p.rep z ∨ (Q.display y = d ∧ p.rep y ∈ x::C ∧ p.rep z ∈ x::C) := by
  by_cases he : Q.display y = d
  · have he' : Q.display z = d := hd.symm.trans he
    by_cases hy : p.rep y ∈ x::C <;> by_cases hz : p.rep z ∈ x::C
    · simp [testIndex,he,he',hy,hz]
    · have hne : p.rep y ≠ p.rep z := fun h => hz (h ▸ hy)
      simp [testIndex,he,he',hy,hz,hne]
      omega
    · have hne : p.rep y ≠ p.rep z := fun h => hy (h.symm ▸ hz)
      simp [testIndex,he,he',hy,hz,hne]
    · simp [testIndex,he,he',hy,hz,Q.baseIndex_eq p y z hd]
  · have he' : Q.display z ≠ d := fun h => he (hd.trans h)
    simp [testIndex,he,he',Q.baseIndex_eq p y z hd]

theorem testIndex_centre (p : Q.Partition) (d : D) (x : Variables N) (C : List (Variables N))
    (hx : x ∈ Q.data.active p d) : Q.testIndex p d x C x = 0 := by
  obtain ⟨hd,hr⟩ := (Q.data.mem_active p d x).mp hx
  change Q.display x = d at hd
  simp [testIndex,hd,hr]

theorem testIndex_targets (p : Q.Partition) (d : D) (x : Variables N) (C T : List (Variables N))
    (hx : x ∈ Q.data.active p d) (hl : (Q.data.row p d x).Legal C T) :
    (∀ y ∈ C, Q.testIndex p d x C y = Q.testIndex p d x C x) ∧
    (∀ y ∈ T, Q.testIndex p d x C x < Q.testIndex p d x C y) := by
  rw [Q.testIndex_centre p d x C hx]
  constructor
  · intro y hy
    have h := (mem_drop x y _).mp (hl.1 hy)
    obtain ⟨hd,hr⟩ := (Q.data.mem_active p d y).mp h.1
    change Q.display y = d at hd
    simp [testIndex,hd,hr,hy]
  · intro y hy
    have h := (mem_drop x y _).mp (hl.2.1 hy)
    obtain ⟨hd,hr⟩ := (Q.data.mem_active p d y).mp h.1
    have hn := hl.2.2 y hy
    change Q.display y = d at hd
    simp [testIndex,hd,hr,h.2,hn]
    omega

/-- Strict annotations are imposed on all pairs in each display. Orders
    between distinct displays are already protected by the window lists. -/
def RespectsIndices (i : Indices N) (a : BackgroundWitness N) : Prop :=
  ∀ x y, Q.display x = Q.display y → Q.sign a x y = compare (i x) (i y)

def indexConstraints (E : PaletteEnumeration A) (i : Indices N) : List (NspFormalization.EncodedConstraint A N.base.Var) :=
  ((pairs (N := N)).filter fun q => decide (Q.display q.1 = Q.display q.2)).map fun q =>
    Q.signConstraint E q.1 q.2 (compare (i q.1) (i q.2))

omit [DecidableEq (Variables N)] in
theorem index_holds (E : PaletteEnumeration A) (i : Indices N) (a : BackgroundWitness N) :
    (∀ c ∈ Q.indexConstraints E i, c.decode.Holds a.val) ↔ Q.RespectsIndices i a := by
  constructor
  · intro h x y hd
    exact (Q.signConstraint_holds E a x y _).mp (h _ (List.mem_map.mpr
      ⟨(x,y),List.mem_filter.mpr ⟨pairs_cover (x,y),decide_eq_true hd⟩,rfl⟩))
  · intro h c hc
    obtain ⟨⟨x,y⟩,hq,rfl⟩ := List.mem_map.mp hc
    exact (Q.signConstraint_holds E a x y _).mpr (h x y (of_decide_eq_true (List.mem_filter.mp hq).2))

/-- Retain the indices as data for the next solver, as well as the actual
    colour lists that enforce the current annotations. -/
structure AnnotatedQuery (N : ParentSearch.EncodedInput A) where
  indices : Indices N
  source : List (NspFormalization.EncodedConstraint A N.base.Var)
  hard : List (NspFormalization.EncodedConstraint A N.base.Var)

namespace AnnotatedQuery

def constraints (q : AnnotatedQuery N) := q.source ++ q.hard

def network (q : AnnotatedQuery N) : EncodedNetwork A := {N.base with constraints := q.constraints}

/-- The recursive input retains all inherited and newly fixed constraints
    as protected lists, while the remaining source lists may be relaxed. -/
abbrev descentInput (q : AnnotatedQuery N) : ParentSearch.EncodedInput A :=
  ⟨{N.base with constraints := q.source},q.hard⟩

omit [DecidableEq (Variables N)] in
@[simp] theorem descent_original (q : AnnotatedQuery N) :
    q.descentInput.original = q.network := rfl

end AnnotatedQuery

def annotatedBase (E : PaletteEnumeration A) (p : Q.Partition) : AnnotatedQuery N :=
  ⟨Q.baseIndex p,Q.kept p,N.background ++ Q.ties E p ++ Q.indexConstraints E (Q.baseIndex p)⟩

def annotatedTest (E : PaletteEnumeration A) (p : Q.Partition) (d : D) (x : Variables N)
    (C T : List (Variables N)) : AnnotatedQuery N :=
  ⟨Q.testIndex p d x C,Q.kept p ++ Q.restored p x (C++T),
    N.background ++ Q.ties E p ++ C.map (fun y => Q.signConstraint E x y .eq) ++
      T.map (fun y => Q.signConstraint E x y .lt) ++ Q.indexConstraints E (Q.testIndex p d x C)⟩

/-- The compiler never moves inherited protected lists back into the source. -/
theorem annotatedBase_inherits (E : PaletteEnumeration A) (p : Q.Partition) :
    N.background ⊆ (Q.annotatedBase E p).descentInput.background := by
  intro c hc
  simp only [annotatedBase,List.mem_append]
  tauto

theorem annotatedTest_inherits (E : PaletteEnumeration A) (p : Q.Partition) (d : D) (x : Variables N) (C T : List (Variables N)) :
    N.background ⊆ (Q.annotatedTest E p d x C T).descentInput.background := by
  intro c hc
  simp only [annotatedTest,List.mem_append]
  tauto

omit [DecidableEq (Variables N)] in
/-- Generic interpretation of the additional index constraints. -/
theorem augmented_sat (E : PaletteEnumeration A) (cs : List (NspFormalization.EncodedConstraint A N.base.Var))
    (i : Indices N) (hbg : N.background ⊆ cs) :
    ({N.base with constraints := cs ++ Q.indexConstraints E i} : EncodedNetwork A).decode.Sat ↔
      ∃ a : BackgroundWitness N, (∀ c ∈ cs, c.decode.Holds a.val) ∧ Q.RespectsIndices i a := by
  constructor
  · rintro ⟨a,ha⟩
    have h : ∀ c ∈ cs ++ Q.indexConstraints E i, c.decode.Holds a := fun c hc => ha _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
    have hb : ∀ c ∈ N.background, c.decode.Holds a := fun c hc => h c (List.mem_append.mpr (Or.inl (hbg hc)))
    let b : BackgroundWitness N := ⟨a,hb⟩
    refine ⟨b,fun c hc => h c (List.mem_append.mpr (Or.inl hc)),?_⟩
    exact (Q.index_holds E i b).mp (fun c hc => h c (List.mem_append.mpr (Or.inr hc)))
  · rintro ⟨a,h,hi⟩
    refine ⟨a.val,?_⟩
    intro c hc
    change c ∈ (cs ++ Q.indexConstraints E i).map NspFormalization.EncodedConstraint.decode at hc
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hc
    rw [← he]
    exact (List.mem_append.mp hq).elim (h q) (fun hh => (Q.index_holds E i a).mpr hi q hh)

theorem annotatedBase_sat (E : PaletteEnumeration A) (p : Q.Partition) :
    (Q.annotatedBase E p).network.decode.Sat ↔ ∃ a : BackgroundWitness N, Q.data.base p a ∧ Q.RespectsIndices (Q.baseIndex p) a := by
  have h : (Q.annotatedBase E p).network.decode.Sat ↔
      ({N.base with constraints := Q.baseConstraints E p ++ Q.indexConstraints E (Q.baseIndex p)} : EncodedNetwork A).decode.Sat := by
    change (∃ a : Assignment N.base.Var X, ∀ c ∈ (Q.kept p ++ (N.background ++ Q.ties E p ++ Q.indexConstraints E (Q.baseIndex p))).map EncodedConstraint.decode, c.Holds a) ↔
      (∃ a : Assignment N.base.Var X, ∀ c ∈ (Q.baseConstraints E p ++ Q.indexConstraints E (Q.baseIndex p)).map EncodedConstraint.decode, c.Holds a)
    apply exists_congr
    intro a
    simp only [baseConstraints,List.map_append,List.forall_mem_append]
    tauto
  rw [h,Q.augmented_sat E _ _ (by intro c hc; simp only [baseConstraints,List.mem_append]; tauto)]
  exact exists_congr (fun a => and_congr (Q.base_holds E p a) Iff.rfl)

theorem annotatedTest_sat (E : PaletteEnumeration A) (p : Q.Partition) (d : D) (x : Variables N) (C T : List (Variables N)) :
    (Q.annotatedTest E p d x C T).network.decode.Sat ↔ ∃ a : BackgroundWitness N,
      (Q.data.row p d x).Test C T a ∧ Q.RespectsIndices (Q.testIndex p d x C) a := by
  have h : (Q.annotatedTest E p d x C T).network.decode.Sat ↔
      ({N.base with constraints := Q.testConstraints E p x C T ++ Q.indexConstraints E (Q.testIndex p d x C)} : EncodedNetwork A).decode.Sat := by
    change (∃ a : Assignment N.base.Var X, ∀ c ∈ ((Q.kept p ++ Q.restored p x (C++T)) ++ (N.background ++ Q.ties E p ++ C.map (fun y => Q.signConstraint E x y .eq) ++ T.map (fun y => Q.signConstraint E x y .lt) ++ Q.indexConstraints E (Q.testIndex p d x C))).map EncodedConstraint.decode, c.Holds a) ↔
      (∃ a : Assignment N.base.Var X, ∀ c ∈ (Q.testConstraints E p x C T ++ Q.indexConstraints E (Q.testIndex p d x C)).map EncodedConstraint.decode, c.Holds a)
    apply exists_congr
    intro a
    simp only [testConstraints,baseConstraints,List.map_append,List.forall_mem_append]
    tauto
  rw [h,Q.augmented_sat E _ _ (by intro c hc; simp only [testConstraints,baseConstraints,List.mem_append]; tauto)]
  exact exists_congr (fun a => and_congr (Q.test_holds E p d x C T a) Iff.rfl)

/-- The exact remaining geometric placement input. Its conclusion refers
    to the concrete plans above, and only to base/strict-row tests. -/
structure IndexPlacement : Prop where
  base : ∀ p : Q.Partition, (∃ a, Q.data.base p a) →
    ∃ a, Q.data.base p a ∧ Q.RespectsIndices (Q.baseIndex p) a
  test : ∀ (p : Q.Partition) d x C T, x ∈ Q.data.active p d → (Q.data.row p d x).Legal C T →
    (∃ a, (Q.data.row p d x).Test C T a) →
    ∃ a, (Q.data.row p d x).Test C T a ∧ Q.RespectsIndices (Q.testIndex p d x C) a

abbrev LowerOracle (N : ParentSearch.EncodedInput A) := AnnotatedQuery N → Bool

/-- Correctness is requested only on the explicit annotated queries made by
    this level. No unannotated weak-row query may call this oracle. -/
def LowerCorrect (E : PaletteEnumeration A) (O : LowerOracle N) : Prop :=
  (∀ p : Q.Partition, O (Q.annotatedBase E p) = true ↔ (Q.annotatedBase E p).network.decode.Sat) ∧
  ∀ p d x C T, x ∈ Q.data.active p d → (Q.data.row p d x).Legal C T →
    (O (Q.annotatedTest E p d x C T) = true ↔ (Q.annotatedTest E p d x C T).network.decode.Sat)

def legalTest (p : Q.Partition) (d : D) (x : Variables N) (C T : List (Variables N)) : Bool :=
  C.all (fun y => decide (y ∈ (Q.data.row p d x).targets)) &&
  T.all (fun y => decide (y ∈ (Q.data.row p d x).targets)) && T.all (fun y => decide (y ∉ C))

theorem legalTest_iff (p : Q.Partition) (d : D) (x : Variables N) (C T : List (Variables N)) :
    Q.legalTest p d x C T = true ↔ (Q.data.row p d x).Legal C T := by
  simp [legalTest,Bool.and_eq_true,List.all_eq_true,Row.Legal,and_assoc]
  rfl

def baseOracle (E : PaletteEnumeration A) (O : LowerOracle N) : System.BaseOracle Q.Partition :=
  fun p => O (Q.annotatedBase E p)

def rowOracles (E : PaletteEnumeration A) (O : LowerOracle N) : System.RowOracles Q.Partition D (Variables N) :=
  fun p d x C T => if Q.legalTest p d x C T then O (Q.annotatedTest E p d x C T) else false

theorem baseOracle_correct (E : PaletteEnumeration A) (O : LowerOracle N) (hc : Q.LowerCorrect E O)
    (place : Q.IndexPlacement) (p : Q.Partition) : Q.baseOracle E O p = true ↔ ∃ a, Q.data.base p a := by
  rw [baseOracle,hc.1,Q.annotatedBase_sat]
  exact ⟨fun ⟨a,ha,_⟩ => ⟨a,ha⟩,place.base p⟩

theorem rowOracle_correct (E : PaletteEnumeration A) (O : LowerOracle N) (hc : Q.LowerCorrect E O)
    (place : Q.IndexPlacement) (p : Q.Partition) (d : D) (x : Variables N) (hx : x ∈ Q.data.active p d) :
    (Q.data.row p d x).OracleCorrect (Q.rowOracles E O p d x) := by
  intro C T
  by_cases h : Q.legalTest p d x C T = true
  · have hl := (Q.legalTest_iff p d x C T).mp h
    simp only [rowOracles,h,↓reduceIte]
    rw [hc.2 p d x C T hx hl,Q.annotatedTest_sat]
    exact ⟨fun ⟨a,ha,_⟩ => ⟨hl,a,ha⟩,fun ⟨_,ha⟩ => place.test p d x C T hx hl ha⟩
  · simp [rowOracles,h]
    intro hs
    exact h ((Q.legalTest_iff p d x C T).mpr hs.1)

end ChildEncoding
end NspFormalization.RowSearch
