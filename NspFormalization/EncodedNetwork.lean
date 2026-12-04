import NspFormalization.ParentProjection

namespace NspFormalization

universe u v w p
variable {S : Type u} {X : S → Type v} {A : Palette S X}

/-- Actual list data, retained at runtime. The semantic network is its interpretation. -/
structure EncodedConstraint (A : Palette S X) (V : S → Type v) where
  s : S
  t : S
  left : V s
  right : V t
  allowed : List (A.Colour s t)

namespace EncodedConstraint
variable {V : S → Type v}

abbrev decode (c : EncodedConstraint A V) : BinaryConstraint A V where
  s := c.s
  t := c.t
  left := c.left
  right := c.right
  allowed z := z ∈ c.allowed

end EncodedConstraint

structure EncodedNetwork (A : Palette S X) where
  Var : S → Type v
  varEnum : List (Sigma Var)
  covers : ∀ x, x ∈ varEnum
  constraints : List (EncodedConstraint A Var)

namespace EncodedNetwork

abbrev decode (N : EncodedNetwork A) : FiniteListNetwork A where
  Var := N.Var
  varEnum := N.varEnum
  covers := N.covers
  constraints := N.constraints.map EncodedConstraint.decode

end EncodedNetwork

/-- Explicit finite palette enumerations. No decision procedure on the real
    carriers is required for constructing the lists. -/
structure PaletteEnumeration (A : Palette S X) where
  colours : (s t : S) → List (A.Colour s t)
  covers : ∀ s t c, c ∈ colours s t

namespace ParentSearch

structure EncodedInput (A : Palette S X) where
  base : EncodedNetwork A
  background : List (EncodedConstraint A base.Var)

namespace EncodedInput

abbrev decode (N : EncodedInput A) : Input A where
  base := N.base.decode
  background := N.background.map EncodedConstraint.decode

def original (N : EncodedInput A) : EncodedNetwork A :=
  {N.base with constraints := N.base.constraints ++ N.background}

@[simp] theorem decode_original (N : EncodedInput A) : N.original.decode = N.decode.original := by
  change ({N.base.decode with constraints := (N.base.constraints ++ N.background).map EncodedConstraint.decode}) =
    {N.base.decode with constraints := N.base.constraints.map EncodedConstraint.decode ++ N.background.map EncodedConstraint.decode}
  exact congrArg (fun cs : List (BinaryConstraint A N.base.Var) => {N.base.decode with constraints := cs}) List.map_append

end EncodedInput

/-- In a fixed finite palette the parent-equality predicate is a Boolean
    lookup table, with a proof of the semantic readout. -/
structure EncodedScope (A : Palette S X) (P : Type p) where
  active : S → Bool
  value : (s : S) → active s = true → X s → P
  equalTest : (s t : S) → active s = true → active t = true → A.Colour s t → Bool
  reads : ∀ s t hs ht x y, value s hs x = value t ht y ↔ equalTest s t hs ht (A.colour s t x y) = true

namespace EncodedScope
variable {P : Type p} (R : EncodedScope A P) (E : PaletteEnumeration A) (N : EncodedInput A)

abbrev decode : Scope A P where
  active := R.active
  value := R.value
  equalList s t hs ht z := R.equalTest s t hs ht z = true
  reads := R.reads

abbrev Selected := R.decode.Selected N.decode
abbrev Matrix := R.decode.Matrix N.decode

def equalityPalette (s t : S) (hs : R.active s = true) (ht : R.active t = true) (same : Bool) :
    List (A.Colour s t) := (E.colours s t).filter fun z => R.equalTest s t hs ht z == same

theorem equalityPalette_mem (s t : S) (hs : R.active s = true) (ht : R.active t = true)
    (same : Bool) (z : A.Colour s t) : z ∈ R.equalityPalette E s t hs ht same ↔
    R.equalTest s t hs ht z = same := by
  simp [equalityPalette,List.mem_filter,E.covers]

def relaxConstraint (pi : R.Matrix N) (c : EncodedConstraint A N.base.Var) : EncodedConstraint A N.base.Var :=
  if hs : R.active c.s = true then
    if ht : R.active c.t = true then
      if pi ⟨⟨c.s,c.left⟩,hs⟩ ⟨⟨c.t,c.right⟩,ht⟩ then c
      else {c with allowed := c.allowed ++ R.equalityPalette E c.s c.t hs ht true}
    else c
  else c

theorem decode_relaxConstraint (pi : R.Matrix N) (c : EncodedConstraint A N.base.Var) :
    (R.relaxConstraint E N pi c).decode = R.decode.relaxConstraint N.decode pi c.decode := by
  unfold relaxConstraint Scope.relaxConstraint
  by_cases hs : R.active c.s = true
  · rw [dite_eq_left hs,dite_eq_left hs]
    by_cases ht : R.active c.t = true
    · rw [dite_eq_left ht,dite_eq_left ht]
      by_cases hp : pi ⟨⟨c.s,c.left⟩,hs⟩ ⟨⟨c.t,c.right⟩,ht⟩ = true
      · rw [ite_eq_left hp,ite_eq_left hp]
      · rw [ite_eq_right hp,ite_eq_right hp]
        unfold EncodedConstraint.decode
        congr
        funext z
        exact propext (List.mem_append.trans (or_congr Iff.rfl (R.equalityPalette_mem E _ _ _ _ _ z)))
    · rw [dite_eq_right ht,dite_eq_right ht]
  · rw [dite_eq_right hs,dite_eq_right hs]

def equalityConstraint (x y : R.Selected N) (same : Bool) : EncodedConstraint A N.base.Var where
  s := x.val.1
  t := y.val.1
  left := x.val.2
  right := y.val.2
  allowed := R.equalityPalette E x.val.1 y.val.1 x.property y.property same

theorem decode_equalityConstraint (x y : R.Selected N) (same : Bool) :
    (R.equalityConstraint E N x y same).decode = R.decode.equalityConstraint N.decode x y same := by
  unfold equalityConstraint Scope.equalityConstraint EncodedConstraint.decode
  congr
  funext z
  apply propext
  rw [R.equalityPalette_mem E]
  cases same <;> simp [decode]

def imposed (pi : R.Matrix N) : List (EncodedConstraint A N.base.Var) :=
  ((R.decode.pairs N.decode).filter fun q => pi q.1 q.2).map fun q => R.equalityConstraint E N q.1 q.2 true

def relaxed (pi : R.Matrix N) : EncodedNetwork A :=
  {N.base with constraints := (N.base.constraints.map (R.relaxConstraint E N pi) ++ N.background) ++ R.imposed E N pi}

def queryConstraints (pi : R.Matrix N) (test : Option (R.Selected N × R.Selected N)) :
    List (EncodedConstraint A N.base.Var) :=
  match test with
  | none => (R.relaxed E N pi).constraints
  | some (x,y) => R.equalityConstraint E N x y false :: (R.relaxed E N pi).constraints

def query (pi : R.Matrix N) (test : Option (R.Selected N × R.Selected N)) : EncodedNetwork A :=
  {N.base with constraints := R.queryConstraints E N pi test}

theorem decode_relaxed_constraints (pi : R.Matrix N) :
    ((R.relaxed E N pi).constraints : List (EncodedConstraint A N.base.Var)).map EncodedConstraint.decode =
      (R.decode.relaxed N.decode pi).constraints := by
  have hb : (N.base.constraints.map (R.relaxConstraint E N pi)).map EncodedConstraint.decode =
      (N.base.constraints.map EncodedConstraint.decode).map (R.decode.relaxConstraint N.decode pi) := by
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro c _
    exact R.decode_relaxConstraint E N pi c
  have hi : (R.imposed E N pi).map EncodedConstraint.decode = R.decode.imposed N.decode pi := by
    unfold imposed Scope.imposed
    rw [List.map_map]
    apply List.map_congr_left
    intro q _
    exact R.decode_equalityConstraint E N q.1 q.2 true
  change ((N.base.constraints.map (R.relaxConstraint E N pi) ++ N.background) ++ R.imposed E N pi).map EncodedConstraint.decode =
    ((N.base.constraints.map EncodedConstraint.decode).map (R.decode.relaxConstraint N.decode pi) ++ N.background.map EncodedConstraint.decode) ++ R.decode.imposed N.decode pi
  rw [List.map_append,List.map_append,hb,hi]

theorem decode_relaxed (pi : R.Matrix N) : (R.relaxed E N pi).decode = R.decode.relaxed N.decode pi :=
  congrArg (fun cs : List (BinaryConstraint A N.base.Var) => {N.base.decode with constraints := cs})
    (R.decode_relaxed_constraints E N pi)

theorem decode_query (pi : R.Matrix N) (test : Option (R.Selected N × R.Selected N)) :
    (R.query E N pi test).decode = R.decode.queryNetwork N.decode pi test := by
  cases test with
  | none => exact R.decode_relaxed E N pi
  | some q =>
    rcases q with ⟨x,y⟩
    have h : (R.equalityConstraint E N x y false).decode :: ((R.relaxed E N pi).constraints : List (EncodedConstraint A N.base.Var)).map EncodedConstraint.decode =
        R.decode.equalityConstraint N.decode x y false :: (R.decode.relaxed N.decode pi).constraints := by
      exact congrArg₂ List.cons (R.decode_equalityConstraint E N x y false) (R.decode_relaxed_constraints E N pi)
    exact congrArg (fun cs : List (BinaryConstraint A N.base.Var) => {N.base.decode with constraints := cs}) h

theorem query_length_bound (pi : R.Matrix N) (test : Option (R.Selected N × R.Selected N)) :
    (R.queryConstraints E N pi test).length ≤ N.base.constraints.length + N.background.length +
      (R.decode.pairs N.decode).length + 1 := by
  have h : (R.relaxed E N pi).constraints.length ≤ N.base.constraints.length + N.background.length +
      (R.decode.pairs N.decode).length := by
    change (N.base.constraints.map (R.relaxConstraint E N pi) ++ N.background ++ R.imposed E N pi).length ≤ _
    simp only [List.length_append,List.length_map,imposed]
    exact Nat.add_le_add_left (List.length_filter_le _ _) _
  cases test with
  | none => exact le_trans h (Nat.le_succ _)
  | some q =>
    rcases q with ⟨x,y⟩
    exact Nat.succ_le_succ h

theorem relaxConstraint_size (pi : R.Matrix N) (c : EncodedConstraint A N.base.Var) :
    (R.relaxConstraint E N pi c).allowed.length ≤ c.allowed.length + (E.colours c.s c.t).length := by
  unfold relaxConstraint
  by_cases hs : R.active c.s = true
  · rw [dite_eq_left hs]
    by_cases ht : R.active c.t = true
    · rw [dite_eq_left ht]
      by_cases hp : pi ⟨⟨c.s,c.left⟩,hs⟩ ⟨⟨c.t,c.right⟩,ht⟩ = true
      · rw [ite_eq_left hp]; exact Nat.le_add_right _ _
      · rw [ite_eq_right hp]
        simp only [List.length_append,equalityPalette]
        exact Nat.add_le_add_left (List.length_filter_le _ _) _
    · rw [dite_eq_right ht]; exact Nat.le_add_right _ _
  · rw [dite_eq_right hs]; exact Nat.le_add_right _ _

/-- The palette size is controlled uniformly by the fixed template, because
    each relaxation starts from the original lists, not an earlier relaxation. -/
theorem query_palette_bound (pi : R.Matrix N) (test : Option (R.Selected N × R.Selected N))
    (k : Nat) (hc : ∀ s t, (E.colours s t).length ≤ k)
    (hb : ∀ c ∈ N.base.constraints, c.allowed.length ≤ k)
    (hbg : ∀ c ∈ N.background, c.allowed.length ≤ k) :
    ∀ c ∈ R.queryConstraints E N pi test, c.allowed.length ≤ k+k := by
  have eqBound (x y : R.Selected N) (b : Bool) :
      (R.equalityConstraint E N x y b).allowed.length ≤ k :=
    le_trans (List.length_filter_le _ _) (hc _ _)
  have main (c : EncodedConstraint A N.base.Var) (hm : c ∈ (R.relaxed E N pi).constraints) :
      c.allowed.length ≤ k+k := by
    change c ∈ (N.base.constraints.map (R.relaxConstraint E N pi) ++ N.background) ++ R.imposed E N pi at hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
        exact le_trans (R.relaxConstraint_size E N pi d) (Nat.add_le_add (hb d hd) (hc d.s d.t))
      · exact le_trans (hbg c hm) (Nat.le_add_right _ _)
    · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hm
      exact le_trans (eqBound q.1 q.2 true) (Nat.le_add_right _ _)
  intro c hm
  cases test with
  | none => exact main c hm
  | some q =>
    rcases q with ⟨x,y⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact le_trans (eqBound x y false) (Nat.le_add_right _ _)
    · exact main c hm

/-- The actual data-valued oracle is called on explicit finite colour lists. -/
def solve [DecidableEq (Sigma N.base.Var)] (oracle : List (EncodedConstraint A N.base.Var) → Bool) : Result :=
  R.decode.solve N.decode (fun pi test => oracle (R.queryConstraints E N pi test))

theorem solve_correct [DecidableEq (Sigma N.base.Var)] (oracle : List (EncodedConstraint A N.base.Var) → Bool)
    (correct : ∀ pi, R.decode.Valid N.decode pi → ∀ test,
      oracle (R.queryConstraints E N pi test) = true ↔ (R.query E N pi test).decode.Sat)
    (least : ∀ pi, R.decode.Valid N.decode pi → (R.decode.relaxed N.decode pi).Sat → R.decode.LeastAttained N.decode pi) :
    (R.solve E N oracle).answer = true ↔ N.original.decode.Sat := by
  rw [EncodedInput.decode_original]
  apply R.decode.solve_correct N.decode _ _ least
  intro pi hv
  constructor
  · simpa only [R.decode_query,Scope.queryNetwork] using correct pi hv none
  · intro x y
    simpa only [R.decode_query,Scope.queryNetwork] using correct pi hv (some (x,y))

theorem solve_bound [DecidableEq (Sigma N.base.Var)] (oracle : List (EncodedConstraint A N.base.Var) → Bool) :
    (R.solve E N oracle).calls ≤ ((R.decode.selectedEnum N.decode).length+1) *
      (1+(R.decode.selectedEnum N.decode).length * (R.decode.selectedEnum N.decode).length) :=
  R.decode.solve_query_bound N.decode _

end EncodedScope
end ParentSearch
end NspFormalization
