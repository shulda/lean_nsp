import NspFormalization.ParentFolding

namespace NspFormalization.ParentSearch

universe u v w p
variable {S : Type u} {X : S → Type v} {A : Palette S X}

/-- The selected sorts at one parent step and their exact cross-sort parent equality lists. -/
structure Scope (A : Palette S X) (P : Type p) where
  active : S → Bool
  value : (s : S) → active s = true → X s → P
  equalList : (s t : S) → active s = true → active t = true → A.Colour s t → Prop
  reads : ∀ s t hs ht x y, value s hs x = value t ht y ↔ equalList s t hs ht (A.colour s t x y)

/-- The input lists and the protected background lists are kept separately. -/
structure Input (A : Palette S X) where
  base : FiniteListNetwork A
  background : List (BinaryConstraint A base.Var)

namespace Input
variable (N : Input A)

def original : FiniteListNetwork A := { N.base with constraints := N.base.constraints ++ N.background }

end Input

namespace Scope
variable {P : Type p} (R : Scope A P) (N : Input A)

abbrev Selected := {x : Sigma N.base.Var // R.active x.1 = true}

abbrev Matrix := R.Selected N → R.Selected N → Bool

def selectedEnum : List (R.Selected N) := N.base.varEnum.filterMap fun x =>
  if h : R.active x.1 = true then some ⟨x,h⟩ else none

theorem selected_covers (x : R.Selected N) : x ∈ R.selectedEnum N := by
  apply List.mem_filterMap.mpr
  exact ⟨x.val,N.base.covers x.val,by simp [x.property]⟩

def pairs : List (R.Selected N × R.Selected N) :=
  (R.selectedEnum N).flatMap fun x => (R.selectedEnum N).map fun y => (x,y)

theorem pairs_cover (q : R.Selected N × R.Selected N) : q ∈ R.pairs N :=
  List.mem_flatMap.mpr ⟨q.1,R.selected_covers N q.1,List.mem_map.mpr ⟨q.2,R.selected_covers N q.2,rfl⟩⟩

theorem pairs_length : (R.pairs N).length = (R.selectedEnum N).length * (R.selectedEnum N).length := by
  unfold pairs
  generalize R.selectedEnum N = xs
  have h (ys : List (R.Selected N)) : (ys.flatMap fun x => xs.map fun y => (x,y)).length = ys.length * xs.length := by
    induction ys with
    | nil => simp
    | cons a ys ih => simp [List.flatMap_cons,ih,Nat.add_mul,Nat.add_comm]
  exact h xs

def parent (a : Assignment N.base.Var X) (x : R.Selected N) : P :=
  R.value x.val.1 x.property (a x.val.1 x.val.2)

def Respects (pi : R.Matrix N) (a : Assignment N.base.Var X) : Prop :=
  ∀ x y, pi x y = true → R.parent N a x = R.parent N a y

def Exact (pi : R.Matrix N) (a : Assignment N.base.Var X) : Prop :=
  ∀ x y, pi x y = true ↔ R.parent N a x = R.parent N a y

def Forced (pi : R.Matrix N) : Prop :=
  ∀ a : Assignment N.base.Var X, (∀ c ∈ N.original.constraints, c.Holds a) → R.Respects N pi a

/-- Relax only the input lists between distinct provisional blocks. Background
    lists are never modified, and the original list is restored at disequality. -/
def relaxConstraint (pi : R.Matrix N) (c : BinaryConstraint A N.base.Var) : BinaryConstraint A N.base.Var :=
  if hs : R.active c.s = true then
    if ht : R.active c.t = true then
      if pi ⟨⟨c.s,c.left⟩,hs⟩ ⟨⟨c.t,c.right⟩,ht⟩ then c
      else {c with allowed := fun z => c.allowed z ∨ R.equalList c.s c.t hs ht z}
    else c
  else c

def equalityConstraint (x y : R.Selected N) (same : Bool) : BinaryConstraint A N.base.Var where
  s := x.val.1
  t := y.val.1
  left := x.val.2
  right := y.val.2
  allowed := fun z => if same then R.equalList x.val.1 y.val.1 x.property y.property z
    else ¬ R.equalList x.val.1 y.val.1 x.property y.property z

theorem equalityConstraint_true (a : Assignment N.base.Var X) (x y : R.Selected N) :
    (R.equalityConstraint N x y true).Holds a ↔ R.parent N a x = R.parent N a y := by
  exact (R.reads _ _ _ _ _ _).symm

theorem equalityConstraint_false (a : Assignment N.base.Var X) (x y : R.Selected N) :
    (R.equalityConstraint N x y false).Holds a ↔ R.parent N a x ≠ R.parent N a y := by
  exact not_congr (R.reads _ _ _ _ _ _).symm

def imposed (pi : R.Matrix N) : List (BinaryConstraint A N.base.Var) :=
  ((R.pairs N).filter fun q => pi q.1 q.2).map fun q => R.equalityConstraint N q.1 q.2 true

def relaxed (pi : R.Matrix N) : FiniteListNetwork A :=
  {N.base with constraints := (N.base.constraints.map (R.relaxConstraint N pi) ++ N.background) ++ R.imposed N pi}

def separated (pi : R.Matrix N) (x y : R.Selected N) : FiniteListNetwork A :=
  {R.relaxed N pi with constraints := R.equalityConstraint N x y false :: (R.relaxed N pi).constraints}

theorem relaxConstraint_of_original (pi : R.Matrix N) (a : Assignment N.base.Var X)
    (c : BinaryConstraint A N.base.Var) (h : c.Holds a) : (R.relaxConstraint N pi c).Holds a := by
  unfold relaxConstraint
  split
  · split
    · split
      · exact h
      · exact Or.inl h
    · exact h
  · exact h

theorem relaxConstraint_restore (pi : R.Matrix N) (a : Assignment N.base.Var X)
    (he : R.Exact N pi a) (c : BinaryConstraint A N.base.Var) (h : (R.relaxConstraint N pi c).Holds a) : c.Holds a := by
  unfold relaxConstraint at h
  split at h
  · rename_i hs
    split at h
    · rename_i ht
      split at h
      · exact h
      · rename_i hpi
        rcases h with h | h
        · exact h
        · have hv := (R.reads c.s c.t hs ht _ _).mpr h
          have hp := (he ⟨⟨c.s,c.left⟩,hs⟩ ⟨⟨c.t,c.right⟩,ht⟩).mpr hv
          exact (hpi hp).elim
    · exact h
  · exact h

theorem imposed_iff (pi : R.Matrix N) (a : Assignment N.base.Var X) :
    (∀ c ∈ R.imposed N pi, c.Holds a) ↔ R.Respects N pi a := by
  constructor
  · intro h x y hpi
    apply (R.equalityConstraint_true N a x y).mp
    apply h
    apply List.mem_map.mpr
    exact ⟨(x,y),List.mem_filter.mpr ⟨R.pairs_cover N (x,y),hpi⟩,rfl⟩
  · intro h c hc
    obtain ⟨⟨x,y⟩,hq,rfl⟩ := List.mem_map.mp hc
    exact (R.equalityConstraint_true N a x y).mpr (h x y (List.mem_filter.mp hq).2)

/-- Exact semantic contract of the concrete relaxation. -/
theorem relaxed_holds (pi : R.Matrix N) (a : Assignment N.base.Var X) :
    (∀ c ∈ (R.relaxed N pi).constraints, c.Holds a) ↔
    (∀ c ∈ N.base.constraints, (R.relaxConstraint N pi c).Holds a) ∧
      (∀ c ∈ N.background, c.Holds a) ∧ R.Respects N pi a := by
  change (∀ c ∈ (N.base.constraints.map (R.relaxConstraint N pi) ++ N.background) ++ R.imposed N pi, c.Holds a) ↔ _
  constructor
  · intro h
    refine ⟨?_,?_,(R.imposed_iff N pi a).mp (fun c hc => h c (List.mem_append.mpr (Or.inr hc)))⟩
    · intro c hc
      exact h _ (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨c,hc,rfl⟩)))))
    · intro c hc
      exact h c (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hc))))
  · rintro ⟨hbase,hbg,hi⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
        exact hbase d hd
      · exact hbg c hc
    · exact (R.imposed_iff N pi a).mpr hi c hc

/-- An original witness survives every sound provisional relaxation. -/
theorem original_to_relaxed (pi : R.Matrix N) (hp : R.Forced N pi)
    {a : Assignment N.base.Var X} (ha : ∀ c ∈ N.original.constraints, c.Holds a) :
    ∀ c ∈ (R.relaxed N pi).constraints, c.Holds a :=
  (R.relaxed_holds N pi a).mpr ⟨fun c hc => R.relaxConstraint_of_original N pi a c
    (ha c (List.mem_append.mpr (Or.inl hc))),fun c hc => ha c (List.mem_append.mpr (Or.inr hc)),hp a ha⟩

/-- At a fixed point of the least-partition search, all original lists hold. -/
theorem relaxed_exact_to_original (pi : R.Matrix N) {a : Assignment N.base.Var X}
    (ha : ∀ c ∈ (R.relaxed N pi).constraints, c.Holds a) (he : R.Exact N pi a) :
    ∀ c ∈ N.original.constraints, c.Holds a := by
  obtain ⟨hbase,hbg,_⟩ := (R.relaxed_holds N pi a).mp ha
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact R.relaxConstraint_restore N pi a he c (hbase c hc)
  · exact hbg c hc

theorem separated_sat (pi : R.Matrix N) (x y : R.Selected N) :
    (R.separated N pi x y).Sat ↔ ∃ a : Assignment N.base.Var X,
      (∀ c ∈ (R.relaxed N pi).constraints, c.Holds a) ∧ R.parent N a x ≠ R.parent N a y := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,fun c hc => ha c (List.mem_cons_of_mem _ hc),
      (R.equalityConstraint_false N a x y).mp (ha _ List.mem_cons_self)⟩
  · rintro ⟨a,ha,hn⟩
    refine ⟨a,?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact (R.equalityConstraint_false N a x y).mpr hn
    · exact ha c hc

theorem relaxed_length_bound (pi : R.Matrix N) :
    (R.relaxed N pi).constraints.length ≤ N.base.constraints.length + N.background.length + (R.pairs N).length := by
  simp only [relaxed,List.length_append,List.length_map,imposed]
  exact Nat.add_le_add_left (List.length_filter_le _ _) _

end Scope
end NspFormalization.ParentSearch
