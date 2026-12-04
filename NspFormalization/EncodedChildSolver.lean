import NspFormalization.ChildAnnotations

namespace NspFormalization.RowSearch

universe b d w u v w'

namespace ChildData
variable {B : Type b} {D : Type d} {W : Type w} (G : ChildData B D W)
variable [DecidableEq B] [DecidableEq D]

/-- A display is counted at most once in the block budget. The variables
    themselves may have a repeated covering enumeration. -/
theorem size_le_vars (p : G.Partition) (hn : G.displays.Nodup) : G.size p ≤ G.vars.length := by
  have hcount (x : B) (ds : List D) (hds : ds.Nodup) :
      (ds.map fun e => if G.display x = e ∧ p.rep x = x then 1 else 0).sum ≤ 1 := by
    induction ds with
    | nil => simp
    | cons e ds ih =>
      obtain ⟨hne,hn'⟩ := List.nodup_cons.mp hds
      simp only [List.map_cons,List.sum_cons]
      by_cases h : G.display x = e ∧ p.rep x = x
      · have hz : (ds.map fun e => if G.display x = e ∧ p.rep x = x then 1 else 0).sum = 0 := by
          have hall : ds.map (fun e => if G.display x = e ∧ p.rep x = x then 1 else 0) = ds.map (fun _ => 0) := by
            apply List.map_congr_left
            intro f hf
            have hn : ¬ (G.display x = f ∧ p.rep x = x) := fun hh => hne (h.1 ▸ hh.1 ▸ hf)
            simp [hn]
          rw [hall]
          induction ds <;> simp_all
        rw [ite_eq_left h,hz]
      · simpa [h] using ih hn'
  have hf (vs : List B) :
      (G.displays.map fun e => (vs.filter fun x => decide (G.display x = e ∧ p.rep x = x)).length).sum ≤ vs.length := by
    induction vs with
    | nil => simp
    | cons x xs ih =>
      have he : G.displays.map (fun e => ((x::xs).filter fun y => decide (G.display y = e ∧ p.rep y = y)).length) =
          G.displays.map (fun e => (if G.display x = e ∧ p.rep x = x then 1 else 0) +
            (xs.filter fun y => decide (G.display y = e ∧ p.rep y = y)).length) := by
        apply List.map_congr_left
        intro e _
        by_cases h : G.display x = e ∧ p.rep x = x <;> simp [h,Nat.add_comm]
      rw [he,List.sum_map_add]
      have hx := hcount x G.displays hn
      simp only [List.length_cons]
      omega
  exact hf G.vars

end ChildData

variable {S : Type u} {X : S → Type v} {A : Palette S X}

namespace ChildEncoding
variable {N : ParentSearch.EncodedInput A} {D : Type d} (Q : ChildEncoding N D)
variable [DecidableEq (Variables N)] [DecidableEq D]

/-- All remaining hypotheses are geometric. The base/row oracle contracts,
    actual merger, and its progress bound are supplied by the compiler. -/
structure GeometryContract : Prop where
  indices : Q.IndexPlacement
  place : ∀ (p : Q.Partition) d, d ∈ Q.displays → ∀ x ∈ Q.data.active p d, (Q.data.row p d x).Placement
  combine : ∀ (p : Q.Partition) d, d ∈ Q.displays → ∀ x ∈ Q.data.active p d, (Q.data.row p d x).Combination
  assembly : ∀ p : Q.Partition, (Q.data.assembly p).Geometry

theorem contracts (E : PaletteEnumeration A) (O : LowerOracle N) (hc : Q.LowerCorrect E O)
    (geo : Q.GeometryContract) : Q.data.system.Contracts (Q.baseOracle E O) (Q.rowOracles E O) := by
  intro p
  exact ⟨Q.baseOracle_correct E O hc geo.indices p,Q.data.scoped_ok p,
    fun d hd => ⟨fun x hx => Q.rowOracle_correct E O hc geo.indices p d x hx,geo.place p d hd,geo.combine p d hd⟩,
    geo.assembly p⟩

omit [DecidableEq (Variables N)] [DecidableEq D] in
theorem original_sat : N.original.decode.Sat ↔ ∃ a : BackgroundWitness N, ∀ x y, source (N := N) x y a := by
  constructor
  · rintro ⟨a,ha⟩
    have h : ∀ c ∈ N.base.constraints ++ N.background, c.decode.Holds a :=
      fun c hc => ha _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
    rw [List.forall_mem_append] at h
    exact ⟨⟨a,h.2⟩,fun _ _ c hc _ _ => h.1 c hc⟩
  · rintro ⟨a,ha⟩
    refine ⟨a.val,?_⟩
    intro c hc
    change c ∈ (N.base.constraints ++ N.background).map NspFormalization.EncodedConstraint.decode at hc
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hc
    rw [← he]
    exact (List.mem_append.mp hq).elim (fun h => ha _ _ q h rfl rfl) (a.property q)

def solve (E : PaletteEnumeration A) (O : LowerOracle N) : System.Result :=
  Q.data.system.solve (Q.baseOracle E O) (Q.rowOracles E O) Q.data.singleton

/-- One complete windowed child solver with explicit encoded queries to the
    next level. It does not call the next solver on an unannotated row. -/
theorem solve_correct (E : PaletteEnumeration A) (O : LowerOracle N) (hc : Q.LowerCorrect E O)
    (geo : Q.GeometryContract) : (Q.solve E O).answer = true ↔ N.original.decode.Sat := by
  unfold solve
  rw [Q.data.singleton_solve _ _ (Q.contracts E O hc geo), original_sat]
  simp only [ChildEncoding.data,true_and]

/-- Uniform fifth-degree call bound on the number of variables. -/
theorem solve_calls (E : PaletteEnumeration A) (O : LowerOracle N) (hc : Q.LowerCorrect E O)
    (geo : Q.GeometryContract) (hn : Q.displays.Nodup) :
    (Q.solve E O).calls ≤ (N.base.varEnum.length+1)*(1+N.base.varEnum.length*(N.base.varEnum.length+1)^3) := by
  have h := (Q.data.system.solve_bound (Q.baseOracle E O) (Q.rowOracles E O)
    (Q.contracts E O hc geo) Q.data.merge_correct Q.data.singleton).1
  have hs : Q.data.system.size Q.data.singleton ≤ N.base.varEnum.length := Q.data.size_le_vars _ hn
  exact Nat.le_trans h (Nat.mul_le_mul (Nat.add_le_add_right hs 1)
    (Nat.add_le_add_left (Nat.mul_le_mul hs (Nat.pow_le_pow_left (Nat.add_le_add_right hs 1) _)) 1))

omit [DecidableEq (Variables N)] in
/-- Size of all concrete queries, including the complete index constraints. -/
theorem pairs_length : (pairs (N := N)).length = N.base.varEnum.length * N.base.varEnum.length := by
  unfold pairs
  generalize N.base.varEnum = xs
  have h (ys : List (Variables N)) : (ys.flatMap fun x => xs.map fun y => (x,y)).length = ys.length * xs.length := by
    induction ys with
    | nil => simp
    | cons a ys ih => simp [List.flatMap_cons,ih,Nat.add_mul,Nat.add_comm]
  exact h xs

theorem base_length (E : PaletteEnumeration A) (p : Q.Partition) :
    (Q.annotatedBase E p).constraints.length ≤ N.background.length + N.base.constraints.length + 2*(N.base.varEnum.length*N.base.varEnum.length) := by
  have hk : (Q.kept p).length ≤ N.base.constraints.length := List.length_filter_le _ _
  have ht : (Q.ties E p).length ≤ (pairs (N := N)).length := by simp only [ties,List.length_map]; exact List.length_filter_le _ _
  have hi : (Q.indexConstraints E (Q.baseIndex p)).length ≤ (pairs (N := N)).length := by
    simp only [indexConstraints,List.length_map]; exact List.length_filter_le _ _
  simp only [annotatedBase,AnnotatedQuery.constraints,List.length_append]
  rw [pairs_length] at ht hi
  omega

theorem test_length (E : PaletteEnumeration A) (p : Q.Partition) (d : D) (x : Variables N) (C T : List (Variables N)) :
    (Q.annotatedTest E p d x C T).constraints.length ≤ N.background.length + 2*N.base.constraints.length +
      2*(N.base.varEnum.length*N.base.varEnum.length) + C.length + T.length := by
  have hk : (Q.kept p).length ≤ N.base.constraints.length := List.length_filter_le _ _
  have hr : (Q.restored p x (C++T)).length ≤ N.base.constraints.length := List.length_filter_le _ _
  have ht : (Q.ties E p).length ≤ (pairs (N := N)).length := by simp only [ties,List.length_map]; exact List.length_filter_le _ _
  have hi : (Q.indexConstraints E (Q.testIndex p d x C)).length ≤ (pairs (N := N)).length := by
    simp only [indexConstraints,List.length_map]; exact List.length_filter_le _ _
  simp only [annotatedTest,AnnotatedQuery.constraints,List.length_append,List.length_map]
  rw [pairs_length] at ht hi
  omega

end ChildEncoding
end NspFormalization.RowSearch
