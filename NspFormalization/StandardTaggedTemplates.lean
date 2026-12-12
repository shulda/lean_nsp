import NspFormalization.StandardLeafTable
import CslibFrontier.Computability.PolyTime.CSP.ToCNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

namespace NspFormalization.StandardTaggedTemplates

open Cslib.Logic.PL Cslib.Complexity StandardLeafTable
universe u v

/-- Finite data for one CSP template and a chosen conservative ternary WNU. -/
structure Template where
  Domain : Type v
  Rel : Type
  domainFinite : Fintype Domain
  relFinite : Fintype Rel
  default : Domain
  arity : Rel → Nat
  sem : Rel → List Domain → Bool
  op : Domain → Domain → Domain → Domain
  conservative : ∀ a b c, op a b c = a ∨ op a b c = b ∨ op a b c = c
  wnu : WNU3 op
  polymorphism : CSP.HasPolymorphism arity sem (indexed op)

variable {n : Nat} (T : Fin n → Template.{v})

/-- The extra fibre supplies one value also when the list is empty. -/
abbrev Fibre : Option (Fin n) → Type v
  | none => ULift.{v} Unit
  | some i => (T i).Domain

instance (i : Option (Fin n)) : Fintype (Fibre T i) :=
  match i with
  | none => inferInstanceAs (Fintype (ULift.{v} Unit))
  | some i => (T i).domainFinite

instance (i : Fin n) : Fintype (T i).Rel := (T i).relFinite

abbrev Domain := Sigma (Fibre T)
abbrev Rel := Σ i : Fin n, (T i).Rel

def tag (i : Fin n) (x : (T i).Domain) : Domain T := ⟨some i,x⟩

def untag? (i : Fin n) (x : Domain T) : Option (T i).Domain :=
  if h : x.1 = some i then some (cast (congrArg (Fibre T) h) x.2) else none

@[simp] theorem untag_tag (i : Fin n) (x : (T i).Domain) : untag? T i (tag T i x) = some x := by
  change (if h : (some i : Option (Fin n)) = some i then
    some (cast (congrArg (Fibre T) h) x) else none) = some x
  exact dite_eq_left rfl

theorem untag_eq (i : Fin n) (x : Domain T) (y : (T i).Domain) :
    untag? T i x = some y ↔ tag T i y = x := by
  cases x with
  | mk j x =>
    by_cases h : j = some i
    · subst j
      change untag? T i (tag T i x) = some y ↔ tag T i y = tag T i x
      constructor
      · intro he
        have hxy : x = y := Option.some.inj ((untag_tag T i x).symm.trans he)
        exact congrArg (tag T i) hxy.symm
      · intro he
        have hxy : y = x := eq_of_heq (Sigma.mk.inj_iff.mp he).2
        exact (untag_tag T i x).trans (congrArg some hxy.symm)
    · rw [untag?,dite_eq_right h]
      constructor
      · intro he
        cases he
      · intro he
        exact (h (congrArg Sigma.fst he).symm).elim

def unpack (i : Fin n) : List (Domain T) → Option (List (T i).Domain)
  | [] => some []
  | x :: xs =>
    match untag? T i x, unpack i xs with
    | some a, some as => some (a :: as)
    | _, _ => none

@[simp] theorem unpack_map (i : Fin n) (xs : List (T i).Domain) :
    unpack T i (xs.map (tag T i)) = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [unpack,ih]

theorem unpack_eq_map (i : Fin n) {xs : List (Domain T)} {ys : List (T i).Domain}
    (h : unpack T i xs = some ys) : ys.map (tag T i) = xs := by
  induction xs generalizing ys with
  | nil =>
    have he : [] = ys := Option.some.inj h
    subst ys
    rfl
  | cons x xs ih =>
    cases hx : untag? T i x <;> cases ht : unpack T i xs <;> simp [unpack,hx,ht] at h
    rename_i a as
    subst ys
    exact congrArg₂ List.cons ((untag_eq T i x a).mp hx) (ih ht)

def taggedArity (r : Rel T) : Nat := (T r.1).arity r.2

def taggedSem (r : Rel T) (xs : List (Domain T)) : Bool :=
  match unpack T r.1 xs with
  | none => false
  | some ys => (T r.1).sem r.2 ys

def project (i : Fin n) (x : Domain T) : (T i).Domain :=
  (untag? T i x).getD (T i).default

@[simp] theorem project_tag (i : Fin n) (x : (T i).Domain) :
    project T i (tag T i x) = x := by simp [project]

theorem eval_tagged (i : Fin n) (r : (T i).Rel) (xs : List (T i).Domain) :
    taggedSem T ⟨i,r⟩ (xs.map (tag T i)) = (T i).sem r xs := by
  simp [taggedSem]

theorem sem_recover (i : Fin n) (r : (T i).Rel) (xs : List (Domain T))
    (h : taggedSem T ⟨i,r⟩ xs = true) :
    (T i).sem r (xs.map (project T i)) = true ∧
      (xs.map (project T i)).map (tag T i) = xs := by
  cases hx : unpack T i xs with
  | none => simp [taggedSem,hx] at h
  | some ys =>
    have he : ys.map (tag T i) = xs := unpack_eq_map T i hx
    have hy : (T i).sem r ys = true := by simpa [taggedSem,hx] using h
    rw [← he]
    simpa [List.map_map,Function.comp_def] using hy

def fibreOp (i : Option (Fin n)) : Fibre T i → Fibre T i → Fibre T i → Fibre T i :=
  match i with
  | none => fun a _ _ => a
  | some i => (T i).op

/-- The computable extension uses the repeated tag on a mixed triple. -/
def operation (a b c : Domain T) : Domain T :=
  if hab : b.1 = a.1 then
    if hac : c.1 = a.1 then ⟨a.1, fibreOp T a.1 a.2 (hab ▸ b.2) (hac ▸ c.2)⟩ else a
  else if c.1 = b.1 then b else a

theorem operation_eq : operation T = extend (fibreOp T) := by
  funext a b c
  classical
  by_cases hab : b.1 = a.1 <;> by_cases hac : c.1 = a.1 <;> by_cases hbc : c.1 = b.1 <;>
    simp [operation,extend,hab,hac,hbc]

@[simp] theorem operation_tag (i : Fin n) (a b c : (T i).Domain) :
    operation T (tag T i a) (tag T i b) (tag T i c) = tag T i ((T i).op a b c) := by
  rw [operation_eq]
  exact extend_same (fibreOp T) (.some i) a b c

theorem tagged_conservative (a b c : Domain T) :
    operation T a b c = a ∨ operation T a b c = b ∨ operation T a b c = c := by
  rw [operation_eq]
  apply extend_conservative
  intro i
  cases i with
  | none => intro a b c; exact Or.inl rfl
  | some i => exact (T i).conservative

theorem tagged_wnu : WNU3 (operation T) := by
  rw [operation_eq]
  apply extend_wnu
  intro i
  cases i with
  | none =>
    intro a b
    have h : b = a := @Subsingleton.elim (ULift.{v} Unit) inferInstance _ _
    subst b
    exact ⟨rfl,rfl,rfl⟩
  | some i => exact (T i).wnu

theorem tagged_poly : CSP.HasPolymorphism (taggedArity T) (taggedSem T) (indexed (operation T)) := by
  rintro ⟨i,r⟩ rows hrows
  change Fin 3 → Fin ((T i).arity r) → Domain T at rows
  change ∀ j : Fin 3, taggedSem T ⟨i,r⟩ (List.ofFn (rows j)) = true at hrows
  let base (j : Fin 3) (k : Fin ((T i).arity r)) := project T i (rows j k)
  have read (j : Fin 3) := sem_recover T i r (List.ofFn (rows j)) (hrows j)
  have good (j : Fin 3) : (T i).sem r (List.ofFn (base j)) = true := by
    simpa only [List.map_ofFn, Function.comp_def, base] using (read j).1
  have tags (j : Fin 3) : tag T i ∘ base j = rows j := by
    apply List.ofFn_inj.mp
    simpa only [List.map_ofFn, Function.comp_def, base] using (read j).2
  have hbase := (T i).polymorphism r base good
  let out (k : Fin ((T i).arity r)) := indexed (T i).op (fun j => base j k)
  have he (k : Fin ((T i).arity r)) :
      indexed (operation T) (fun j => rows j k) = tag T i (out k) := by
    change operation T (rows 0 k) (rows 1 k) (rows 2 k) = _
    rw [← congrFun (tags 0) k,← congrFun (tags 1) k,← congrFun (tags 2) k]
    exact operation_tag T i _ _ _
  change taggedSem T ⟨i,r⟩ (List.ofFn (fun k : Fin ((T i).arity r) => indexed (operation T) (fun j => rows j k))) = true
  have hencode := eval_tagged T i r (List.ofFn out)
  rw [List.map_ofFn] at hencode
  rw [funext he]
  change taggedSem T ⟨i,r⟩ (List.ofFn (tag T i ∘ out)) = true
  change (T i).sem r (List.ofFn out) = true at hbase
  exact hencode.trans hbase

/-- The single finite target, computable from the finite indexed family. -/
def aggregate : Template.{v} where
  Domain := Domain T
  Rel := Rel T
  domainFinite := inferInstance
  relFinite := inferInstance
  default := ⟨none,⟨()⟩⟩
  arity := taggedArity T
  sem := taggedSem T
  op := operation T
  conservative := tagged_conservative T
  wnu := tagged_wnu T
  polymorphism := tagged_poly T

theorem empty_domain (T : Fin 0 → Template.{v}) (x : (aggregate T).Domain) :
    x = (aggregate T).default := by
  rcases x with ⟨i,x⟩
  cases i with
  | none => exact congrArg (fun y : ULift.{v} Unit => (⟨none,y⟩ : Domain T)) (Subsingleton.elim _ _)
  | some i => exact Fin.elim0 i

variable {V : Type u}

def tagConstraint (i : Fin n) (c : Constraint (T i).Rel V) : Constraint (Rel T) V :=
  ⟨⟨i,c.rel⟩,c.scope⟩

def tagInstance (i : Fin n) (I : CSP (T i).Rel V) : CSP (Rel T) V :=
  I.map (tagConstraint T i)

theorem tag_wellFormed (i : Fin n) (I : CSP (T i).Rel V) :
    (tagInstance T i I).WellFormed (taggedArity T) ↔ I.WellFormed (T i).arity := by
  constructor
  · intro h c hc
    exact h _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
  · intro h c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    exact h d hd

theorem tag_sat (i : Fin n) (I : CSP (T i).Rel V) :
    (tagInstance T i I).Satisfiable (taggedSem T) ↔ I.Satisfiable (T i).sem := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨project T i ∘ f,List.all_eq_true.mpr ?_⟩
    intro c hc
    have he := List.all_eq_true.mp h (tagConstraint T i c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
    have hsem : taggedSem T ⟨i,c.rel⟩ (c.scope.map f) = true := he
    simpa [Constraint.eval,List.map_map] using (sem_recover T i c.rel (c.scope.map f) hsem).1
  · rintro ⟨f,h⟩
    refine ⟨tag T i ∘ f,List.all_eq_true.mpr ?_⟩
    intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    change taggedSem T ⟨i,d.rel⟩ (d.scope.map (tag T i ∘ f)) = true
    rw [← List.map_map,eval_tagged]
    exact List.all_eq_true.mp h d hd

theorem tag_exact (i : Fin n) (I : CSP (T i).Rel Nat) :
    tagInstance T i I ∈ ExactCSPSAT (Domain T) (taggedArity T) (taggedSem T) ↔
      I ∈ ExactCSPSAT (T i).Domain (T i).arity (T i).sem := by
  rw [ExactCSPSAT.mem_iff, ExactCSPSAT.mem_iff, tag_wellFormed, tag_sat]

section Time
open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

/-- Tagging the fixed relation alphabet is polynomial on the native
    binary encoding and leaves every variable name unchanged. -/
theorem tag_time (i : Fin n) (e : (T i).Rel ↪ List Bool) (out : Rel T ↪ List Bool) :
    ComputableInPolyTime (tagInstance (V := Nat) T i) (encCSP e encNat) (encCSP out encNat) := by
  unfold tagInstance tagConstraint
  apply ComputableInPolyTime.map
  apply encConstraint_mk_polyTime
  · exact (of_finite (fun r : (T i).Rel => (⟨i,r⟩ : Rel T))).comp (encConstraint_rel_polyTime id')
  · exact encConstraint_scope_polyTime id'

theorem tag_reducible (i : Fin n) (e : (T i).Rel ↪ List Bool) (out : Rel T ↪ List Bool) :
    PolyTimeReducible (encCSP e encNat) (encCSP out encNat)
      (ExactCSPSAT (T i).Domain (T i).arity (T i).sem)
      (ExactCSPSAT (Domain T) (taggedArity T) (taggedSem T)) :=
  ⟨tagInstance T i,tag_time T i e out,fun I => (tag_exact T i I).symm⟩

end Time

/-- Aggregate a list using its actual list positions as the tags. -/
def aggregateList (candidates : List Template.{v}) : Template.{v} :=
  aggregate candidates.get

theorem tag_list_exact (candidates : List Template.{v}) (i : Fin candidates.length)
    (I : CSP (candidates.get i).Rel Nat) :
    tagInstance candidates.get i I ∈ ExactCSPSAT (aggregateList candidates).Domain
        (aggregateList candidates).arity (aggregateList candidates).sem ↔
      I ∈ ExactCSPSAT (candidates.get i).Domain (candidates.get i).arity (candidates.get i).sem :=
  tag_exact candidates.get i I

theorem empty_list_domain (x : (aggregateList ([] : List Template.{v})).Domain) :
    x = (aggregateList ([] : List Template.{v})).default :=
  empty_domain _ x

end NspFormalization.StandardTaggedTemplates
