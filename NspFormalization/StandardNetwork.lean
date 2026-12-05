import NspFormalization.EncodedNetwork
import CslibFrontier.Computability.Complexity.Problems.CSP.ExactArity
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin

namespace NspFormalization.StandardNetwork

open Cslib.Logic.PL Cslib.Complexity
open Cslib.Encoding (encNat)

universe v j
variable {S : Type} {X : S → Type v} (A : Palette.{0,v,0} S X)

/-- The fixed alphabet contains all unary sort guards and all typed binary lists. -/
abbrev Rel : Type := S ⊕ (Σ s : S, Σ t : S, A.Colour s t → Bool)

instance [Finite S] [∀ s t, Finite (A.Colour s t)] : Finite (Rel A) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let (s t : S) : Fintype (A.Colour s t) := Fintype.ofFinite _
  exact Finite.of_fintype _

/-- Fix one finite alphabet encoding independently of every instance. -/
noncomputable def encRel [Finite S] [∀ s t, Finite (A.Colour s t)] : Rel A ↪ List Bool := by
  classical
  letI : Fintype (Rel A) := Fintype.ofFinite _
  exact (Fintype.equivFin (Rel A)).toEmbedding.trans
    ((show Fin (Fintype.card (Rel A)) ↪ Nat from ⟨Fin.val, Fin.val_injective⟩).trans encNat)

noncomputable def encoding [Finite S] [∀ s t, Finite (A.Colour s t)] :
    CSP (Rel A) Nat ↪ List Bool := encCSP (encRel A) encNat

def arity : Rel A → Nat
  | .inl _ => 1
  | .inr _ => 2

variable [DecidableEq S]

/-- Exact-arity semantics on the tagged union of the actual carriers. -/
def sem : Rel A → List (Sigma X) → Bool
  | .inl s, [x] => decide (x.1 = s)
  | .inr ⟨s,t,L⟩, [x,y] =>
    if hx : x.1 = s then
      if hy : y.1 = t then L (A.colour s t (hx ▸ x.2) (hy ▸ y.2)) else false
    else false
  | _, _ => false

@[simp] theorem guard_iff (s : S) (x : Sigma X) :
    sem A (.inl s) [x] = true ↔ x.1 = s := by simp [sem]

@[simp] theorem edge_iff (s t : S) (L : A.Colour s t → Bool) (x y : Sigma X) :
    sem A (.inr ⟨s,t,L⟩) [x,y] = true ↔
      ∃ (a : X s) (b : X t), x = ⟨s,a⟩ ∧ y = ⟨t,b⟩ ∧ L (A.colour s t a b) = true := by
  rcases x with ⟨s',a⟩
  rcases y with ⟨t',b⟩
  by_cases hs : s' = s
  · subst s'
    by_cases ht : t' = t
    · subst t'; simp [sem]
    · simp [sem,ht]
  · simp [sem,hs]

omit [DecidableEq S] in
theorem tag_cast (x : Sigma X) (s : S) (h : x.1 = s) :
    x = ⟨s,h ▸ x.2⟩ := by
  rcases x with ⟨t,a⟩
  cases h
  rfl

/-- The native decision problem, without a second notion of complexity. -/
def problem : Set (CSP (Rel A) Nat) := ExactCSPSAT (Sigma X) (arity A) (sem A)

theorem eval_iff {V : Type j} (F : CSP (Rel A) V) (f : V → Sigma X) :
    F.eval (sem A) f = true ↔ ∀ c ∈ F, sem A c.rel (c.scope.map f) = true := by
  simp [CSP.eval, Constraint.eval, List.all_eq_true]

variable {A}

/-- Every variable is declared, even if it is absent from the binary lists.
    Repetitions in the covering enumeration do not impose extra conditions. -/
noncomputable def compileWith (N : FiniteListNetwork A) (name : Sigma N.Var → Nat) :
    CSP (Rel A) Nat := by
  classical
  exact (N.varEnum.map fun x => ⟨.inl x.1, [name x]⟩) ++
    (N.constraints.map fun c =>
      ⟨.inr ⟨c.s,c.t,fun z => decide (c.allowed z)⟩,
        [name ⟨c.s,c.left⟩, name ⟨c.t,c.right⟩]⟩)

omit [DecidableEq S] in
theorem compileWith_wellFormed (N : FiniteListNetwork A) (name : Sigma N.Var → Nat) :
    (compileWith N name).WellFormed (arity A) := by
  classical
  intro c hc
  rcases List.mem_append.mp hc with hc|hc
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
    rfl
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
    rfl

omit [DecidableEq S] in
theorem compileWith_length (N : FiniteListNetwork A) (name : Sigma N.Var → Nat) :
    (compileWith N name).length = N.varEnum.length + N.constraints.length := by
  classical
  simp [compileWith]

/-- The standard semantics uses a total assignment on Nat, hence an extension
    outside the occurring variables requires a nonempty tagged domain. -/
theorem compileWith_correct [Nonempty (Sigma X)] (N : FiniteListNetwork A)
    (name : Sigma N.Var → Nat) (hinj : Function.Injective name) :
    compileWith N name ∈ problem A ↔ N.Sat := by
  classical
  rw [problem, ExactCSPSAT.mem_iff, and_iff_right (compileWith_wellFormed N name)]
  constructor
  · rintro ⟨f,hf⟩
    have he := (eval_iff A _ f).mp hf
    have hsort (s : S) (x : N.Var s) : (f (name ⟨s,x⟩)).1 = s := by
      apply (guard_iff A s _).mp
      exact he _ (List.mem_append_left _ (List.mem_map.mpr ⟨⟨s,x⟩,N.covers _,rfl⟩))
    let g : Assignment N.Var X := fun s x => hsort s x ▸ (f (name ⟨s,x⟩)).2
    have hg (s : S) (x : N.Var s) : f (name ⟨s,x⟩) = ⟨s,g s x⟩ := by
      exact tag_cast (f (name ⟨s,x⟩)) s (hsort s x)
    refine ⟨g,?_⟩
    intro c hc
    have h := he _ (List.mem_append_right _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
    change sem A (.inr ⟨c.s,c.t,fun z => decide (c.allowed z)⟩)
      [f (name ⟨c.s,c.left⟩), f (name ⟨c.t,c.right⟩)] = true at h
    rw [hg,hg] at h
    simpa [sem, BinaryConstraint.Holds] using h
  · rintro ⟨g,hg⟩
    let f : Nat → Sigma X := fun n => if h : ∃ x, name x = n then
      ⟨(Classical.choose h).1, g (Classical.choose h).1 (Classical.choose h).2⟩
      else Classical.choice inferInstance
    have hf (x : Sigma N.Var) : f (name x) = ⟨x.1,g x.1 x.2⟩ := by
      unfold f
      split
      · rename_i h
        have he : Classical.choose h = x := hinj (Classical.choose_spec h)
        rw [he]
      · rename_i h
        exact False.elim (h ⟨x,rfl⟩)
    refine ⟨f,(eval_iff A _ f).mpr ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc|hc
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
      simp [hf,sem]
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
      change sem A (.inr ⟨x.s,x.t,fun z => decide (x.allowed z)⟩)
        [f (name ⟨x.s,x.left⟩), f (name ⟨x.t,x.right⟩)] = true
      simp only [hf]
      simpa [sem,BinaryConstraint.Holds] using hg x hx

/-- Dense first-occurrence names; their values are bounded by the covering
    enumeration, regardless of the original labels of the variables. -/
noncomputable def name (N : FiniteListNetwork A) (x : Sigma N.Var) : Nat := by
  classical
  exact N.varEnum.idxOf x

theorem name_injective (N : FiniteListNetwork A) : Function.Injective (name N) := by
  classical
  intro x y h
  exact (List.idxOf_inj (N.covers x)).mp h

theorem name_lt (N : FiniteListNetwork A) (x : Sigma N.Var) : name N x < N.varEnum.length := by
  classical
  exact List.idxOf_lt_length_iff.mpr (N.covers x)

noncomputable def compile (N : FiniteListNetwork A) : CSP (Rel A) Nat :=
  compileWith N (name N)

theorem compile_correct [Nonempty (Sigma X)] (N : FiniteListNetwork A) :
    compile N ∈ problem A ↔ N.Sat := compileWith_correct N _ (name_injective N)

/-- The empty total carrier is an explicit special case: there is no total
    Nat assignment in the native language, even on the empty list. -/
theorem empty_problem (h : ¬ Nonempty (Sigma X)) : problem A = ∅ := by
  ext F
  constructor
  · rintro ⟨_,f,_⟩
    exact False.elim (h ⟨f 0⟩)
  · intro hF
    exact False.elim hF

omit [DecidableEq S] in
theorem sat_empty_carrier (h : ¬ Nonempty (Sigma X)) (N : FiniteListNetwork A) :
    N.Sat ↔ IsEmpty (Sigma N.Var) := by
  constructor
  · rintro ⟨f,_⟩
    exact ⟨fun x => h ⟨⟨x.1,f x.1 x.2⟩⟩⟩
  · intro e
    let f : Assignment N.Var X := fun s x => (e.false ⟨s,x⟩).elim
    exact ⟨f,fun c _ => (e.false ⟨c.s,c.left⟩).elim⟩


/-- The two arity-correct forms of a standard constraint. This is a parser
    view of the native syntax, not an alternative decision-problem encoding. -/
inductive Atom (A : Palette.{0,v,0} S X) : Type
  | guard (s : S) (n : Nat)
  | edge (s t : S) (allowed : A.Colour s t → Bool) (n m : Nat)

namespace Atom

def toConstraint : Atom A → Constraint (Rel A) Nat
  | .guard s n => ⟨.inl s,[n]⟩
  | .edge s t L n m => ⟨.inr ⟨s,t,L⟩,[n,m]⟩

def parse (c : Constraint (Rel A) Nat) : Option (Atom A) :=
  match c.rel,c.scope with
  | .inl s,[n] => some (.guard s n)
  | .inr ⟨s,t,L⟩,[n,m] => some (.edge s t L n m)
  | _,_ => none

omit [DecidableEq S] in
@[simp] theorem parse_toConstraint (a : Atom A) : parse a.toConstraint = some a := by
  cases a <;> rfl

omit [DecidableEq S] in
theorem parse_of_arity (c : Constraint (Rel A) Nat)
    (h : c.scope.length = arity A c.rel) : ∃ a : Atom A, parse c = some a ∧ a.toConstraint = c := by
  rcases c with ⟨r,l⟩
  cases r with
  | inl s =>
    cases l with
    | nil => simp [arity] at h
    | cons n rest =>
      cases rest with
      | nil => exact ⟨.guard s n,rfl,rfl⟩
      | cons m tail => simp [arity] at h
  | inr e =>
    rcases e with ⟨s,t,L⟩
    cases l with
    | nil => simp [arity] at h
    | cons n rest =>
      cases rest with
      | nil => simp [arity] at h
      | cons m tail =>
        cases tail with
        | nil => exact ⟨.edge s t L n m,rfl,rfl⟩
        | cons k rest => simp [arity] at h

def tags : Atom A → List (S × Nat)
  | .guard s n => [(s,n)]
  | .edge s t _ n m => [(s,n),(t,m)]

theorem tags_of_eval (a : Atom A) (f : Nat → Sigma X)
    (h : sem A a.toConstraint.rel (a.toConstraint.scope.map f) = true)
    (s : S) (n : Nat) (hm : (s,n) ∈ a.tags) : (f n).1 = s := by
  cases a with
  | guard t m =>
    have he : (s,n) = (t,m) := by simpa [tags] using hm
    injection he with hs hn
    subst t; subst m
    exact (guard_iff A s _).mp h
  | edge t u L m k =>
    obtain ⟨x,y,hx,hy,_⟩ := (edge_iff A t u L (f m) (f k)).mp h
    simp only [tags,List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with he|he <;> injection he with hs hn
    · subst t; subst m; exact congrArg Sigma.fst hx
    · subst u; subst k; exact congrArg Sigma.fst hy

end Atom

/-- Read the native CSP list in its arity-correct parser view. -/
def atoms (F : CSP (Rel A) Nat) : List (Atom A) := F.filterMap Atom.parse

omit [DecidableEq S] in
theorem atoms_roundtrip (F : CSP (Rel A) Nat) (h : F.WellFormed (arity A)) :
    (atoms F).map Atom.toConstraint = F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    obtain ⟨a,ha,hc⟩ := Atom.parse_of_arity c (h c (by simp))
    have ht : CSP.WellFormed (arity A) F := fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp [atoms,ha,hc,show (F.filterMap Atom.parse).map Atom.toConstraint = F from ih ht]

def tags (as : List (Atom A)) : List (S × Nat) := as.flatMap Atom.tags

def Coherent (as : List (Atom A)) : Prop :=
  ∀ s t n, (s,n) ∈ tags as → (t,n) ∈ tags as → s = t

/-- A finite executable consistency guard on all variable occurrences. -/
def tagsAgree (as : List (Atom A)) : Bool :=
  (tags as).all fun p => (tags as).all fun q => decide (p.2 = q.2 → p.1 = q.1)

theorem tagsAgree_iff (as : List (Atom A)) : tagsAgree as = true ↔ Coherent as := by
  simp only [tagsAgree,List.all_eq_true,decide_eq_true_eq,Coherent]
  constructor
  · intro h s t n hs ht
    exact h (s,n) hs (t,n) ht rfl
  · intro h p hp q hq he
    rcases p with ⟨s,n⟩
    rcases q with ⟨t,m⟩
    dsimp at he
    subst m
    exact h s t n hp hq

omit [DecidableEq S] in
theorem mem_tags {as : List (Atom A)} {a : Atom A} (ha : a ∈ as)
    {p : S × Nat} (hp : p ∈ a.tags) : p ∈ tags as := List.mem_flatMap.mpr ⟨a,ha,hp⟩

/-- All variables that occur, including guards with no incident binary list.
    Membership, rather than a bound on the numerical name, makes this finite. -/
abbrev Var (as : List (Atom A)) (s : S) : Type v :=
  ULift.{v} {n : Nat // (s,n) ∈ tags as}

def varOf (as : List (Atom A)) (s : S) (n : Nat) (h : (s,n) ∈ tags as) : Var as s :=
  ⟨⟨n,h⟩⟩

def nameOf (as : List (Atom A)) (x : Sigma (Var as)) : Nat := x.2.down.val

omit [DecidableEq S] in
theorem nameOf_injective (as : List (Atom A)) (h : Coherent as) :
    Function.Injective (nameOf as) := by
  rintro ⟨s,⟨⟨n,hs⟩⟩⟩ ⟨t,⟨⟨m,ht⟩⟩⟩ he
  change n = m at he
  subst m
  have hst := h s t n hs ht
  subst t
  rfl

def enumOf (as : List (Atom A)) : List (Sigma (Var as)) :=
  (tags as).attach.map fun p => ⟨p.val.1,varOf as p.val.1 p.val.2 p.property⟩

omit [DecidableEq S] in
theorem enumOf_covers (as : List (Atom A)) (x : Sigma (Var as)) : x ∈ enumOf as := by
  rcases x with ⟨s,⟨⟨n,h⟩⟩⟩
  exact List.mem_map.mpr ⟨⟨(s,n),h⟩,List.mem_attach _ _,rfl⟩

/-- Unary guards become variable declarations; every binary occurrence retains
    its full list, including empty lists and repeated endpoints. -/
def binaryOf (as : List (Atom A)) : {a : Atom A // a ∈ as} →
    Option (BinaryConstraint A (Var as))
  | ⟨.guard _ _,_⟩ => none
  | ⟨.edge s t L n m,ha⟩ => some
    { s := s, t := t,
      left := varOf as s n (mem_tags ha (by simp [Atom.tags])),
      right := varOf as t m (mem_tags ha (by simp [Atom.tags])),
      allowed := fun z => L z = true }

def decodeAtoms (as : List (Atom A)) : FiniteListNetwork A where
  Var := Var as
  varEnum := enumOf as
  covers := enumOf_covers as
  constraints := as.attach.filterMap (binaryOf as)

theorem tag_of_solution (as : List (Atom A)) (f : Nat → Sigma X)
    (hf : CSP.eval (sem A) f (as.map Atom.toConstraint) = true)
    (s : S) (n : Nat) (h : (s,n) ∈ tags as) : (f n).1 = s := by
  obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp h
  exact a.tags_of_eval f ((eval_iff A _ f).mp hf _ (List.mem_map.mpr ⟨a,ha,rfl⟩)) s n hs

/-- Decode *all* arity-correct native instances, including instances lacking
    explicit unary guards. Binary occurrences also declare their endpoint sorts. -/
theorem atoms_correct [Nonempty (Sigma X)] (as : List (Atom A)) :
    CSP.Satisfiable (sem A) (as.map Atom.toConstraint) ↔
      Coherent as ∧ (decodeAtoms as).Sat := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    have hsort := tag_of_solution as f hf
    let g : Assignment (Var as) X := fun s x => hsort s x.down.val x.down.property ▸ (f x.down.val).2
    have hg (s : S) (x : Var as s) : f x.down.val = ⟨s,g s x⟩ :=
      tag_cast (f x.down.val) s (hsort s x.down.val x.down.property)
    refine ⟨fun s t n hs ht => (hsort s n hs).symm.trans (hsort t n ht),⟨g,?_⟩⟩
    intro c hc
    obtain ⟨⟨a,ha⟩,_,he⟩ := List.mem_filterMap.mp hc
    cases a with
    | guard s n => simp [binaryOf] at he
    | edge s t L n m =>
      simp only [binaryOf] at he
      have he' := Option.some.inj he
      subst c
      have h := (eval_iff A _ f).mp hf _ (List.mem_map.mpr ⟨Atom.edge s t L n m,ha,rfl⟩)
      change sem A (.inr ⟨s,t,L⟩) [f n,f m] = true at h
      let x : Var as s := varOf as s n (mem_tags ha (by simp [Atom.tags]))
      let y : Var as t := varOf as t m (mem_tags ha (by simp [Atom.tags]))
      have hx : f n = ⟨s,g s x⟩ := hg s x
      have hy : f m = ⟨t,g t y⟩ := hg t y
      -- Use congruence on the two slots separately (they may have the same name).
      have hxy := (edge_iff A s t L (f n) (f m)).mp h
      obtain ⟨a,b,ha',hb',hab⟩ := hxy
      have hax : a = g s x := by
        have e : (⟨s,a⟩ : Sigma X) = ⟨s,g s x⟩ := ha'.symm.trans hx
        simpa using e
      have hby : b = g t y := by
        have e : (⟨t,b⟩ : Sigma X) = ⟨t,g t y⟩ := hb'.symm.trans hy
        simpa using e
      simpa [BinaryConstraint.Holds,x,y,hax,hby] using hab
  · rintro ⟨hc,⟨g,hg⟩⟩
    let f : Nat → Sigma X := fun n => if h : ∃ x, nameOf as x = n then
      ⟨(Classical.choose h).1,g (Classical.choose h).1 (Classical.choose h).2⟩
      else Classical.choice inferInstance
    have hf (x : Sigma (Var as)) : f (nameOf as x) = ⟨x.1,g x.1 x.2⟩ := by
      unfold f
      split
      · rename_i h
        have he : Classical.choose h = x := nameOf_injective as hc (Classical.choose_spec h)
        rw [he]
      · rename_i h
        exact False.elim (h ⟨x,rfl⟩)
    refine ⟨f,(eval_iff A _ f).mpr ?_⟩
    intro c hmem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hmem
    cases a with
    | guard s n =>
      let x := varOf as s n (mem_tags ha (by simp [Atom.tags]))
      have hx : f n = ⟨s,g s x⟩ := hf ⟨s,x⟩
      exact (guard_iff A s (f n)).mpr (congrArg Sigma.fst hx)
    | edge s t L n m =>
      let x := varOf as s n (mem_tags ha (by simp [Atom.tags]))
      let y := varOf as t m (mem_tags ha (by simp [Atom.tags]))
      have hx : f n = ⟨s,g s x⟩ := hf ⟨s,x⟩
      have hy : f m = ⟨t,g t y⟩ := hf ⟨t,y⟩
      have he : ∃ c ∈ (decodeAtoms as).constraints,
          c = {s:=s,t:=t,left:=x,right:=y,allowed:=fun z => L z = true} := by
        refine ⟨_,List.mem_filterMap.mpr ⟨⟨Atom.edge s t L n m,ha⟩,List.mem_attach _ _,rfl⟩,rfl⟩
      obtain ⟨c,hc',rfl⟩ := he
      exact (edge_iff A s t L (f n) (f m)).mpr ⟨g s x,g t y,hx,hy,hg _ hc'⟩

/-- The complete native language equivalence; malformed scopes and conflicting
    sort requirements are explicitly rejected. -/
theorem problem_iff [Nonempty (Sigma X)] (F : CSP (Rel A) Nat) :
    F ∈ problem A ↔ F.WellFormed (arity A) ∧
      Coherent (atoms F) ∧ (decodeAtoms (atoms F)).Sat := by
  rw [problem,ExactCSPSAT.mem_iff]
  constructor
  · rintro ⟨h,hSat⟩
    refine ⟨h,(atoms_correct (atoms F)).mp ?_⟩
    rwa [atoms_roundtrip F h]
  · rintro ⟨h,hSat⟩
    refine ⟨h,?_⟩
    simpa only [atoms_roundtrip F h] using (atoms_correct (atoms F)).mpr hSat

/-- Both syntactic guards are executable on the native CSP data. -/
def valid (F : CSP (Rel A) Nat) : Bool :=
  F.validArity (arity A) && tagsAgree (atoms F)

theorem valid_iff (F : CSP (Rel A) Nat) : valid F = true ↔
    F.WellFormed (arity A) ∧ Coherent (atoms F) := by
  simp only [valid,Bool.and_eq_true,CSP.validArity_eq_true_iff,tagsAgree_iff]

theorem problem_iff_valid [Nonempty (Sigma X)] (F : CSP (Rel A) Nat) :
    F ∈ problem A ↔ valid F = true ∧ (decodeAtoms (atoms F)).Sat := by
  rw [problem_iff,valid_iff,and_assoc]


omit [DecidableEq S] in
/-- The parser and covering enumeration do not allocate up to the largest
    numerical variable name. Their list lengths are linear in the input. -/
theorem tags_length_le (as : List (Atom A)) : (tags as).length ≤ 2 * as.length := by
  induction as with
  | nil => simp [tags]
  | cons a rest ih =>
    cases a <;> simp [tags,Atom.tags] at ih ⊢ <;> omega

omit [DecidableEq S] in
theorem decode_enum_length_le (F : CSP (Rel A) Nat) :
    (decodeAtoms (atoms F)).varEnum.length ≤ 2 * F.length := by
  have h := tags_length_le (atoms F)
  have hF : (atoms F).length ≤ F.length := List.length_filterMap_le _ _
  simpa [decodeAtoms,enumOf] using le_trans h (Nat.mul_le_mul_left 2 hF)

/-- An executable forward compiler when the finite lists and variable names
    are provided as data. It agrees with the semantic compiler. -/
def compileEncodedWith [∀ s t, DecidableEq (A.Colour s t)]
    (N : EncodedNetwork A) (nm : Sigma N.Var → Nat) : CSP (Rel A) Nat :=
  (N.varEnum.map fun x => ⟨.inl x.1,[nm x]⟩) ++
  (N.constraints.map fun c =>
    ⟨.inr ⟨c.s,c.t,fun z => decide (z ∈ c.allowed)⟩,
      [nm ⟨c.s,c.left⟩,nm ⟨c.t,c.right⟩]⟩)

omit [DecidableEq S] in
theorem compileEncodedWith_eq [∀ s t, DecidableEq (A.Colour s t)]
    (N : EncodedNetwork A) (nm : Sigma N.Var → Nat) :
    compileEncodedWith N nm = compileWith N.decode nm := by
  classical
  unfold compileEncodedWith compileWith EncodedNetwork.decode
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  congr 2
  apply congrArg (fun m : A.Colour c.s c.t → Bool =>
    (⟨c.s,c.t,m⟩ : Σ s : S, Σ t : S, A.Colour s t → Bool))
  funext z
  apply Bool.eq_iff_iff.mpr
  simp

theorem compileEncodedWith_correct [∀ s t, DecidableEq (A.Colour s t)] [Nonempty (Sigma X)]
    (N : EncodedNetwork A) (nm : Sigma N.Var → Nat) (hinj : Function.Injective nm) :
    compileEncodedWith N nm ∈ problem A ↔ N.decode.Sat := by
  rw [compileEncodedWith_eq]
  exact compileWith_correct _ _ hinj

end NspFormalization.StandardNetwork
