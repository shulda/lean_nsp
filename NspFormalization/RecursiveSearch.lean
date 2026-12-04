import NspFormalization.ParentChildBridge

namespace NspFormalization.ParentSearch

open RowSearch
universe u v p
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {V : S → Type v}

/-- The variable family and its enumeration remain fixed at all levels.
    Only the lists and the history of index annotations change. -/
structure RecursiveInput (A : Palette S X) (V : S → Type v) where
  source : List (EncodedConstraint A V)
  hard : List (EncodedConstraint A V)
  indices : List (Sigma V → Nat)

namespace RecursiveInput
variable (xs : List (Sigma V)) (cover : ∀ x, x ∈ xs)

abbrev encode (I : RecursiveInput A V) : EncodedInput A :=
  ⟨⟨V,xs,cover,I.source⟩,I.hard⟩

abbrev Sat (I : RecursiveInput A V) : Prop := (I.encode xs cover).original.decode.Sat

/-- Keep the newly produced indices as well as all previous index data. -/
def descend (I : RecursiveInput A V) {P : Type p} (R : EncodedScope A P)
    (E : PaletteEnumeration A) (pi : R.Matrix (I.encode xs cover))
    (test : Option (R.Selected (I.encode xs cover) × R.Selected (I.encode xs cover)))
    (windows : List (EncodedConstraint A V))
    (q : ChildEncoding.AnnotatedQuery (R.windowInput E (I.encode xs cover) pi test windows)) : RecursiveInput A V :=
  ⟨q.source,q.hard,q.indices::I.indices⟩

@[simp] theorem descend_sat (I : RecursiveInput A V) {P : Type p} (R : EncodedScope A P)
    (E : PaletteEnumeration A) (pi : R.Matrix (I.encode xs cover))
    (test : Option (R.Selected (I.encode xs cover) × R.Selected (I.encode xs cover)))
    (windows : List (EncodedConstraint A V))
    (q : ChildEncoding.AnnotatedQuery (R.windowInput E (I.encode xs cover) pi test windows)) :
    (I.descend xs cover R E pi test windows q).Sat xs cover ↔ q.network.decode.Sat := Iff.rfl

end RecursiveInput

variable (E : PaletteEnumeration A) (xs : List (Sigma V)) (cover : ∀ x, x ∈ xs)
variable [DecidableEq (Sigma V)]

/-- A layer is constructed for the current actual annotated input. The
    geometric proofs are erased; a solver only uses its finite query data. -/
structure Layer (I : RecursiveInput A V) where
  P : Type p
  D : Type p
  decD : DecidableEq D
  scope : EncodedScope A P
  family : scope.WindowFamily E (I.encode xs cover) D

namespace Layer
variable {E xs cover} {I : RecursiveInput A V} (L : Layer.{u,v,p} E xs cover I)

/-- The only unproved inputs at one level are geometric. They do not refer
    to the recursive solver or to an instance-dependent decision procedure. -/
structure Geometry : Prop where
  windows : ∀ pi, L.scope.decode.Valid (I.encode xs cover).decode pi → ∀ test,
    (L.scope.query E (I.encode xs cover) pi test).decode.Sat →
    (L.scope.windowInput E (I.encode xs cover) pi test (L.family.windows pi test)).original.decode.Sat
  child : ∀ pi, L.scope.decode.Valid (I.encode xs cover).decode pi → ∀ test,
    letI := L.decD
    (L.family.child pi test).GeometryContract
  least : ∀ pi, L.scope.decode.Valid (I.encode xs cover).decode pi →
    (L.scope.decode.relaxed (I.encode xs cover).decode pi).Sat →
    L.scope.decode.LeastAttained (I.encode xs cover).decode pi
  nodup : ∀ pi test, (L.family.child pi test).displays.Nodup

def lower (next : RecursiveInput A V → Bool) :
    letI := L.decD
    L.family.Lower := fun pi test q => next (I.descend xs cover L.scope E pi test (L.family.windows pi test) q)

def run (next : RecursiveInput A V → Bool) : Result :=
  letI := L.decD
  L.family.solveLower (L.lower next)

/-- The validity of the next stage is required only for legal annotated
    queries of valid parent matrices, not for arbitrary index histories. -/
def ValidDescent (valid : RecursiveInput A V → Prop) : Prop :=
  letI := L.decD
  ∀ pi, L.scope.decode.Valid (I.encode xs cover).decode pi → ∀ test,
    let Q := L.family.child pi test
    (∀ p : Q.Partition, valid (I.descend xs cover L.scope E pi test (L.family.windows pi test) (Q.annotatedBase E p))) ∧
    ∀ p d x C T, x ∈ Q.data.active p d → (Q.data.row p d x).Legal C T →
      valid (I.descend xs cover L.scope E pi test (L.family.windows pi test) (Q.annotatedTest E p d x C T))

theorem lower_correct (next : RecursiveInput A V → Bool) {valid : RecursiveInput A V → Prop}
    (hn : ∀ J, valid J → (next J = true ↔ J.Sat xs cover)) (h : L.Geometry)
    (hd : L.ValidDescent valid) :
    letI := L.decD
    L.family.Correct (L.lower next) := by
  let := L.decD
  refine ⟨h.windows,h.child,?_⟩
  intro pi hv test
  constructor
  · intro p
    exact hn _ ((hd pi hv test).1 p)
  · intro p d x C T hx hl
    exact hn _ ((hd pi hv test).2 p d x C T hx hl)

theorem run_correct (next : RecursiveInput A V → Bool) {valid : RecursiveInput A V → Prop}
    (hn : ∀ J, valid J → (next J = true ↔ J.Sat xs cover)) (h : L.Geometry)
    (hd : L.ValidDescent valid) :
    (L.run next).answer = true ↔ I.Sat xs cover := by
  let := L.decD
  exact L.family.solveLower_correct _ (L.lower_correct next hn h hd) h.least

def layerBound (n : Nat) : Nat := (n+1)*(1+n*n)*((n+1)*(1+n*(n+1)^3))

theorem run_bound (next : RecursiveInput A V → Bool) {valid : RecursiveInput A V → Prop}
    (hn : ∀ J, valid J → (next J = true ↔ J.Sat xs cover)) (h : L.Geometry)
    (hd : L.ValidDescent valid) : (L.run next).calls ≤ layerBound xs.length := by
  let := L.decD
  exact L.family.solveLower_bound _ (L.lower_correct next hn h hd) h.least h.nodup

end Layer

/-- A fixed list of parent types, each with a constructor for its actual
    window family. A constructor may inspect the accumulated index history. -/
abbrev Plan := List (∀ I : RecursiveInput A V, Layer.{u,v,p} E xs cover I)

def solveRecursive (leaf : RecursiveInput A V → Bool) (plan : Plan.{u,v,p} E xs cover) :
    RecursiveInput A V → Bool :=
  match plan with
  | [] => leaf
  | step::rest => fun I => ((step I).run (solveRecursive leaf rest)).answer

/-- Inductive contract for the ancestor-first plan. Every valid input at a
    level must have the geometric certificates and produce valid lower inputs.
    The predicate at the next level can depend on the accumulated annotations. -/
inductive PlanCorrect (leaf : RecursiveInput A V → Bool) :
    Plan.{u,v,p} E xs cover → (RecursiveInput A V → Prop) → Prop
  | leaf {valid} (h : ∀ I, valid I → (leaf I = true ↔ I.Sat xs cover)) : PlanCorrect leaf [] valid
  | step {l : ∀ I : RecursiveInput A V, Layer.{u,v,p} E xs cover I} {rest valid nextValid}
      (tail : PlanCorrect leaf rest nextValid)
      (geo : ∀ I, valid I → (l I).Geometry)
      (desc : ∀ I, valid I → (l I).ValidDescent nextValid) : PlanCorrect leaf (l::rest) valid

/-- A uniform leaf specification and the concrete geometric obligations
    at each level give correctness for the executable recursive solver. -/
theorem solveRecursive_correct (leaf : RecursiveInput A V → Bool) (plan : Plan.{u,v,p} E xs cover)
    (valid : RecursiveInput A V → Prop) (h : PlanCorrect E xs cover leaf plan valid) :
    ∀ I, valid I → (solveRecursive E xs cover leaf plan I = true ↔ I.Sat xs cover) := by
  induction h with
  | leaf h => exact h
  | @step l rest valid nextValid tail geo desc ih =>
    intro I hI
    change ((l I).run (solveRecursive E xs cover leaf rest)).answer = true ↔ _
    exact (l I).run_correct _ ih (geo I hI) (desc I hI)

/-- The bound on direct recursive queries of each actual layer is uniform
    in the input's source and protected lists. -/
theorem recursive_step_bound (leaf : RecursiveInput A V → Bool) (plan : Plan.{u,v,p} E xs cover)
    (step : ∀ I : RecursiveInput A V, Layer.{u,v,p} E xs cover I)
    (valid nextValid : RecursiveInput A V → Prop)
    (tail : PlanCorrect E xs cover leaf plan nextValid)
    (geo : ∀ I, valid I → (step I).Geometry)
    (desc : ∀ I, valid I → (step I).ValidDescent nextValid) (I : RecursiveInput A V) (hI : valid I) :
    ((step I).run (solveRecursive E xs cover leaf plan)).calls ≤ Layer.layerBound xs.length :=
  (step I).run_bound _ (solveRecursive_correct E xs cover leaf plan nextValid tail) (geo I hI) (desc I hI)

end NspFormalization.ParentSearch
