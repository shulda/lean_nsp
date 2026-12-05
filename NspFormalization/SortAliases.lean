import NspFormalization.ObstructionReduction

namespace NspFormalization.SortAliases

open BinaryExtraction

universe u v w

variable {S : Type v} {X : S → Type v} {A : Palette.{v,v,w} S X}
variable {R : Type u}

/-- Chosen actual representative sorts and globally equivariant real bijections. -/
structure Folding (A : Palette.{v,v,w} S X) (R : Type u) where
  representative : R → S
  owner : S → R
  owner_representative : ∀ r, owner (representative r) = r
  equiv : ∀ s, X s ≃ X (representative (owner s))
  equivariant : ∀ s (g : Relabelling A) x,
    equiv s (g.forward s x) = g.forward (representative (owner s)) (equiv s x)

namespace Folding
variable (F : Folding A R)

abbrev Point (r : R) := X (F.representative r)

/-- The palette is the actual induced family of representative sorts. -/
def palette : Palette R F.Point where
  Colour r t := A.Colour (F.representative r) (F.representative t)
  colour r t := A.colour (F.representative r) (F.representative t)
  identity r := A.identity (F.representative r)
  identity_iff r := A.identity_iff (F.representative r)
  converse r t := A.converse (F.representative r) (F.representative t)
  colour_converse r t := A.colour_converse (F.representative r) (F.representative t)

theorem representative_injective : Function.Injective F.representative :=
  fun _ _ h => (F.owner_representative _).symm.trans ((congrArg F.owner h).trans (F.owner_representative _))

/-- The transported colour is a complete readout of the original actual colour. -/
theorem colour_iff (hh : (full A).EdgeTransitive) {s t : S}
    (x x' : X s) (y y' : X t) :
    F.palette.colour (F.owner s) (F.owner t) (F.equiv s x) (F.equiv t y) =
      F.palette.colour (F.owner s) (F.owner t) (F.equiv s x') (F.equiv t y') ↔
    A.colour s t x y = A.colour s t x' y' := by
  constructor
  · intro h
    obtain ⟨g,_,hg⟩ := hh (F.representative (F.owner s)) (F.representative (F.owner t))
      (F.equiv s x,F.equiv t y) (F.equiv s x',F.equiv t y') h
    have hx : g.forward s x = x' := (F.equiv s).injective
      ((F.equivariant s g x).trans (congrArg Prod.fst hg))
    have hy : g.forward t y = y' := (F.equiv t).injective
      ((F.equivariant t g y).trans (congrArg Prod.snd hg))
    rw [← hx, ← hy, g.preserves]
  · intro h
    obtain ⟨g,_,hg⟩ := hh s t (x,y) (x',y') h
    have hx : g.forward s x = x' := congrArg Prod.fst hg
    have hy : g.forward t y = y' := congrArg Prod.snd hg
    change A.colour _ _ (F.equiv s x) (F.equiv t y) = A.colour _ _ (F.equiv s x') (F.equiv t y')
    rw [← hx, ← hy, F.equivariant, F.equivariant, g.preserves]

/-- Transport the list of allowed colours by its actual witnesses, ignoring unrealized colours. -/
def allowed {s t : S} (L : A.Colour s t → Prop) : F.palette.Colour (F.owner s) (F.owner t) → Prop :=
  fun p => ∃ x : X s, ∃ y : X t,
    L (A.colour s t x y) ∧ F.palette.colour _ _ (F.equiv s x) (F.equiv t y) = p

theorem allowed_iff (hh : (full A).EdgeTransitive) {s t : S} (L : A.Colour s t → Prop)
    (x : X s) (y : X t) :
    F.allowed L (F.palette.colour _ _ (F.equiv s x) (F.equiv t y)) ↔ L (A.colour s t x y) := by
  constructor
  · rintro ⟨a,b,ha,hb⟩
    rw [← (F.colour_iff hh a x b y).mp hb]
    exact ha
  · intro h
    exact ⟨x,y,h,rfl⟩

/-- Distinct old variables keep their identities even when their sorts are identified. -/
def Var (V : S → Type v) (r : R) := {a : Sigma V // F.owner a.1 = r}

def varAt (V : S → Type v) (s : S) (x : V s) : F.Var V (F.owner s) := ⟨⟨s,x⟩,rfl⟩

def variableMap {V : S → Type v} (a : Sigma V) : Sigma (F.Var V) :=
  ⟨F.owner a.1,F.varAt V a.1 a.2⟩

theorem variableMap_surjective {V : S → Type v} : Function.Surjective (F.variableMap (V := V)) := by
  rintro ⟨r,⟨⟨s,x⟩,h⟩⟩
  change F.owner s = r at h
  subst r
  exact ⟨⟨s,x⟩,rfl⟩

theorem variableMap_injective {V : S → Type v} : Function.Injective (F.variableMap (V := V)) := by
  intro a b h
  exact congrArg (fun q : Sigma (F.Var V) => q.2.val) h

/-- Transport every value using the chosen actual equivariant bijection. -/
def foldAssignment {V : S → Type v} (f : Assignment V X) : Assignment (F.Var V) F.Point :=
  fun _r a => a.property ▸ F.equiv a.val.1 (f a.val.1 a.val.2)

@[simp] theorem foldAssignment_variable {V : S → Type v} (f : Assignment V X) (s : S) (x : V s) :
    F.foldAssignment f (F.owner s) (F.varAt V s x) = F.equiv s (f s x) := rfl

def unfoldAssignment {V : S → Type v} (f : Assignment (F.Var V) F.Point) : Assignment V X :=
  fun s x => (F.equiv s).symm (f (F.owner s) (F.varAt V s x))

@[simp] theorem equiv_unfoldAssignment {V : S → Type v} (f : Assignment (F.Var V) F.Point)
    (s : S) (x : V s) : F.equiv s (F.unfoldAssignment f s x) = f (F.owner s) (F.varAt V s x) := by
  simp [unfoldAssignment]

@[simp] theorem unfold_foldAssignment {V : S → Type v} (f : Assignment V X) :
    F.unfoldAssignment (F.foldAssignment f) = f := by
  funext s x
  simp [unfoldAssignment]

@[simp] theorem fold_unfoldAssignment {V : S → Type v} (f : Assignment (F.Var V) F.Point) :
    F.foldAssignment (F.unfoldAssignment f) = f := by
  funext r a
  rcases a with ⟨⟨s,x⟩,h⟩
  change F.owner s = r at h
  subst r
  exact F.equiv_unfoldAssignment f s x

/-- Each old constraint gives exactly one new constraint. -/
def constraint {V : S → Type v} (c : BinaryConstraint A V) : BinaryConstraint F.palette (F.Var V) where
  s := F.owner c.s
  t := F.owner c.t
  left := F.varAt V c.s c.left
  right := F.varAt V c.t c.right
  allowed := F.allowed c.allowed

theorem constraint_fold_iff (hh : (full A).EdgeTransitive) {V : S → Type v}
    (c : BinaryConstraint A V) (f : Assignment V X) :
    (F.constraint c).Holds (F.foldAssignment f) ↔ c.Holds f := by
  change F.allowed c.allowed (F.palette.colour _ _ (F.equiv c.s (f c.s c.left)) (F.equiv c.t (f c.t c.right))) ↔ _
  exact F.allowed_iff hh c.allowed _ _

theorem constraint_unfold_iff (hh : (full A).EdgeTransitive) {V : S → Type v}
    (c : BinaryConstraint A V) (f : Assignment (F.Var V) F.Point) :
    (F.constraint c).Holds f ↔ c.Holds (F.unfoldAssignment f) := by
  simpa only [F.fold_unfoldAssignment] using F.constraint_fold_iff hh c (F.unfoldAssignment f)

/-- A finite network on the old sorts becomes one on the actual representatives. -/
def network (N : FiniteListNetwork A) : FiniteListNetwork F.palette where
  Var := F.Var N.Var
  varEnum := N.varEnum.map F.variableMap
  covers a := by
    obtain ⟨b,rfl⟩ := F.variableMap_surjective a
    exact List.mem_map.mpr ⟨b,N.covers b,rfl⟩
  constraints := N.constraints.map F.constraint

theorem network_counts (N : FiniteListNetwork A) :
    (F.network N).varEnum.length = N.varEnum.length ∧ (F.network N).constraints.length = N.constraints.length := by
  simp [network]

theorem network_sat_iff (hh : (full A).EdgeTransitive) (N : FiniteListNetwork A) :
    (F.network N).Sat ↔ N.Sat := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨F.unfoldAssignment f,?_⟩
    intro c hc
    exact (F.constraint_unfold_iff hh c f).mp (hf (F.constraint c) (List.mem_map.mpr ⟨c,hc,rfl⟩))
  · rintro ⟨f,hf⟩
    refine ⟨F.foldAssignment f,?_⟩
    intro c hc
    obtain ⟨c',hc',rfl⟩ := List.mem_map.mp hc
    exact (F.constraint_fold_iff hh c' f).mpr (hf c' hc')

/-- Reattach all removed sorts to an operation on the representatives. -/
def liftOp {n : Nat} (f : Operation F.Point n) : Operation X n :=
  fun s xs => (F.equiv s).symm (f (F.owner s) (fun k => F.equiv s (xs k)))

@[simp] theorem equiv_liftOp {n : Nat} (f : Operation F.Point n) (s : S) (xs : Power X n s) :
    F.equiv s (F.liftOp f s xs) = f (F.owner s) (fun k => F.equiv s (xs k)) := by
  simp [liftOp]

theorem liftOp_preserves {n : Nat} (hh : (full A).EdgeTransitive) {f : Operation F.Point n}
    (hf : ListPreserving F.palette f) : ListPreserving A (F.liftOp f) := by
  rintro ⟨⟨s,xs⟩,⟨t,ys⟩⟩
  obtain ⟨k,hk⟩ := hf (⟨F.owner s,fun k => F.equiv s (xs k)⟩,⟨F.owner t,fun k => F.equiv t (ys k)⟩)
  refine ⟨k,(F.colour_iff hh (F.liftOp f s xs) (xs k) (F.liftOp f t ys) (ys k)).mp ?_⟩
  rw [F.equiv_liftOp, F.equiv_liftOp]
  exact hk

/-- Conjugation by the real sort bijections preserves projection terms and composition. -/
theorem liftOp_projection {n : Nat} (k : Fin n) :
    F.liftOp (projection (X := F.Point) k) = projection (X := X) k := by
  funext s xs
  simp [liftOp,projection]

theorem liftOp_compose {n m : Nat} (f : Operation F.Point n) (g : Fin n → Operation F.Point m) :
    F.liftOp (compose f g) = compose (F.liftOp f) (fun k => F.liftOp (g k)) := by
  funext s xs
  apply (F.equiv s).injective
  simp [compose]

theorem liftOp_idempotent {n : Nat} (f : Operation F.Point n)
    (hf : ∀ r (x : F.Point r), f r (diagonal x) = x) :
    ∀ s (x : X s), F.liftOp f s (diagonal x) = x := by
  intro s x
  apply (F.equiv s).injective
  rw [F.equiv_liftOp]
  exact hf (F.owner s) (F.equiv s x)

/-- Every equation between two minors of an operation survives reattachment. -/
theorem liftOp_minor_identity {n k : Nat} (f : Operation F.Point n) (p q : Fin n → Fin k)
    (hf : ∀ r (a : Power F.Point k r), f r (a ∘ p) = f r (a ∘ q)) :
    ∀ s (a : Power X k s), F.liftOp f s (a ∘ p) = F.liftOp f s (a ∘ q) := by
  intro s a
  apply (F.equiv s).injective
  rw [F.equiv_liftOp, F.equiv_liftOp]
  exact hf (F.owner s) (fun i => F.equiv s (a i))

/-- Restricting an original operation to actual representatives preserves their lists. -/
def restrictOp {n : Nat} (f : Operation X n) : Operation F.Point n := fun r => f (F.representative r)

theorem restrictOp_preserves {n : Nat} {f : Operation X n} (hf : ListPreserving A f) :
    ListPreserving F.palette (F.restrictOp f) := by
  rintro ⟨⟨r,xs⟩,⟨t,ys⟩⟩
  exact hf (⟨F.representative r,xs⟩,⟨F.representative t,ys⟩)

/-- Any real relabelling of the representatives lifts to a real relabelling of all sorts. -/
def liftRelabelling (hh : (full A).EdgeTransitive) (g : Relabelling F.palette) : Relabelling A where
  forward s x := (F.equiv s).symm (g.forward (F.owner s) (F.equiv s x))
  backward s x := (F.equiv s).symm (g.backward (F.owner s) (F.equiv s x))
  backward_forward s x := by simp [g.backward_forward]
  forward_backward s x := by simp [g.forward_backward]
  preserves s t x y := by
    apply (F.colour_iff hh _ x _ y).mp
    simp only [Equiv.apply_symm_apply]
    exact g.preserves _ _ _ _

/-- Automorphisms restrict to actual representative carriers. -/
def restrictRelabelling (g : Relabelling A) : Relabelling F.palette where
  forward r := g.forward (F.representative r)
  backward r := g.backward (F.representative r)
  backward_forward r := g.backward_forward (F.representative r)
  forward_backward r := g.forward_backward (F.representative r)
  preserves r t := g.preserves (F.representative r) (F.representative t)

theorem edgeTransitive (hh : (full A).EdgeTransitive) : (full F.palette).EdgeTransitive := by
  intro r t e d he
  obtain ⟨g,_,hg⟩ := hh (F.representative r) (F.representative t) e d he
  refine ⟨F.restrictRelabelling g, ?_, hg⟩
  intro s x
  exact nomatch x

end Folding
end NspFormalization.SortAliases
