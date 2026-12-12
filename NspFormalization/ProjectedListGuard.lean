import NspFormalization.ProjectedGuardObstruction

namespace NspFormalization.ProjectedGuardObstruction

universe v a b

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s t : S} {P : Type a} {Q : Type b}
variable {V : S → Type v}

/-- A guard spoke is a single list between a network variable and
    a terminal. The list can use converse colours for an outgoing spoke. -/
structure Spoke (A : Palette.{0,v,0} S X) (V : S → Type v) (s : S) where
  sort : S
  node : V sort
  allowed : A.Colour sort s → Prop

def Spoke.Holds (e : Spoke A V s) (w : Assignment V X) (x : X s) : Prop :=
  e.allowed (A.colour e.sort s (w e.sort e.node) x)

/-- A finite network with the two guard spokes for each terminal pair. -/
structure ListGuard (A : Palette.{0,v,0} S X) (V : S → Type v) (s t : S) where
  constraints : List (BinaryConstraint A V)
  firstLeft : Spoke A V s
  secondLeft : Spoke A V s
  firstRight : Spoke A V t
  secondRight : Spoke A V t

namespace ListGuard

variable (J : ListGuard A V s t) (D : ParentOrder A s P) (E : ParentOrder A t Q)

def holds (p : D.Pair) (q : E.Pair) : Prop :=
  ∃ w : Assignment V X, (∀ c ∈ J.constraints, c.Holds w) ∧
    J.firstLeft.Holds w p.val.1 ∧ J.secondLeft.Holds w p.val.2 ∧
    J.firstRight.Holds w q.val.1 ∧ J.secondRight.Holds w q.val.2

theorem closed {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (ps : Fin n → D.Pair) (qs : Fin n → E.Pair) (hw : ∀ i, J.holds D E (ps i) (qs i)) :
    J.holds D E (D.eval hf ps) (E.eval hf qs) := by
  classical
  let ws (i : Fin n) := Classical.choose (hw i)
  have spec (i : Fin n) := Classical.choose_spec (hw i)
  let w := evaluate (columns ws) f
  have preserve {u : S} (e : Spoke A V u) (xs : Fin n → X u)
      (hs : ∀ i, e.Holds (ws i) (xs i)) : e.Holds w (f u xs) :=
    (listPreserving_iff f).mp hf e.sort u e.allowed (fun i => ws i e.sort e.node) xs hs
  exact ⟨w,fun c hc => (listPreserving_iff f).mp hf c.s c.t c.allowed
    (fun i => ws i c.s c.left) (fun i => ws i c.t c.right) (fun i => (spec i).1 c hc),
    preserve J.firstLeft _ (fun i => (spec i).2.1),
    preserve J.secondLeft _ (fun i => (spec i).2.2.1),
    preserve J.firstRight _ (fun i => (spec i).2.2.2.1),
    preserve J.secondRight _ (fun i => (spec i).2.2.2.2)⟩

end ListGuard

end NspFormalization.ProjectedGuardObstruction
