import NspFormalization.TwoCopyGuard
import NspFormalization.FinitePower

namespace NspFormalization
universe u v a b j
variable {S : Type u} {X : S → Type v} {A : Palette S X}

namespace PPDefinition
variable {J V : S → Type v} {g : Assignment J X} {R : Assignment V X → Prop}

/-- Actual pp definitions are preserved by every pinned list polymorphism. -/
theorem preserved (P : PPDefinition A g R) {n : Nat} {f : Operation X n}
    (hf : ListPreserving A f) (hp : Pins g f) : PreservesRelation f R := by
  classical
  intro ts hts
  have hw (r : Fin n) := (P.correct (ts r)).mp (hts r)
  let ws (r : Fin n) := Classical.choose (hw r)
  have spec (r : Fin n) := Classical.choose_spec (hw r)
  refine (P.correct _).mpr ⟨evaluate (columns ws) f,?_,?_,?_⟩
  · intro s x
    change f s (fun r => ws r s (P.frameVar s x)) = g s x
    rw [show (fun r => ws r s (P.frameVar s x)) = (fun _ => g s x) from funext (fun r => (spec r).1 s x)]
    exact hp s x
  · intro s x
    change f s (fun r => ws r s (P.terminalVar s x)) = f s (fun r => ts r s x)
    exact congrArg (f s) (funext fun r => (spec r).2.1 s x)
  · intro c hc
    exact (listPreserving_iff f).mp hf c.s c.t c.allowed
      (fun r => ws r c.s c.left) (fun r => ws r c.t c.right) (fun r => (spec r).2.2 c hc)

/-- The witness relation of an actual finite list network over a frame is
    itself pp-defined, without any further algebraic hypothesis. -/
def ofNetwork (hV : FiniteFamily V) (idx : ∀ t, J t → V t)
    (cs : List (BinaryConstraint A V)) : PPDefinition A g
      (fun a : Assignment V X => FixesFrame idx g a ∧ ∀ c ∈ cs, c.Holds a) where
  Var := V
  finite := hV
  frameVar := idx
  terminalVar := fun _ x => x
  constraints := cs
  correct a := by
    constructor
    · intro h
      exact ⟨a,h.1,fun _ _ => rfl,h.2⟩
    · rintro ⟨f,hp,he,hc⟩
      have eq : f = a := funext (fun t => funext (he t))
      subst f
      exact ⟨hp,hc⟩

end PPDefinition

namespace OrderPlacement
variable {J : S → Type v} {g : Assignment J X} {s : S} {α : Type a} [LinearOrder α]

/-- A reference fibre is specified by real lists to a fixed frame. Its
    ordered image need only be dense in the common order, not surjective. -/
def domainByLists (A : Palette S X) (g : Assignment J X) (s : S)
    (ls : ∀ t, J t → A.Colour t s → Prop) (x : X s) : Prop :=
  ∀ t j, ls t j (A.colour t s (g t j) x)

structure Reference (A : Palette S X) (g : Assignment J X) (s : S) (α : Type a) [LinearOrder α] where
  value : X s → α
  domainList : ∀ t, J t → A.Colour t s → Prop
  lessList : A.Colour s s → Prop
  reads : ∀ x y, domainByLists A g s domainList x → domainByLists A g s domainList y →
    (value x < value y ↔ lessList (A.colour s s x y))
  dense : ∀ a b : α, a < b → ∃ x, domainByLists A g s domainList x ∧ a < value x ∧ value x < b

namespace Reference
variable (R : Reference A g s α)

abbrev Domain := domainByLists A g s R.domainList
abbrev Point := {x : X s // R.Domain x}
abbrev val (x : R.Point) := R.value x.val

/-- The order on the fibre is read from the original fine colours. -/
theorem domain_closed {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (hp : Pins g f)
    (xs : Fin n → R.Point) : R.Domain (f s (fun r => (xs r).val)) := by
  intro t j
  have h := (listPreserving_iff f).mp hf t s (R.domainList t j) (fun _ => g t j)
    (fun r => (xs r).val) (fun r => (xs r).property t j)
  rwa [show f t (fun _ => g t j) = g t j from hp t j] at h

def op {n : Nat} (f : Operation X n) (hf : ListPreserving A f) (hp : Pins g f)
    (xs : Fin n → R.Point) : R.Point := ⟨f s (fun r => (xs r).val),R.domain_closed hf hp xs⟩

theorem lt_closed {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (hp : Pins g f)
    (xs ys : Fin n → R.Point) (h : ∀ r, R.val (xs r) < R.val (ys r)) :
    R.val (R.op f hf hp xs) < R.val (R.op f hf hp ys) := by
  apply (R.reads _ _ (R.op f hf hp xs).property (R.op f hf hp ys).property).mpr
  exact (listPreserving_iff f).mp hf s s R.lessList _ _ (fun r => (R.reads _ _ (xs r).property (ys r).property).mp (h r))

theorem domain_relabel (a : Relabelling A) (ha : ∀ t j, a.forward t (g t j) = g t j)
    (x : R.Point) : R.Domain (a.forward s x.val) := by
  intro t j
  rw [← ha t j,a.preserves]
  exact x.property t j

def relabel (a : Relabelling A) (ha : ∀ t j, a.forward t (g t j) = g t j) (x : R.Point) : R.Point :=
  ⟨a.forward s x.val,R.domain_relabel a ha x⟩

theorem lt_relabel (a : Relabelling A) (ha : ∀ t j, a.forward t (g t j) = g t j) (x y : R.Point) :
    R.val (R.relabel a ha x) < R.val (R.relabel a ha y) ↔ R.val x < R.val y := by
  rw [R.reads _ _ (R.relabel a ha x).property (R.relabel a ha y).property,R.reads _ _ x.property y.property]
  exact Iff.of_eq (congrArg R.lessList (a.preserves s s x.val y.val))

/-- The reversed orientation uses the converse fine lists. -/
abbrev reverse : Reference A g s αᵒᵈ where
  value := R.value
  domainList := R.domainList
  lessList c := R.lessList (A.converse s s c)
  reads x y hx hy := by
    change R.value y < R.value x ↔ _
    rw [R.reads y x hy hx,A.colour_converse]
  dense a b hab := by
    obtain ⟨x,hx,hb,ha⟩ := R.dense b a hab
    exact ⟨x,hx,ha,hb⟩

def MaxClosed {n : Nat} (F : (Fin n → R.Point) → R.Point) : Prop :=
  ∀ x y z : Fin n → R.Point, (∀ i, R.val (x i) < R.val (y i) ∨ R.val (x i) < R.val (z i)) →
    R.val (F x) < R.val (F y) ∨ R.val (F x) < R.val (F z)

def MinClosed {n : Nat} (F : (Fin n → R.Point) → R.Point) : Prop :=
  ∀ x y z : Fin n → R.Point, (∀ i, R.val (y i) < R.val (x i) ∨ R.val (z i) < R.val (x i)) →
    R.val (F y) < R.val (F x) ∨ R.val (F z) < R.val (F x)

end Reference

/-- A real finite display test. Its witnesses are actual typed tuples and
    its validity has an actual finite pp definition. All added comparisons
    (including those between two private copies) are colour-list readouts. -/
structure RealDisplay (R : Reference A g s α) (B : Type b) (V : S → Type v) where
  test : DisplayTest B α (Assignment V X)
  node : B → Sigma V
  value : ∀ i, X (node i).1 → α
  pos_eq : ∀ w i, test.pos w i = value i (w (node i).1 (node i).2)
  pp : PPDefinition A g test.valid
  betweenList : ∀ i j, A.Colour (node i).1 (node j).1 → Prop
  leftList : ∀ i, A.Colour s (node i).1 → Prop
  rightList : ∀ i, A.Colour (node i).1 s → Prop
  reads_between : ∀ w z, test.valid w → test.valid z → ∀ i j,
    (test.pos w i < test.pos z j ↔ betweenList i j (A.colour _ _ (w (node i).1 (node i).2) (z (node j).1 (node j).2)))
  reads_left : ∀ (x : R.Point) w, test.valid w → ∀ i,
    (R.val x < test.pos w i ↔ leftList i (A.colour _ _ x.val (w (node i).1 (node i).2)))
  reads_right : ∀ w (x : R.Point), test.valid w → ∀ i,
    (test.pos w i < R.val x ↔ rightList i (A.colour _ _ (w (node i).1 (node i).2) x.val))

namespace RealDisplay
variable {R : Reference A g s α} {B : Type b} {V : S → Type v} (D : RealDisplay R B V)

/-- Every mixed comparison between copies survives the real polymorphism. -/
theorem between_closed {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (hp : Pins g f)
    (ws zs : Fin n → Assignment V X) (hw : ∀ r, D.test.valid (ws r)) (hz : ∀ r, D.test.valid (zs r)) (i j : B)
    (h : ∀ r, D.test.pos (ws r) i < D.test.pos (zs r) j) :
    D.test.pos (evaluate (columns ws) f) i < D.test.pos (evaluate (columns zs) f) j := by
  apply (D.reads_between _ _ (D.pp.preserved hf hp ws hw) (D.pp.preserved hf hp zs hz) i j).mpr
  exact (listPreserving_iff f).mp hf _ _ _ _ _ (fun r => (D.reads_between _ _ (hw r) (hz r) i j).mp (h r))

theorem left_closed {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (hp : Pins g f)
    (xs : Fin n → R.Point) (ws : Fin n → Assignment V X) (hw : ∀ r, D.test.valid (ws r)) (i : B)
    (h : ∀ r, R.val (xs r) < D.test.pos (ws r) i) :
    R.val (R.op f hf hp xs) < D.test.pos (evaluate (columns ws) f) i := by
  apply (D.reads_left _ _ (D.pp.preserved hf hp ws hw) i).mpr
  exact (listPreserving_iff f).mp hf _ _ _ _ _ (fun r => (D.reads_left (xs r) _ (hw r) i).mp (h r))

theorem right_closed {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (hp : Pins g f)
    (ws : Fin n → Assignment V X) (xs : Fin n → R.Point) (hw : ∀ r, D.test.valid (ws r)) (i : B)
    (h : ∀ r, D.test.pos (ws r) i < R.val (xs r)) :
    D.test.pos (evaluate (columns ws) f) i < R.val (R.op f hf hp xs) := by
  apply (D.reads_right _ _ (D.pp.preserved hf hp ws hw) i).mpr
  exact (listPreserving_iff f).mp hf _ _ _ _ _ (fun r => (D.reads_right _ (xs r) (hw r) i).mp (h r))

theorem restrict_closed {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (hp : Pins g f)
    (cs : List (B × B)) (ws : Fin n → Assignment V X) (hw : ∀ r, (D.test.restrict cs).valid (ws r)) :
    (D.test.restrict cs).valid (evaluate (columns ws) f) := by
  refine ⟨D.pp.preserved hf hp _ (fun r => (hw r).1),?_⟩
  intro c hc
  exact D.between_closed hf hp ws ws (fun r => (hw r).1) (fun r => (hw r).1) c.1 c.2 (fun r => (hw r).2 c hc)

/-- A two-copy guard, including the added prefix comparisons, is preserved
    by actual pinned polymorphisms. No closure assumption on a hypothetical
    structure of order values is used. -/
theorem guard_closed {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (hp : Pins g f)
    (pre : List (B × B)) (x y z : B) (us vs ws : Fin n → R.Point)
    (h : ∀ r, (D.test.restrict pre).Guard x y z (R.val (us r)) (R.val (vs r)) (R.val (ws r))) :
    (D.test.restrict pre).Guard x y z (R.val (R.op f hf hp us)) (R.val (R.op f hf hp vs)) (R.val (R.op f hf hp ws)) := by
  classical
  let a (r : Fin n) := Classical.choose (h r)
  let b (r : Fin n) := Classical.choose (Classical.choose_spec (h r))
  have spec (r : Fin n) := Classical.choose_spec (Classical.choose_spec (h r))
  have ha (r : Fin n) : (D.test.restrict pre).valid (a r) := (spec r).1
  have hb (r : Fin n) : (D.test.restrict pre).valid (b r) := (spec r).2.1
  refine ⟨evaluate (columns a) f,evaluate (columns b) f,D.restrict_closed hf hp pre a ha,D.restrict_closed hf hp pre b hb,?_,?_,?_,?_,?_⟩
  · exact D.left_closed hf hp us a (fun r => (ha r).1) z (fun r => (spec r).2.2.1)
  · exact D.left_closed hf hp us b (fun r => (hb r).1) z (fun r => (spec r).2.2.2.1)
  · exact D.right_closed hf hp a vs (fun r => (ha r).1) y (fun r => (spec r).2.2.2.2.1)
  · exact D.right_closed hf hp b ws (fun r => (hb r).1) y (fun r => (spec r).2.2.2.2.2.1)
  · intro t ht
    exact ⟨D.between_closed hf hp a b (fun r => (ha r).1) (fun r => (hb r).1) x t (fun r => ((spec r).2.2.2.2.2.2 t ht).1),
      D.between_closed hf hp b a (fun r => (hb r).1) (fun r => (ha r).1) x t (fun r => ((spec r).2.2.2.2.2.2 t ht).2)⟩

/-- A failed first-element rule gives preservation of the max clause on
    the common reference fibre by all pinned list polymorphisms. -/
theorem failure_max [Finite B] [DenselyOrdered α] [NoMinOrder α]
    (x : B) (cs : List (B × B)) (hcs : ∀ c ∈ cs, c.1 ≠ x ∧ c.2 ≠ x)
    (hfirst : ∃ w, D.test.valid w ∧ D.test.First w x)
    (horder : ∃ w, (D.test.restrict cs).valid w)
    (hfail : ¬ ∃ w, (D.test.restrict cs).valid w ∧ D.test.First w x)
    {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (hp : Pins g f) :
    R.MaxClosed (R.op f hf hp) := by
  obtain ⟨pre,c,_,hguard⟩ := D.test.failed_prepend_guard x cs hcs hfirst horder hfail
  intro us vs ws h
  exact (hguard _ _ _).mp (D.guard_closed hf hp pre x c.1 c.2 us vs ws (fun r => (hguard _ _ _).mpr (h r)))

/-- All tests are available in the reverse orientation as well. The pp
    witness relation is unchanged, and mixed comparisons use converse lists. -/
def reverse : RealDisplay R.reverse B V where
  test := D.test.reverse
  node := D.node
  value := D.value
  pos_eq := D.pos_eq
  pp := D.pp
  betweenList i j c := D.betweenList j i (A.converse _ _ c)
  leftList i c := D.rightList i (A.converse _ _ c)
  rightList i c := D.leftList i (A.converse _ _ c)
  reads_between w z hw hz i j := by
    change D.test.pos z j < D.test.pos w i ↔ _
    rw [D.reads_between z w hz hw j i,A.colour_converse]
  reads_left x w hw i := by
    change D.test.pos w i < R.val x ↔ _
    rw [D.reads_right w x hw i,A.colour_converse]
  reads_right w x hw i := by
    change R.val x < D.test.pos w i ↔ _
    rw [D.reads_left x w hw i,A.colour_converse]

end RealDisplay

end OrderPlacement
end NspFormalization
