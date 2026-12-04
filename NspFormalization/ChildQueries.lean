import NspFormalization.ChildPartition
import NspFormalization.EncodedNetwork

namespace NspFormalization.RowSearch

universe u v w d
variable {S : Type u} {X : S → Type v} {A : Palette S X}

abbrev Variables (N : ParentSearch.EncodedInput A) := Sigma N.base.Var
abbrev BackgroundWitness (N : ParentSearch.EncodedInput A) :=
  {a : Assignment N.base.Var X // ∀ c ∈ N.background, c.decode.Holds a}

namespace EncodedConstraint
variable {V : S → Type v}
def leftVar (c : NspFormalization.EncodedConstraint A V) : Sigma V := ⟨c.s,c.left⟩
def rightVar (c : NspFormalization.EncodedConstraint A V) : Sigma V := ⟨c.t,c.right⟩
end EncodedConstraint

/-- The order on each display is read from the fine colours. The comparison
    between distinct displays can be an arbitrary fixed order of displays;
    their actual window constraints belong to the background lists. -/
structure ChildEncoding (N : ParentSearch.EncodedInput A) (D : Type d) where
  displays : List D
  covers : ∀ d, d ∈ displays
  display : Variables N → D
  cmp : (x y : Variables N) → A.Colour x.1 y.1 → Ordering
  refl : ∀ a : BackgroundWitness N, ∀ x, cmp x x (A.colour x.1 x.1 (a.val x.1 x.2) (a.val x.1 x.2)) = .eq
  trans : ∀ a : BackgroundWitness N, ∀ x y z,
    cmp x y (A.colour x.1 y.1 (a.val x.1 x.2) (a.val y.1 y.2)) ≠ .gt →
    cmp y z (A.colour y.1 z.1 (a.val y.1 y.2) (a.val z.1 z.2)) ≠ .gt →
    cmp x z (A.colour x.1 z.1 (a.val x.1 x.2) (a.val z.1 z.2)) ≠ .gt
  total : ∀ a : BackgroundWitness N, ∀ x y,
    cmp x y (A.colour x.1 y.1 (a.val x.1 x.2) (a.val y.1 y.2)) ≠ .gt ∨
    cmp y x (A.colour y.1 x.1 (a.val y.1 y.2) (a.val x.1 x.2)) ≠ .gt
  tie : ∀ a : BackgroundWitness N, ∀ x y,
    cmp x y (A.colour x.1 y.1 (a.val x.1 x.2) (a.val y.1 y.2)) = .eq ↔
    cmp x y (A.colour x.1 y.1 (a.val x.1 x.2) (a.val y.1 y.2)) ≠ .gt ∧
    cmp y x (A.colour y.1 x.1 (a.val y.1 y.2) (a.val x.1 x.2)) ≠ .gt

namespace ChildEncoding
variable {N : ParentSearch.EncodedInput A} {D : Type d} (Q : ChildEncoding N D)

abbrev sign (a : BackgroundWitness N) (x y : Variables N) : Ordering :=
  Q.cmp x y (A.colour x.1 y.1 (a.val x.1 x.2) (a.val y.1 y.2))

def source (x y : Variables N) (a : BackgroundWitness N) : Prop :=
  ∀ c ∈ N.base.constraints, EncodedConstraint.leftVar c = x → EncodedConstraint.rightVar c = y → c.decode.Holds a.val

def data : ChildData (Variables N) D (BackgroundWitness N) where
  vars := N.base.varEnum
  covers := N.base.covers
  displays := Q.displays
  display_covers := Q.covers
  display := Q.display
  background := fun _ => True
  source := source (N := N)
  le a x y := Q.sign a x y ≠ .gt
  le_refl a x := by
    have h : Q.sign a x x = .eq := Q.refl a x
    rw [h]; decide
  le_trans := Q.trans
  le_total := Q.total
  sign := Q.sign
  sign_weak := fun _ _ _ => Iff.rfl
  sign_tie := Q.tie

abbrev Partition := Q.data.Partition

/-- One complete enumeration of ordered variable pairs. -/
def pairs : List (Variables N × Variables N) := N.base.varEnum.flatMap fun x => N.base.varEnum.map fun y => (x,y)

theorem pairs_cover (q : Variables N × Variables N) : q ∈ pairs (N := N) :=
  List.mem_flatMap.mpr ⟨q.1,N.base.covers _,List.mem_map.mpr ⟨q.2,N.base.covers _,rfl⟩⟩

variable [DecidableEq (Variables N)] [DecidableEq D]

/-- Explicit list of colours giving a chosen sign. -/
def signConstraint (E : PaletteEnumeration A) (x y : Variables N) (k : Ordering) : NspFormalization.EncodedConstraint A N.base.Var where
  s := x.1
  t := y.1
  left := x.2
  right := y.2
  allowed := (E.colours x.1 y.1).filter fun c => Q.cmp x y c == k

omit [DecidableEq (Variables N)] [DecidableEq D] in
theorem signConstraint_holds (E : PaletteEnumeration A) (a : BackgroundWitness N) (x y : Variables N) (k : Ordering) :
    (Q.signConstraint E x y k).decode.Holds a.val ↔ Q.sign a x y = k := by
  change A.colour x.1 y.1 (a.val x.1 x.2) (a.val y.1 y.2) ∈ (E.colours x.1 y.1).filter _ ↔ _
  simp [E.covers]

/-- Select the original source lists that are not relaxed at this state. -/
def kept (p : Q.Partition) : List (NspFormalization.EncodedConstraint A N.base.Var) :=
  N.base.constraints.filter fun c => decide (Q.display (EncodedConstraint.leftVar c) ≠ Q.display (EncodedConstraint.rightVar c) ∨
    p.rep (EncodedConstraint.leftVar c) = p.rep (EncodedConstraint.rightVar c))

def ties (E : PaletteEnumeration A) (p : Q.Partition) : List (NspFormalization.EncodedConstraint A N.base.Var) :=
  ((pairs (N := N)).filter fun q => decide (p.rep q.1 = p.rep q.2)).map fun q => Q.signConstraint E q.1 q.2 .eq

def baseConstraints (E : PaletteEnumeration A) (p : Q.Partition) := N.background ++ Q.kept p ++ Q.ties E p

def baseQuery (E : PaletteEnumeration A) (p : Q.Partition) : EncodedNetwork A := { N.base with constraints := Q.baseConstraints E p }

theorem kept_holds (p : Q.Partition) (a : BackgroundWitness N) :
    (∀ c ∈ Q.kept p, c.decode.Holds a.val) ↔
    ∀ x y, Q.display x ≠ Q.display y ∨ p.rep x = p.rep y → source (N := N) x y a := by
  constructor
  · intro h x y hc c hm hx hy
    apply h c
    apply List.mem_filter.mpr
    exact ⟨hm,decide_eq_true (by rwa [hx,hy])⟩
  · intro h c hc
    obtain ⟨hm,hk⟩ := List.mem_filter.mp hc
    exact h _ _ (of_decide_eq_true hk) c hm rfl rfl

omit [DecidableEq D] in
theorem ties_holds (E : PaletteEnumeration A) (p : Q.Partition) (a : BackgroundWitness N) :
    (∀ c ∈ Q.ties E p, c.decode.Holds a.val) ↔ ∀ x y, p.rep x = p.rep y → Q.sign a x y = .eq := by
  constructor
  · intro h x y he
    apply (Q.signConstraint_holds E a x y .eq).mp
    exact h _ (List.mem_map.mpr ⟨(x,y),List.mem_filter.mpr ⟨pairs_cover (x,y),decide_eq_true he⟩,rfl⟩)
  · intro h c hc
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := List.mem_map.mp hc
    exact (Q.signConstraint_holds E a x y .eq).mpr (h x y (of_decide_eq_true (List.mem_filter.mp hm).2))

theorem base_holds (E : PaletteEnumeration A) (p : Q.Partition) (a : BackgroundWitness N) :
    (∀ c ∈ Q.baseConstraints E p, c.decode.Holds a.val) ↔ Q.data.base p a := by
  simp only [baseConstraints,List.forall_mem_append,ChildData.base,data,true_and]
  rw [Q.kept_holds,Q.ties_holds]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨a.property,h.2⟩,h.1⟩⟩

/-- Restore all original lists between the fixed centre block and a target
    block, in both directions. The original global partition is used even
    when several target blocks have been temporarily tied to the centre. -/
def restored (p : Q.Partition) (x : Variables N) (T : List (Variables N)) : List (NspFormalization.EncodedConstraint A N.base.Var) :=
  N.base.constraints.filter fun c => T.any fun y => decide
    ((p.rep (EncodedConstraint.leftVar c) = x ∧ p.rep (EncodedConstraint.rightVar c) = y) ∨
     (p.rep (EncodedConstraint.leftVar c) = y ∧ p.rep (EncodedConstraint.rightVar c) = x))

omit [DecidableEq D] in
theorem restored_holds (p : Q.Partition) (x : Variables N) (T : List (Variables N)) (a : BackgroundWitness N) :
    (∀ c ∈ Q.restored p x T, c.decode.Holds a.val) ↔ ∀ y ∈ T, Q.data.rowList p x y a := by
  constructor
  · intro h y hy u v huv c hc hl hr
    apply h c
    refine List.mem_filter.mpr ⟨hc,List.any_eq_true.mpr ⟨y,hy,?_⟩⟩
    exact decide_eq_true (by simpa only [hl,hr] using huv)
  · intro h c hc
    obtain ⟨hm,hq⟩ := List.mem_filter.mp hc
    obtain ⟨y,hy,hz⟩ := List.any_eq_true.mp hq
    exact h y hy _ _ (of_decide_eq_true hz) c hm rfl rfl

def testConstraints (E : PaletteEnumeration A) (p : Q.Partition) (x : Variables N) (C T : List (Variables N)) :=
  Q.baseConstraints E p ++ Q.restored p x (C++T) ++ C.map (fun y => Q.signConstraint E x y .eq) ++
    T.map (fun y => Q.signConstraint E x y .lt)

def testQuery (E : PaletteEnumeration A) (p : Q.Partition) (x : Variables N) (C T : List (Variables N)) : EncodedNetwork A :=
  {N.base with constraints := Q.testConstraints E p x C T}

theorem test_holds (E : PaletteEnumeration A) (p : Q.Partition) (d : D) (x : Variables N) (C T : List (Variables N))
    (a : BackgroundWitness N) : (∀ c ∈ Q.testConstraints E p x C T, c.decode.Holds a.val) ↔ (Q.data.row p d x).Test C T a := by
  simp only [testConstraints,List.forall_mem_append]
  rw [Q.base_holds,Q.restored_holds]
  simp only [List.forall_mem_append,List.forall_mem_map,Q.signConstraint_holds]
  change (((Q.data.base p a ∧ (∀ y ∈ C, Q.data.rowList p x y a) ∧ (∀ y ∈ T, Q.data.rowList p x y a)) ∧ _) ∧ _) ↔ _
  constructor
  · rintro ⟨⟨⟨hb,hC,hT⟩,hc⟩,ht⟩
    exact ⟨hb,fun y hy => ⟨hC y hy,hc y hy⟩,fun y hy => ⟨hT y hy,ht y hy⟩⟩
  · rintro ⟨hb,hC,hT⟩
    exact ⟨⟨⟨hb,fun y hy => (hC y hy).1,fun y hy => (hT y hy).1⟩,fun y hy => (hC y hy).2⟩,fun y hy => (hT y hy).2⟩

/-- Read satisfiability of the encoded base or row network in its exact
    intended witness space. -/
theorem base_sat (E : PaletteEnumeration A) (p : Q.Partition) :
    (Q.baseQuery E p).decode.Sat ↔ ∃ a, Q.data.base p a := by
  constructor
  · rintro ⟨a,ha⟩
    have hh : ∀ c ∈ Q.baseConstraints E p, c.decode.Holds a := fun c hc => ha _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
    have hb : ∀ c ∈ N.background, c.decode.Holds a := fun c hc => hh _ (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hc))))
    exact ⟨⟨a,hb⟩,(Q.base_holds E p ⟨a,hb⟩).mp hh⟩
  · rintro ⟨a,ha⟩
    refine ⟨a.val,?_⟩
    intro c hc
    change c ∈ (Q.baseConstraints E p).map NspFormalization.EncodedConstraint.decode at hc
    obtain ⟨d,hd,he⟩ := List.mem_map.mp hc
    rw [← he]
    exact (Q.base_holds E p a).mpr ha d hd

theorem test_sat (E : PaletteEnumeration A) (p : Q.Partition) (d : D) (x : Variables N) (C T : List (Variables N)) :
    (Q.testQuery E p x C T).decode.Sat ↔ ∃ a, (Q.data.row p d x).Test C T a := by
  constructor
  · rintro ⟨a,ha⟩
    have hh : ∀ c ∈ Q.testConstraints E p x C T, c.decode.Holds a := fun c hc => ha _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
    have hb : ∀ c ∈ N.background, c.decode.Holds a := by
      intro c hc
      apply hh c
      simp only [testConstraints,baseConstraints,List.mem_append]
      tauto
    exact ⟨⟨a,hb⟩,(Q.test_holds E p d x C T ⟨a,hb⟩).mp hh⟩
  · rintro ⟨a,ha⟩
    refine ⟨a.val,?_⟩
    intro c hc
    change c ∈ (Q.testConstraints E p x C T).map NspFormalization.EncodedConstraint.decode at hc
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hc
    rw [← he]
    exact (Q.test_holds E p d x C T a).mpr ha q hq

end ChildEncoding
end NspFormalization.RowSearch
