import NspFormalization.BooleanCode

namespace NspFormalization

universe u v w a b
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {J V B : S → Type v} {g : Assignment J X} {R : Assignment V X → Prop}

namespace BinaryConstraint

def reindex {W W' : S → Type v} (c : BinaryConstraint A W) (m : ∀ s, W s → W' s) : BinaryConstraint A W' where
  s := c.s
  t := c.t
  left := m c.s c.left
  right := m c.t c.right
  allowed := c.allowed

def equality {W : S → Type v} (A : Palette S X) (s : S) (x y : W s) : BinaryConstraint A W where
  s := s
  t := s
  left := x
  right := y
  allowed c := c = A.identity s

theorem equality_iff {W : S → Type v} (s : S) (x y : W s) (f : Assignment W X) :
    (equality A s x y).Holds f ↔ f s x = f s y := A.identity_iff _ _ _

theorem relabel_holds {W : S → Type v} (c : BinaryConstraint A W) (f : Assignment W X)
    (a : Relabelling A) (hf : c.Holds f) : c.Holds (fun s x => a.forward s (f s x)) := by
  change c.allowed (A.colour c.s c.t (a.forward c.s (f c.s c.left)) (a.forward c.t (f c.t c.right)))
  rw [a.preserves]
  exact hf

end BinaryConstraint

namespace PPDefinition

abbrev Occurrence (V B : S → Type v) := ∀ s, V s → B s

variable (P : PPDefinition A g R) (occ : List (Occurrence V B))

abbrev CompiledVar := FrameAnd J (FrameAnd B (fun s => Fin occ.length × P.Var s))

def frameNode (s : S) (x : J s) : P.CompiledVar occ s := .inl x

def sharedNode (s : S) (x : B s) : P.CompiledVar occ s := .inr (.inl x)

def privateNode (r : Fin occ.length) (s : S) (x : P.Var s) : P.CompiledVar occ s := .inr (.inr (r,x))

def frameEdge (x y : Sigma J) : BinaryConstraint A (P.CompiledVar occ) where
  s := x.1
  t := y.1
  left := P.frameNode occ x.1 x.2
  right := P.frameNode occ y.1 y.2
  allowed c := c = A.colour x.1 y.1 (g x.1 x.2) (g y.1 y.2)

def frameLink (r : Fin occ.length) (x : Sigma J) : BinaryConstraint A (P.CompiledVar occ) :=
  BinaryConstraint.equality A x.1 (P.privateNode occ r x.1 (P.frameVar x.1 x.2)) (P.frameNode occ x.1 x.2)

def terminalLink (r : Fin occ.length) (x : Sigma V) : BinaryConstraint A (P.CompiledVar occ) :=
  BinaryConstraint.equality A x.1 (P.privateNode occ r x.1 (P.terminalVar x.1 x.2))
    (P.sharedNode occ x.1 (occ.get r x.1 x.2))

def localConstraints (frame : List (Sigma J)) (args : List (Sigma V)) (r : Fin occ.length) :
    List (BinaryConstraint A (P.CompiledVar occ)) :=
  P.constraints.map (fun c => c.reindex (P.privateNode occ r)) ++
    frame.map (P.frameLink occ r) ++ args.map (P.terminalLink occ r)

/-- One shared frame, one shared variable for each real argument, and a
    private copy of the pp variables for each occurrence. Equalities are lists. -/
def compile (frame : List (Sigma J)) (args : List (Sigma V)) :
    List (BinaryConstraint A (P.CompiledVar occ)) :=
  frame.flatMap (fun x => frame.map (P.frameEdge occ x)) ++
    (List.finRange occ.length).flatMap (P.localConstraints occ frame args)

theorem compiled_finite (hJ : FiniteFamily J) (hB : FiniteFamily B) : FiniteFamily (P.CompiledVar occ) :=
  hJ.sum (hB.sum (BooleanCode.copies_finite P.finite occ.length))

private theorem flatMap_length_const {α : Type a} {β : Type b} (xs : List α) (f : α → List β) (n : Nat)
    (h : ∀ a, (f a).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, h, ih, Nat.succ_mul, Nat.add_comm]

/-- For a fixed definition and fixed tuple enumerations the constraint count
    is affine linear in the number of occurrences, including the shared frame. -/
theorem compile_length (frame : List (Sigma J)) (args : List (Sigma V)) :
    (P.compile occ frame args).length = frame.length * frame.length +
      occ.length * (P.constraints.length + frame.length + args.length) := by
  unfold compile
  rw [List.length_append, flatMap_length_const _ _ frame.length (fun _ => by simp),
    flatMap_length_const _ _ (P.constraints.length + frame.length + args.length) (fun _ => by simp [localConstraints, Nat.add_assoc]),
    List.length_finRange]

/-- Correctness of replacing all relation occurrences by finite gadgets and
    eliminating their real constants using one common frame diagram. -/
theorem compile_correct (frame : List (Sigma J)) (args : List (Sigma V))
    (hframe : ∀ x, x ∈ frame) (hargs : ∀ x, x ∈ args) (hh : Relocates A J) :
    (∃ f : Assignment B X, ∀ c ∈ occ, R (fun s x => f s (c s x))) ↔
    (∃ f : Assignment (P.CompiledVar occ) X, ∀ c ∈ P.compile occ frame args, c.Holds f) := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    have ex (r : Fin occ.length) := (P.correct (fun s x => f s (occ.get r s x))).mp (hf (occ.get r) (List.get_mem _ _))
    let localAssignment (r : Fin occ.length) : Assignment P.Var X := Classical.choose (ex r)
    have spec (r : Fin occ.length) := Classical.choose_spec (ex r)
    let all : Assignment (P.CompiledVar occ) X := fun s x => match x with
      | .inl x => g s x
      | .inr (.inl x) => f s x
      | .inr (.inr (r,x)) => localAssignment r s x
    refine ⟨all,?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hc
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
      rfl
    · obtain ⟨r,_,hc⟩ := List.mem_flatMap.mp hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
          exact (spec r).2.2 d hd
        · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
          exact (BinaryConstraint.equality_iff _ _ _ all).mpr ((spec r).1 x.1 x.2)
      · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
        exact (BinaryConstraint.equality_iff _ _ _ all).mpr ((spec r).2.1 x.1 x.2)
  · rintro ⟨f,hf⟩
    have frameAgree (s t : S) (x : J s) (y : J t) :
        A.colour s t (f s (P.frameNode occ s x)) (f t (P.frameNode occ t y)) = A.colour s t (g s x) (g t y) :=
      hf (P.frameEdge occ ⟨s,x⟩ ⟨t,y⟩) (List.mem_append.mpr (Or.inl
        (List.mem_flatMap.mpr ⟨⟨s,x⟩,hframe _,List.mem_map.mpr ⟨⟨t,y⟩,hframe _,rfl⟩⟩)))
    obtain ⟨a,ha⟩ := hh ⟨frame,hframe⟩ (fun s x => f s (P.frameNode occ s x)) g frameAgree
    let all : Assignment (P.CompiledVar occ) X := fun s x => a.forward s (f s x)
    have holds (c : BinaryConstraint A (P.CompiledVar occ)) (hc : c ∈ P.compile occ frame args) : c.Holds all :=
      c.relabel_holds f a (hf c hc)
    have local_holds (r : Fin occ.length) (c : BinaryConstraint A (P.CompiledVar occ))
        (hc : c ∈ P.localConstraints occ frame args r) : c.Holds all :=
      holds c (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨r,List.mem_finRange r,hc⟩)))
    refine ⟨fun s x => all s (P.sharedNode occ s x), ?_⟩
    intro c hc
    obtain ⟨r,hr⟩ := List.get_of_mem hc
    rw [← hr]
    apply (P.correct _).mpr
    refine ⟨fun s x => all s (P.privateNode occ r s x), ?_, ?_, ?_⟩
    · intro s x
      have h := local_holds r (P.frameLink occ r ⟨s,x⟩) (List.mem_append.mpr (Or.inl
        (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨⟨s,x⟩,hframe _,rfl⟩)))))
      exact ((BinaryConstraint.equality_iff _ _ _ all).mp h).trans (ha s x)
    · intro s x
      exact (BinaryConstraint.equality_iff _ _ _ all).mp (local_holds r (P.terminalLink occ r ⟨s,x⟩)
        (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨⟨s,x⟩,hargs _,rfl⟩))))
    · intro d hd
      exact local_holds r (d.reindex (P.privateNode occ r)) (List.mem_append.mpr (Or.inl
        (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨d,hd,rfl⟩)))))

end PPDefinition

namespace BooleanCode

variable (C : BooleanCode X V) {Q : Type v}

def naeOccurrences (clauses : List (Fin 3 → Q)) :
    List (PPDefinition.Occurrence (Copies V 3) (fun s => Q × V s)) :=
  clauses.map (fun c _ p => (c p.1,p.2))

/-- The compiled finite list network is satisfiable exactly when the original
    Boolean NAE instance is satisfiable, with repetitions in clauses allowed. -/
theorem nae_compiled_iff (P : PPDefinition A g C.NAERelation) (clauses : List (Fin 3 → Q))
    (frame : List (Sigma J)) (args : List (Sigma (Copies V 3)))
    (hframe : ∀ x, x ∈ frame) (hargs : ∀ x, x ∈ args) (hh : Relocates A J) :
    (∃ bits : Q → Bool, ∀ c ∈ clauses, NotAllEqual (fun r => bits (c r))) ↔
    (∃ f : Assignment (P.CompiledVar (naeOccurrences clauses)) X,
      ∀ c ∈ P.compile (naeOccurrences clauses) frame args, c.Holds f) := by
  rw [C.nae_instance_iff, ← P.compile_correct (naeOccurrences clauses) frame args hframe hargs hh]
  constructor
  · rintro ⟨real,hreal⟩
    refine ⟨fun s x => real x.1 s x.2, ?_⟩
    intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    exact hreal d hd
  · rintro ⟨f,hf⟩
    exact ⟨fun q s x => f s (q,x), fun c hc => hf _ (List.mem_map.mpr ⟨c,hc,rfl⟩)⟩

end BooleanCode
end NspFormalization
