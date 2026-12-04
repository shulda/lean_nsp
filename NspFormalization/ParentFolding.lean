import NspFormalization.ObstructionReduction

namespace NspFormalization.CoordinateCharts
open BinaryExtraction

universe u v w y k t p i
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {T : Type t} {F : Family A T}

/-- Copies of parent coordinates embedded into a common parent space. The
    equal-parent relation between any two copies is exactly a real colour list. -/
structure ParentReadout (F : Family A T) (P : Type p) where
  embed : (c : T) → F.carrier c → P
  injective : ∀ c, Function.Injective (embed c)
  equalList : (c d : T) → A.Colour (F.sort c) (F.sort d) → Prop
  reads : ∀ c d x z, embed c ((F.coord c).value x) = embed d ((F.coord d).value z) ↔
    equalList c d (A.colour (F.sort c) (F.sort d) x z)

namespace ParentReadout
variable {P : Type p} (R : ParentReadout F P)

abbrev value (c : T) (x : X (F.sort c)) : P := R.embed c ((F.coord c).value x)

/-- Real equal-parent lists and real point transitivity make the images of
    two copied coordinates either disjoint or equal. We use the overlap
    witness directly, without choosing a global identification. -/
theorem transfer_of_overlap (ht : (full A).EdgeTransitive) {c d : T}
    {x : X (F.sort c)} {z : X (F.sort d)} (he : R.value c x = R.value d z)
    (a : X (F.sort c)) : ∃ b : X (F.sort d), R.value c a = R.value d b := by
  have hcol : colour A (x,x) = colour A (a,a) :=
    ((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm
  obtain ⟨g,_,hg⟩ := ht (F.sort c) (F.sort c) (x,x) (a,a) hcol
  have hx : g.forward (F.sort c) x = a := congrArg Prod.fst hg
  refine ⟨g.forward (F.sort d) z,?_⟩
  apply (R.reads c d _ _).mpr
  rw [← hx,g.preserves]
  exact (R.reads c d _ _).mp he

/-- Cross-sort parent equality after a common injection is exactly the
    conjunction of the two input equalities. Overlap of the output values
    itself supplies the identification needed for the proof. -/
theorem equal_fold (ht : (full A).EdgeTransitive) {f : Operation X 2} (hf : ListPreserving A f)
    {c d : T} (hi : Function.Injective ((F.coord d).induced f ()))
    (x₀ x₁ : X (F.sort c)) (z₀ z₁ : X (F.sort d)) :
    R.value c (f (F.sort c) (two x₀ x₁)) = R.value d (f (F.sort d) (two z₀ z₁)) ↔
      R.value c x₀ = R.value d z₀ ∧ R.value c x₁ = R.value d z₁ := by
  have keep (a₀ a₁ : X (F.sort c)) (b₀ b₁ : X (F.sort d))
      (h₀ : R.value c a₀ = R.value d b₀) (h₁ : R.value c a₁ = R.value d b₁) :
      R.value c (f (F.sort c) (two a₀ a₁)) = R.value d (f (F.sort d) (two b₀ b₁)) := by
    apply (R.reads c d _ _).mpr
    apply (listPreserving_iff f).mp hf _ _ (R.equalList c d)
    intro r
    rcases fin2_cases r with rfl | rfl
    · simpa using (R.reads c d _ _).mp h₀
    · simpa using (R.reads c d _ _).mp h₁
  constructor
  · intro he
    obtain ⟨b₀,h₀⟩ := R.transfer_of_overlap ht he x₀
    obtain ⟨b₁,h₁⟩ := R.transfer_of_overlap ht he x₁
    have hb := R.injective d ((keep x₀ x₁ b₀ b₁ h₀ h₁).symm.trans he)
    rw [← (F.coord d).induced_two hf,← (F.coord d).induced_two hf] at hb
    have hh := hi hb
    exact ⟨h₀.trans (congrArg (R.embed d) (congrFun hh 0)),
      h₁.trans (congrArg (R.embed d) (by simpa using congrFun hh 1))⟩
  · rintro ⟨h₀,h₁⟩
    exact keep x₀ x₁ z₀ z₁ h₀ h₁

end ParentReadout

end NspFormalization.CoordinateCharts

namespace NspFormalization.FiniteListNetwork
open BinaryExtraction
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette S X}

variable (N : FiniteListNetwork A)

def Solution (N : FiniteListNetwork A) := {a : Assignment N.Var X // ∀ c ∈ N.constraints, c.Holds a}

/-- Real solutions of a list instance are closed under every list polymorphism. -/
def foldSolutions {f : Operation X 2} (hf : ListPreserving A f) (a b : N.Solution) : N.Solution :=
  ⟨fun s v => f s (two (a.val s v) (b.val s v)), by
    intro c hc
    apply (listPreserving_iff f).mp hf c.s c.t c.allowed
    intro r
    rcases fin2_cases r with rfl | rfl
    · simpa [BinaryConstraint.Holds] using a.property c hc
    · simpa [BinaryConstraint.Holds] using b.property c hc⟩

end NspFormalization.FiniteListNetwork

namespace NspFormalization.CoordinateCharts
open BinaryExtraction
universe u v w y k t p i
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {T : Type t} {F : Family A T}

/-- A finite family of tests whose truth is preserved by the union of two
    witnesses can be made true simultaneously whenever each is attainable. -/
theorem fold_attainable {U : Type*} {I : Type*} (base : U) (fold : U → U → U)
    (test : I → U → Prop) (hfold : ∀ q a b, test q a ∨ test q b → test q (fold a b))
    (qs : List I) : ∃ a : U, ∀ q ∈ qs, (∃ b : U, test q b) → test q a := by
  classical
  induction qs with
  | nil => exact ⟨base,by simp⟩
  | cons q qs ih =>
    obtain ⟨a,ha⟩ := ih
    by_cases h : ∃ b : U, test q b
    · obtain ⟨b,hb⟩ := h
      refine ⟨fold a b,?_⟩
      intro r hr he
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hfold r a b (Or.inr hb)
      · exact hfold r a b (Or.inl (ha r hr he))
    · refine ⟨a,?_⟩
      intro r hr he
      rcases List.mem_cons.mp hr with rfl | hr
      · exact (h he).elim
      · exact ha r hr he

namespace ParentReadout

variable {P : Type p} (R : ParentReadout F P)
variable (N : FiniteListNetwork A) {I : Type i}
variable (pick : I → T) (node : ∀ j, N.Var (F.sort (pick j)))

/-- One parent value for each selected variable of the original network. -/
def parentValue (a : N.Solution) (j : I) : P :=
  R.value (pick j) (a.val _ (node j))

/-- The intersection of all feasible parent equality relations is itself
    feasible. No number-of-projection-types assumption occurs here. -/
theorem least_partition (ht : (full A).EdgeTransitive) {f : Operation X 2} (hf : ListPreserving A f)
    (hi : ∀ j, Function.Injective ((F.coord (pick j)).induced f ()))
    (is : List I) (hall : ∀ j, j ∈ is) (base : N.Solution) :
    ∃ a : N.Solution, ∀ j l, R.parentValue N pick node a j = R.parentValue N pick node a l ↔
      ∀ b : N.Solution, R.parentValue N pick node b j = R.parentValue N pick node b l := by
  classical
  let qs := is.flatMap (fun j => is.map (fun l => (j,l)))
  let test (q : I × I) (a : N.Solution) :=
    R.parentValue N pick node a q.1 ≠ R.parentValue N pick node a q.2
  have hfold (q : I × I) (a b : N.Solution) (h : test q a ∨ test q b) :
      test q (N.foldSolutions hf a b) := by
    intro he
    have eq := (R.equal_fold ht hf (hi q.2) (a.val _ (node q.1)) (b.val _ (node q.1))
      (a.val _ (node q.2)) (b.val _ (node q.2))).mp he
    exact h.elim (fun h => h eq.1) (fun h => h eq.2)
  obtain ⟨a,ha⟩ := fold_attainable base (N.foldSolutions hf) test hfold qs
  refine ⟨a,?_⟩
  intro j l
  constructor
  · intro he b
    by_contra hn
    have hmem : (j,l) ∈ qs := List.mem_flatMap.mpr ⟨j,hall j,List.mem_map.mpr ⟨l,hall l,rfl⟩⟩
    exact ha (j,l) hmem ⟨b,hn⟩ he
  · intro h
    exact h a

/-- The common-injection alternative gives the least partition for the
    selected variables, without requiring the chosen coordinate types to be
    bounded independently of the instance. -/
theorem recurrent_least_or_obstruction [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    [∀ c, Finite ((F.palette c).Colour () ())]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (cs : List T)
    (hn : ∀ c ∈ cs, ∃ a b : F.carrier c, a ≠ b)
    (hs : ∀ c ∈ cs, Coordinate.NoFiniteSections (F.palette c))
    (hr : ∀ c ∈ cs, ∀ x y : F.carrier c, ∃ n, DirectedWalks.Directed
      (fun a b => (F.palette c).colour () () a b = (F.palette c).colour () () x y) y n x)
    (hcs : ∀ j, pick j ∈ cs) (is : List I) (hall : ∀ j, j ∈ is) (base : N.Solution) :
    (∃ a : N.Solution, ∀ j l, R.parentValue N pick node a j = R.parentValue N pick node a l ↔
      ∀ b : N.Solution, R.parentValue N pick node b j = R.parentValue N pick node b l) ∨
    Coordinate.HasNAEObstruction A := by
  rcases F.recurrent_common_or_obstruction hh cs hn hs hr with ⟨f,hf,_,hi⟩ | h
  · exact Or.inl (R.least_partition N pick node (full_edge_transitive hh) hf
      (fun j => hi (pick j) (hcs j)) is hall base)
  · exact Or.inr h

/-- The test network adds just one complement of the equal-parent list. -/
def separateNetwork (j l : I) : FiniteListNetwork A where
  Var := N.Var
  varEnum := N.varEnum
  covers := N.covers
  constraints := ({
    s := F.sort (pick j)
    t := F.sort (pick l)
    left := node j
    right := node l
    allowed := fun c => ¬ R.equalList (pick j) (pick l) c } : BinaryConstraint A N.Var) :: N.constraints

theorem separateNetwork_length (j l : I) : (R.separateNetwork N pick node j l).constraints.length =
    N.constraints.length+1 := rfl

theorem separateNetwork_sat (j l : I) : (R.separateNetwork N pick node j l).Sat ↔
    ∃ a : N.Solution, R.parentValue N pick node a j ≠ R.parentValue N pick node a l := by
  constructor
  · rintro ⟨a,ha⟩
    have hold := ha _ (List.mem_cons_self)
    refine ⟨⟨a,fun c hc => ha c (List.mem_cons_of_mem _ hc)⟩,?_⟩
    intro he
    exact hold ((R.reads (pick j) (pick l) _ _).mp he)
  · rintro ⟨a,ha⟩
    refine ⟨a.val,?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · intro he
      exact ha ((R.reads (pick j) (pick l) _ _).mpr he)
    · exact a.property c hc

/-- A decision oracle for the original list language recovers every entry of
    the least feasible partition by one additional disequality test. -/
theorem least_partition_oracle (oracle : FiniteListNetwork A → Bool)
    (correct : ∀ M, oracle M = true ↔ M.Sat)
    (a : N.Solution) (least : ∀ j l, R.parentValue N pick node a j = R.parentValue N pick node a l ↔
      ∀ b : N.Solution, R.parentValue N pick node b j = R.parentValue N pick node b l)
    (j l : I) : oracle (R.separateNetwork N pick node j l) = false ↔
      R.parentValue N pick node a j = R.parentValue N pick node a l := by
  classical
  rw [← Bool.not_eq_true,correct,R.separateNetwork_sat,least]
  push Not
  rfl

end ParentReadout
end NspFormalization.CoordinateCharts
