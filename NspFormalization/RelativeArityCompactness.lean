import NspFormalization.RelativeKernelGlobalization
import NspFormalization.TernaryObstructionTransport
import NspFormalization.ResetThreeTests

namespace NspFormalization.RelativeArityCompactness
noncomputable section
open BinaryExtraction RelativeOperations CoordinateCharts CutGeometry
open FinitaryOwnerTransport FinitarySiteTransport RelativeKernelGlobalization
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {Y : Type y} {B : Palette Unit (fun _ => Y)}
variable (Q : Coordinate A s B) (E : Setoid Y) (o : Y)
variable (r t : B.Colour () ()) (hne : r ≠ t)
local notation "W" => classWord E o r t hne
local notation "LS" => LocalSite E o r t hne
local notation "LC" => classClone Q E o

abbrev Tests (n : Nat) := Fin n → LS

/-- The selected real representatives for the two endpoints of a test. -/
def leftInput {n : Nat} (z : Tests E o r t hne n) : (Q.classChart E o).Input n :=
  realInput Q E o (fun i => (z i).val.1)

def rightInput {n : Nat} (z : Tests E o r t hne n) : (Q.classChart E o).Input n :=
  realInput Q E o (fun i => (z i).val.2)

def leftReal {n : Nat} (z : Tests E o r t hne n) : Power X n s :=
  fun i => ((leftInput Q E o r t hne z).2 i).val

def rightReal {n : Nat} (z : Tests E o r t hne n) : Power X n s :=
  fun i => ((rightInput Q E o r t hne z).2 i).val

/-- The actual fine colour read at the two real output tuples. -/
def outputRead {n : Nat} (f : Operation X n) (z : Tests E o r t hne n) : B.Colour () () :=
  Q.read (A.colour s s (f s (leftReal Q E o r t hne z)) (f s (rightReal Q E o r t hne z)))

def outputColour {n : Nat} (g : Operation (fun _ : Unit => CutClass E o) n)
    (z : Tests E o r t hne n) : B.Colour () () :=
  B.colour () () (g () (fun i => (z i).val.1)).val (g () (fun i => (z i).val.2)).val

/-- Agreement at the actual representatives suffices to read exactly the
    colour of a relative test. -/
theorem read_of_agrees {n : Nat} {f : Operation X n}
    {g : Operation (fun _ : Unit => CutClass E o) n} (z : Tests E o r t hne n)
    (hl : (Q.classChart E o).Agrees (leftInput Q E o r t hne z) f g)
    (hr : (Q.classChart E o).Agrees (rightInput Q E o r t hne z) f g) :
    outputRead Q E o r t hne f z = outputColour E o r t hne g z := by
  have hl' : (Q.classChart E o).values (leftInput Q E o r t hne z) = fun i => (z i).val.1 :=
    realInput_values Q E o _
  have hr' : (Q.classChart E o).values (rightInput Q E o r t hne z) = fun i => (z i).val.2 :=
    realInput_values Q E o _
  have he := congrArg Subtype.val hl.value_eq
  have hd := congrArg Subtype.val hr.value_eq
  rw [hl'] at he
  rw [hr'] at hd
  change Q.value (f s (leftReal Q E o r t hne z)) =
    (g () (fun i => (z i).val.1)).val at he
  change Q.value (f s (rightReal Q E o r t hne z)) =
    (g () (fun i => (z i).val.2)).val at hd
  unfold outputRead outputColour
  rw [← Q.reads,he,hd]

/-- Postcomposition changes points, but leaves every output colour intact. -/
theorem read_post {n : Nat} (a : Relabelling A) (f : Operation X n)
    (z : Tests E o r t hne n) :
    outputRead Q E o r t hne (postcompose a f) z = outputRead Q E o r t hne f z := by
  unfold outputRead
  exact congrArg Q.read (a.preserves _ _ _ _)

/-- Fix one actual real point by postcomposition. The frame uses a
    repeated point, so no injectivity of the witness is required. -/
theorem normalize {n : Nat} (ht : (full A).EdgeTransitive) (a : X s) (f : Operation X n) :
    ∃ k : Relabelling A, Pins (pairAssignment.{0,v,v} (a,a)) (postcompose k f) := by
  let w := f s (diagonal a)
  obtain ⟨k,_,hk⟩ := ht s s (w,w) (a,a)
    (((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm)
  have he : k.forward s w = a := congrArg Prod.fst hk
  refine ⟨k,?_⟩
  intro u i
  rcases i with ⟨i⟩
  rcases i with h | h <;> rcases h with ⟨h⟩ <;> cases h <;> exact he

/-- A target colour at one relative test is a genuine two-evaluation
    finite condition on ambient operations. -/
def condition {n : Nat} (target : Tests E o r t hne n → B.Colour () ())
    (z : Tests E o r t hne n) : FiniteCondition A (Power X n) where
  support := [⟨s,leftReal Q E o r t hne z⟩,⟨s,rightReal Q E o r t hne z⟩]
  test f := outputRead Q E o r t hne f z = target z
  invariant := by
    intro f g h hf
    have he := h s s (leftReal Q E o r t hne z) (rightReal Q E o r t hne z)
      (by simp) (by simp)
    exact (congrArg Q.read he).symm.trans hf

/-- A finite family of relative witnesses has a single actual real
    list-preserving, normalized witness for its output colours. -/
theorem finite_real {n : Nat} (ht : (full A).EdgeTransitive) (a : X s)
    (target : Tests E o r t hne n → B.Colour () ())
    (tests : List (Tests E o r t hne n))
    (hsat : ∃ g : Operation (fun _ : Unit => CutClass E o) n,
      (LC).allowed n g ∧ ∀ z ∈ tests, outputColour E o r t hne g z = target z) :
    ∃ f : Operation X n, Pins (pairAssignment.{0,v,v} (a,a)) f ∧ ListPreserving A f ∧
      ∀ z ∈ tests, outputRead Q E o r t hne f z = target z := by
  obtain ⟨g,hg,hout⟩ := hsat
  let ps := tests.flatMap (fun z => [leftInput Q E o r t hne z,rightInput Q E o r t hne z])
  obtain ⟨f,hf,ha⟩ := hg ps
  change ListPreserving A f at hf
  obtain ⟨k,hpin⟩ := normalize ht a f
  refine ⟨postcompose k f,hpin,postcompose_preserves k hf,?_⟩
  intro z hz
  have hl := ha (leftInput Q E o r t hne z) (List.mem_flatMap.mpr ⟨z,hz,by simp⟩)
  have hr := ha (rightInput Q E o r t hne z) (List.mem_flatMap.mpr ⟨z,hz,by simp⟩)
  exact (read_post Q E o r t hne k f z).trans
    ((read_of_agrees Q E o r t hne z hl hr).trans (hout z hz))

variable [Countable S] [∀ u, Countable (X u)] [∀ u v, Finite (A.Colour u v)]

/-- Compactness of the actual class table at any fixed arity. The real
    operation is obtained from finite satisfiability, not assumed. -/
theorem global_real {n : Nat} (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (a : X s) (target : Tests E o r t hne n → B.Colour () ())
    (hsat : ∀ tests : List (Tests E o r t hne n),
      ∃ g : Operation (fun _ : Unit => CutClass E o) n,
        (LC).allowed n g ∧ ∀ z ∈ tests, outputColour E o r t hne g z = target z) :
    ∃ f : Operation X n, Pins (pairAssignment.{0,v,v} (a,a)) f ∧ ListPreserving A f ∧
      ∀ z, outputRead Q E o r t hne f z = target z := by
  let : Countable Y := Function.Surjective.countable Q.onto
  let C := condition Q E o r t hne target
  have sat (qs : List (Sum (EvalPair X n) (Tests E o r t hne n))) :
      ∃ f : Operation X n, Pins (pairAssignment.{0,v,v} (a,a)) f ∧
        ∀ q ∈ qs, (operationCondition C q).test f := by
    let pick : Sum (EvalPair X n) (Tests E o r t hne n) → Option (Tests E o r t hne n)
      | .inl _ => none
      | .inr z => some z
    let tests := qs.filterMap pick
    obtain ⟨f,hp,hf,hout⟩ := finite_real Q E o r t hne (full_edge_transitive hh) a target tests (hsat tests)
    refine ⟨f,hp,?_⟩
    intro q hq
    cases q with
    | inl x => exact hf x
    | inr z => exact hout z (List.mem_filterMap.mpr ⟨.inr z,hq,rfl⟩)
  exact operation_compactness (pairAssignment.{0,v,v} (a,a)) (pairSlots_finite s s) hh C sat

/-- The normalized real operation actually restricts to the chosen class
    and has the prescribed output colours on the entire site domain. -/
theorem global_class {n : Nat} (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (hE : ColourInvariant (B.colour () ()) E) (a : X s) (ha : Q.value a = o)
    (target : Tests E o r t hne n → B.Colour () ())
    (hsat : ∀ tests : List (Tests E o r t hne n),
      ∃ g : Operation (fun _ : Unit => CutClass E o) n,
        (LC).allowed n g ∧ ∀ z ∈ tests, outputColour E o r t hne g z = target z) :
    ∃ (f : Operation X n) (hp : ListPreserving A f) (hpin : Pins (pairAssignment.{0,v,v} (a,a)) f),
      ∀ z, outputColour E o r t hne (Q.classInduced E o hp hE a ha hpin) z = target z := by
  obtain ⟨f,hpin,hp,ht⟩ := global_real Q E o r t hne hh a target hsat
  refine ⟨f,hp,hpin,?_⟩
  intro z
  have he := read_of_agrees Q E o r t hne z
    (Q.class_agrees E o hp hE a ha hpin (leftInput Q E o r t hne z))
    (Q.class_agrees E o hp hE a ha hpin (rightInput Q E o r t hne z))
  exact he.symm.trans (ht z)


open TernaryObstructionTransport

/-- Finite ternary pin feasibility is precisely sufficient for a real
    normalized operation realizing every ternary pin. -/
theorem global_ternary (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (hE : ColourInvariant (B.colour () ()) E) (a : X s) (ha : Q.value a = o)
    (b : BooleanTerms.Op (Fin 3))
    [DecidableEq (Triple W)]
    (hsat : ∀ M : Finset (Triple W), Feasible W LC b M) :
    ∃ (f : Operation X 3) (hp : ListPreserving A f) (hpin : Pins (pairAssignment.{0,v,v} (a,a)) f),
      ∀ z, Hits W b (Q.classInduced E o hp hE a ha hpin) z := by
  let target (z : Triple W) := bitColour W (desired W b z)
  have sat (tests : List (Tests E o r t hne 3)) :
      ∃ g : Operation (fun _ : Unit => CutClass E o) 3,
        (LC).allowed 3 g ∧ ∀ z ∈ tests, outputColour E o r t hne g z = target z := by
    obtain ⟨g,hg,hout⟩ := hsat tests.toFinset
    exact ⟨g,hg,fun z hz => hout z (List.mem_toFinset.mpr hz)⟩
  exact global_class Q E o r t hne hh hE a ha target sat

omit [Countable S] [∀ u, Countable (X u)] [∀ u v, Finite (A.Colour u v)] in
/-- The state vector of an actual test is determined by the complete
    colour vector, with no choice of representatives involved. -/
theorem state_word (z : Triple W) (u v w : Bool)
    (h : (fun i => B.colour () () (z i).val.1.val (z i).val.2.val) =
      ResetThreeTests.triple (bitColour W u) (bitColour W v) (bitColour W w)) :
    (fun i => state (z i)) = BooleanTerms.triple u v w := by
  funext i
  apply bitColour_injective W
  rw [← bitColour_state W (z i)]
  change B.colour () () (z i).val.1.val (z i).val.2.val = _
  rw [congrFun h i]
  rcases BooleanTerms.fin3_cases i with h0 | h1 | h2 <;> subst i <;> rfl

omit [Countable S] [∀ u, Countable (X u)] [∀ u v, Finite (A.Colour u v)] in
theorem rotation_domain (x y : Fin 3 → CutClass E o)
    (h : ResetThreeTests.Rotations r t (fun i => B.colour () () (x i).val (y i).val)) :
    ∀ i, B.colour () () (x i).val (y i).val = r ∨ B.colour () () (x i).val (y i).val = t := by
  intro i
  rcases h with h | h | h <;> rw [congrFun h i] <;>
    rcases BooleanTerms.fin3_cases i with h0 | h1 | h2 <;> subst i <;>
    first | exact Or.inl rfl | exact Or.inr rfl

omit [Countable S] [∀ u, Countable (X u)] [∀ u v, Finite (A.Colour u v)] in
/-- A cyclic Boolean table has one common output on the three rotations
    of (first,first,second), as required by RESET. -/
theorem rotations_of_hits (b : BooleanTerms.Op (Fin 3)) (hb : BooleanTerms.Cyclic b)
    (g : Operation (fun _ : Unit => CutClass E o) 3)
    (hall : ∀ z, Hits W b g z)
    (x y : Fin 3 → CutClass E o)
    (hrot : ResetThreeTests.Rotations r t (fun i => B.colour () () (x i).val (y i).val)) :
    B.colour () () (g () x).val (g () y).val = bitColour W (b (BooleanTerms.triple false false true)) := by
  let z : Triple W := fun i => ⟨(x i,y i),rotation_domain E o r t x y hrot i⟩
  have he := hall z
  change B.colour () () (g () x).val (g () y).val = bitColour W (b (fun i => state (z i))) at he
  rw [he]
  apply congrArg (bitColour W)
  rcases hrot with h | h | h
  · have hb' := state_word E o r t hne z false false true h
    rw [hb']
  · have hb' := state_word E o r t hne z false true false h
    rw [hb']
    exact (hb false false true).symm
  · have hb' := state_word E o r t hne z true false false h
    rw [hb']
    exact ((hb false false true).trans (hb false true false)).symm

/-- The finite obstruction argument can now export a genuine local
    rotation witness, with a single real pinned operation behind it. -/
theorem rotation_table (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (hE : ColourInvariant (B.colour () ()) E) (a : X s) (ha : Q.value a = o)
    (b : BooleanTerms.Op (Fin 3)) (hb : BooleanTerms.Cyclic b)
    [DecidableEq (Triple W)]
    (hsat : ∀ M : Finset (Triple W), Feasible W LC b M) :
    ∃ d : B.Colour () (), (d = r ∨ d = t) ∧
      ∃ (f : Operation X 3) (hp : ListPreserving A f) (hpin : Pins (pairAssignment.{0,v,v} (a,a)) f),
        let g := Q.classInduced E o hp hE a ha hpin
        (LC).allowed 3 g ∧ ∀ x y : Fin 3 → CutClass E o,
          ResetThreeTests.Rotations r t (fun i => B.colour () () (x i).val (y i).val) →
          B.colour () () (g () x).val (g () y).val = d := by
  obtain ⟨f,hp,hpin,hall⟩ := global_ternary Q E o r t hne hh hE a ha b hsat
  let d := bitColour W (b (BooleanTerms.triple false false true))
  refine ⟨d,?_,f,hp,hpin, Q.class_local E o hp hE a ha hpin,?_⟩
  · dsimp [d,bitColour]
    cases b (BooleanTerms.triple false false true)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact rotations_of_hits E o r t hne b hb _ hall

end
end NspFormalization.RelativeArityCompactness
