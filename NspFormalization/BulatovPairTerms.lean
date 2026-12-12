import NspFormalization.FineWNUCertificate
import NspFormalization.FiniteTermTheorem

namespace NspFormalization.BulatovPairTerms

open Cslib.Complexity
open Cslib.Logic.PL hiding Term
open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3 indexed)

universe u v

variable {A : Type u}

/-- The four restrictions of a conservative ternary WNU to a Boolean pair. -/
inductive PairKind
  | meet
  | join
  | majority
  | minority

def pairValue (a b : A) (i : Bool) : A := if i then b else a

def pairOp : PairKind → Bool → Bool → Bool → Bool
  | .meet, x, y, z => x && y && z
  | .join, x, y, z => x || y || z
  | .majority, x, y, z => (x && y) || (x && z) || (y && z)
  | .minority, x, y, z => Bool.xor (Bool.xor x y) z

theorem pairKind {w : A → A → A → A} (hc : Term.Conservative w) (hw : WNU3 w)
    (a b : A) :
    ∃ k, ∀ x y z,
      w (pairValue a b x) (pairValue a b y) (pairValue a b z) =
        pairValue a b (pairOp k x y z) := by
  have hab : w a a b = a ∨ w a a b = b := by
    rcases hc a a b with h | h | h
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  have hba : w b b a = a ∨ w b b a = b := by
    rcases hc b b a with h | h | h
    · exact Or.inr h
    · exact Or.inr h
    · exact Or.inl h
  have haa := (hw a a).1
  have hbb := (hw b b).1
  have ha₁ := (hw a b).2.1.symm
  have ha₂ := ((hw a b).2.1.trans (hw a b).2.2).symm
  have hb₁ := (hw b a).2.1.symm
  have hb₂ := ((hw b a).2.1.trans (hw b a).2.2).symm
  have read (k : PairKind)
      (ha : w a a b = pairValue a b (pairOp k false false true))
      (hb : w b b a = pairValue a b (pairOp k true true false)) :
      ∀ x y z, w (pairValue a b x) (pairValue a b y) (pairValue a b z) =
        pairValue a b (pairOp k x y z) := by
    intro x y z
    cases k <;> cases x <;> cases y <;> cases z <;>
      simp [pairValue, pairOp, haa, hbb, ha₁, ha₂, hb₁, hb₂, ha, hb]
  rcases hab with hab | hab <;> rcases hba with hba | hba
  · exact ⟨.meet, read .meet hab hba⟩
  · exact ⟨.majority, read .majority hab hba⟩
  · exact ⟨.minority, read .minority hab hba⟩
  · exact ⟨.join, read .join hab hba⟩

/-- A semilattice on the meet and join pairs and first projection elsewhere. -/
def binaryTerm : Term 2 := .app (.var 0) (.var 0) (.app (.var 0) (.var 1) (.var 1))

/-- The original operation on the majority and semilattice pairs. -/
def majorityTerm : Term 3 := .app (.var 1) (.var 2) (.app (.var 0) (.var 1) (.var 2))

/-- The original operation on the minority and semilattice pairs. -/
def minorityTerm : Term 3 := .app (.var 0) (.var 0) (.app (.var 0) (.var 1) (.var 2))

/-- The second projection on majority pairs and the first on minority pairs. -/
def selectionTerm : Term 2 := .app (.var 0) (.var 1) (.var 1)

def binaryBehaviour (k : PairKind) (x : Fin 2 → Bool) : Bool :=
  match k with
  | .meet => x 0 && x 1
  | .join => x 0 || x 1
  | _ => x 0

def majorityBehaviour (k : PairKind) (x : Fin 3 → Bool) : Bool :=
  match k with
  | .minority => x 0
  | _ => pairOp k (x 0) (x 1) (x 2)

def minorityBehaviour (k : PairKind) (x : Fin 3 → Bool) : Bool :=
  match k with
  | .majority => x 0
  | _ => pairOp k (x 0) (x 1) (x 2)

def selectionBehaviour (k : PairKind) (x : Fin 2 → Bool) : Bool :=
  match k with
  | .majority => x 1
  | _ => binaryBehaviour k x

private theorem binary_eval (k : PairKind) (x : Fin 2 → Bool) :
    binaryTerm.eval (pairOp k) x = binaryBehaviour k x := by
  cases k <;> cases h₀ : x 0 <;> cases h₁ : x 1 <;>
    simp [binaryTerm, FiniteTermTheorem.Term.eval, pairOp, binaryBehaviour, h₀, h₁]

private theorem majority_eval (k : PairKind) (x : Fin 3 → Bool) :
    majorityTerm.eval (pairOp k) x = majorityBehaviour k x := by
  cases k <;> cases h₀ : x 0 <;> cases h₁ : x 1 <;> cases h₂ : x 2 <;>
    simp [majorityTerm, FiniteTermTheorem.Term.eval, pairOp, majorityBehaviour, h₀, h₁, h₂]

private theorem minority_eval (k : PairKind) (x : Fin 3 → Bool) :
    minorityTerm.eval (pairOp k) x = minorityBehaviour k x := by
  cases k <;> cases h₀ : x 0 <;> cases h₁ : x 1 <;> cases h₂ : x 2 <;>
    simp [minorityTerm, FiniteTermTheorem.Term.eval, pairOp, minorityBehaviour, h₀, h₁, h₂]

private theorem selection_eval (k : PairKind) (x : Fin 2 → Bool) :
    selectionTerm.eval (pairOp k) x = selectionBehaviour k x := by
  cases k <;> cases h₀ : x 0 <;> cases h₁ : x 1 <;>
    simp [selectionTerm, FiniteTermTheorem.Term.eval, pairOp, selectionBehaviour, binaryBehaviour, h₀, h₁]

/-- The same four terms normalize all pairs of the WNU. -/
theorem normalized_on_pair {w : A → A → A → A} (hc : Term.Conservative w) (hw : WNU3 w)
    (a b : A) :
    ∃ k,
      (∀ x, binaryTerm.eval w (fun i => pairValue a b (x i)) =
        pairValue a b (binaryBehaviour k x)) ∧
      (∀ x, majorityTerm.eval w (fun i => pairValue a b (x i)) =
        pairValue a b (majorityBehaviour k x)) ∧
      (∀ x, minorityTerm.eval w (fun i => pairValue a b (x i)) =
        pairValue a b (minorityBehaviour k x)) ∧
      (∀ x, selectionTerm.eval w (fun i => pairValue a b (x i)) =
        pairValue a b (selectionBehaviour k x)) := by
  obtain ⟨k, hk⟩ := pairKind hc hw a b
  have transfer {n : Nat} (t : Term n) (x : Fin n → Bool) :
      t.eval w (fun i => pairValue a b (x i)) = pairValue a b (t.eval (pairOp k) x) :=
    (Term.eval_map (pairOp k) w (pairValue a b) (fun x y z => (hk x y z).symm) t x).symm
  exact ⟨k, fun x => (transfer binaryTerm x).trans (congrArg (pairValue a b) (binary_eval k x)),
    fun x => (transfer majorityTerm x).trans (congrArg (pairValue a b) (majority_eval k x)),
    fun x => (transfer minorityTerm x).trans (congrArg (pairValue a b) (minority_eval k x)),
    fun x => (transfer selectionTerm x).trans (congrArg (pairValue a b) (selection_eval k x))⟩

def pairArity : PairKind → Nat
  | .meet | .join => 2
  | .majority | .minority => 3

def witnessBehaviour : (k : PairKind) → (Fin (pairArity k) → Bool) → Bool
  | .meet, x => binaryBehaviour .meet x
  | .join, x => binaryBehaviour .join x
  | .majority, x => majorityBehaviour .majority x
  | .minority, x => minorityBehaviour .minority x

/-- Every pair has a conservative polymorphism restricting to a semilattice,
majority, or minority operation. Conservativity also preserves every unary list. -/
def PairCriterion {Rel : Type v} (arity : Rel → Nat) (sem : Rel → List A → Bool) : Prop :=
  ∀ a b : A, a ≠ b → ∃ k, ∃ f : (Fin (pairArity k) → A) → A,
    CSP.HasPolymorphism arity sem f ∧ (∀ x, ∃ i, f x = x i) ∧
      ∀ x, f (fun i => pairValue a b (x i)) = pairValue a b (witnessBehaviour k x)

theorem pairCriterion_of_wnu {Rel : Type v} (arity : Rel → Nat) (sem : Rel → List A → Bool)
    (w : A → A → A → A) (hc : Term.Conservative w) (hw : WNU3 w)
    (hp : CSP.HasPolymorphism arity sem (indexed w)) :
    PairCriterion arity sem := by
  intro a b _
  obtain ⟨k, hf, hg, hh, _⟩ := normalized_on_pair hc hw a b
  cases k
  · exact ⟨.meet, binaryTerm.eval w, binaryTerm.preserves arity sem w hp,
      binaryTerm.eval_mem w hc, hf⟩
  · exact ⟨.join, binaryTerm.eval w, binaryTerm.preserves arity sem w hp,
      binaryTerm.eval_mem w hc, hf⟩
  · exact ⟨.majority, majorityTerm.eval w, majorityTerm.preserves arity sem w hp,
      majorityTerm.eval_mem w hc, hg⟩
  · exact ⟨.minority, minorityTerm.eval w, minorityTerm.preserves arity sem w hp,
      minorityTerm.eval_mem w hc, hh⟩

/-- The remaining positive list-CSP theorem for the pair criterion and the
same exact-arity encoding used by the native compiler. -/
def ConservativePairTractability : Prop :=
  ∀ (D R : Type) [Finite D] [Nonempty D] [Finite R]
    (arity : R → Nat) (sem : R → List D → Bool) (enc : R ↪ List Bool),
    PairCriterion arity sem → ExactCSPSAT D arity sem ∈ P (encCSP enc Cslib.Encoding.encNat)

theorem finiteWNUTractability_of_pairTractability (h : ConservativePairTractability) :
    FineWNUCertificate.FiniteWNUTractability := by
  intro D R _ _ _ arity sem enc hW
  obtain ⟨w, hc, hw, hp⟩ := hW
  exact h D R arity sem enc (pairCriterion_of_wnu arity sem w hc hw hp)

end NspFormalization.BulatovPairTerms
