import NspFormalization.FiniteCSPPackedRelabel
import NspFormalization.FiniteCSPPackedListsRestrict
import NspFormalization.FiniteCSPConsistentDomains
import NspFormalization.FiniteCSPMarotiLevel
import NspFormalization.FiniteCSPSolverTime

namespace NspFormalization.FiniteCSPPackedDriver

open Cslib.Logic FiniteCSPPackedLists FiniteCSPRetraction FiniteCSPThreeMinimal
open FiniteCSPMarotiLevel FiniteCSPSolverTime
open StandardLeafTable (indexed)

abbrev Oracle (A : Type) := (V : Type) → [DecidableEq V] → State V A → Bool

abbrev Advance (A : Type) := Oracle A → (V : Type) → [DecidableEq V] → State V A →
  Reaction (DomainList V A)

variable {A V : Type} [DecidableEq A] [DecidableEq V]

/-- Intersect a proposed reduction with the input lists. This keeps variable
    names, entry multiplicities, and value order fixed by the input. -/
def cap (previous proposed : DomainList V A) : DomainList V A :=
  previous.map fun e => (e.1,e.2.filter fun a => allows proposed (e.1,a))

theorem cap_models {D E : V → Finset A} {previous proposed : DomainList V A}
    (hD : DomainModels D previous) (hE : DomainModels E proposed) (hsub : ∀ x, E x ⊆ D x) :
    DomainModels E (cap previous proposed) := by
  constructor
  · intro x
    obtain ⟨l,hl⟩ := hD.1 x
    exact ⟨_,List.mem_map.mpr ⟨(x,l),hl,rfl⟩⟩
  · intro x l hl
    obtain ⟨⟨y,s⟩,hs,he⟩ := List.mem_map.mp hl
    have hyp : y = x := congrArg Prod.fst he
    subst y
    have hse := congrArg Prod.snd he
    dsimp at hse
    subst l
    ext a
    simp only [List.mem_toFinset,List.mem_filter,allows_iff hE]
    exact ⟨And.right,fun ha => ⟨List.mem_toFinset.mp (hD.2 x s hs ▸ hsub x ha),ha⟩⟩

def capped (previous : DomainList V A) (next : Reaction (DomainList V A)) : Reaction (DomainList V A) :=
  (next.1,cap previous next.2)

/-- A fixed alphabet bounds each actual domain even when the input lists
    repeat names or values. -/
def nodeFuel (alphabet : List A) (domains : DomainList V A) : Nat :=
  domains.length * alphabet.length + 1

theorem nodeFuel_gt_domainMass [Fintype V] [Fintype A] (alphabet : List A) (hA : ∀ a, a ∈ alphabet)
    {D : V → Finset A} {domains : DomainList V A} (hD : DomainModels D domains) :
    domainMass D < nodeFuel alphabet domains := by
  classical
  have hdoms : (domains.map Prod.fst).toFinset = Finset.univ := by
    ext x
    obtain ⟨l,hl⟩ := hD.1 x
    simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
    exact List.mem_map.mpr ⟨(x,l),hl,rfl⟩
  have halph : alphabet.toFinset = Finset.univ := by ext a; simp [hA a]
  have hV : Fintype.card V ≤ domains.length := by
    simpa only [hdoms,Finset.card_univ,List.length_map] using List.toFinset_card_le (domains.map Prod.fst)
  have hA' : Fintype.card A ≤ alphabet.length := by
    simpa only [halph,Finset.card_univ] using List.toFinset_card_le alphabet
  exact Nat.lt_succ_of_le ((FiniteCSPConsistentDomains.domainMass_le_card D).trans (Nat.mul_le_mul hV hA'))

variable {K : Type} {scope : K → Finset V}

def Sat (D : V → Finset A) (rows : Tables A scope) : Prop := ∃ a, DomainSolution D rows a

variable [Fintype V]

/-- Semantic guarantee of one local packed step, relative to the source
    table bank. A narrowing keeps the source bank and decreases domain mass. -/
def ReactionCorrect (D : V → Finset A) (rows : Tables A scope) : Reaction (DomainList V A) → Prop
  | (some b,_) => b = true ↔ Sat D rows
  | (none,proposal) => ∃ E, DomainModels E proposal ∧ (∀ x, E x ⊆ D x) ∧
      domainMass E < domainMass D ∧ (Sat E rows ↔ Sat D rows)

theorem run_correct (D : V → Finset A) (rows : Tables A scope) (act : DomainList V A → Reaction (DomainList V A))
    (hact : ∀ E, (∀ x, E x ⊆ D x) → ∀ current, DomainModels E current → ReactionCorrect E rows (act current))
    {E : V → Finset A} {current : DomainList V A} (hsub : ∀ x, E x ⊆ D x) (hmodel : DomainModels E current)
    {fuel : Nat} (hcount : domainMass E < fuel) :
    run (fun ds => capped ds (act ds)) fuel current = true ↔ Sat E rows := by
  induction fuel generalizing E current with
  | zero => omega
  | succ fuel ih =>
    have h := hact E hsub current hmodel
    rcases hr : act current with ⟨status,proposal⟩
    rw [hr] at h
    cases status with
    | some b =>
      rw [run_decided fuel (answer := b) (next := cap current proposal) (by simp [capped,hr])]
      exact h
    | none =>
      obtain ⟨F,hF,hFD,hlt,hiff⟩ := h
      rw [run_narrowed fuel (next := cap current proposal) (by simp [capped,hr])]
      exact (ih (fun x => (hFD x).trans (hsub x)) (cap_models hmodel hF hFD) (by omega)).trans hiff

/-- The depth parameter bounds recursive subproblems; within each such node
    the separate clock counts strict local domain reductions. -/
def solveRank (alphabet : List A) (advance : Advance A) : Nat → Oracle A
  | 0 => fun _ _ _ => false
  | rank + 1 => fun V _ state =>
    run (fun ds => capped ds (advance (solveRank alphabet advance rank) V (ds,state.2)))
      (nodeFuel alphabet state.1) state.1

/-- Semantic contract of a lower-rank oracle. The scope bound is stated for
    the actual lists so repeated labels also count towards it. -/
def OracleCorrectBelow (w : A → A → A → A) (arityBound depth : Nat) (solve : Oracle A) : Prop :=
  ∀ (X : Type) [DecidableEq X] [Fintype X] (I : Type) [DecidableEq I] [Fintype I]
    {scope : I → Finset X} (D : X → Finset A) (rows : Tables A scope) (state : State X A),
    DomainModels D state.1 → BankModels rows state.2 → (∀ e ∈ state.2, e.1.length ≤ arityBound) →
    (∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k)))) →
    branchRank w D < depth → (solve X state = true ↔ Sat D rows)

/-- A concrete local strategy may call its oracle on any smaller recursion
    rank, including a different type of variable names. -/
def AdvanceCorrect (w : A → A → A → A) (arityBound : Nat) (advance : Advance A) : Prop :=
  ∀ (depth : Nat) (solve : Oracle A), OracleCorrectBelow w arityBound depth solve →
    ∀ (X : Type) [DecidableEq X] [Fintype X] (I : Type) [DecidableEq I] [Fintype I]
      {scope : I → Finset X} (D : X → Finset A) (rows : Tables A scope) (state : State X A),
      DomainModels D state.1 → BankModels rows state.2 → (∀ e ∈ state.2, e.1.length ≤ arityBound) →
      (∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k)))) →
      branchRank w D ≤ depth → ReactionCorrect D rows (advance solve X state)

variable [Fintype A]

/-- Correctness of the uniform recursion over variable-label types, once
    the local strategy supplies its reaction contract. -/
theorem solveRank_correct (alphabet : List A) (hA : ∀ a, a ∈ alphabet)
    (w : A → A → A → A) (arityBound : Nat) (advance : Advance A) (hadvance : AdvanceCorrect w arityBound advance) :
    ∀ depth, OracleCorrectBelow w arityBound depth (solveRank alphabet advance depth) := by
  intro depth
  induction depth with
  | zero => intro X _ _ I _ _ scope D rows state hd hb hsize hp hr; omega
  | succ depth ih =>
    intro X _ _ I _ _ scope D rows state hd hb hsize hp hr
    change run (fun ds => capped ds (advance (solveRank alphabet advance depth) X (ds,state.2)))
      (nodeFuel alphabet state.1) state.1 = true ↔ Sat D rows
    refine run_correct D rows _ ?_ (fun _ _ h => h) hd (nodeFuel_gt_domainMass alphabet hA hd)
    intro E hsub current hmodel
    exact hadvance depth _ ih X I E rows (current,state.2) hmodel hb hsize hp
      ((branchRank_restriction_le (w := w) hsub).trans (by omega))

section Runtime

omit [Fintype V] [Fintype A]
open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable (eA : A ↪ List Bool) (eV : V ↪ List Bool)

private theorem encList_filter_length_le {X : Type} (eX : X ↪ List Bool) (p : X → Bool) (l : List X) :
    (encList eX (l.filter p)).length ≤ (encList eX l).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;>
      simp only [List.filter_cons,h,Bool.false_eq_true,ite_false,ite_true,encList_cons,List.length_append] <;> omega

theorem cap_encoding_length_le (previous proposed : DomainList V A) :
    (encDomainList eV eA (cap previous proposed)).length ≤ (encDomainList eV eA previous).length := by
  induction previous with
  | nil => rfl
  | cons e l ih =>
    have hf := encList_filter_length_le eA (fun a => allows proposed (e.1,a)) e.2
    have hentry (b : List A) : (encProd eV (encList eA) (e.1,b)).length =
        (delimit (eV e.1)).length + (encList eA b).length := by
      change (delimit (eV e.1) ++ encList eA b).length = _
      rw [List.length_append]
    simp only [cap,List.map_cons,encDomainList,encList_cons,List.length_append,length_delimit,hentry]
    simp only [encDomainList,cap] at ih
    omega

theorem cap_time : ComputableInPolyTime (fun p : DomainList V A × DomainList V A => cap p.1 p.2)
    (encProd (encDomainList eV eA) (encDomainList eV eA)) (encDomainList eV eA) := by
  let eD := encDomainList eV eA
  let eE := encProd eV (encList eA)
  let eP := encProd eD eD
  let e := encProd eP eE
  unfold cap
  apply mapWithInput (fst eD eD)
  have hx := (snd eP eE).fst'
  apply hx.prod
  apply filterWithInput (snd eP eE).snd'
  exact (allows_time eV eA).comp ((fst e eA).fst'.snd'.prod
    ((hx.comp (fst e eA)).prod (snd e eA)))

omit [DecidableEq A] [DecidableEq V] in
theorem nodeFuel_time (alphabet : List A) : ComputableInPolyTime (nodeFuel alphabet)
    (encDomainList eV eA) encUnary :=
  unary_add' (unary_mul' (length_list' id') (const alphabet.length)) (const 1)

def OraclePolynomial (eA : A ↪ List Bool) (solve : Oracle A) : Prop :=
  ∀ (X : Type) [DecidableEq X] (eX : X ↪ List Bool), ComputableInPolyTime (solve X) (encState eX eA) encBool

def AdvancePolynomial (eA : A ↪ List Bool) (advance : Advance A) : Prop :=
  ∀ solve, OraclePolynomial eA solve → ∀ (X : Type) [DecidableEq X] (eX : X ↪ List Bool),
    ComputableInPolyTime (advance solve X) (encState eX eA) (encReaction (encDomainList eX eA))

/-- At fixed depth, polynomial time of the local strategy relative to a
    polynomial lower solver gives polynomial time of the actual driver. -/
theorem solveRank_time (alphabet : List A) (advance : Advance A) (hadvance : AdvancePolynomial eA advance) :
    ∀ depth, OraclePolynomial eA (solveRank alphabet advance depth) := by
  intro depth
  induction depth with
  | zero => intro X _ eX; exact const false
  | succ depth ih =>
    intro X _ eX
    let eD := encDomainList eX eA
    let eS := encState eX eA
    let e := encProd eS eD
    let lower := solveRank alphabet advance depth
    let move (p : State X A) (ds : DomainList X A) := capped ds (advance lower X (ds,p.2))
    have htest := (hadvance lower ih X eX).comp ((snd eS eD).prod (fst eS eD).snd')
    have hmove : ComputableInPolyTime (fun p : State X A × DomainList X A => move p.1 p.2)
        e (encReaction eD) :=
      htest.fst'.prod ((cap_time eA eX).comp ((snd eS eD).prod htest.snd'))
    let invariant (p : State X A) (ds : DomainList X A) := (eD ds).length ≤ (eD p.1).length
    refine run_time hmove ((nodeFuel_time eA eX alphabet).comp (fst eD (encBank eX eA)))
      (fst eD (encBank eX eA)) invariant (fun _ => le_rfl) ?_
      (size := fun p => (eS p).length) ⟨id,Cslib.PolynomiallyBounded.id,fun _ => le_rfl⟩ ?_
    · intro p ds next hi he
      have hnext : cap ds (advance lower X (ds,p.2)).2 = next := congrArg Prod.snd he
      rw [← hnext]
      exact (cap_encoding_length_le eA eX _ _).trans hi
    · intro p ds hi
      apply hi.trans
      change _ ≤ (delimit (eD p.1) ++ encBank eX eA p.2).length
      rw [List.length_append,length_delimit]
      omega

end Runtime

end NspFormalization.FiniteCSPPackedDriver
