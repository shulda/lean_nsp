import NspFormalization.BulatovConsistentComponents
import NspFormalization.FiniteCSPCenteredCopies

namespace NspFormalization.FiniteCSPComponentSelection

open BulatovComponents Cslib.Logic FiniteCSPThreeMinimal FiniteCSPCenteredCopies
open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3 indexed)

universe u v k
variable {A : Type u} {V : Type v} {K : Type k}
variable [DecidableEq V] {scope : K → Finset V}
variable {w : A → A → A → A}

private theorem domain_closed (hc : Term.Conservative w) (D : Set A) : Closed w D := by
  intro a b c ha hb hC
  rcases hc a b c with h | h | h
  · exact h.symm ▸ ha
  · exact h.symm ▸ hb
  · exact h.symm ▸ hC

/-- The conservative operation on the actual current domain of a variable. -/
def domainOp (hc : Term.Conservative w) (D : Set A) : D → D → D → D :=
  restrictOp (domain_closed hc D)

theorem domainOp_conservative (hc : Term.Conservative w) (D : Set A) :
    Term.Conservative (domainOp hc D) := by
  intro a b c
  rcases hc a.val b.val c.val with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

theorem domainOp_wnu (hc : Term.Conservative w) (hw : WNU3 w) (D : Set A) :
    WNU3 (domainOp hc D) := by
  intro a b
  obtain ⟨h₁,h₂,h₃⟩ := hw a.val b.val
  exact ⟨Subtype.ext h₁,Subtype.ext h₂,Subtype.ext h₃⟩

variable {domain : V → Set A} {rows : Tables A scope} {center : V}

/-- A supported unary value extends to the centred instance at any copy of
    its variable, including the shared centre. -/
theorem copy_value_supported (hcover : CoversSmall scope) (hstable : Supported rows)
    (hrows : Respects domain rows) (hne : ∀ x, (domain x).Nonempty)
    (hfull : ∀ x a, a ∈ domain x → Partial rows (fun _ : ({x} : Finset V) => a))
    (x : Copies K center) (a : A) (ha : a ∈ domain (original center x)) :
    ∃ g, CopySolution domain rows center g ∧ g x = a := by
  let y := original center x
  let s : Finset V := {y}
  let t := insert center s
  have hy : y ∈ s := Finset.mem_singleton_self _
  have hs : s ⊆ t := Finset.subset_insert _ _
  have ht : t.card ≤ 3 := (Finset.card_insert_le _ _).trans (by simp [s])
  obtain ⟨b,hb,hmatch⟩ := (extend_to_small hstable hcover hs ht).mp (hfull y a ha)
  obtain ⟨g,hg,he⟩ := lift_partial hcover hrows hne (Finset.mem_insert_self _ _) hb
  have lift (k : K) : g (inCopy center k y) = a :=
    (he k ⟨y,hs hy⟩).trans (congrFun hmatch ⟨y,hy⟩)
  refine ⟨g,hg,?_⟩
  cases x with
  | none =>
    obtain ⟨k,_⟩ := hcover {center} (by simp)
    simpa [y,original] using lift k
  | some p =>
    obtain ⟨k,z⟩ := p
    simpa [y,original,inCopy_of_ne k z.property] using lift k

/-- Extend a consistent terminal choice away from the centre by one
    terminal component of the centre's actual domain. -/
theorem extend_one_component [Finite A] [Finite V] [Finite K]
    (hc : Term.Conservative w) (hw : WNU3 w)
    (hcover : CoversSmall scope) (hstable : Supported rows) (hrows : Respects domain rows)
    (hfull : ∀ x a, a ∈ domain x → Partial rows (fun _ : ({x} : Finset V) => a))
    (hpoly : ∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k))))
    (chosen : ∀ x : {x : V // x ≠ center}, Set (domain x.val))
    (hC : ∀ x : {x : V // x ≠ center}, IsTerminalComponent (domainOp hc (domain x.val)) (chosen x))
    (hchosen : ConsistentAway rows center (fun x => Subtype.val '' chosen x)) :
    ∃ C : Set (domain center), IsTerminalComponent (domainOp hc (domain center)) C ∧
      ∀ k, ∃ b ∈ rows k, ∀ x : scope k,
        b x ∈ (if hx : x.val = center then Subtype.val '' C else Subtype.val '' chosen ⟨x.val,hx⟩) := by
  let L := Copies K center
  let E (i : L) := domain (original center i)
  let f (i : L) := domainOp hc (E i)
  let down (a : ∀ i, E i) (i : L) : A := (a i).val
  let R : Set (∀ i, E i) := {a | CopySolution domain rows center (down a)}
  have hne (x : V) : (domain x).Nonempty := by
    obtain ⟨k,hk⟩ := hcover {x} (by simp)
    obtain ⟨a,ha,_⟩ := hchosen k
    have hx : x ∈ scope k := by simp [hk]
    exact ⟨a ⟨x,hx⟩,hrows k a ha ⟨x,hx⟩⟩
  have hproj (i : L) (a : E i) : ∃ t ∈ R, t i = a := by
    obtain ⟨g,hg,he⟩ := copy_value_supported hcover hstable hrows hne hfull i a.val a.property
    exact ⟨fun i => ⟨g i,hg.1 i⟩,hg,Subtype.ext he⟩
  have hRne : R.Nonempty := by
    obtain ⟨a,ha⟩ := hne center
    obtain ⟨g,hg,_⟩ := hproj none ⟨a,ha⟩
    exact ⟨g,hg⟩
  have hdomain (x : V) (a : Fin 3 → A) (ha : ∀ j, a j ∈ domain x) : indexed w a ∈ domain x :=
    domain_closed hc _ (ha 0) (ha 1) (ha 2)
  have hP := copySolution_preserved center hdomain hpoly
  have hR : Closed (fun a b c i => f i (a i) (b i) (c i)) R := by
    intro a b c ha hb hC'
    have he (j : Fin 3) : ![down a,down b,down c] j ∈ {g | CopySolution domain rows center g} := by
      fin_cases j <;> assumption
    exact hP _ he
  let J : Set L := {i | i ≠ none}
  let away (i : J) : {x : V // x ≠ center} := ⟨original center i.val,by
    rcases i with ⟨_ | ⟨k,x⟩,hi⟩
    · exact (hi rfl).elim
    · exact x.property⟩
  let pick (i : J) : Set (E i.val) := chosen (away i)
  have hpick (i : J) : IsTerminalComponent (f i.val) (pick i) := hC (away i)
  have hpair (i j : J) : ∃ x ∈ R, x i.val ∈ pick i ∧ x j.val ∈ pick j := by
    rcases i with ⟨_ | ⟨k,x⟩,hi⟩
    · exact (hi rfl).elim
    rcases j with ⟨_ | ⟨l,y⟩,hj⟩
    · exact (hj rfl).elim
    obtain ⟨g,hg,⟨a,ha,hea⟩,⟨b,hb,heb⟩⟩ :=
      copied_pair_supported hcover hstable hrows hchosen k l x y
    refine ⟨fun i => ⟨g i,hg.1 i⟩,hg,?_,?_⟩
    · have h : a = (⟨g (some (k,x)),hg.1 (some (k,x))⟩ : domain x.val) := Subtype.ext hea
      change (⟨g (some (k,x)),hg.1 (some (k,x))⟩ : domain x.val) ∈ chosen x
      exact h ▸ ha
    · have h : b = (⟨g (some (l,y)),hg.1 (some (l,y))⟩ : domain y.val) := Subtype.ext heb
      change (⟨g (some (l,y)),hg.1 (some (l,y))⟩ : domain y.val) ∈ chosen y
      exact h ▸ hb
  obtain ⟨x,hx,hxTerminal⟩ := pair_supported_extends
    (fun i => domainOp_conservative hc (E i)) (fun i => domainOp_wnu hc hw (E i))
    hR hproj hRne J pick hpick hpair
  obtain ⟨C,hC,hx0⟩ := hxTerminal none
  have hk (k : K) (y : {x : V // x ≠ center}) : down x.val (some (k,y)) ∈ Subtype.val '' chosen y :=
    ⟨x.val (some (k,y)),hx ⟨some (k,y),by simp [J]⟩,rfl⟩
  exact ⟨C,hC,extend_collection (centerSet := Subtype.val '' C) x.property ⟨x.val none,hx0,rfl⟩ hk⟩

end NspFormalization.FiniteCSPComponentSelection
