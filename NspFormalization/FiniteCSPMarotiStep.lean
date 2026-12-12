import NspFormalization.FiniteCSPMarotiPolymorphism
import NspFormalization.FiniteCSPWitnessSearch

namespace NspFormalization.FiniteCSPMarotiStep

open FiniteCSPThreeMinimal FiniteCSPRetraction FiniteCSPMarotiRows

universe u v w
variable {A : Type u} {V : Type v} {K : Type w} {scope : K → Finset V}
variable [DecidableEq A]
variable (f : A → A → A) (D : V → Finset A)

/-- The nonpermutational right translations, in the supplied order. -/
def candidates (entries : List (Expanded D)) : List (Expanded D) :=
  entries.filter fun z => decide (z.2.val ∉ permutationalValues f D z.1)

theorem mem_candidates {entries : List (Expanded D)} (hf : FiniteCSPMarotiRows.Closed f D)
    (z : Expanded D) :
    z ∈ candidates f D entries ↔ z ∈ entries ∧
      ¬ Function.Surjective (rightTranslation f D hf z.1 z.2) := by
  simp [candidates,mem_permutationalValues f D hf]

/-- A raw assignment to expanded variables gives a map of the original
    domains. The fallback is unused for a solution of a pinned test. -/
def family (g : Expanded D → A) (x : V) (b : D x) : D x :=
  if h : g ⟨x,b⟩ ∈ D x then ⟨g ⟨x,b⟩,h⟩ else b

theorem family_eq_of_auxiliary {rows : Tables A scope} {g : Expanded D → A}
    (hf : FiniteCSPMarotiRows.Closed f D) (hc : rowCompatible f rows)
    (hg : AuxiliarySolution f D rows g) : Consistent D (family D g) rows := by
  obtain ⟨p,hp,he⟩ := extracts_consistent f D rows hf hc hg
  have hh : family D g = p := by
    funext x b
    have hb : g ⟨x,b⟩ ∈ D x := (he x b) ▸ (p x b).property
    apply Subtype.ext
    simpa [family,hb] using (he x b).symm
  exact hh.symm ▸ hp

theorem family_pin {g : Expanded D → A} (hf : FiniteCSPMarotiRows.Closed f D)
    (z : Expanded D) (hg : Pinned f D g z.1 z.2) :
    family D g z.1 = rightTranslation f D hf z.1 z.2 := by
  funext b
  have hd : f b.val z.2.val ∈ D z.1 := hf z.1 b.val z.2.val b.property z.2.property
  apply Subtype.ext
  simp [family,hg b,hd,rightTranslation]

inductive Result (A : Type u) (V : Type v)
  | accept
  | reject
  | narrow (domains : V → Finset A)

/-- Try the direct restriction first, then the pinned tests in list order.
    A successful test supplies the strictly smaller domains for the next iteration. -/
def step (entries : List (Expanded D)) (direct : Bool)
    (tryPin : Expanded D → Option (Expanded D → A)) : Result A V :=
  if direct then .accept
  else match (candidates f D entries).findSome? tryPin with
    | none => .reject
    | some g => .narrow (images D (family D g))

variable [Fintype V]

/-- Specification for one iteration on the actual tables. In the narrowing
    case the next table is obtained by filtering the original table. -/
def StepSpec (rows : Tables A scope) : Result A V → Prop
  | .accept => ∃ a, DomainSolution D rows a
  | .reject => ¬ ∃ a, DomainSolution D rows a
  | .narrow D' => (∀ x, D' x ⊆ D x) ∧ domainMass D' < domainMass D ∧
      ((∃ a, DomainSolution D' (restrictValues D' rows) a) ↔ ∃ a, DomainSolution D rows a)

theorem step_correct (rows : Tables A scope) (entries : List (Expanded D)) (hv : ∀ z, z ∈ entries)
    (hf : FiniteCSPMarotiRows.Closed f D) (hc : rowCompatible f rows)
    {direct : Bool} (hdirect : direct = true ↔ ∃ a, DomainSolution (permutationalValues f D)
      (restrictValues (permutationalValues f D) rows) a)
    (tryPin : Expanded D → Option (Expanded D → A))
    (hsound : ∀ z ∈ candidates f D entries, ∀ g, tryPin z = some g →
      AuxiliarySolution f D rows g ∧ Pinned f D g z.1 z.2)
    (hcomplete : ∀ z ∈ candidates f D entries,
      (∃ g, AuxiliarySolution f D rows g ∧ Pinned f D g z.1 z.2) →
      ∃ g, tryPin z = some g) :
    StepSpec D rows (step f D entries direct tryPin) := by
  cases hd : direct with
  | true =>
    obtain ⟨a,ha⟩ := hdirect.mp hd
    have h₁ : Solution rows a := fun k => (Finset.mem_filter.mp (ha.1 k)).1
    have h₂ : ∀ x, a x ∈ D x := fun x => (Finset.mem_filter.mp (ha.2 x)).1
    simpa [step,StepSpec] using (show ∃ a, DomainSolution D rows a from ⟨a,h₁,h₂⟩)
  | false =>
    cases ht : (candidates f D entries).findSome? tryPin with
    | none =>
      simp only [step,Bool.false_eq_true,ite_false,ht,StepSpec]
      rintro ⟨a,ha⟩
      rcases solution_has_branch f D rows hf ha with h | ⟨x,d,hn,haux⟩
      · exact Bool.false_ne_true (hd.symm.trans (hdirect.mpr ⟨a,h⟩))
      · have hz : (⟨x,d⟩ : Expanded D) ∈ candidates f D entries :=
          (mem_candidates f D hf ⟨x,d⟩).mpr ⟨hv ⟨x,d⟩,hn⟩
        obtain ⟨g,hg⟩ := hcomplete ⟨x,d⟩ hz haux
        rw [List.findSome?_eq_none_iff.mp ht _ hz] at hg
        contradiction
    | some g =>
      simp only [step,Bool.false_eq_true,ite_false,ht,StepSpec]
      obtain ⟨xs,z,ys,he,hz,_⟩ := List.findSome?_eq_some_iff.mp ht
      have hm : z ∈ candidates f D entries := by rw [he]; simp
      obtain ⟨haux,hpin⟩ := hsound z hm g hz
      have hn : ¬ Function.Surjective (family D g z.1) := by
        rw [family_pin f D hf z hpin]
        exact ((mem_candidates f D hf z).mp hm).2
      exact ⟨images_subset D (family D g),domainMass_lt D _ ⟨z.1,hn⟩,
        retract_sat_iff D _ (family_eq_of_auxiliary f D hf hc haux)⟩

section Compiled

open FiniteCSPMarotiCompile FiniteCSPWitnessSearch

variable [DecidableEq V]
variable (rows : Tables A scope)

/-- Use the recursive Boolean solver on the actual compiled test tables.
    Witnesses are recovered by solving successive unary restrictions. -/
def compiledStep (entries : List (Expanded D)) (values : Expanded D → List A) (fallback : A)
    (direct : Bool) (solvePin : ∀ z : Expanded D, (Expanded D → Finset A) →
      Tables A (pinnedScope D rows z.1) → Bool) : Result A V :=
  step f D entries direct fun z =>
    findSolution (solvePin z) (expandedDomains f D) (pinnedTables D rows f z.1 z.2)
      entries values fallback

theorem compiledStep_correct (entries : List (Expanded D)) (hv : ∀ z, z ∈ entries)
    (values : Expanded D → List A) (fallback : A)
    (hvalues : ∀ z b, b ∈ expandedDomains f D z → b ∈ values z)
    (hf : FiniteCSPMarotiRows.Closed f D) (hc : rowCompatible f rows)
    {direct : Bool} (hdirect : direct = true ↔ ∃ a, DomainSolution (permutationalValues f D)
      (restrictValues (permutationalValues f D) rows) a)
    (solvePin : ∀ z : Expanded D, (Expanded D → Finset A) →
      Tables A (pinnedScope D rows z.1) → Bool)
    (hsolve : ∀ z ∈ candidates f D entries, ∀ pins,
      let E := pinDomains (expandedDomains f D) pins
      let T := restrictValues E (pinnedTables D rows f z.1 z.2)
      solvePin z E T = true ↔ ∃ g, DomainSolution E T g) :
    StepSpec D rows (compiledStep f D rows entries values fallback direct solvePin) := by
  have specs (z : Expanded D) (hz : z ∈ candidates f D entries) :=
    findSolution_spec (solvePin z) (expandedDomains f D) (pinnedTables D rows f z.1 z.2)
      entries values fallback hv hvalues (hsolve z hz)
  unfold compiledStep
  refine step_correct f D rows entries hv hf hc hdirect _ ?_ ?_
  · intro z hz g hg
    exact (pinnedTables_solution_iff D rows f z.1 z.2 g).mp ((specs z hz).1 g hg)
  · rintro z hz ⟨g,hg⟩
    exact (specs z hz).2.mpr ⟨g,(pinnedTables_solution_iff D rows f z.1 z.2 g).mpr hg⟩

open Cslib.Logic FiniteCSPMarotiLevel FiniteCSPMarotiPolymorphism
open FiniteTermTheorem (Term)
open StandardLeafTable (indexed WNU3)

/-- Every call made by witness search on the compiled test is on a strictly
    lower level and retains the original conservative WNU. -/
theorem pinnedSearch_inputs_of_maximal {w : A → A → A → A}
    (hc : Term.Conservative w) (hw : WNU3 w)
    (hop : ∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k))))
    (hconn : MaximalNonfreeConnected w D)
    (hpositive : 0 < semilatticeLevel w D) (z : Expanded D)
    (pins : FiniteCSPWitnessSearch.Pins (Expanded D) A) :
    let E := pinDomains (expandedDomains (binary w) D) pins
    let T := restrictValues E (pinnedTables D rows (binary w) z.1 z.2)
    semilatticeLevel w E < semilatticeLevel w D ∧
      ∀ k, IsPolymorphism (indexed w) (T k : Set (Tuple A (pinnedScope D rows z.1 k))) := by
  intro E T
  refine ⟨(semilatticeLevel_mono id (pinDomains_subset (expandedDomains (binary w) D) pins)).trans_lt
    (semilatticeLevel_expanded_lt_of_maximal hc hw D hconn hpositive),?_⟩
  apply restrictValues_preserves E (pinnedTables_preserve_wnu hc hw hop D z.1 z.2)
  intro xs
  rcases hc (xs 0) (xs 1) (xs 2) with h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

theorem pinnedSearch_inputs {w : A → A → A → A}
    (hc : Term.Conservative w) (hw : WNU3 w)
    (hop : ∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k))))
    (hconn : ∀ x, ¬ FiniteGMM.SemilatticeFree (fun _ : Unit => (D x : Set A)) w →
      DirectedWalks.StronglyConnected (fun a b : D x => BulatovComponents.Step w a.val b.val))
    (hpositive : 0 < semilatticeLevel w D) (z : Expanded D)
    (pins : FiniteCSPWitnessSearch.Pins (Expanded D) A) :
    let E := pinDomains (expandedDomains (binary w) D) pins
    let T := restrictValues E (pinnedTables D rows (binary w) z.1 z.2)
    semilatticeLevel w E < semilatticeLevel w D ∧
      ∀ k, IsPolymorphism (indexed w) (T k : Set (Tuple A (pinnedScope D rows z.1 k))) :=
  pinnedSearch_inputs_of_maximal D rows hc hw hop (fun x hx _ => hconn x hx) hpositive z pins

end Compiled

section Iteration

omit [Fintype V] in
private theorem restrictValues_twice {D E : V → Finset A} (h : ∀ x, E x ⊆ D x)
    (rows : Tables A scope) : restrictValues E (restrictValues D rows) = restrictValues E rows := by
  funext k
  ext a
  simp only [restrictValues,Finset.mem_filter]
  exact ⟨fun ⟨⟨ha,_⟩,he⟩ => ⟨ha,he⟩,fun ⟨ha,he⟩ => ⟨⟨ha,fun x => h x.val (he x)⟩,he⟩⟩

/-- Iterate the strict domain reductions at one node of the algorithm.
    The callback reads the current domains and the corresponding restriction
    of the original tables. Its recursive tests are separate from this loop. -/
def iterate (advance : (V → Finset A) → Result A V) : Nat → (V → Finset A) → Bool
  | 0, _ => false
  | fuel + 1, D => match advance D with
    | .accept => true
    | .reject => false
    | .narrow E => iterate advance fuel E

theorem iterate_correct (rows : Tables A scope) (advance : (V → Finset A) → Result A V)
    (hstep : ∀ E, (∀ x, E x ⊆ D x) → StepSpec E (restrictValues E rows) (advance E))
    {E : V → Finset A} (hsub : ∀ x, E x ⊆ D x) {fuel : Nat} (hfuel : domainMass E < fuel) :
    iterate advance fuel E = true ↔ ∃ a, DomainSolution E (restrictValues E rows) a := by
  induction fuel generalizing E with
  | zero => omega
  | succ fuel ih =>
    have hs := hstep E hsub
    cases he : advance E with
    | accept =>
      rw [he] at hs
      simpa only [iterate,he,true_iff,StepSpec] using hs
    | reject =>
      rw [he] at hs
      simpa only [iterate,he,Bool.false_eq_true,false_iff,StepSpec] using hs
    | narrow F =>
      rw [he] at hs
      obtain ⟨hF,hlt,hiff⟩ := hs
      rw [restrictValues_twice hF] at hiff
      simpa only [iterate,he] using (ih (fun x => (hF x).trans (hsub x)) (by omega)).trans hiff

end Iteration

end NspFormalization.FiniteCSPMarotiStep
