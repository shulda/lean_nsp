import NspFormalization.FiniteCSPStrandExclusion
import NspFormalization.FiniteCSPComponentSelection
import NspFormalization.BulatovStrandProjection

namespace NspFormalization.FiniteCSPStrandAssembly

open Cslib.Logic FiniteCSPThreeMinimal FiniteCSPRetraction FiniteCSPVariableProjection
open FiniteCSPStrandExclusion
open FiniteCSPComponentSelection (domainOp domainOp_conservative domainOp_wnu)
open BulatovComponents (SameStrand Closed IsTerminalComponent strand_product_of_projected_witnesses)
open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3 indexed)

universe u v k
variable {A : Type u} {V : Type v} {K : Type k} {scope : K → Finset V}
variable {w : A → A → A → A} (domain : V → Finset A)

variable (rows : Tables A scope) (chosen : V → Finset A)

private def typedRelation (k : K) : Set ((j : scope k) → domain j.val) :=
  {a | (fun j => (a j).val) ∈ rows k}

/-- Apply the local strand theorem directly to one source table and witnesses from its global projections. -/
theorem row_mem_of_projected_strands (hc : Term.Conservative w) (hw : WNU3 w) (k : K)
    (hop : IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k))))
    (hdom : ∀ a ∈ rows k, ∀ j : scope k, a j ∈ domain j.val)
    (hproj : ∀ (j : scope k) (b : domain j.val), ∃ a ∈ rows k, a j = b.val)
    (hC : ∀ j : scope k, IsTerminalComponent (domainOp hc (domain j.val : Set A)) {a | a.val ∈ chosen j.val})
    (hne : ∃ a ∈ rows k, ∀ j : scope k, a j ∈ chosen j.val)
    {t : Tuple A (scope k)} (htd : ∀ j : scope k, t j ∈ domain j.val) (htc : ∀ j : scope k, t j ∈ chosen j.val)
    (hW : ∀ i : scope k, ∃ a ∈ rows k, ∀ j : scope k, Reach rows chosen i.val j.val → a j = t j) :
    t ∈ rows k := by
  let R := typedRelation domain rows k
  let C (j : scope k) : Set (domain j.val) := {a | a.val ∈ chosen j.val}
  let localW (j : scope k) := domainOp hc (domain j.val : Set A)
  have hclosed : Closed (fun a b c j => localW j (a j) (b j) (c j)) R := by
    intro a b c ha hb hc'
    exact hop ![fun j => (a j).val,fun j => (b j).val,fun j => (c j).val] (by
      intro i
      fin_cases i <;> assumption)
  have hsub : ∀ j (a : domain j.val), ∃ x ∈ R, x j = a := by
    intro j a
    obtain ⟨b,hb,he⟩ := hproj j a
    exact ⟨fun i => ⟨b i,hdom b hb i⟩,hb,Subtype.ext he⟩
  have hbox : ∃ a ∈ R, ∀ j, a j ∈ C j := by
    obtain ⟨a,ha,haC⟩ := hne
    exact ⟨fun i => ⟨a i,hdom a ha i⟩,ha,haC⟩
  let t' : (j : scope k) → domain j.val := fun j => ⟨t j,htd j⟩
  have hW' : ∀ i, ∃ a ∈ R, ∀ j, SameStrand R C i j → a j = t' j := by
    intro i
    obtain ⟨a,ha,haT⟩ := hW i
    refine ⟨fun j => ⟨a j,hdom a ha j⟩,ha,fun j hij => Subtype.ext (haT j ?_)⟩
    apply Relation.ReflTransGen.single
    refine ⟨k,i.property,j.property,fun b hb => ?_⟩
    exact hij (fun q => ⟨b q,hdom b hb q⟩) hb
  exact strand_product_of_projected_witnesses (fun j => domainOp_conservative hc (domain j.val : Set A))
    (fun j => domainOp_wnu hc hw (domain j.val : Set A)) hclosed hsub hC hbox (t := t') htc hW'

variable [DecidableEq V] [DecidableEq A]

/-- The selected components of the original instance admit a solution exactly when all strand instances do. -/
theorem selected_solution_iff_strands (hc : Term.Conservative w) (hw : WNU3 w)
    (hop : ∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k))))
    (hdom : ∀ k a, a ∈ rows k → ∀ j : scope k, a j ∈ domain j.val)
    (hproj : ∀ k (j : scope k) (b : domain j.val), ∃ a ∈ rows k, a j = b.val)
    (hC : ∀ x, IsTerminalComponent (domainOp hc (domain x : Set A)) {a | a.val ∈ chosen x})
    (hne : ∀ k, ∃ a ∈ rows k, ∀ j : scope k, a j ∈ chosen j.val)
    (strand : V → Finset V) (hs : ∀ x y, y ∈ strand x ↔ Reach rows chosen x y) :
    (∃ a, DomainSolution domain rows a ∧ ∀ x, a x ∈ chosen x) ↔
      ∀ x, ∃ g, DomainSolution (strandDomains chosen domain (strand x))
        (strandTables rows chosen domain (strand x)) g := by
  constructor
  · rintro ⟨a,ha,hac⟩ x
    exact ⟨_,restrict_solution rows chosen domain (strand x) ha (fun y _ => hac y)⟩
  · intro hsolve
    classical
    let S := {s : Finset V // ∃ x, s = strand x}
    let idx (x : V) : S := ⟨strand x,⟨x,rfl⟩⟩
    have hex (s : S) : ∃ g, DomainSolution (strandDomains chosen domain s.val)
        (strandTables rows chosen domain s.val) g := by
      obtain ⟨x,hx⟩ := s.property
      rw [hx]
      exact hsolve x
    choose g hg using hex
    have hself (x : V) : x ∈ strand x := (hs x x).mpr .refl
    let assemble (x : V) : A := g (idx x) ⟨x,hself x⟩
    have hsame (x y : V) (hy : y ∈ strand x) : idx x = idx y := by
      apply Subtype.ext
      have hyx := isStrand_connected rows chosen (keep := strand x) ⟨x,hs x⟩ y hy x (hself x)
      change strand x = strand y
      ext z
      exact ⟨fun hz => (hs y z).mpr (hyx.trans ((hs x z).mp hz)),
        fun hz => (hs x z).mpr (((hs x y).mp hy).trans ((hs y z).mp hz))⟩
    have heq (s t : S) (he : s = t) (x : V) (hs : x ∈ s.val) (ht : x ∈ t.val) :
        g s ⟨x,hs⟩ = g t ⟨x,ht⟩ := by cases he; rfl
    have hagree (x y : V) (hy : y ∈ strand x) : g (idx x) ⟨y,hy⟩ = assemble y :=
      heq (idx x) (idx y) (hsame x y hy) y hy (hself y)
    have hvalid (x : V) : assemble x ∈ domain x ∧ assemble x ∈ chosen x :=
      Finset.mem_inter.mp ((hg (idx x)).2 ⟨x,hself x⟩)
    refine ⟨assemble,⟨?_,fun x => (hvalid x).1⟩,fun x => (hvalid x).2⟩
    intro k
    refine row_mem_of_projected_strands domain rows chosen hc hw k (hop k) (hdom k) (hproj k)
      (fun j => hC j.val) (hne k) (fun j => (hvalid j.val).1) (fun j => (hvalid j.val).2) ?_
    intro i
    have htest := Finset.mem_filter.mp ((hg (idx i.val)).1 k)
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp htest.1
    refine ⟨b,hb,fun j hij => ?_⟩
    let y : strand i.val := ⟨j.val,(hs i.val j.val).mpr hij⟩
    let z : subScope (strand i.val) (scope k) := ⟨y,mem_subScope.mpr j.property⟩
    exact (congrFun he z).trans (hagree i.val j.val y.property)

end NspFormalization.FiniteCSPStrandAssembly
