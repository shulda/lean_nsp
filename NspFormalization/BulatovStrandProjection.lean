import NspFormalization.BulatovStrandProduct

namespace NspFormalization.BulatovComponents

open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3)

universe i u
variable {I : Type i} {D : I → Type u}

section TerminalBox

variable [Finite I] [∀ i, Finite (D i)] {w : ∀ i, D i → D i → D i → D i}
variable (hc : ∀ i, Term.Conservative (w i)) (hw : ∀ i, WNU3 (w i))
variable {R : Set (∀ i, D i)} (hR : Closed (fun a b c i => w i (a i) (b i) (c i)) R)
variable (hproj : ∀ i (a : D i), ∃ x ∈ R, x i = a) {C : ∀ i, Set (D i)}
variable (hC : ∀ i, IsTerminalComponent (w i) (C i))

include hc hw hR hproj hC

/-- The nonempty chosen terminal box projects onto the entire corresponding
    terminal box of each projection. -/
theorem terminal_box_project_surjective {a : ∀ i, D i} (ha : a ∈ R) (haC : ∀ i, a i ∈ C i)
    (J : Set I) (b : projectRows J R) (hb : ∀ j : J, b.val j ∈ C j.val) :
    ∃ z ∈ R, (∀ i, z i ∈ C i) ∧ ∀ j : J, z j.val = b.val j := by
  let project (x : R) : projectRows J R := ⟨fun j => x.val j.val,x.val,x.property,rfl⟩
  have hom (x y z : R) : project (restrictOp hR x y z) =
      restrictOp (projectRows_closed hR J) (project x) (project y) (project z) := rfl
  have surjective : Function.Surjective project := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  have laws (i : I) := laws_of_wnu (hc i) (hw i)
  have term := restrict_product_terminal (fun j : J => hc j.val) (fun j : J => hw j.val)
    (projectRows_closed hR J) (projectRows_subdirect J hproj) (fun j : J => hC j.val)
    ⟨(project ⟨a,ha⟩).val,(project ⟨a,ha⟩).property,fun j => haC j.val⟩
  obtain ⟨n,path⟩ := term.connected (a := project ⟨a,ha⟩) (b := b) (fun j => haC j.val) hb
  obtain ⟨z,hz,hwalk⟩ := lift_image_walk project hom ((Laws.pi laws).restrict hR) surjective path rfl
  exact ⟨z.val,z.property,fun i => (hC i).reach_closed (haC i) (reach_coordinate hR ⟨n,hwalk⟩ i),
    fun j => congrArg (fun x : projectRows J R => x.val j) hz⟩

/-- A tuple in the selected terminal box belongs to the relation if its
    restriction to each strand occurs in a projection of the source relation. -/
theorem strand_product_of_projected_witnesses (hne : ∃ a ∈ R, ∀ i, a i ∈ C i)
    {t : ∀ i, D i} (ht : ∀ i, t i ∈ C i)
    (hwitness : ∀ i, ∃ x ∈ R, ∀ j, SameStrand R C i j → x j = t j) : t ∈ R := by
  apply strand_product_mem hc hw hR hproj hC hne
  intro i
  obtain ⟨a,ha,haC⟩ := hne
  obtain ⟨b,hb,hagree⟩ := hwitness i
  let J : Set I := {j | SameStrand R C i j}
  let q : projectRows J R := ⟨fun j => b j.val,b,hb,rfl⟩
  have hq (j : J) : q.val j ∈ C j.val := by
    change b j.val ∈ C j.val
    rw [hagree j.val j.property]
    exact ht j.val
  obtain ⟨z,hz,hzC,hzagree⟩ := terminal_box_project_surjective hc hw hR hproj hC ha haC J q hq
  exact ⟨z,hz,hzC,fun j hj => (hzagree ⟨j,hj⟩).trans (hagree j hj)⟩

end TerminalBox

end NspFormalization.BulatovComponents
