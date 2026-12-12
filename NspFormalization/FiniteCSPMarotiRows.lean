import NspFormalization.FiniteCSPRetraction

namespace NspFormalization.FiniteCSPMarotiRows

open Cslib.Logic FiniteCSPThreeMinimal FiniteCSPRetraction

universe u v w i
variable {A : Type u} {V : Type v} {K : Type w} {scope : K → Finset V}
variable [DecidableEq A]
variable (f : A → A → A)

section Row

variable {s : Finset V}

def rowImage (R : Finset (Tuple A s)) (a : Tuple A s) : Finset (Tuple A s) :=
  R.image (fun b x => f (a x) (b x))

/-- The row image is the original table filtered by the fixed points of
    the coordinate translations. -/
theorem mem_rowImage_iff {R : Finset (Tuple A s)} {a b : Tuple A s}
    (hi : ∀ x y, f x (f x y) = f x y)
    (hc : ∀ q ∈ R, ∀ r ∈ R, (fun x => f (q x) (r x)) ∈ R) (ha : a ∈ R) :
    b ∈ rowImage f R a ↔ b ∈ R ∧ ∀ x, f (a x) (b x) = b x := by
  constructor
  · intro h
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
    exact ⟨hc a ha r hr,fun x => hi (a x) (r x)⟩
  · rintro ⟨hb,hf⟩
    exact Finset.mem_image.mpr ⟨b,hb,funext hf⟩

/-- On a domain-respecting table, those same fixed points are exactly
    the coordinate images of the domains. -/
theorem mem_rowImage_iff_domain {D : V → Finset A} {R : Finset (Tuple A s)}
    {a b : Tuple A s} (hi : ∀ x y, f x (f x y) = f x y)
    (hc : ∀ q ∈ R, ∀ r ∈ R, (fun x => f (q x) (r x)) ∈ R) (ha : a ∈ R)
    (hd : ∀ r ∈ R, ∀ x : s, r x ∈ D x.val) :
    b ∈ rowImage f R a ↔ b ∈ R ∧ ∀ x : s, b x ∈ (D x.val).image (f (a x)) := by
  rw [mem_rowImage_iff f hi hc ha]
  refine and_congr_right (fun hb => ?_)
  constructor
  · intro h x
    exact Finset.mem_image.mpr ⟨b x,hd b hb x,h x⟩
  · intro h x
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp (h x)
    rw [← he,hi]

/-- Every conservative polymorphism of the original table preserves the
    image under the idempotent coordinate translations. -/
theorem rowImage_preserves {I : Type i} {op : (I → A) → A} {R : Finset (Tuple A s)}
    {a : Tuple A s} (hi : ∀ x y, f x (f x y) = f x y)
    (hc : ∀ q ∈ R, ∀ r ∈ R, (fun x => f (q x) (r x)) ∈ R) (ha : a ∈ R)
    (hop : IsPolymorphism op (R : Set (Tuple A s))) (hk : ∀ xs, ∃ j, op xs = xs j) :
    IsPolymorphism op (rowImage f R a : Set (Tuple A s)) := by
  intro cs hcs
  have hm (j : I) := (mem_rowImage_iff f hi hc ha).mp (hcs j)
  apply (mem_rowImage_iff f hi hc ha).mpr
  refine ⟨hop cs (fun j => (hm j).1),?_⟩
  intro x
  obtain ⟨j,hj⟩ := hk (fun j => cs j x)
  rw [hj]
  exact (hm j).2 x

end Row

section Auxiliary

variable (D : V → Finset A)
variable (rows : Tables A scope)

abbrev Expanded (D : V → Finset A) := (x : V) × D x

def expandedDomains (z : Expanded D) : Finset A := (D z.1).image (f z.2.val)

/-- The row-only auxiliary test on the expanded variables, with a row
    constraint for each original row in its declared domains. -/
def AuxiliarySolution (g : Expanded D → A) : Prop :=
  (∀ z, g z ∈ expandedDomains f D z) ∧
  ∀ k (a : Tuple A (scope k)), a ∈ rows k → ∀ ha : ∀ x : scope k, a x ∈ D x.val,
    (fun x => g ⟨x.val,⟨a x,ha x⟩⟩) ∈ rowImage f (rows k) a

def Pinned (g : Expanded D → A) (x : V) (d : D x) : Prop :=
  ∀ b : D x, g ⟨x,b⟩ = f b.val d.val

theorem auxiliary_of_solution {a : V → A} (ha : DomainSolution D rows a) :
    AuxiliarySolution f D rows (fun z => f z.2.val (a z.1)) := by
  refine ⟨fun z => Finset.mem_image.mpr ⟨a z.1,ha.2 z.1,rfl⟩,?_⟩
  intro k b _ hb
  exact Finset.mem_image.mpr ⟨fun x => a x.val,ha.1 k,rfl⟩

/-- A solution attaining the pinned value satisfies all the row tests and
    the pins simultaneously. -/
theorem pinned_auxiliary_of_solution {a : V → A} (ha : DomainSolution D rows a)
    (x : V) (d : D x) (h : a x = d.val) :
    ∃ g, AuxiliarySolution f D rows g ∧ Pinned f D g x d := by
  refine ⟨fun z => f z.2.val (a z.1),auxiliary_of_solution f D rows ha,?_⟩
  intro b
  exact congrArg (f b.val) h

def Closed : Prop := ∀ x a b, a ∈ D x → b ∈ D x → f a b ∈ D x

def rightTranslation (hf : Closed f D) (x : V) (d : D x) (b : D x) : D x :=
  ⟨f b.val d.val,hf x b.val d.val b.property d.property⟩

def rowCompatible : Prop :=
  ∀ k (a b : Tuple A (scope k)), a ∈ rows k → b ∈ rows k →
    (fun x => f (a x) (b x)) ∈ rows k

theorem extracts_consistent (hf : Closed f D) (hc : rowCompatible f rows)
    {g : Expanded D → A} (hg : AuxiliarySolution f D rows g) :
    ∃ p : (x : V) → D x → D x, Consistent D p rows ∧ ∀ x b, (p x b).val = g ⟨x,b⟩ := by
  let p (x : V) (b : D x) : D x := ⟨g ⟨x,b⟩,by
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp (hg.1 ⟨x,b⟩)
    exact he ▸ hf x b.val d b.property hd⟩
  refine ⟨p,?_,fun _ _ => rfl⟩
  intro k a ha hdom
  obtain ⟨d,hd,he⟩ := Finset.mem_image.mp (hg.2 k a ha hdom)
  change (fun x => g ⟨x.val,⟨a x,hdom x⟩⟩) ∈ rows k
  rw [← he]
  exact hc k a d ha hd

/-- The pin constraints force a nonpermutational consistent family when
    the chosen right translation is not surjective. -/
theorem extracts_nonsurjective (hf : Closed f D) (hc : rowCompatible f rows)
    (x : V) (d : D x) (h : ¬ Function.Surjective (rightTranslation f D hf x d))
    {g : Expanded D → A} (hg : AuxiliarySolution f D rows g) (hp : Pinned f D g x d) :
    ∃ p : (x : V) → D x → D x, Consistent D p rows ∧ ¬ Function.Surjective (p x) := by
  obtain ⟨p,hc',hp'⟩ := extracts_consistent f D rows hf hc hg
  have he : p x = rightTranslation f D hf x d := by
    funext b
    exact Subtype.ext ((hp' x b).trans (hp b))
  exact ⟨p,hc',he ▸ h⟩


/-- The values used by the direct restriction: their right translations
    have the entire current domain as image. -/
def permutationalValues (x : V) : Finset A :=
  (D x).filter (fun d => (D x).image (fun b => f b d) = D x)

theorem mem_permutationalValues (hf : Closed f D) (x : V) (d : D x) :
    d.val ∈ permutationalValues f D x ↔ Function.Surjective (rightTranslation f D hf x d) := by
  constructor
  · intro hm b
    have he := (Finset.mem_filter.mp hm).2
    have hb : b.val ∈ (D x).image (fun a => f a d.val) := he.symm ▸ b.property
    obtain ⟨a,ha,hab⟩ := Finset.mem_image.mp hb
    exact ⟨⟨a,ha⟩,Subtype.ext hab⟩
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨d.property,Finset.Subset.antisymm ?_ ?_⟩
    · intro b hb
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
      exact hf x a d.val ha d.property
    · intro b hb
      obtain ⟨a,hab⟩ := h ⟨b,hb⟩
      exact Finset.mem_image.mpr ⟨a.val,a.property,congrArg Subtype.val hab⟩

/-- Every solution survives the direct restriction or supplies a
    successful pin at a nonsurjective right translation. -/
theorem solution_has_branch (hf : Closed f D) {a : V → A} (ha : DomainSolution D rows a) :
    DomainSolution (permutationalValues f D) (restrictValues (permutationalValues f D) rows) a ∨
      ∃ (x : V) (d : D x), ¬ Function.Surjective (rightTranslation f D hf x d) ∧
        ∃ g, AuxiliarySolution f D rows g ∧ Pinned f D g x d := by
  classical
  by_cases h : ∀ x, a x ∈ permutationalValues f D x
  · exact Or.inl ⟨fun k => Finset.mem_filter.mpr ⟨ha.1 k,fun x => h x.val⟩,h⟩
  · obtain ⟨x,hx⟩ := not_forall.mp h
    let d : D x := ⟨a x,ha.2 x⟩
    exact Or.inr ⟨x,d,fun hs => hx ((mem_permutationalValues f D hf x d).mpr hs),
      pinned_auxiliary_of_solution f D rows ha x d rfl⟩

end Auxiliary

end NspFormalization.FiniteCSPMarotiRows
