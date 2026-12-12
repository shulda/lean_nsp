import NspFormalization.FiniteCSPThreeMinimal

namespace NspFormalization.FiniteCSPRetraction

open FiniteCSPThreeMinimal
open scoped BigOperators

universe u v w
variable {A : Type u} {V : Type v} {K : Type w} {scope : K → Finset V}
variable [DecidableEq A]

variable (domain : V → Finset A)

/-- Retain the constraint rows which use only values from the new domains. -/
def restrictValues (rows : Tables A scope) : Tables A scope :=
  fun k => (rows k).filter (fun a => ∀ x : scope k, a x ∈ domain x.val)

/-- Include the domain tests even for variables absent from every scope. -/
def DomainSolution (rows : Tables A scope) (a : V → A) : Prop :=
  Solution rows a ∧ ∀ x, a x ∈ domain x

theorem solution_restrictValues_iff (rows : Tables A scope) (a : V → A)
    (hcover : ∀ x, ∃ k, x ∈ scope k) :
    Solution (restrictValues domain rows) a ↔ DomainSolution domain rows a := by
  constructor
  · intro h
    refine ⟨fun k => (Finset.mem_filter.mp (h k)).1,?_⟩
    intro x
    obtain ⟨k,hx⟩ := hcover x
    exact (Finset.mem_filter.mp (h k)).2 ⟨x,hx⟩
  · rintro ⟨h,hd⟩ k
    exact Finset.mem_filter.mpr ⟨h k,fun x => hd x.val⟩

variable (p : (x : V) → domain x → domain x)

def images (x : V) : Finset A := (domain x).attach.image (fun a => (p x a).val)

theorem images_subset (x : V) : images domain p x ⊆ domain x := by
  intro b hb
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
  exact (p x a).property

def Consistent (rows : Tables A scope) : Prop :=
  ∀ k (a : Tuple A (scope k)), a ∈ rows k → ∀ ha : ∀ x : scope k, a x ∈ domain x.val,
    (fun x => (p x.val ⟨a x,ha x⟩).val) ∈ rows k

def retract (rows : Tables A scope) : Tables A scope := restrictValues (images domain p) rows

def mapAssignment (a : V → A) (ha : ∀ x, a x ∈ domain x) : V → A :=
  fun x => (p x ⟨a x,ha x⟩).val

theorem maps_solution {rows : Tables A scope} (hp : Consistent domain p rows) {a : V → A}
    (ha : DomainSolution domain rows a) :
    DomainSolution (images domain p) (retract domain p rows) (mapAssignment domain p a ha.2) := by
  have himage (x : V) : mapAssignment domain p a ha.2 x ∈ images domain p x :=
    Finset.mem_image.mpr ⟨⟨a x,ha.2 x⟩,Finset.mem_attach _ _,rfl⟩
  exact ⟨fun k => Finset.mem_filter.mpr ⟨hp k _ (ha.1 k) (fun x => ha.2 x.val),fun x => himage x.val⟩,himage⟩

theorem lifts_solution {rows : Tables A scope} {a : V → A}
    (ha : DomainSolution (images domain p) (retract domain p rows) a) :
    DomainSolution domain rows a :=
  ⟨fun k => (Finset.mem_filter.mp (ha.1 k)).1,fun x => images_subset domain p x (ha.2 x)⟩

/-- The image restriction is equisatisfiable with the original instance. -/
theorem retract_sat_iff {rows : Tables A scope} (hp : Consistent domain p rows) :
    (∃ a, DomainSolution (images domain p) (retract domain p rows) a) ↔
      ∃ a, DomainSolution domain rows a :=
  ⟨fun ⟨a,ha⟩ => ⟨a,lifts_solution domain p ha⟩,
    fun ⟨a,ha⟩ => ⟨mapAssignment domain p a ha.2,maps_solution domain p hp ha⟩⟩

/-- An idempotent family fixes every assignment in its image domains. -/
theorem map_fixes_images (hi : ∀ x a, p x (p x a) = p x a) (a : V → A)
    (ha : ∀ x, a x ∈ images domain p x) :
    mapAssignment domain p a (fun x => images_subset domain p x (ha x)) = a := by
  funext x
  obtain ⟨b,_,hb⟩ := Finset.mem_image.mp (ha x)
  have he : (⟨a x,images_subset domain p x (ha x)⟩ : domain x) = p x b := Subtype.ext hb.symm
  change (p x ⟨a x,images_subset domain p x (ha x)⟩).val = a x
  rw [he,hi x b]
  exact hb

theorem images_eq_iff_surjective (x : V) :
    images domain p x = domain x ↔ Function.Surjective (p x) := by
  constructor
  · intro h b
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (show b.val ∈ images domain p x from h.symm ▸ b.property)
    exact ⟨a,Subtype.ext ha⟩
  · intro h
    apply Finset.Subset.antisymm (images_subset domain p x)
    intro b hb
    obtain ⟨a,ha⟩ := h ⟨b,hb⟩
    exact Finset.mem_image.mpr ⟨a,Finset.mem_attach _ _,congrArg Subtype.val ha⟩

variable [Fintype V]

/-- Sum of the actual current domain sizes. -/
def domainMass : Nat := ∑ x, (domain x).card

theorem domainMass_lt (h : ∃ x, ¬ Function.Surjective (p x)) :
    domainMass (images domain p) < domainMass domain := by
  obtain ⟨x,hx⟩ := h
  exact Finset.sum_lt_sum (fun y _ => Finset.card_le_card (images_subset domain p y))
    ⟨x,Finset.mem_univ _,Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨images_subset domain p x,fun he => hx ((images_eq_iff_surjective domain p x).mp he)⟩)⟩

end NspFormalization.FiniteCSPRetraction
