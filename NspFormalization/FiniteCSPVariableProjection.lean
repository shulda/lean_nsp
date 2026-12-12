import NspFormalization.FiniteCSPThreeMinimal

namespace NspFormalization.FiniteCSPVariableProjection

open Cslib.Logic FiniteCSPThreeMinimal

universe u v w i
variable {A : Type u} {V : Type v} {K : Type w} {scope : K → Finset V}
variable [DecidableEq V]

/-- Restrict a scope to the retained variable type. -/
def subScope (keep : Finset V) (s : Finset V) : Finset keep :=
  keep.attach.filter (fun x => x.val ∈ s)

def ambient {keep : Finset V} (s : Finset keep) : Finset V := s.map ⟨Subtype.val,Subtype.val_injective⟩

theorem mem_subScope {keep s : Finset V} {x : keep} : x ∈ subScope keep s ↔ x.val ∈ s := by
  simp [subScope]

omit [DecidableEq V] in
theorem mem_ambient {keep : Finset V} (s : Finset keep) {x : keep} : x.val ∈ ambient s ↔ x ∈ s := by
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hx
    exact (Subtype.ext he : y = x) ▸ hy
  · intro hx
    exact Finset.mem_map.mpr ⟨x,hx,rfl⟩

theorem subScope_ambient {keep : Finset V} (s : Finset keep) : subScope keep (ambient s) = s := by
  ext x
  exact mem_subScope.trans (mem_ambient s)

theorem subScopes_cover (keep : Finset V) (hcover : CoversSmall scope) :
    CoversSmall (fun k => subScope keep (scope k)) := by
  intro s hs
  obtain ⟨k,hk⟩ := hcover (ambient s) (by rwa [ambient,Finset.card_map])
  refine ⟨k,?_⟩
  change subScope keep (scope k) = s
  rw [hk,subScope_ambient]

def dropTuple (keep : Finset V) {s : Finset V} (a : Tuple A s) : Tuple A (subScope keep s) :=
  fun x => a ⟨x.val.val,mem_subScope.mp x.property⟩

omit [DecidableEq V] in
theorem ambient_subset {keep : Finset V} (s : Finset keep) : ambient s ⊆ keep := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
  exact y.property

def liftTuple {keep : Finset V} {s : Finset keep} (a : Tuple A s) : Tuple A (ambient s) :=
  fun x => a ⟨⟨x.val,ambient_subset s x.property⟩,(mem_ambient s).mp x.property⟩

variable [DecidableEq A]

/-- Project every explicit constraint table onto its retained variables. -/
def subTables (keep : Finset V) (rows : Tables A scope) : Tables A (fun k => subScope keep (scope k)) :=
  fun k => (rows k).image (dropTuple keep)

theorem subTables_supported (keep : Finset V) {rows : Tables A scope} (h : Supported rows) :
    Supported (subTables keep rows) := by
  intro j a ha k
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨c,hc,he⟩ := h j b hb k
  refine ⟨dropTuple keep c,Finset.mem_image.mpr ⟨c,hc,rfl⟩,?_⟩
  intro x
  exact he.eq_on (mem_subScope.mp (Finset.mem_inter.mp x.property).1)
    (mem_subScope.mp (Finset.mem_inter.mp x.property).2)

theorem subTables_preserves {I : Type i} {op : (I → A) → A} (keep : Finset V) {rows : Tables A scope}
    (h : ∀ k, IsPolymorphism op (rows k : Set (Tuple A (scope k)))) (k : K) :
    IsPolymorphism op (subTables keep rows k : Set (Tuple A (subScope keep (scope k)))) := by
  classical
  intro a ha
  choose b hb he using fun j => Finset.mem_image.mp (ha j)
  refine Finset.mem_image.mpr ⟨fun x => op (fun j => b j x),h k b hb,?_⟩
  funext x
  exact congrArg op (funext fun j => congrFun (he j) x)

/-- Restriction to retained variables does not change the meaning of
    partial solutions on those variables. -/
theorem partial_subTables_iff {keep : Finset V} {rows : Tables A scope} {s : Finset keep} (a : Tuple A s) :
    Partial (subTables keep rows) a ↔ Partial rows (liftTuple a) := by
  constructor
  · intro h k
    obtain ⟨b,hb,hm⟩ := h k
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    refine ⟨c,hc,?_⟩
    intro x
    obtain ⟨hx,ht⟩ := Finset.mem_inter.mp x.property
    let xu : keep := ⟨x.val,ambient_subset s hx⟩
    exact hm.eq_on (x := xu) ((mem_ambient s).mp hx) (mem_subScope.mpr ht)
  · intro h k
    obtain ⟨b,hb,hm⟩ := h k
    refine ⟨dropTuple keep b,Finset.mem_image.mpr ⟨b,hb,rfl⟩,?_⟩
    intro x
    obtain ⟨hx,ht⟩ := Finset.mem_inter.mp x.property
    exact hm.eq_on ((mem_ambient s).mpr hx) (mem_subScope.mp ht)

/-- A collection of chosen sets on the retained variables is consistent in
    the projected tables exactly when every original table supports it. -/
theorem collection_subTables_iff {keep : Finset V} (rows : Tables A scope) (chosen : keep → Set A) :
    (∀ k, ∃ b ∈ subTables keep rows k, ∀ x : subScope keep (scope k), b x ∈ chosen x.val) ↔
    (∀ k, ∃ b ∈ rows k, ∀ (x : scope k) (hx : x.val ∈ keep), b x ∈ chosen ⟨x.val,hx⟩) := by
  constructor
  · intro h k
    obtain ⟨c,hc,he⟩ := h k
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hc
    refine ⟨b,hb,fun x hx => ?_⟩
    exact he ⟨⟨x.val,hx⟩,mem_subScope.mpr x.property⟩
  · intro h k
    obtain ⟨b,hb,he⟩ := h k
    exact ⟨dropTuple keep b,Finset.mem_image.mpr ⟨b,hb,rfl⟩,
      fun x => he ⟨x.val.val,mem_subScope.mp x.property⟩ x.val.property⟩

end NspFormalization.FiniteCSPVariableProjection
