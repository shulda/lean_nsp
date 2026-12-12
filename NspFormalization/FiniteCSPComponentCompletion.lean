import NspFormalization.FiniteCSPComponentSelection
import NspFormalization.FiniteCSPVariableProjection

namespace NspFormalization.FiniteCSPComponentSelection

open BulatovComponents Cslib.Logic FiniteCSPThreeMinimal FiniteCSPCenteredCopies
open FiniteCSPVariableProjection
open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3 indexed)

universe u v k
variable {A : Type u} {V : Type v} {K : Type k}
variable [DecidableEq V] [DecidableEq A] {scope : K → Finset V}
variable {w : A → A → A → A}
variable {domain : V → Set A} {rows : Tables A scope}

/-- The selected components are jointly supported in every projected constraint. -/
def SupportedOn (rows : Tables A scope) (s : Finset V) (C : ∀ j, Set (domain j)) : Prop :=
  ∀ k, ∃ b ∈ rows k, ∀ j : scope k, j.val ∈ s → b j ∈ Subtype.val '' C j.val

theorem extend_component_on [Finite A] [Finite V] [Finite K]
    (hc : Term.Conservative w) (hw : WNU3 w)
    (hcover : CoversSmall scope) (hstable : Supported rows) (hrows : Respects domain rows)
    (hfull : ∀ x a, a ∈ domain x → Partial rows (fun _ : ({x} : Finset V) => a))
    (hpoly : ∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k))))
    (s : Finset V) (C : ∀ j, Set (domain j))
    (hC : ∀ j ∈ s, IsTerminalComponent (domainOp hc (domain j)) (C j))
    (hs : SupportedOn rows s C) (x : V) (hx : x ∉ s) :
    ∃ C' : ∀ j, Set (domain j),
      (∀ j ∈ insert x s, IsTerminalComponent (domainOp hc (domain j)) (C' j)) ∧
      (∀ j ∈ s, C' j = C j) ∧ SupportedOn rows (insert x s) C' := by
  let keep := insert x s
  let center : keep := ⟨x,Finset.mem_insert_self _ _⟩
  let D (j : keep) := domain j.val
  let T := subTables keep rows
  let C₀ (j : {j : keep // j ≠ center}) := C j.val.val
  have away (j : keep) (h : j ≠ center) : j.val ∈ s :=
    (Finset.mem_insert.mp j.property).resolve_left (fun h' => h (Subtype.ext h'))
  have hchosen : ConsistentAway T center (fun j => Subtype.val '' C₀ j) := by
    intro k
    obtain ⟨b,hb,hbC⟩ := hs k
    refine ⟨dropTuple keep b,Finset.mem_image.mpr ⟨b,hb,rfl⟩,?_⟩
    intro j hj
    exact hbC ⟨j.val.val,mem_subScope.mp j.property⟩ (away j.val hj)
  have hT : Respects D T := by
    intro k a ha j
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact hrows k b hb ⟨j.val.val,mem_subScope.mp j.property⟩
  have hTfull (j : keep) (a : A) (ha : a ∈ D j) :
      Partial T (fun _ : ({j} : Finset keep) => a) := by
    intro k
    obtain ⟨b,hb,hbe⟩ := hfull j.val a ha k
    refine ⟨dropTuple keep b,Finset.mem_image.mpr ⟨b,hb,rfl⟩,?_⟩
    intro i
    obtain ⟨hi,hik⟩ := Finset.mem_inter.mp i.property
    have he := Finset.mem_singleton.mp hi
    exact hbe.eq_on (Finset.mem_singleton.mpr (congrArg Subtype.val he)) (mem_subScope.mp hik)
  obtain ⟨E,hE,hEC⟩ := extend_one_component hc hw (subScopes_cover keep hcover)
    (subTables_supported keep hstable) hT hTfull (subTables_preserves keep hpoly)
    C₀ (fun j => hC j.val.val (away j.val j.property)) hchosen
  let next (j : V) : Set (domain j) := if h : x = j then h ▸ E else C j
  refine ⟨next,?_,?_,?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa [next] using hE
    · simpa [next,(ne_of_mem_of_not_mem hj hx).symm] using hC j hj
  · intro j hj
    simp [next,(ne_of_mem_of_not_mem hj hx).symm]
  · intro k
    obtain ⟨b,hb,hbC⟩ := hEC k
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    refine ⟨a,ha,?_⟩
    rintro ⟨j,hjsc⟩ hj
    let t : keep := ⟨j,hj⟩
    have ht : t ∈ subScope keep (scope k) := mem_subScope.mpr hjsc
    have h := hbC ⟨t,ht⟩
    change a ⟨j,hjsc⟩ ∈ Subtype.val '' next j
    by_cases hjx : j = x
    · subst j
      have htx : t = center := Subtype.ext rfl
      simpa [htx,next,D,dropTuple,center] using h
    · have htx : t ≠ center := fun h => hjx (congrArg Subtype.val h)
      simpa [htx,next,Ne.symm hjx,C₀,dropTuple,t,D] using h

/-- Bulatov 4.2. Complete any compatible partial choice of terminal components
    while preserving the originally prescribed components. -/
theorem complete_components [Finite A] [Finite V] [Finite K]
    (hc : Term.Conservative w) (hw : WNU3 w)
    (hcover : CoversSmall scope) (hstable : Supported rows) (hrows : Respects domain rows)
    (hfull : ∀ x a, a ∈ domain x → Partial rows (fun _ : ({x} : Finset V) => a))
    (hpoly : ∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k))))
    (s : Finset V) (C : ∀ j, Set (domain j))
    (hC : ∀ j ∈ s, IsTerminalComponent (domainOp hc (domain j)) (C j))
    (hs : SupportedOn rows s C) :
    ∃ C' : ∀ j, Set (domain j), (∀ j, IsTerminalComponent (domainOp hc (domain j)) (C' j)) ∧
      (∀ j ∈ s, C' j = C j) ∧ ∀ k, ∃ b ∈ rows k, ∀ j : scope k, b j ∈ Subtype.val '' C' j.val := by
  classical
  let _ := Fintype.ofFinite V
  have on (t : Finset V) : ∃ B : ∀ j, Set (domain j),
      (∀ j ∈ s ∪ t, IsTerminalComponent (domainOp hc (domain j)) (B j)) ∧
      (∀ j ∈ s, B j = C j) ∧ SupportedOn rows (s ∪ t) B := by
    induction t using Finset.induction_on with
    | empty => exact ⟨C,by simpa using hC,fun _ _ => rfl,by simpa using hs⟩
    | @insert x t _ ih =>
      obtain ⟨B,hB,hBC,hSB⟩ := ih
      rw [Finset.union_insert]
      by_cases hx : x ∈ s ∪ t
      · rw [Finset.insert_eq_of_mem hx]
        exact ⟨B,hB,hBC,hSB⟩
      · obtain ⟨B',hB',hB'B,hSB'⟩ :=
          extend_component_on hc hw hcover hstable hrows hfull hpoly (s ∪ t) B hB hSB x hx
        exact ⟨B',hB',fun j hj => (hB'B j (Finset.mem_union.mpr (Or.inl hj))).trans (hBC j hj),hSB'⟩
  obtain ⟨B,hB,hBC,hSB⟩ := on Finset.univ
  refine ⟨B,fun j => hB j (by simp),hBC,?_⟩
  intro k
  obtain ⟨b,hb,hbC⟩ := hSB k
  exact ⟨b,hb,fun j => hbC j (by simp)⟩

end NspFormalization.FiniteCSPComponentSelection
