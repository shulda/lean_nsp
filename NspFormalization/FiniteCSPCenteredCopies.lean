import NspFormalization.FiniteCSPThreeMinimal

namespace NspFormalization.FiniteCSPCenteredCopies

open Cslib.Logic FiniteCSPThreeMinimal

universe u v w i
variable {A : Type u} {V : Type v} {K : Type w}
variable [DecidableEq V] {scope : K → Finset V}

/-- The centre is shared; every other variable has one copy per constraint. -/
abbrev Copies (K : Type w) (center : V) := Option (K × {x : V // x ≠ center})

def original (center : V) : Copies K center → V
  | none => center
  | some (_,x) => x.val

def inCopy (center : V) (k : K) (x : V) : Copies K center :=
  if h : x = center then none else some (k,⟨x,h⟩)

@[simp] theorem inCopy_center (center : V) (k : K) : inCopy center k center = none := by simp [inCopy]

theorem inCopy_of_ne {center x : V} (k : K) (h : x ≠ center) :
    inCopy center k x = some (k,⟨x,h⟩) := by simp [inCopy,h]

@[simp] theorem original_inCopy (center : V) (k : K) (x : V) : original center (inCopy center k x) = x := by
  by_cases h : x = center
  · subst x
    rw [inCopy_center]
    rfl
  · rw [inCopy_of_ne k h]
    rfl

def Respects (domain : V → Set A) (rows : Tables A scope) : Prop :=
  ∀ k b, b ∈ rows k → ∀ x : scope k, b x ∈ domain x.val

def CopySolution (domain : V → Set A) (rows : Tables A scope) (center : V)
    (g : Copies K center → A) : Prop :=
  (∀ x, g x ∈ domain (original center x)) ∧ ∀ k, (fun x => g (inCopy center k x.val)) ∈ rows k

/-- Each original constraint has a row in the chosen sets for all of its
    variables except for the centre, whose set is still to be selected. -/
def ConsistentAway (rows : Tables A scope) (center : V) (chosen : {x : V // x ≠ center} → Set A) : Prop :=
  ∀ k, ∃ b ∈ rows k, ∀ (x : scope k) (hx : x.val ≠ center), b x ∈ chosen ⟨x.val,hx⟩

theorem partial_respects {domain : V → Set A} {rows : Tables A scope}
    (hcover : CoversSmall scope) (hrows : Respects domain rows)
    {s : Finset V} {a : Tuple A s} (ha : Partial rows a) (x : s) : a x ∈ domain x.val := by
  obtain ⟨k,hk⟩ := hcover {x.val} (by simp)
  have hx : x.val ∈ scope k := by simp [hk]
  obtain ⟨b,hb,he⟩ := ha k
  rw [he.eq_on x.property hx]
  exact hrows k b hb ⟨x.val,hx⟩

/-- A partial solution containing the centre extends in every copy at once.
    For each constraint we can use its own supporting row. -/
theorem lift_partial {domain : V → Set A} {rows : Tables A scope} {center : V}
    (hcover : CoversSmall scope) (hrows : Respects domain rows) (hne : ∀ x, (domain x).Nonempty)
    {s : Finset V} (hcenter : center ∈ s) {a : Tuple A s} (ha : Partial rows a) :
    ∃ g, CopySolution domain rows center g ∧ ∀ (k : K) (x : s), g (inCopy center k x.val) = a x := by
  classical
  have hdom := partial_respects hcover hrows ha
  choose b hb hmatch using ha
  choose fallback hfallback using hne
  let g : Copies K center → A := fun x => match x with
    | none => a ⟨center,hcenter⟩
    | some (k,y) => if hy : y.val ∈ scope k then b k ⟨y.val,hy⟩
      else if hs : y.val ∈ s then a ⟨y.val,hs⟩ else fallback y.val
  have g_center : g none = a ⟨center,hcenter⟩ := rfl
  have g_copy (k : K) (y : V) (hy : y ≠ center) (hsc : y ∈ scope k) :
      g (some (k,⟨y,hy⟩)) = b k ⟨y,hsc⟩ := by simp [g,hsc]
  have g_partial (k : K) (y : V) (hy : y ≠ center) (h' : y ∈ s) :
      g (some (k,⟨y,hy⟩)) = a ⟨y,h'⟩ := by
    by_cases hsc : y ∈ scope k
    · exact (g_copy k y hy hsc).trans ((hmatch k).eq_on h' hsc).symm
    · simp [g,hsc,h']
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · rintro (_ | ⟨k,y⟩)
    · exact hdom ⟨center,hcenter⟩
    · by_cases hsc : y.val ∈ scope k
      · rw [g_copy k y.val y.property hsc]
        exact hrows k (b k) (hb k) ⟨y.val,hsc⟩
      · by_cases h' : y.val ∈ s
        · rw [g_partial k y.val y.property h']
          exact hdom ⟨y.val,h'⟩
        · simpa [g,original,hsc,h'] using hfallback y.val
  · intro k
    have he : (fun x : scope k => g (inCopy center k x.val)) = b k := by
      funext x
      by_cases hx : x.val = center
      · obtain ⟨x,hxsc⟩ := x
        change x = center at hx
        subst x
        rw [inCopy_center,g_center]
        exact (hmatch k).eq_on hcenter hxsc
      · rw [inCopy_of_ne k hx,g_copy k x.val hx x.property]
    rw [he]
    exact hb k
  · intro k x
    by_cases hx : x.val = center
    · obtain ⟨x,hxs⟩ := x
      change x = center at hx
      subst x
      rw [inCopy_center,g_center]
    · rw [inCopy_of_ne k hx,g_partial k x.val hx x.property]

theorem copySolution_preserved {I : Type i} {op : (I → A) → A} {domain : V → Set A}
    {rows : Tables A scope} (center : V)
    (hdom : ∀ x (a : I → A), (∀ j, a j ∈ domain x) → op a ∈ domain x)
    (hrows : ∀ k, IsPolymorphism op (rows k : Set (Tuple A (scope k)))) :
    IsPolymorphism op {g | CopySolution domain rows center g} := by
  intro a ha
  exact ⟨fun x => hdom _ _ (fun j => (ha j).1 x),
    fun k => hrows k (fun j x => a j (inCopy center k x.val)) (fun j => (ha j).2 k)⟩

/-- Pair compatibility of the chosen sets survives duplication around a
    shared centre. The two copied coordinates can come from the same or
    different constraints, and can represent the same original variable. -/
theorem copied_pair_supported {domain : V → Set A} {rows : Tables A scope} {center : V}
    {chosen : {x : V // x ≠ center} → Set A}
    (hcover : CoversSmall scope) (hstable : Supported rows) (hrows : Respects domain rows)
    (hchosen : ConsistentAway rows center chosen) (i j : K) (x y : {x : V // x ≠ center}) :
    ∃ g, CopySolution domain rows center g ∧ g (some (i,x)) ∈ chosen x ∧ g (some (j,y)) ∈ chosen y := by
  have hne (z : V) : (domain z).Nonempty := by
    obtain ⟨k,hk⟩ := hcover {z} (by simp)
    obtain ⟨a,ha,_⟩ := hchosen k
    have hz : z ∈ scope k := by simp [hk]
    exact ⟨a ⟨z,hz⟩,hrows k a ha ⟨z,hz⟩⟩
  let pair : Finset V := {x.val,y.val}
  have hp : pair.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨k,hk⟩ := hcover pair (hp.trans (by decide))
  have hx : x.val ∈ scope k := by simp [hk,pair]
  have hy : y.val ∈ scope k := by simp [hk,pair]
  obtain ⟨a,ha,hpick⟩ := hchosen k
  have hsub : scope k ⊆ insert center (scope k) := Finset.subset_insert _ _
  have ht : (insert center (scope k)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hk ▸ hp))
  obtain ⟨b,hb,hb_eq⟩ := (extend_to_small hstable hcover hsub ht).mp (hstable k a ha)
  obtain ⟨g,hg,he⟩ := lift_partial hcover hrows hne (Finset.mem_insert_self _ _) hb
  have gx := (he i ⟨x.val,hsub hx⟩).trans (congrFun hb_eq ⟨x.val,hx⟩)
  have gy := (he j ⟨y.val,hsub hy⟩).trans (congrFun hb_eq ⟨y.val,hy⟩)
  rw [inCopy_of_ne i x.property] at gx
  rw [inCopy_of_ne j y.property] at gy
  exact ⟨g,hg,gx.symm ▸ hpick ⟨x.val,hx⟩ x.property,gy.symm ▸ hpick ⟨y.val,hy⟩ y.property⟩

/-- A solution of the copied instance with the prescribed memberships
    gives a compatible row in every original table. -/
theorem extend_collection {domain : V → Set A} {rows : Tables A scope} {center : V}
    {chosen : {x : V // x ≠ center} → Set A} {centerSet : Set A}
    {g : Copies K center → A} (hg : CopySolution domain rows center g)
    (hcenter : g none ∈ centerSet) (hother : ∀ k x, g (some (k,x)) ∈ chosen x) :
    ∀ k, ∃ b ∈ rows k, ∀ x : scope k,
      b x ∈ (if hx : x.val = center then centerSet else chosen ⟨x.val,hx⟩) := by
  intro k
  refine ⟨fun x => g (inCopy center k x.val),hg.2 k,?_⟩
  intro x
  by_cases hx : x.val = center
  · simpa [hx] using hcenter
  · simpa [hx,inCopy_of_ne k hx] using hother k ⟨x.val,hx⟩

end NspFormalization.FiniteCSPCenteredCopies
