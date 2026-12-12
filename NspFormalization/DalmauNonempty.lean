import NspFormalization.DalmauCompactRepresentation

namespace NspFormalization.FiniteGMM.DalmauNonempty

open Cslib.Logic
open StandardLeafTable (indexed)

universe u v k
variable {T : Type u} {K : Type k}

def candidates (combine : T → T → T → T) (rows : List T) : List T :=
  rows.flatMap (fun x => rows.flatMap (fun y => rows.map (combine x y)))

theorem mem_candidates {combine : T → T → T → T} {rows : List T} {z : T} :
    z ∈ candidates combine rows ↔
      ∃ x ∈ rows, ∃ y ∈ rows, ∃ t ∈ rows, combine x y t = z := by
  simp only [candidates, List.mem_flatMap, List.mem_map]

variable [DecidableEq K]

/-- Add one witness over a previously unseen key. -/
def fresh (combine : T → T → T → T) (key : T → K) (rows : List T) : Option T :=
  (candidates combine rows).find? fun r => !(rows.any fun t => decide (key r = key t))

def grow (combine : T → T → T → T) (key : T → K) (rows : List T) : List T :=
  match fresh combine key rows with
  | none => rows
  | some r => r :: rows

def saturate (combine : T → T → T → T) (key : T → K) (fuel : Nat) (rows : List T) : List T :=
  (grow combine key)^[fuel] rows

private theorem fresh_sound {combine : T → T → T → T} {key : T → K} {rows : List T} {r : T}
    (h : fresh combine key rows = some r) :
    r ∈ candidates combine rows ∧ key r ∉ rows.map key := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have hn := List.find?_some h
  change !(rows.any fun t => decide (key r = key t)) = true at hn
  have hn' : (rows.any fun t => decide (key r = key t)) = false := by simpa using hn
  intro hr
  obtain ⟨t, ht, he⟩ := List.mem_map.mp hr
  exact List.any_eq_false.mp hn' t ht (by simpa using he.symm)

private theorem subset_grow (combine : T → T → T → T) (key : T → K) (rows : List T) :
    rows ⊆ grow combine key rows := by
  intro r hr
  unfold grow
  split
  · exact hr
  · exact List.mem_cons_of_mem _ hr

theorem subset_saturate (combine : T → T → T → T) (key : T → K) (fuel : Nat) (rows : List T) :
    rows ⊆ saturate combine key fuel rows := by
  induction fuel generalizing rows with
  | zero => exact fun _ h => h
  | succ fuel ih =>
    rw [saturate, Function.iterate_succ_apply]
    intro t ht
    exact ih _ (subset_grow combine key rows ht)

theorem saturate_length_le (combine : T → T → T → T) (key : T → K) (fuel : Nat) (rows : List T) :
    (saturate combine key fuel rows).length ≤ rows.length + fuel := by
  induction fuel generalizing rows with
  | zero => simp [saturate]
  | succ fuel ih =>
    rw [saturate, Function.iterate_succ_apply]
    change (saturate combine key fuel (grow combine key rows)).length ≤ rows.length + fuel.succ
    have h := ih (grow combine key rows)
    have hstep : (grow combine key rows).length ≤ rows.length + 1 := by
      unfold grow
      split <;> simp
    omega

private theorem stable_on_none {combine : T → T → T → T} {key : T → K} {rows : List T}
    (h : fresh combine key rows = none) (fuel : Nat) : saturate combine key fuel rows = rows := by
  have hfix : grow combine key rows = rows := by simp [grow, h]
  induction fuel with
  | zero => rfl
  | succ fuel ih => simpa [saturate, Function.iterate_succ_apply, hfix] using ih

/-- At most one representative is added for each key of the finite observation space. -/
theorem fresh_saturate_eq_none (combine : T → T → T → T) (key : T → K)
    (possible : Finset K) (hkey : ∀ t, key t ∈ possible)
    (fuel : Nat) (rows : List T) (hbound : possible.card ≤ (rows.map key).toFinset.card + fuel) :
    fresh combine key (saturate combine key fuel rows) = none := by
  induction fuel generalizing rows with
  | zero =>
    change fresh combine key rows = none
    cases h : fresh combine key rows with
    | none => rfl
    | some r =>
      have hn : key r ∉ (rows.map key).toFinset := by
        simpa using (fresh_sound h).2
      have hh : insert (key r) (rows.map key).toFinset ⊆ possible := by
        intro q hq
        rw [← List.toFinset_cons] at hq
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp
          (show q ∈ ((r :: rows).map key).toFinset from hq))
        exact hkey t
      have hcard := Finset.card_le_card hh
      rw [Finset.card_insert_of_notMem hn] at hcard
      omega
  | succ fuel ih =>
    cases h : fresh combine key rows with
    | none => rwa [stable_on_none h]
    | some r =>
      rw [saturate, Function.iterate_succ_apply]
      have hbound' : possible.card ≤ ((grow combine key rows).map key).toFinset.card + fuel := by
        have hn : key r ∉ (rows.map key).toFinset := by
          simpa using (fresh_sound h).2
        simp only [grow, h, List.map_cons, List.toFinset_cons, Finset.card_insert_of_notMem hn]
        omega
      exact ih _ hbound'

private theorem closed_at_stable {combine : T → T → T → T} {key : T → K} {rows : List T}
    (h : fresh combine key rows = none) {x y z : T} (hx : x ∈ rows) (hy : y ∈ rows)
    (hz : z ∈ rows) :
    ∃ r ∈ rows, key r = key (combine x y z) := by
  have hmem : combine x y z ∈ candidates combine rows :=
    mem_candidates.mpr ⟨x, hx, y, hy, z, hz, rfl⟩
  have hn := List.find?_eq_none.mp h _ hmem
  have hs : (rows.any fun r => decide (key (combine x y z) = key r)) = true := by
    by_contra hb
    have hf' : (rows.any fun r => decide (key (combine x y z) = key r)) = false := by
      simpa using hb
    exact hn (by simp [hf'])
  obtain ⟨r, hr, he⟩ := List.any_eq_true.mp hs
  exact ⟨r, hr, (of_decide_eq_true he).symm⟩

private theorem preserves_saturate (combine : T → T → T → T) (key : T → K)
    {R : Set T} (closed : ∀ {x y z}, x ∈ R → y ∈ R → z ∈ R → combine x y z ∈ R)
    (fuel : Nat) (rows : List T) (hrows : ∀ r ∈ rows, r ∈ R) :
    ∀ r ∈ saturate combine key fuel rows, r ∈ R := by
  induction fuel generalizing rows with
  | zero => exact hrows
  | succ fuel ih =>
    rw [saturate, Function.iterate_succ_apply]
    apply ih
    intro r hr
    unfold grow at hr
    split at hr
    · exact hrows _ hr
    · rename_i s h
      rcases List.mem_cons.mp hr with rfl | hr
      · obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := mem_candidates.mp (fresh_sound h).1
        exact closed (hrows _ hx) (hrows _ hy) (hrows _ hz)
      · exact hrows _ hr

section Scoped

variable {A : Type u} {I : Type v} [DecidableEq A] [Fintype A]

def combineRows (w : A → A → A → A) (x y z : I → A) : I → A := fun i => w (x i) (y i) (z i)

/-- A successful search retains a full tuple, including coordinates outside the query. -/
def searchFor (w : A → A → A → A) (fuel : Nat) (rows : List (I → A)) (scope : List I)
    (accept : List A → Bool) : Option (I → A) :=
  (saturate (combineRows w) (fun r => scope.map r) fuel rows).find? (fun r => accept (scope.map r))

/-- The projected tuple space bounds the required fuel. -/
def search (w : A → A → A → A) (rows : List (I → A)) (scope : List I) (accept : List A → Bool) :
    Option (I → A) :=
  searchFor w ((Fintype.card A) ^ scope.length) rows scope accept

private theorem scoped_stable (w : A → A → A → A) (scope : List I) (rows : List (I → A))
    (fuel : Nat) (hFuel : (Fintype.card A) ^ scope.length ≤ fuel) :
    fresh (combineRows w) (fun r => scope.map r)
      (saturate (combineRows w) (fun r => scope.map r) fuel rows) = none := by
  let keys := (Finset.univ : Finset (Fin scope.length → A)).image List.ofFn
  have hkey (r : I → A) : scope.map r ∈ keys := by
    refine Finset.mem_image.mpr ⟨fun i => r (scope.get i), Finset.mem_univ _, ?_⟩
    calc
      _ = (List.ofFn scope.get).map r := List.map_ofFn.symm
      _ = scope.map r := by simp
  have hcard : keys.card ≤ (Fintype.card A) ^ scope.length := by
    apply Finset.card_image_le.trans
    simp
  exact fresh_saturate_eq_none (combineRows w) (fun r => scope.map r) keys hkey _ rows
    (by omega)

omit [Fintype A] in
theorem searchFor_sound {w : A → A → A → A} {fuel : Nat} {rows : List (I → A)} {scope : List I}
    {accept : List A → Bool} {r : I → A} (h : searchFor w fuel rows scope accept = some r) :
    r ∈ generated w {t | t ∈ rows} ∧ accept (scope.map r) = true := by
  refine ⟨?_, List.find?_some (p := fun t => accept (scope.map t)) h⟩
  have hclosed {x y z : I → A}
      (hx : x ∈ generated w {t | t ∈ rows}) (hy : y ∈ generated w {t | t ∈ rows})
      (hz : z ∈ generated w {t | t ∈ rows}) :
      combineRows w x y z ∈ generated w {t | t ∈ rows} := by
    change (fun i => w (x i) (y i) (z i)) ∈ generated w {t | t ∈ rows}
    simpa [indexed] using generated_preserved w {t : I → A | t ∈ rows}
      (![x, y, z] : Fin 3 → I → A) (by
        intro i
        fin_cases i
        · exact hx
        · exact hy
        · exact hz)
  exact preserves_saturate (combineRows w) (fun r => scope.map r) hclosed _ rows
    (fun _ h => subset_generated w h) r (List.mem_of_find?_eq_some h)

theorem searchFor_complete {w : A → A → A → A} {fuel : Nat} {rows : List (I → A)} {scope : List I}
    {accept : List A → Bool} {r : I → A} (hFuel : (Fintype.card A) ^ scope.length ≤ fuel)
    (hr : r ∈ generated w {t | t ∈ rows}) (ha : accept (scope.map r) = true) :
    (searchFor w fuel rows scope accept).isSome = true := by
  let U := saturate (combineRows w) (fun r => scope.map r) fuel rows
  let R : Set (I → A) := {r | ∃ t ∈ U, scope.map t = scope.map r}
  have hseed : {t : I → A | t ∈ rows} ⊆ R := fun t ht => ⟨t, subset_saturate _ _ _ _ ht, rfl⟩
  have hR : IsPolymorphism (indexed w) R := by
    intro a ha'
    obtain ⟨x, hx, hxa⟩ := ha' 0
    obtain ⟨y, hy, hya⟩ := ha' 1
    obtain ⟨z, hz, hza⟩ := ha' 2
    obtain ⟨t, ht, he⟩ := closed_at_stable (scoped_stable w scope rows fuel hFuel) hx hy hz
    refine ⟨t, ht, he.trans ?_⟩
    apply List.map_congr_left
    intro i hi
    simp only [combineRows, indexed, List.map_eq_map_iff.mp hxa i hi,
      List.map_eq_map_iff.mp hya i hi, List.map_eq_map_iff.mp hza i hi]
  obtain ⟨t, ht, he⟩ := hr R hseed hR
  exact List.find?_isSome.mpr ⟨t, ht, he ▸ ha⟩

theorem search_sound {w : A → A → A → A} {rows : List (I → A)} {scope : List I}
    {accept : List A → Bool} {r : I → A} (h : search w rows scope accept = some r) :
    r ∈ generated w {t | t ∈ rows} ∧ accept (scope.map r) = true :=
  searchFor_sound h

theorem search_complete {w : A → A → A → A} {rows : List (I → A)} {scope : List I}
    {accept : List A → Bool} {r : I → A}
    (hr : r ∈ generated w {t | t ∈ rows}) (ha : accept (scope.map r) = true) :
    (search w rows scope accept).isSome = true :=
  searchFor_complete (Nat.le_refl _) hr ha

/-- On a compact representation the successful search returns a compatible tuple of the represented relation. -/
theorem search_spec {n : Nat} {w : A → A → A → A} (hw : IsGMM w)
    {R : Set (Fin n → A)} (hR : IsPolymorphism (indexed w) R)
    (rows : List (Fin n → A)) (hrep : Represents w R {t | t ∈ rows})
    (scope : List (Fin n)) (accept : List A → Bool) :
    (∀ t, search w rows scope accept = some t → t ∈ R ∧ accept (scope.map t) = true) ∧
      ((search w rows scope accept).isSome = true ↔ ∃ r ∈ R, accept (scope.map r) = true) := by
  have he := hrep.generated_eq hw hR
  have hs : ∀ t, search w rows scope accept = some t → t ∈ R ∧ accept (scope.map t) = true := by
    intro t ht
    simpa only [he] using search_sound ht
  refine ⟨hs, ?_, ?_⟩
  · intro h
    cases ht : search w rows scope accept with
    | none => simp [ht] at h
    | some t => exact ⟨t, hs t ht⟩
  · rintro ⟨t, ht, ha⟩
    exact search_complete (he.symm ▸ ht) ha

end Scoped

end NspFormalization.FiniteGMM.DalmauNonempty
