import NspFormalization.DalmauNonempty

namespace NspFormalization.FiniteGMM.DalmauNonempty

universe u v k
variable {T : Type u} {U : Type v} {K : Type k}

private theorem map_candidates (repr : T → U)
    (combine : T → T → T → T) (combine' : U → U → U → U)
    (hc : ∀ x y z, combine' (repr x) (repr y) (repr z) = repr (combine x y z))
    (rows : List T) :
    candidates combine' (rows.map repr) = (candidates combine rows).map repr := by
  simp only [candidates, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def, hc]

variable [DecidableEq K]

/-- Changing the tuple representation commutes with saturation when it preserves observations. -/
theorem map_saturate (repr : T → U) (combine : T → T → T → T) (combine' : U → U → U → U)
    (key : T → K) (key' : U → K)
    (hc : ∀ x y z, combine' (repr x) (repr y) (repr z) = repr (combine x y z))
    (hk : ∀ x, key' (repr x) = key x) (fuel : Nat) (rows : List T) :
    saturate combine' key' fuel (rows.map repr) = (saturate combine key fuel rows).map repr := by
  have h : Function.Semiconj (List.map repr) (grow combine key) (grow combine' key') := by
    intro rows
    have hnew : fresh combine' key' (rows.map repr) = (fresh combine key rows).map repr := by
      simp only [fresh, map_candidates repr combine combine' hc, List.find?_map, Function.comp_def,
        List.any_map, hk]
    unfold grow
    rw [hnew]
    cases fresh combine key rows <;> rfl
  exact (h.iterate_right fuel rows).symm

section Dense

variable {A : Type u} [Inhabited A]

/-- Rows are stored as dense lists, and the first row gives the output width.
The solver operates on rows of one common width. -/
def denseCombine (w : A → A → A → A) (x y z : List A) : List A :=
  (List.range x.length).map fun i => w (x.getD i default) (y.getD i default) (z.getD i default)

def denseProjection (scope : List Nat) (r : List A) : List A :=
  scope.map fun i => r.getD i default

variable [DecidableEq A]

def denseSearch (w : A → A → A → A) (fuel : Nat) (rows : List (List A)) (scope : List Nat)
    (accept : List A → Bool) : Option (List A) :=
  (saturate (denseCombine w) (denseProjection scope) fuel rows).find?
    (fun r => accept (denseProjection scope r))

omit [DecidableEq A] in
theorem denseCombine_ofFn {n : Nat} (w : A → A → A → A) (x y z : Fin n → A) :
    denseCombine w (List.ofFn x) (List.ofFn y) (List.ofFn z) =
      List.ofFn (combineRows w x y z) := by
  apply List.ext_get
  · simp [denseCombine]
  · intro i h₁ h₂
    have hi : i < n := by simpa using h₂
    simp [denseCombine, combineRows, List.get_eq_getElem, hi]

omit [DecidableEq A] in
theorem denseProjection_ofFn {n : Nat} (scope : List (Fin n)) (r : Fin n → A) :
    denseProjection (scope.map Fin.val) (List.ofFn r) = scope.map r := by
  simp only [denseProjection, List.map_map]
  apply List.map_congr_left
  intro i _
  simp [i.isLt]

theorem denseSearch_on_rows {n : Nat} (w : A → A → A → A) (fuel : Nat)
    (rows : List (Fin n → A)) (scope : List (Fin n)) (accept : List A → Bool) :
    denseSearch w fuel (rows.map List.ofFn) (scope.map Fin.val) accept =
      (searchFor w fuel rows scope accept).map List.ofFn := by
  simp only [denseSearch, searchFor,
    map_saturate List.ofFn (combineRows w) (denseCombine w) (fun r => scope.map r)
      (denseProjection (scope.map Fin.val)) (denseCombine_ofFn w) (denseProjection_ofFn scope),
    List.find?_map, Function.comp_def, denseProjection_ofFn]

/-- The dense search returns a compatible full row of the represented relation. Its fuel
can be fixed in advance from any bound on the number of observed coordinates. -/
theorem denseSearch_spec {n : Nat} [Fintype A] {w : A → A → A → A} (hw : IsGMM w)
    {R : Set (Fin n → A)} (hR : Cslib.Logic.IsPolymorphism (StandardLeafTable.indexed w) R)
    (rows : List (Fin n → A)) (hrep : Represents w R {t | t ∈ rows})
    (scope : List (Fin n)) (accept : List A → Bool) (fuel : Nat)
    (hFuel : (Fintype.card A) ^ scope.length ≤ fuel) :
    (∀ l, denseSearch w fuel (rows.map List.ofFn) (scope.map Fin.val) accept = some l →
      ∃ r ∈ R, List.ofFn r = l ∧ accept (scope.map r) = true) ∧
    ((denseSearch w fuel (rows.map List.ofFn) (scope.map Fin.val) accept).isSome = true ↔
      ∃ r ∈ R, accept (scope.map r) = true) := by
  have hgen := hrep.generated_eq hw hR
  have hmap := denseSearch_on_rows w fuel rows scope accept
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    rw [hmap] at hl
    obtain ⟨r, hr, hl⟩ := Option.map_eq_some_iff.mp hl
    have hs := searchFor_sound hr
    exact ⟨r, hgen ▸ hs.1, hl, hs.2⟩
  · intro hsome
    cases h : denseSearch w fuel (rows.map List.ofFn) (scope.map Fin.val) accept with
    | none => simp [h] at hsome
    | some l =>
      rw [hmap] at h
      obtain ⟨r, hr, _⟩ := Option.map_eq_some_iff.mp h
      have hs := searchFor_sound hr
      exact ⟨r, hgen ▸ hs.1, hs.2⟩
  · rintro ⟨r, hr, ha⟩
    rw [hmap, Option.isSome_map]
    exact searchFor_complete hFuel (hgen.symm ▸ hr) ha

end Dense

end NspFormalization.FiniteGMM.DalmauNonempty
