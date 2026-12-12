import NspFormalization.DalmauDenseSolver

namespace NspFormalization.FiniteGMM.DalmauNonempty

universe u v
variable {T : Type u} {K : Type v} [DecidableEq K]

/-- Further rounds cannot change a list whose set of keys is already closed. -/
theorem saturate_add_of_closed (combine : T → T → T → T) (key : T → K)
    (fuel extra : Nat) (rows : List T)
    (h : fresh combine key (saturate combine key fuel rows) = none) :
    saturate combine key (fuel + extra) rows = saturate combine key fuel rows := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
    rw [Nat.add_succ, saturate, Function.iterate_succ_apply']
    change grow combine key (saturate combine key (fuel + extra) rows) = _
    rw [ih]
    simp [grow, h]

variable {A : Type u} [Inhabited A] [DecidableEq A] [Fintype A]

/-- For dense inputs, the number of possible keys depends only on the number
of observed coordinates, even when the unobserved part of each row is long. -/
theorem denseSearch_sufficient_fuel (w : A → A → A → A) (rows : List (List A))
    (scope : List Nat) (accept : List A → Bool) (fuel : Nat)
    (hFuel : (Fintype.card A) ^ scope.length ≤ fuel) :
    denseSearch w fuel rows scope accept =
      denseSearch w ((Fintype.card A) ^ scope.length) rows scope accept := by
  let keys := (Finset.univ : Finset (Fin scope.length → A)).image List.ofFn
  have hkey (row : List A) : denseProjection scope row ∈ keys := by
    refine Finset.mem_image.mpr ⟨fun i => row.getD (scope.get i) default, Finset.mem_univ _, ?_⟩
    calc
      _ = (List.ofFn scope.get).map (fun i => row.getD i default) := List.map_ofFn.symm
      _ = denseProjection scope row := by simp [denseProjection]
  have hcard : keys.card ≤ (Fintype.card A) ^ scope.length := by
    apply Finset.card_image_le.trans
    simp
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hFuel
  have hs := fresh_saturate_eq_none (denseCombine w) (denseProjection scope) keys hkey
    ((Fintype.card A) ^ scope.length) rows (by omega)
  simp only [denseSearch, saturate_add_of_closed _ _ _ _ _ hs]

theorem denseSearch_at_scope_bound (w : A → A → A → A) (bound : Nat)
    (rows : List (List A)) (scope : List Nat) (accept : List A → Bool) (hscope : scope.length ≤ bound) :
    denseSearch w ((Fintype.card A) ^ bound) rows scope accept =
      denseSearch w ((Fintype.card A) ^ scope.length) rows scope accept := by
  have hbase : 0 < Fintype.card A := Fintype.card_pos
  exact denseSearch_sufficient_fuel w rows scope accept _ (Nat.pow_le_pow_right hbase hscope)

end NspFormalization.FiniteGMM.DalmauNonempty
