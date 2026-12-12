import NspFormalization.DalmauDenseSearchTime

namespace NspFormalization.FiniteCSPRelationTable

open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM

variable {A R : Type} [Fintype A] [DecidableEq A]

/-- Store the accepted tuples of the declared arity for each fixed relation symbol. -/
noncomputable def table (arity : R → Nat) (sem : R → List A → Bool) (r : R) : List (List A) :=
  ((Finset.univ : Finset (Fin (arity r) → A)).toList.map List.ofFn).filter (sem r)

noncomputable def accepts (arity : R → Nat) (sem : R → List A → Bool) (r : R) (xs : List A) : Bool :=
  (table arity sem r).contains xs

theorem accepts_iff (arity : R → Nat) (sem : R → List A → Bool) (r : R) (xs : List A) :
    accepts arity sem r xs = true ↔ xs.length = arity r ∧ sem r xs = true := by
  rw [accepts, List.contains_iff_mem, table, List.mem_filter]
  constructor
  · rintro ⟨hm, hs⟩
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hm
    exact ⟨List.length_ofFn, hs⟩
  · rintro ⟨hlen, hs⟩
    let y (i : Fin (arity r)) := xs.get (Fin.cast hlen.symm i)
    refine ⟨List.mem_map.mpr ⟨y, by simp, ?_⟩, hs⟩
    apply List.ext_get
    · simp [hlen]
    · simp [List.get_eq_getElem, y]

/-- The native constraint test is a polynomial lookup even when the supplied
semantics has arbitrary behavior on lists of the wrong length. -/
theorem accepts_time [Finite R] (eR : R ↪ List Bool) (eA : A ↪ List Bool)
    (arity : R → Nat) (sem : R → List A → Bool) :
    ComputableInPolyTime (fun p : R × List A => accepts arity sem p.1 p.2)
      (encProd eR (encList eA)) encBool := by
  have ht := (ComputableInPolyTime.of_finite (encIn := eR) (encOut := encList (encList eA))
    (table arity sem)).comp (ComputableInPolyTime.fst eR (encList eA))
  exact ComputableInPolyTime.contains ht (ComputableInPolyTime.snd eR (encList eA))

end NspFormalization.FiniteCSPRelationTable
