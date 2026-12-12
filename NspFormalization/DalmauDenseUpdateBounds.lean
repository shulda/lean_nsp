import NspFormalization.DalmauDenseUpdate

namespace NspFormalization.DalmauDenseUpdate

open FiniteGMM.DalmauNonempty (denseCombine denseSearch candidates mem_candidates fresh grow saturate)

variable {A : Type} [Inhabited A] [DecidableEq A]

omit [DecidableEq A] in
/-- Dense combination uses precisely the width of its first input. -/
theorem denseCombine_length (w : A → A → A → A) (x y z : List A) :
    (denseCombine w x y z).length = x.length := by simp [denseCombine]

omit [DecidableEq A] in
private theorem grow_width {K : Type} [DecidableEq K] (w : A → A → A → A) (key : List A → K)
    (Q : Nat → Prop) (U : List (List A)) (hU : ∀ t ∈ U, Q t.length) :
    ∀ t ∈ grow (denseCombine w) key U, Q t.length := by
  intro t ht
  cases h : fresh (denseCombine w) key U with
  | none => exact hU t (by simpa [grow,h] using ht)
  | some r =>
    have ht' : t = r ∨ t ∈ U := by simpa [grow,h] using ht
    rcases ht' with rfl | ht'
    · have hmem : t ∈ candidates (denseCombine w) U := List.mem_of_find?_eq_some h
      obtain ⟨x,hx,y,_,z,_,he⟩ := mem_candidates.mp hmem
      rw [← he,denseCombine_length]
      exact hU x hx
    · exact hU t ht'

omit [DecidableEq A] in
private theorem saturate_width {K : Type} [DecidableEq K] (w : A → A → A → A) (key : List A → K)
    (fuel : Nat) (Q : Nat → Prop) (U : List (List A)) (hU : ∀ t ∈ U, Q t.length) :
    ∀ t ∈ saturate (denseCombine w) key fuel U, Q t.length := by
  induction fuel generalizing U with
  | zero => exact hU
  | succ steps ih =>
    rw [saturate,Function.iterate_succ_apply]
    exact ih _ (grow_width w key Q U hU)

/-- The selected witness has a width already permitted for the input rows. -/
theorem denseSearch_width (w : A → A → A → A) (fuel : Nat) (U : List (List A))
    (scope : List Nat) (accept : List A → Bool) (Q : Nat → Prop) (hU : ∀ t ∈ U, Q t.length)
    {t : List A} (ht : denseSearch w fuel U scope accept = some t) : Q t.length :=
  saturate_width w _ fuel Q U hU t (List.mem_of_find?_eq_some ht)

/-- The repair can only return widths already present among the input rows. -/
theorem denseFixStep_width (n : Nat) (w : A → A → A → A) (fuel : Nat) (alphabet : List A)
    (U : List (List A)) (k : Nat) (c : A) (Q : Nat → Prop) (hU : ∀ t ∈ U, Q t.length) :
    ∀ t ∈ denseFixStep n w (denseSearch w fuel) alphabet U k c, Q t.length := by
  intro t ht
  simp only [denseFixStep,List.mem_append] at ht
  rcases ht with ht | ht
  · obtain ⟨⟨i,a,b⟩,_,ht⟩ := List.mem_flatMap.mp ht
    simp only [denseFixFork] at ht
    split at ht
    · cases hfork : denseFindFork n U i a b <;>
        cases hfind : denseFindExact (denseSearch w fuel) U [k,i] [c,a] <;> simp [hfork,hfind] at ht
      rename_i fork r
      have hr := denseSearch_width w fuel U [k,i] _ Q hU (t := r) hfind
      rcases ht with h | h <;> rw [h]
      · exact hr
      · simpa only [denseMinorityPatch,denseCombine_length] using hr
    · simp at ht
  · obtain ⟨q,_,h⟩ := List.mem_filterMap.mp ht
    exact denseSearch_width w fuel U (k :: q.1) _ Q hU h

omit [Inhabited A] [DecidableEq A] in
/-- Bound on the number of rows issued by a complete repair step. -/
def repairBound (n alphabetSize : Nat) : Nat :=
  n * (alphabetSize * alphabetSize) * 2 + (1 + n * (alphabetSize * (1 + n * alphabetSize)))

private theorem denseFixFork_length (n : Nat) (w : A → A → A → A) (dense : DenseSearch A)
    (U : List (List A)) (k : Nat) (c : A) (key : Nat × (A × A)) :
    (denseFixFork n w dense U k c key).length ≤ 2 := by
  obtain ⟨i,a,b⟩ := key
  simp only [denseFixFork]
  split
  · cases denseFindFork n U i a b <;> cases denseFindExact dense U [k,i] [c,a] <;> simp
  · simp

/-- The bound does not require the input rows to be well formed. -/
theorem denseFixStep_length (n : Nat) (w : A → A → A → A) (dense : DenseSearch A)
    (alphabet : List A) (U : List (List A)) (k : Nat) (c : A) :
    (denseFixStep n w dense alphabet U k c).length ≤ repairBound n alphabet.length := by
  let keys := (List.range n).flatMap (fun i => alphabet.flatMap (fun a => alphabet.map (fun b => (i,a,b))))
  let scopes := (([],[]) : List Nat × List A) :: (List.range n).flatMap (fun i => alphabet.flatMap (fun a =>
    ([i],[a]) :: (List.range n).flatMap (fun j => alphabet.map (fun b => ([i,j],[a,b])))))
  change (keys.flatMap (denseFixFork n w dense U k c) ++
    scopes.filterMap (fun q => denseFindExact dense U (k :: q.1) (c :: q.2))).length ≤ _
  rw [List.length_append]
  have hkeys : keys.length = n * (alphabet.length * alphabet.length) := by
    simp [keys,List.length_flatMap]
  have hscopes : scopes.length = 1 + n * (alphabet.length * (1 + n * alphabet.length)) := by
    simp [scopes,List.length_flatMap,Nat.add_comm]
  rw [repairBound,←hkeys,←hscopes]
  exact Nat.add_le_add (List.length_flatMap_le (fun q _ => denseFixFork_length n w dense U k c q))
    (List.length_filterMap_le _ _)

end NspFormalization.DalmauDenseUpdate
