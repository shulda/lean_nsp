import NspFormalization.DalmauDenseSearch
import NspFormalization.DalmauNextBeta

namespace NspFormalization.DalmauDenseUpdate

open DalmauFixValues DalmauNextBeta FiniteGMM.DalmauNonempty

universe u v
variable {A : Type u} {n : Nat}

abbrev DenseSearch (A : Type u) := List (List A) → List Nat → (List A → Bool) → Option (List A)

def SearchConjugates (search : Search A n) (dense : DenseSearch A) : Prop :=
  ∀ U scope accept, dense (U.map List.ofFn) (scope.map Fin.val) accept =
    (search U scope accept).map List.ofFn

theorem searchConjugates_of_fuel [Inhabited A] [DecidableEq A] (w : A → A → A → A) (fuel : Nat) :
    SearchConjugates (n := n) (searchFor w fuel) (denseSearch w fuel) :=
  denseSearch_on_rows w fuel

private def scopeQueries {J : Type v} (indices : List J) (alphabet : List A) :
    List (List J × List A) :=
  ([], []) :: indices.flatMap (fun i => alphabet.flatMap (fun a =>
    ([i], [a]) :: indices.flatMap (fun j => alphabet.map (fun b => ([i, j], [a, b])))))

private def signatureQueries {J : Type v} (indices : List J) (alphabet : List A) :
    List (J × A × A) :=
  indices.flatMap (fun i => alphabet.flatMap (fun a => alphabet.map (fun b => (i, a, b))))

section Executable
variable [DecidableEq A] [Inhabited A]

def denseFindExact (dense : DenseSearch A) (U : List (List A)) (scope : List Nat)
    (values : List A) : Option (List A) :=
  dense U scope (fun xs => decide (xs = values))

def denseForkTest (n i : Nat) (a b : A) (r : List A × List A) : Bool :=
  decide (r.1.getD i default = a ∧ r.2.getD i default = b) &&
    (List.range n).all (fun j => decide (j < i → r.1.getD j default = r.2.getD j default))

def denseFindFork (n : Nat) (U : List (List A)) (i : Nat) (a b : A) : Option (List A × List A) :=
  (U.product U).find? (denseForkTest n i a b)

def denseMinorityPatch (w : A → A → A → A) (x y z : List A) : List A :=
  denseCombine w x x (denseCombine w x z y)

def denseFixFork (n : Nat) (w : A → A → A → A) (dense : DenseSearch A) (U : List (List A))
    (k : Nat) (c : A) (key : Nat × A × A) : List (List A) :=
  let (i, a, b) := key
  if k < i ∧ a ≠ b ∧ w a a b = b then
    match denseFindFork n U i a b, denseFindExact dense U [k, i] [c, a] with
    | some (r, s), some t => [t, denseMinorityPatch w t s r]
    | _, _ => []
  else []

def denseFixStep (n : Nat) (w : A → A → A → A) (dense : DenseSearch A) (alphabet : List A)
    (U : List (List A)) (k : Nat) (c : A) : List (List A) :=
  (signatureQueries (List.range n) alphabet).flatMap (denseFixFork n w dense U k c) ++
    (scopeQueries (List.range n) alphabet).filterMap (fun q => denseFindExact dense U (k :: q.1) (c :: q.2))

def denseFixValues (n : Nat) (w : A → A → A → A) (dense : DenseSearch A) (alphabet target : List A)
    (U : List (List A)) : Nat → List (List A)
  | 0 => U
  | m + 1 => denseFixStep n w dense alphabet (denseFixValues n w dense alphabet target U m)
      m (target.getD m default)

def denseFindExtension (dense : DenseSearch A) (U : List (List A)) (scope : List Nat)
    (accept : List A → Bool) (extra : List Nat) (values : List A) : Option (List A) :=
  dense U (scope ++ extra) (extensionTest scope.length accept values)

def denseNextFork (n : Nat) (w : A → A → A → A) (dense : DenseSearch A) (alphabet : List A)
    (U : List (List A)) (scope : List Nat) (accept : List A → Bool) (key : Nat × A × A) : List (List A) :=
  let (i, a, b) := key
  if a ≠ b ∧ w a a b = b then
    match denseFindExtension dense U scope accept [i] [a] with
    | none => []
    | some x =>
      let fixed := denseFixValues n w dense alphabet x U i
      match denseFindExtension dense fixed scope accept [i] [b] with
      | none => []
      | some y => [x, y]
  else []

def denseNextBeta (n : Nat) (w : A → A → A → A) (dense : DenseSearch A) (alphabet : List A)
    (U : List (List A)) (scope : List Nat) (accept : List A → Bool) : List (List A) :=
  (signatureQueries (List.range n) alphabet).flatMap (denseNextFork n w dense alphabet U scope accept) ++
    (scopeQueries (List.range n) alphabet).filterMap (fun q => denseFindExtension dense U scope accept q.1 q.2)

private theorem map_finRange (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_get
  · simp
  · intro j h₁ h₂
    simp [List.get_eq_getElem]

omit [DecidableEq A] [Inhabited A] in
private theorem signatureQueries_ofFn (n : Nat) (alphabet : List A) :
    signatureQueries (List.range n) alphabet =
      (forkQueries n alphabet).map (fun q => (q.1.val, q.2)) := by
  rw [← map_finRange]
  simp only [signatureQueries, forkQueries, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]

omit [DecidableEq A] [Inhabited A] in
private theorem scopeQueries_ofFn (n : Nat) (alphabet : List A) :
    scopeQueries (List.range n) alphabet =
      (smallQueries n alphabet).map (fun q => (q.1.map Fin.val, q.2)) := by
  rw [← map_finRange]
  simp only [scopeQueries, smallQueries, List.map_flatMap, List.flatMap_map, List.map_map,
    List.map_cons, List.map_nil, Function.comp_def]

omit [Inhabited A] in
private theorem denseFindExact_ofFn {search : Search A n} {dense : DenseSearch A}
    (hsearch : SearchConjugates search dense) (U : List (Row A n)) (scope : List (Fin n)) (values : List A) :
    denseFindExact dense (U.map List.ofFn) (scope.map Fin.val) values =
      (findExact search U scope values).map List.ofFn :=
  hsearch U scope _

private theorem denseFindFork_ofFn (U : List (Row A n)) (i : Fin n) (a b : A) :
    denseFindFork n (U.map List.ofFn) i.val a b =
      (findFork U i a b).map (fun r => (List.ofFn r.1, List.ofFn r.2)) := by
  have hproduct : (U.map List.ofFn).product (U.map List.ofFn) =
      (U.product U).map (fun r => (List.ofFn r.1, List.ofFn r.2)) := by
    simp [List.product, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
  have htest (r : Row A n × Row A n) :
      denseForkTest n i.val a b (List.ofFn r.1, List.ofFn r.2) =
        (decide (r.1 i = a ∧ r.2 i = b) &&
          (List.finRange n).all (fun j => decide (j < i → r.1 j = r.2 j))) := by
    have hget (r : Row A n) (j : Fin n) : (List.ofFn r).getD j.val default = r j := by simp [j.isLt]
    simp only [denseForkTest, hget, ← map_finRange n, List.all_map, Function.comp_def,
      ← Fin.lt_def]
  simp only [denseFindFork, hproduct, List.find?_map, Function.comp_def, htest, findFork]
  rfl

omit [DecidableEq A] in
theorem denseMinorityPatch_ofFn (w : A → A → A → A) (x y z : Row A n) :
    denseMinorityPatch w (List.ofFn x) (List.ofFn y) (List.ofFn z) =
      List.ofFn (FiniteGMM.minorityPatch w x y z) := by
  simp only [denseMinorityPatch, denseCombine_ofFn]
  rfl

private theorem denseFixFork_ofFn {search : Search A n} {dense : DenseSearch A}
    (hsearch : SearchConjugates search dense) (w : A → A → A → A) (U : List (Row A n))
    (k i : Fin n) (c a b : A) :
    denseFixFork n w dense (U.map List.ofFn) k.val c (i.val, a, b) =
      (fixFork w search U k c (i, a, b)).map List.ofFn := by
  simp only [denseFixFork, fixFork, ← Fin.lt_def]
  split
  · rw [denseFindFork_ofFn, ← show ([k, i] : List (Fin n)).map Fin.val = [k.val, i.val] from rfl,
      denseFindExact_ofFn hsearch]
    cases findFork U i a b with
    | none => simp
    | some r =>
      rcases r with ⟨r, s⟩
      cases findExact search U [k, i] [c, a] <;> simp [denseMinorityPatch_ofFn]
  · simp

theorem denseFixStep_ofFn {search : Search A n} {dense : DenseSearch A}
    (hsearch : SearchConjugates search dense) (w : A → A → A → A) (alphabet : List A)
    (U : List (Row A n)) (k : Fin n) (c : A) :
    denseFixStep n w dense alphabet (U.map List.ofFn) k.val c =
      (fixStep w search alphabet U k c).map List.ofFn := by
  simp only [denseFixStep, fixStep, signatureQueries_ofFn, scopeQueries_ofFn, List.flatMap_map,
    List.filterMap_map, List.map_append, List.map_flatMap, List.map_filterMap, Function.comp_def]
  congr 2
  · funext q
    rcases q with ⟨i, a, b⟩
    exact denseFixFork_ofFn hsearch w U k i c a b
  · funext q
    exact denseFindExact_ofFn hsearch U (k :: q.1) (c :: q.2)

theorem denseFixValues_ofFn {search : Search A n} {dense : DenseSearch A}
    (hsearch : SearchConjugates search dense) (w : A → A → A → A) (alphabet : List A)
    (target : Row A n) (U : List (Row A n)) (m : Nat) (hm : m ≤ n) :
    denseFixValues n w dense alphabet (List.ofFn target) (U.map List.ofFn) m =
      (fixValues w search alphabet target U m hm).map List.ofFn := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hget : (List.ofFn target).getD m default = target ⟨m, hm⟩ := by
      simp [Nat.lt_of_succ_le hm]
    rw [denseFixValues, ih (Nat.le_of_succ_le hm), hget]
    exact denseFixStep_ofFn hsearch w alphabet _ ⟨m, hm⟩ _

omit [Inhabited A] in
private theorem denseFindExtension_ofFn {search : Search A n} {dense : DenseSearch A}
    (hsearch : SearchConjugates search dense) (U : List (Row A n))
    (scope : List (Fin n)) (accept : List A → Bool) (extra : List (Fin n)) (values : List A) :
    denseFindExtension dense (U.map List.ofFn) (scope.map Fin.val) accept (extra.map Fin.val) values =
      (findExtension search U scope accept extra values).map List.ofFn := by
  simpa only [denseFindExtension, findExtension, List.length_map, List.map_append] using
    hsearch U (scope ++ extra) (extensionTest scope.length accept values)

private theorem denseNextFork_ofFn {search : Search A n} {dense : DenseSearch A}
    (hsearch : SearchConjugates search dense) (w : A → A → A → A) (alphabet : List A)
    (U : List (Row A n)) (scope : List (Fin n)) (accept : List A → Bool) (i : Fin n) (a b : A) :
    denseNextFork n w dense alphabet (U.map List.ofFn) (scope.map Fin.val) accept (i.val, a, b) =
      (nextFork w search alphabet U scope accept (i, a, b)).map List.ofFn := by
  simp only [denseNextFork, nextFork]
  split
  · rw [← show ([i] : List (Fin n)).map Fin.val = [i.val] from rfl, denseFindExtension_ofFn hsearch]
    cases findExtension search U scope accept [i] [a] with
    | none => simp
    | some x =>
      simp only [Option.map_some]
      rw [denseFixValues_ofFn hsearch w alphabet x U i.val (Nat.le_of_lt i.isLt),
        denseFindExtension_ofFn hsearch]
      cases findExtension search (fixValues w search alphabet x U i.val (Nat.le_of_lt i.isLt))
        scope accept [i] [b] <;> simp
  · simp

theorem denseNextBeta_ofFn {search : Search A n} {dense : DenseSearch A}
    (hsearch : SearchConjugates search dense) (w : A → A → A → A) (alphabet : List A)
    (U : List (Row A n)) (scope : List (Fin n)) (accept : List A → Bool) :
    denseNextBeta n w dense alphabet (U.map List.ofFn) (scope.map Fin.val) accept =
      (nextBeta w search alphabet U scope accept).map List.ofFn := by
  simp only [denseNextBeta, nextBeta, signatureQueries_ofFn, scopeQueries_ofFn, List.flatMap_map,
    List.filterMap_map, List.map_append, List.map_flatMap, List.map_filterMap, Function.comp_def]
  congr 2
  · funext q
    rcases q with ⟨i, a, b⟩
    exact denseNextFork_ofFn hsearch w alphabet U scope accept i a b
  · funext q
    exact denseFindExtension_ofFn hsearch U scope accept q.1 q.2

end Executable

/-- Search implementations agree up to a bound on the number of observed coordinates. -/
def SearchAgreesUpTo (width : Nat) (left right : DenseSearch A) : Prop :=
  ∀ U scope accept, scope.length ≤ width → left U scope accept = right U scope accept

theorem SearchAgreesUpTo.mono {width bound : Nat} {left right : DenseSearch A}
    (h : SearchAgreesUpTo bound left right) (hwidth : width ≤ bound) :
    SearchAgreesUpTo width left right :=
  fun U scope accept hs => h U scope accept (hs.trans hwidth)

private theorem scopeQueries_length_le_two {J : Type v} (indices : List J) (alphabet : List A)
    {q : List J × List A} (hq : q ∈ scopeQueries indices alphabet) : q.1.length ≤ 2 := by
  rcases List.mem_cons.mp hq with he | h
  · subst q
    simp
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hi
    rcases List.mem_cons.mp ha with he | h'
    · subst q
      simp
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h'
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hj
      simp

section BoundedQueries
variable [DecidableEq A] [Inhabited A]

omit [Inhabited A] in
private theorem denseFindExact_congr {width : Nat} {left right : DenseSearch A}
    (h : SearchAgreesUpTo width left right) (U : List (List A)) (scope : List Nat)
    (values : List A) (hs : scope.length ≤ width) :
    denseFindExact left U scope values = denseFindExact right U scope values :=
  h U scope _ hs

private theorem denseFixFork_congr {left right : DenseSearch A}
    (h : SearchAgreesUpTo 3 left right) (n : Nat) (w : A → A → A → A) (U : List (List A))
    (k : Nat) (c : A) (key : Nat × A × A) :
    denseFixFork n w left U k c key = denseFixFork n w right U k c key := by
  rcases key with ⟨i, a, b⟩
  simp only [denseFixFork, denseFindExact_congr h U [k, i] [c, a] (by simp)]

theorem denseFixStep_congr {left right : DenseSearch A}
    (h : SearchAgreesUpTo 3 left right) (n : Nat) (w : A → A → A → A) (alphabet : List A)
    (U : List (List A)) (k : Nat) (c : A) :
    denseFixStep n w left alphabet U k c = denseFixStep n w right alphabet U k c := by
  unfold denseFixStep
  apply congrArg₂ List.append
  · apply List.flatMap_congr
    intro key _
    exact denseFixFork_congr h n w U k c key
  · apply List.filterMap_congr rfl
    intro q hq
    apply denseFindExact_congr h
    simpa using Nat.succ_le_succ (scopeQueries_length_le_two (List.range n) alphabet hq)

/-- `Fix-values` only observes the new fixed coordinate and at most two other coordinates. -/
theorem denseFixValues_congr {left right : DenseSearch A}
    (h : SearchAgreesUpTo 3 left right) (n : Nat) (w : A → A → A → A) (alphabet target : List A)
    (U : List (List A)) (m : Nat) :
    denseFixValues n w left alphabet target U m = denseFixValues n w right alphabet target U m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [denseFixValues, ih, denseFixStep_congr h]

omit [Inhabited A] in
private theorem denseFindExtension_congr {width : Nat} {left right : DenseSearch A}
    (h : SearchAgreesUpTo width left right) (U : List (List A)) (scope : List Nat)
    (accept : List A → Bool) (extra : List Nat) (values : List A) (hs : scope.length + extra.length ≤ width) :
    denseFindExtension left U scope accept extra values = denseFindExtension right U scope accept extra values :=
  h U (scope ++ extra) _ (by simpa using hs)

private theorem denseNextFork_congr {left right : DenseSearch A} (n : Nat) (w : A → A → A → A)
    (alphabet : List A) (U : List (List A)) (scope : List Nat) (accept : List A → Bool)
    (h : SearchAgreesUpTo (max 3 (scope.length + 2)) left right) (key : Nat × A × A) :
    denseNextFork n w left alphabet U scope accept key = denseNextFork n w right alphabet U scope accept key := by
  rcases key with ⟨i, a, b⟩
  have hb : scope.length + [i].length ≤ max 3 (scope.length + 2) :=
    (Nat.add_le_add_left (by simp) _).trans (le_max_right _ _)
  have hsmall := h.mono (le_max_left 3 (scope.length + 2))
  simp only [denseNextFork, denseFindExtension_congr h U scope accept [i] [a] hb]
  split
  · cases denseFindExtension right U scope accept [i] [a] with
    | none => rfl
    | some x =>
      simp only [denseFixValues_congr hsmall, denseFindExtension_congr h _ scope accept [i] [b] hb]
  · rfl

/-- `Next-beta` observes the original scope plus at most two coordinates, and its
internal prefix restrictions only observe scopes of length at most three. -/
theorem denseNextBeta_congr {left right : DenseSearch A} (n : Nat) (w : A → A → A → A)
    (alphabet : List A) (U : List (List A)) (scope : List Nat) (accept : List A → Bool)
    (h : SearchAgreesUpTo (max 3 (scope.length + 2)) left right) :
    denseNextBeta n w left alphabet U scope accept = denseNextBeta n w right alphabet U scope accept := by
  unfold denseNextBeta
  apply congrArg₂ List.append
  · apply List.flatMap_congr
    intro key _
    exact denseNextFork_congr n w alphabet U scope accept h key
  · apply List.filterMap_congr rfl
    intro q hq
    exact denseFindExtension_congr h U scope accept q.1 q.2
      ((Nat.add_le_add_left (scopeQueries_length_le_two (List.range n) alphabet hq) _).trans (le_max_right _ _))

end BoundedQueries
end NspFormalization.DalmauDenseUpdate
