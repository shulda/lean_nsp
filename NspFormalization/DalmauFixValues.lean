import NspFormalization.DalmauCompactRepresentation

namespace NspFormalization.DalmauFixValues

open BulatovPairTerms Cslib.Logic FiniteGMM
open StandardLeafTable (indexed)

universe u
variable {A : Type u} {n : Nat}

abbrev Row (A : Type u) (n : Nat) := Fin n → A

/-- Search for a generated row whose values on the given scope pass the Boolean test. -/
abbrev Search (A : Type u) (n : Nat) :=
  List (Row A n) → List (Fin n) → (List A → Bool) → Option (Row A n)

structure SearchSpec (w : A → A → A → A) (search : Search A n) : Prop where
  sound : ∀ U scope accept t, search U scope accept = some t →
    t ∈ generated w {r | r ∈ U} ∧ accept (scope.map t) = true
  complete : ∀ U scope accept, (∃ t ∈ generated w {r | r ∈ U}, accept (scope.map t) = true) →
    ∃ t, search U scope accept = some t

def smallQueries (n : Nat) (alphabet : List A) : List (List (Fin n) × List A) :=
  ([], []) :: (List.finRange n).flatMap (fun i => alphabet.flatMap (fun a =>
    ([i], [a]) :: (List.finRange n).flatMap (fun j => alphabet.map (fun b => ([i, j], [a, b])))))

theorem smallQueries_length (n : Nat) (alphabet : List A) :
    (smallQueries n alphabet).length = n * (alphabet.length * (n * alphabet.length + 1)) + 1 := by
  simp [smallQueries, List.length_flatMap]

theorem smallQueries_cover (alphabet : List A) (hall : ∀ a : A, a ∈ alphabet)
    (t : Row A n) (T : Finset (Fin n)) (hcard : T.card ≤ 2) :
    ∃ scope : List (Fin n), (scope, scope.map t) ∈ smallQueries n alphabet ∧
      ∀ i ∈ T, i ∈ scope := by
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · have he := Finset.card_eq_zero.mp h0
    subst T
    exact ⟨[], by simp [smallQueries], by simp⟩
  by_cases h1 : T.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨[i], ?_, by simp⟩
    exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_flatMap.mpr ⟨t i, hall (t i), List.mem_cons_self⟩⟩))
  · obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp (show T.card = 2 by omega)
    refine ⟨[i, j], ?_, by simp⟩
    exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_flatMap.mpr ⟨t i, hall (t i), List.mem_cons.mpr (Or.inr
        (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨t j, hall (t j), rfl⟩⟩))⟩⟩))

def valueSlice (R : Set (Row A n)) (k : Fin n) (c : A) : Set (Row A n) :=
  {t ∈ R | t k = c}

def prefixSlice (R : Set (Row A n)) (target : Row A n) (m : Nat) : Set (Row A n) :=
  {t ∈ R | ∀ j : Fin n, j.val < m → t j = target j}

theorem prefixSlice_preserved {w : A → A → A → A} (hw : IsGMM w) {R : Set (Row A n)}
    (hR : IsPolymorphism (indexed w) R) (target : Row A n) (m : Nat) :
    IsPolymorphism (indexed w) (prefixSlice R target m) := by
  intro rows hs
  refine ⟨hR rows (fun j => (hs j).1), ?_⟩
  intro j hj
  change w (rows 0 j) (rows 1 j) (rows 2 j) = target j
  rw [(hs 0).2 j hj, (hs 1).2 j hj, (hs 2).2 j hj]
  rcases hw (target j) (target j) with h | h <;>
    simpa [pairValue, pairOp] using h false false false

section Executable
variable [DecidableEq A]

def findExact (search : Search A n) (U : List (Row A n)) (scope : List (Fin n))
    (values : List A) : Option (Row A n) :=
  search U scope (fun xs => decide (xs = values))

private def forkTest (i : Fin n) (a b : A) (r : Row A n × Row A n) : Bool :=
  decide (r.1 i = a ∧ r.2 i = b) && (List.finRange n).all (fun j => decide (j < i → r.1 j = r.2 j))

private theorem forkTest_iff (i : Fin n) (a b : A) (r : Row A n × Row A n) :
    forkTest i a b r = true ↔ r.1 i = a ∧ r.2 i = b ∧ ∀ j < i, r.1 j = r.2 j := by
  simp only [forkTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies, and_assoc]

def findFork (U : List (Row A n)) (i : Fin n) (a b : A) : Option (Row A n × Row A n) :=
  (U.product U).find? (forkTest i a b)

theorem findFork_sound {U : List (Row A n)} {i : Fin n} {a b : A} {r : Row A n × Row A n}
    (hr : findFork U i a b = some r) :
    r.1 ∈ U ∧ r.2 ∈ U ∧ r.1 i = a ∧ r.2 i = b ∧ ∀ j < i, r.1 j = r.2 j := by
  have hr' := List.find?_eq_some_iff_append.mp hr
  obtain ⟨as, bs, he, _⟩ := hr'.2
  have hm : r ∈ U.product U := by rw [he]; simp
  exact ⟨(List.mem_product.mp hm).1, (List.mem_product.mp hm).2, (forkTest_iff i a b r).mp hr'.1⟩

theorem findFork_complete {U : List (Row A n)} {i : Fin n} {a b : A}
    (hf : HasFork {t | t ∈ U} i a b) : ∃ r, findFork U i a b = some r := by
  cases he : findFork U i a b with
  | some r => exact ⟨r, rfl⟩
  | none =>
    obtain ⟨x, hx, y, hy, hx', hy', heq⟩ := hf
    exact False.elim ((List.find?_eq_none.mp he) (x, y) (List.mem_product.mpr ⟨hx, hy⟩)
      ((forkTest_iff i a b (x, y)).mpr ⟨hx', hy', heq⟩))

omit [DecidableEq A] in
theorem minority_swap_of_test {w : A → A → A → A} (hw : IsGMM w) {a b : A}
    (hne : a ≠ b) (h : w a a b = b) : OnPair w b a .minority := by
  rcases hw b a with hmaj | hmin
  · have hh : w a a b = a := by simpa [pairValue, pairOp] using hmaj true true false
    exact False.elim (hne (hh.symm.trans h))
  · exact hmin

def forkQueries (n : Nat) (alphabet : List A) : List (Fin n × A × A) :=
  (List.finRange n).flatMap (fun i => alphabet.flatMap (fun a => alphabet.map (fun b => (i, a, b))))

omit [DecidableEq A] in
theorem forkQueries_length (n : Nat) (alphabet : List A) :
    (forkQueries n alphabet).length = n * (alphabet.length * alphabet.length) := by
  simp [forkQueries, List.length_flatMap]

def fixFork (w : A → A → A → A) (search : Search A n) (U : List (Row A n))
    (k : Fin n) (c : A) (key : Fin n × A × A) : List (Row A n) :=
  let (i, a, b) := key
  if k < i ∧ a ≠ b ∧ w a a b = b then
    match findFork U i a b, findExact search U [k, i] [c, a] with
    | some (r, s), some t => [t, minorityPatch w t s r]
    | _, _ => []
  else []

/-- One Fix-values step records one pair per minority signature and one row per small projection. -/
def fixStep (w : A → A → A → A) (search : Search A n) (alphabet : List A)
    (U : List (Row A n)) (k : Fin n) (c : A) : List (Row A n) :=
  (forkQueries n alphabet).flatMap (fixFork w search U k c) ++
    (smallQueries n alphabet).filterMap (fun q => findExact search U (k :: q.1) (c :: q.2))

/-- Fix the first `m` coordinates in increasing order. -/
def fixValues (w : A → A → A → A) (search : Search A n) (alphabet : List A) (target : Row A n)
    (U : List (Row A n)) : (m : Nat) → m ≤ n → List (Row A n)
  | 0, _ => U
  | m + 1, hm =>
    let k : Fin n := ⟨m, hm⟩
    fixStep w search alphabet (fixValues w search alphabet target U m (Nat.le_of_succ_le hm)) k (target k)

theorem findExact_sound {w : A → A → A → A} {search : Search A n} (hs : SearchSpec w search)
    {U : List (Row A n)} {R : Set (Row A n)} (hgen : generated w {t | t ∈ U} = R)
    {scope : List (Fin n)} {values : List A} {t : Row A n}
    (ht : findExact search U scope values = some t) : t ∈ R ∧ scope.map t = values := by
  obtain ⟨hR, hval⟩ := hs.sound U scope (fun xs => decide (xs = values)) t ht
  exact ⟨hgen ▸ hR, of_decide_eq_true hval⟩

theorem findExact_complete {w : A → A → A → A} {search : Search A n} (hs : SearchSpec w search)
    {U : List (Row A n)} {R : Set (Row A n)} (hgen : generated w {t | t ∈ U} = R)
    {scope : List (Fin n)} {values : List A} {t : Row A n}
    (ht : t ∈ R) (hval : scope.map t = values) : ∃ t', findExact search U scope values = some t' :=
  hs.complete U scope (fun xs => decide (xs = values)) ⟨t, hgen.symm ▸ ht, decide_eq_true hval⟩

private theorem fixFork_sound {w : A → A → A → A} (hw : IsGMM w) {search : Search A n}
    (hs : SearchSpec w search) {U : List (Row A n)} {R : Set (Row A n)}
    (hU : Represents w R {t | t ∈ U}) (hR : IsPolymorphism (indexed w) R)
    {k i : Fin n} {c a b : A} {t : Row A n} (ht : t ∈ fixFork w search U k c (i, a, b)) :
    t ∈ valueSlice R k c := by
  simp only [fixFork] at ht
  split at ht
  · rename_i htest
    cases hfind : findFork U i a b with
    | none => simp [hfind] at ht
    | some r =>
      cases hex : findExact search U [k, i] [c, a] with
      | none => simp [hfind, hex] at ht
      | some x =>
        obtain ⟨hxR, hxval⟩ := findExact_sound hs (hU.generated_eq hw hR) hex
        have hvals : x k = c ∧ x i = a := by simpa using hxval
        have hfork := findFork_sound hfind
        have hpatch := minorityPatch_spec hw hR hxR (hU.subset hfork.2.1) (hU.subset hfork.1) i
          (hfork.2.2.1.trans hvals.2.symm) (by
            rw [hfork.2.2.2.1, hvals.2]
            exact minority_swap_of_test hw htest.2.1 htest.2.2)
        simp only [hfind, hex, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact ⟨hxR, hvals.1⟩
        · exact ⟨hpatch.1, (hpatch.2.2 k (hfork.2.2.2.2 k htest.1).symm).trans hvals.1⟩
  · simp at ht

private theorem fixFork_hasFork {w : A → A → A → A} (hw : IsGMM w) {search : Search A n}
    (hs : SearchSpec w search) {U : List (Row A n)} {R : Set (Row A n)}
    (hU : Represents w R {t | t ∈ U}) (hR : IsPolymorphism (indexed w) R)
    {k i : Fin n} {c a b : A} (hlt : k < i) (hne : a ≠ b) (hmin : OnPair w a b .minority)
    (hf : HasFork (valueSlice R k c) i a b) : HasFork {t | t ∈ fixFork w search U k c (i, a, b)} i a b := by
  obtain ⟨x, hx, y, hy, hx', hy', heq⟩ := hf
  have hfR : HasFork R i a b := ⟨x, hx.1, y, hy.1, hx', hy', heq⟩
  obtain ⟨r, hr⟩ := findFork_complete (hU.fork i a b hne hmin hfR)
  obtain ⟨t, ht⟩ := findExact_complete hs (hU.generated_eq hw hR) hx.1
    (show [k, i].map x = [c, a] by simp [hx.2, hx'])
  obtain ⟨htR, htval⟩ := findExact_sound hs (hU.generated_eq hw hR) ht
  have hvals : t k = c ∧ t i = a := by simpa using htval
  have hf' := findFork_sound hr
  have htest : w a a b = b := by simpa [pairValue, pairOp] using hmin false false true
  have hp := minorityPatch_spec hw hR htR (hU.subset hf'.2.1) (hU.subset hf'.1) i
    (hf'.2.2.1.trans hvals.2.symm) (by
      rw [hf'.2.2.2.1, hvals.2]
      exact minority_swap_of_test hw hne htest)
  refine ⟨t, ?_, minorityPatch w t r.2 r.1, ?_, hvals.2, hp.2.1.trans hf'.2.2.2.1,
    fun j hj => (hp.2.2 j (hf'.2.2.2.2 j hj).symm).symm⟩
  · simp [fixFork, hlt, hne, htest, hr, ht]
  · simp [fixFork, hlt, hne, htest, hr, ht]

/-- Fixing one more coordinate preserves the order-two representation, provided earlier
coordinates have been fixed. The equality constraints in `search` may repeat coordinates. -/
theorem fixStep_represents {w : A → A → A → A} (hw : IsGMM w) {search : Search A n}
    (hs : SearchSpec w search) (alphabet : List A) (hall : ∀ a : A, a ∈ alphabet)
    {U : List (Row A n)} {R : Set (Row A n)} (hU : Represents w R {t | t ∈ U})
    (hR : IsPolymorphism (indexed w) R) (k : Fin n) (c : A)
    (hprefix : ∀ j < k, ∀ x ∈ R, ∀ y ∈ R, x j = y j) :
    Represents w (valueSlice R k c) {t | t ∈ fixStep w search alphabet U k c} := by
  have hgen := hU.generated_eq hw hR
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    change t ∈ fixStep w search alphabet U k c at ht
    rw [fixStep] at ht
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨⟨i, a, b⟩, _, hm⟩ := List.mem_flatMap.mp h
      exact fixFork_sound hw hs hU hR hm
    · obtain ⟨⟨scope, values⟩, _, hfind⟩ := List.mem_filterMap.mp h
      obtain ⟨htR, hval⟩ := findExact_sound hs hgen hfind
      exact ⟨htR, (List.cons.inj hval).1⟩
  · intro t ht T hT
    obtain ⟨scope, hscope, hcover⟩ := smallQueries_cover alphabet hall t T hT
    obtain ⟨s, hs'⟩ := findExact_complete hs hgen ht.1
      (show (k :: scope).map t = c :: scope.map t by simp [ht.2])
    have hval := (findExact_sound hs hgen hs').2
    refine ⟨s, List.mem_append.mpr (Or.inr (List.mem_filterMap.mpr ⟨_, hscope, hs'⟩)), ?_⟩
    intro j hj
    exact List.map_inj_left.mp (List.cons.inj hval).2 j (hcover j hj)
  · intro i a b hne hmin hf
    have hk : k < i := by
      obtain ⟨x, hx, y, hy, hxi, hyi, _⟩ := hf
      rcases lt_trichotomy i k with hlt | heq | hlt
      · exact False.elim (hne (hxi.symm.trans ((hprefix i hlt x hx.1 y hy.1).trans hyi)))
      · subst i
        exact False.elim (hne (hxi.symm.trans (hx.2.trans (hy.2.symm.trans hyi))))
      · exact hlt
    have hkey : (i, a, b) ∈ forkQueries n alphabet := List.mem_flatMap.mpr
      ⟨i, List.mem_finRange i, List.mem_flatMap.mpr ⟨a, hall a, List.mem_map.mpr ⟨b, hall b, rfl⟩⟩⟩
    obtain ⟨x, hx, y, hy, hxi, hyi, heq⟩ := fixFork_hasFork hw hs hU hR hk hne hmin hf
    exact ⟨x, List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨_, hkey, hx⟩)),
      y, List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨_, hkey, hy⟩)), hxi, hyi, heq⟩

theorem fixValues_represents {w : A → A → A → A} (hw : IsGMM w) {search : Search A n}
    (hs : SearchSpec w search) (alphabet : List A) (hall : ∀ a : A, a ∈ alphabet)
    {U : List (Row A n)} {R : Set (Row A n)} (hU : Represents w R {t | t ∈ U})
    (hR : IsPolymorphism (indexed w) R) (target : Row A n) (m : Nat) (hm : m ≤ n) :
    Represents w (prefixSlice R target m) {t | t ∈ fixValues w search alphabet target U m hm} := by
  induction m with
  | zero =>
    have h0 : prefixSlice R target 0 = R := by ext t; simp [prefixSlice]
    rw [h0]
    exact hU
  | succ m ih =>
    let k : Fin n := ⟨m, hm⟩
    have he : prefixSlice R target (m + 1) = valueSlice (prefixSlice R target m) k (target k) := by
      ext t
      change (t ∈ R ∧ ∀ j : Fin n, j.val < m + 1 → t j = target j) ↔
        (t ∈ R ∧ ∀ j : Fin n, j.val < m → t j = target j) ∧ t k = target k
      constructor
      · rintro ⟨hR', h⟩
        exact ⟨⟨hR', fun j hj => h j (Nat.lt_succ_of_lt hj)⟩, h k (Nat.lt_succ_self m)⟩
      · rintro ⟨⟨hR', h⟩, hk⟩
        refine ⟨hR', fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact h j hlt
        · have hjk : j = k := Fin.ext heq
          exact hjk.symm ▸ hk
    rw [he]
    exact fixStep_represents hw hs alphabet hall (ih (Nat.le_of_succ_le hm))
      (prefixSlice_preserved hw hR target m) k (target k)
      (fun j hj _ hx _ hy => (hx.2 j hj).trans (hy.2 j hj).symm)

private theorem fixFork_length (w : A → A → A → A) (search : Search A n)
    (U : List (Row A n)) (k : Fin n) (c : A) (key : Fin n × A × A) :
    (fixFork w search U k c key).length ≤ 2 := by
  obtain ⟨i, a, b⟩ := key
  simp only [fixFork]
  split
  · cases findFork U i a b <;> cases findExact search U [k, i] [c, a] <;> simp
  · simp

theorem fixStep_length (w : A → A → A → A) (search : Search A n) (alphabet : List A)
    (U : List (Row A n)) (k : Fin n) (c : A) :
    (fixStep w search alphabet U k c).length ≤
      (forkQueries n alphabet).length * 2 + (smallQueries n alphabet).length := by
  simp only [fixStep, List.length_append]
  exact Nat.add_le_add (List.length_flatMap_le (fun q _ => fixFork_length w search U k c q))
    (List.length_filterMap_le _ _)

theorem fixValues_length_succ (w : A → A → A → A) (search : Search A n) (alphabet : List A)
    (target : Row A n) (U : List (Row A n)) (m : Nat) (hm : m + 1 ≤ n) :
    (fixValues w search alphabet target U (m + 1) hm).length ≤
      (forkQueries n alphabet).length * 2 + (smallQueries n alphabet).length :=
  fixStep_length w search alphabet _ ⟨m, hm⟩ _

end Executable
end NspFormalization.DalmauFixValues
