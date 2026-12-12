import NspFormalization.DalmauFixValues

namespace NspFormalization.DalmauNextBeta

open BulatovPairTerms Cslib.Logic DalmauFixValues FiniteGMM
open StandardLeafTable (indexed)

universe u
variable {A : Type u} {n : Nat}

def scopeSlice (R : Set (Row A n)) (scope : List (Fin n)) (accept : List A → Bool) : Set (Row A n) :=
  {t ∈ R | accept (scope.map t) = true}

theorem scopeSlice_preserved {w : A → A → A → A} {R : Set (Row A n)}
    (hR : IsPolymorphism (indexed w) R) (scope : List (Fin n)) (accept : List A → Bool)
    (hS : IsPolymorphism (indexed w) {t : Fin scope.length → A | accept (List.ofFn t) = true}) :
    IsPolymorphism (indexed w) (scopeSlice R scope accept) := by
  have hmap (row : Row A n) : (List.ofFn fun i : Fin scope.length => row (scope.get i)) = scope.map row := by
    apply List.ext_get
    · simp
    · simp
  intro rows hs
  refine ⟨hR rows (fun i => (hs i).1), ?_⟩
  have ht := hS (fun i j => rows i (scope.get j)) (fun i => by
    change accept (List.ofFn fun j : Fin scope.length => rows i (scope.get j)) = true
    rw [hmap]
    exact (hs i).2)
  change accept (List.ofFn fun j : Fin scope.length => indexed w (fun i => rows i (scope.get j))) = true at ht
  exact (hmap (fun j => indexed w (fun i => rows i j))) ▸ ht

section Executable
variable [DecidableEq A]

def extensionTest (width : Nat) (accept : List A → Bool) (values : List A) (obs : List A) : Bool :=
  accept (obs.take width) && decide (obs.drop width = values)

theorem extensionTest_iff (scope extra : List (Fin n)) (accept : List A → Bool) (values : List A)
    (t : Row A n) : extensionTest scope.length accept values ((scope ++ extra).map t) = true ↔
      accept (scope.map t) = true ∧ extra.map t = values := by
  simp only [extensionTest, List.map_append]
  have hlen : (scope.map t).length = scope.length := by simp
  rw [← hlen, List.take_left, List.drop_left]
  simp

def findExtension (search : Search A n) (U : List (Row A n)) (scope : List (Fin n))
    (accept : List A → Bool) (extra : List (Fin n)) (values : List A) : Option (Row A n) :=
  search U (scope ++ extra) (extensionTest scope.length accept values)

theorem findExtension_sound {w : A → A → A → A} {search : Search A n} (hs : SearchSpec w search)
    {U : List (Row A n)} {R : Set (Row A n)} (hgen : generated w {t | t ∈ U} = R)
    {scope extra : List (Fin n)} {accept : List A → Bool} {values : List A} {t : Row A n}
    (ht : findExtension search U scope accept extra values = some t) :
    t ∈ scopeSlice R scope accept ∧ extra.map t = values := by
  obtain ⟨hR, hval⟩ := hs.sound U _ _ t ht
  obtain ⟨hac, hex⟩ := (extensionTest_iff scope extra accept values t).mp hval
  exact ⟨⟨hgen ▸ hR, hac⟩, hex⟩

theorem findExtension_complete {w : A → A → A → A} {search : Search A n} (hs : SearchSpec w search)
    {U : List (Row A n)} {R : Set (Row A n)} (hgen : generated w {t | t ∈ U} = R)
    {scope extra : List (Fin n)} {accept : List A → Bool} {values : List A} {t : Row A n}
    (ht : t ∈ scopeSlice R scope accept) (hex : extra.map t = values) :
    ∃ t', findExtension search U scope accept extra values = some t' :=
  hs.complete U _ _ ⟨t, hgen.symm ▸ ht.1, (extensionTest_iff scope extra accept values t).mpr ⟨ht.2, hex⟩⟩

def nextFork (w : A → A → A → A) (search : Search A n) (alphabet : List A)
    (U : List (Row A n)) (scope : List (Fin n)) (accept : List A → Bool)
    (key : Fin n × A × A) : List (Row A n) :=
  let (i, a, b) := key
  if a ≠ b ∧ w a a b = b then
    match findExtension search U scope accept [i] [a] with
    | none => []
    | some x =>
      let fixed := fixValues w search alphabet x U i.val (Nat.le_of_lt i.isLt)
      match findExtension search fixed scope accept [i] [b] with
      | none => []
      | some y => [x, y]
  else []

/-- Restrict a relation by an additional scope-local constraint and refresh its representation. -/
def nextBeta (w : A → A → A → A) (search : Search A n) (alphabet : List A)
    (U : List (Row A n)) (scope : List (Fin n)) (accept : List A → Bool) : List (Row A n) :=
  (forkQueries n alphabet).flatMap (nextFork w search alphabet U scope accept) ++
    (smallQueries n alphabet).filterMap (fun q => findExtension search U scope accept q.1 q.2)

private theorem nextFork_sound {w : A → A → A → A} (hw : IsGMM w) {search : Search A n}
    (hs : SearchSpec w search) (alphabet : List A) (hall : ∀ a : A, a ∈ alphabet)
    {U : List (Row A n)} {R : Set (Row A n)} (hU : Represents w R {t | t ∈ U})
    (hR : IsPolymorphism (indexed w) R) (scope : List (Fin n)) (accept : List A → Bool)
    {i : Fin n} {a b : A} {t : Row A n} (ht : t ∈ nextFork w search alphabet U scope accept (i, a, b)) :
    t ∈ scopeSlice R scope accept := by
  simp only [nextFork] at ht
  split at ht
  · cases hex : findExtension search U scope accept [i] [a] with
    | none => simp [hex] at ht
    | some x =>
      simp only [hex] at ht
      let fixed := fixValues w search alphabet x U i.val (Nat.le_of_lt i.isLt)
      change t ∈ (match findExtension search fixed scope accept [i] [b] with
        | none => [] | some y => [x, y]) at ht
      cases hey : findExtension search fixed scope accept [i] [b] with
      | none => simp [hey] at ht
      | some y =>
        have hfix := fixValues_represents hw hs alphabet hall hU hR x i.val (Nat.le_of_lt i.isLt)
        have hy := (findExtension_sound hs
          (hfix.generated_eq hw (prefixSlice_preserved hw hR x i.val)) hey).1
        simp only [hey, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact (findExtension_sound hs (hU.generated_eq hw hR) hex).1
        · exact ⟨hy.1.1, hy.2⟩
  · simp at ht

private theorem nextFork_hasFork {w : A → A → A → A} (hw : IsGMM w) {search : Search A n}
    (hs : SearchSpec w search) (alphabet : List A) (hall : ∀ a : A, a ∈ alphabet)
    {U : List (Row A n)} {R : Set (Row A n)} (hU : Represents w R {t | t ∈ U})
    (hR : IsPolymorphism (indexed w) R) {scope : List (Fin n)} {accept : List A → Bool}
    (hS : IsPolymorphism (indexed w) (scopeSlice R scope accept)) {i : Fin n} {a b : A}
    (hne : a ≠ b) (hmin : OnPair w a b .minority)
    (hf : HasFork (scopeSlice R scope accept) i a b) :
    HasFork {t | t ∈ nextFork w search alphabet U scope accept (i, a, b)} i a b := by
  obtain ⟨r, hr, s, hs', hri, hsi, heq⟩ := hf
  have hgen := hU.generated_eq hw hR
  obtain ⟨x, hex⟩ := findExtension_complete hs hgen hr (show [i].map r = [a] by simp [hri])
  obtain ⟨hx, hxval⟩ := findExtension_sound hs hgen hex
  have hxi : x i = a := by simpa using hxval
  have htest : w a a b = b := by simpa [pairValue, pairOp] using hmin false false true
  have hp := minorityPatch_spec hw hS hx hs' hr i (hri.trans hxi.symm) (by
    rw [hsi, hxi]
    exact minority_swap_of_test hw hne htest)
  have hpR : minorityPatch w x s r ∈ scopeSlice (prefixSlice R x i.val) scope accept :=
    ⟨⟨hp.1.1, fun j hj => hp.2.2 j (heq j hj).symm⟩, hp.1.2⟩
  have hfix := fixValues_represents hw hs alphabet hall hU hR x i.val (Nat.le_of_lt i.isLt)
  have hfixed := hfix.generated_eq hw (prefixSlice_preserved hw hR x i.val)
  obtain ⟨y, hey⟩ := findExtension_complete hs hfixed hpR
    (show [i].map (minorityPatch w x s r) = [b] by simp [hp.2.1, hsi])
  obtain ⟨hy, hyval⟩ := findExtension_sound hs hfixed hey
  refine ⟨x, ?_, y, ?_, hxi, ?_, fun j hj => (hy.1.2 j hj).symm⟩
  · simp [nextFork, hne, htest, hex, hey]
  · simp [nextFork, hne, htest, hex, hey]
  · simpa using hyval

theorem nextBeta_represents {w : A → A → A → A} (hw : IsGMM w) {search : Search A n}
    (hs : SearchSpec w search) (alphabet : List A) (hall : ∀ a : A, a ∈ alphabet)
    {U : List (Row A n)} {R : Set (Row A n)} (hU : Represents w R {t | t ∈ U})
    (hR : IsPolymorphism (indexed w) R) (scope : List (Fin n)) (accept : List A → Bool)
    (hS : IsPolymorphism (indexed w) (scopeSlice R scope accept)) :
    Represents w (scopeSlice R scope accept) {t | t ∈ nextBeta w search alphabet U scope accept} := by
  have hgen := hU.generated_eq hw hR
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    change t ∈ nextBeta w search alphabet U scope accept at ht
    rw [nextBeta] at ht
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨⟨i, a, b⟩, _, hm⟩ := List.mem_flatMap.mp h
      exact nextFork_sound hw hs alphabet hall hU hR scope accept hm
    · obtain ⟨⟨extra, values⟩, _, hfind⟩ := List.mem_filterMap.mp h
      exact (findExtension_sound hs hgen hfind).1
  · intro t ht T hT
    obtain ⟨extra, hx, hcover⟩ := smallQueries_cover alphabet hall t T hT
    obtain ⟨s, hs'⟩ := findExtension_complete hs hgen ht (show extra.map t = extra.map t from rfl)
    have hval := (findExtension_sound hs hgen hs').2
    exact ⟨s, List.mem_append.mpr (Or.inr (List.mem_filterMap.mpr ⟨_, hx, hs'⟩)),
      fun i hi => List.map_inj_left.mp hval i (hcover i hi)⟩
  · intro i a b hne hmin hf
    have hkey : (i, a, b) ∈ forkQueries n alphabet := List.mem_flatMap.mpr
      ⟨i, List.mem_finRange i, List.mem_flatMap.mpr ⟨a, hall a, List.mem_map.mpr ⟨b, hall b, rfl⟩⟩⟩
    obtain ⟨x, hx, y, hy, hxi, hyi, heq⟩ := nextFork_hasFork hw hs alphabet hall hU hR hS hne hmin hf
    exact ⟨x, List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨_, hkey, hx⟩)),
      y, List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨_, hkey, hy⟩)), hxi, hyi, heq⟩

private theorem nextFork_length (w : A → A → A → A) (search : Search A n) (alphabet : List A)
    (U : List (Row A n)) (scope : List (Fin n)) (accept : List A → Bool) (key : Fin n × A × A) :
    (nextFork w search alphabet U scope accept key).length ≤ 2 := by
  obtain ⟨i, a, b⟩ := key
  simp only [nextFork]
  split
  · cases findExtension search U scope accept [i] [a] with
    | none => simp
    | some x =>
      dsimp only
      split <;> simp
  · simp

theorem nextBeta_length (w : A → A → A → A) (search : Search A n) (alphabet : List A)
    (U : List (Row A n)) (scope : List (Fin n)) (accept : List A → Bool) :
    (nextBeta w search alphabet U scope accept).length ≤
      (forkQueries n alphabet).length * 2 + (smallQueries n alphabet).length := by
  simp only [nextBeta, List.length_append]
  exact Nat.add_le_add (List.length_flatMap_le (fun q _ => nextFork_length w search alphabet U scope accept q))
    (List.length_filterMap_le _ _)

end Executable
end NspFormalization.DalmauNextBeta
