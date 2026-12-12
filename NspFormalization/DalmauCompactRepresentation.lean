import NspFormalization.FiniteGMM

namespace NspFormalization.FiniteGMM

open BulatovPairTerms Cslib.Logic
open StandardLeafTable (indexed)

universe u v
variable {A : Type u} {I : Type v} {w : A → A → A → A}

private theorem gmm_idem (hw : IsGMM w) (a : A) : w a a a = a := by
  rcases hw a a with h | h <;> simpa [pairValue, pairOp] using h false false false

private theorem apply_mem {R : Set (I → A)} (hR : IsPolymorphism (indexed w) R)
    {x y z : I → A} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) :
    (fun i => w (x i) (y i) (z i)) ∈ R := by
  simpa [indexed] using hR (![x, y, z] : Fin 3 → I → A) (by
    intro j
    fin_cases j
    · exact hx
    · exact hy
    · exact hz)

/-- Transport a minority fork to a tuple with the same second value at the fork coordinate. -/
def minorityPatch (w : A → A → A → A) (x y z : I → A) : I → A :=
  fun j => w (x j) (x j) (w (x j) (z j) (y j))

/-- The patch preserves the old entries wherever the two witnesses agree. -/
theorem minorityPatch_spec (hw : IsGMM w) {R : Set (I → A)} (hR : IsPolymorphism (indexed w) R)
    {x y z : I → A} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) (i : I)
    (hzi : z i = x i) (hi : OnPair w (y i) (x i) .minority) :
    minorityPatch w x y z ∈ R ∧ minorityPatch w x y z i = y i ∧
      ∀ j, y j = z j → minorityPatch w x y z j = x j := by
  let d := fun j => w (x j) (z j) (y j)
  have hd : d ∈ R := apply_mem hR hx hz hy
  refine ⟨apply_mem hR hx hx hd, ?_, ?_⟩
  · have hm : w (x i) (x i) (y i) = y i := by
      simpa [pairValue, pairOp] using hi true true false
    simp [minorityPatch, hzi, hm]
  · intro j hj
    rcases hw (x j) (y j) with hm | hm
    · have h₁ : w (x j) (y j) (y j) = y j := by
        simpa [pairValue, pairOp] using hm false true true
      have h₂ : w (x j) (x j) (y j) = x j := by
        simpa [pairValue, pairOp] using hm false false true
      simp [minorityPatch, ← hj, h₁, h₂]
    · have h₁ : w (x j) (y j) (y j) = x j := by
        simpa [pairValue, pairOp] using hm false true true
      simp [minorityPatch, ← hj, h₁, gmm_idem hw]

theorem patch_minority (hw : IsGMM w) {R : Set (I → A)} (hR : IsPolymorphism (indexed w) R)
    {x y z : I → A} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) (i : I)
    (hzi : z i = x i) (hi : OnPair w (y i) (x i) .minority) :
    ∃ t ∈ R, t i = y i ∧ ∀ j, y j = z j → t j = x j :=
  ⟨minorityPatch w x y z, minorityPatch_spec hw hR hx hy hz i hzi hi⟩

/-- When a row agrees away from one majority coordinate, agreement on sets of at most
two coordinates is enough to reconstruct agreement on the entire finite set. -/
theorem patch_majority (hw : IsGMM w) {R : Set (I → A)} (hR : IsPolymorphism (indexed w) R)
    (a x : I → A) (hx : x ∈ R) (i : I) (S : Finset I)
    (hxi : ∀ j ∈ S, j ≠ i → x j = a j) (hi : OnPair w (a i) (x i) .majority)
    (hsmall : ∀ T ⊆ S, T.card ≤ 2 → ∃ t ∈ R, ∀ j ∈ T, t j = a j) :
    ∃ t ∈ R, ∀ j ∈ S, t j = a j := by
  classical
  have recover (T : Finset I) (hTS : T ⊆ S) : ∃ t ∈ R, ∀ j ∈ T, t j = a j := by
    induction T using Finset.strongInductionOn
    case _ T ih =>
      by_cases hil : i ∈ T
      · by_cases hs : T.card ≤ 2
        · exact hsmall T hTS hs
        · have hs' : 1 < (T.erase i).card := by rw [Finset.card_erase_of_mem hil]; omega
          obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hs'
          obtain ⟨hji, hjT⟩ := Finset.mem_erase.mp hj
          obtain ⟨hki, hkT⟩ := Finset.mem_erase.mp hk
          obtain ⟨y, hy, hyT⟩ := ih (T.erase j) (Finset.erase_ssubset hjT)
            ((Finset.erase_subset j T).trans hTS)
          obtain ⟨z, hz, hzT⟩ := ih (T.erase k) (Finset.erase_ssubset hkT)
            ((Finset.erase_subset k T).trans hTS)
          have fixMinor {p : I} (hp : p ≠ i) {r : I → A} (hr : r ∈ R)
              (hrT : ∀ q ∈ T.erase p, r q = a q) (hm : OnPair w (a p) (r p) .minority) :
              ∃ t ∈ R, ∀ q ∈ T, t q = a q := by
            refine ⟨fun q => w (r q) (r q) (x q), apply_mem hR hr hr hx, ?_⟩
            intro q hq
            change w (r q) (r q) (x q) = a q
            by_cases hqp : q = p
            · subst q
              rw [hxi p (hTS hq) hp]
              simpa [pairValue, pairOp] using hm true true false
            · rw [hrT q (Finset.mem_erase.mpr ⟨hqp, hq⟩)]
              by_cases hqi : q = i
              · subst q
                simpa [pairValue, pairOp] using hi false false true
              · rw [hxi q (hTS hq) hqi, gmm_idem hw]
          rcases hw (a j) (y j) with hjmaj | hjmin
          · rcases hw (a k) (z k) with hkmaj | hkmin
            · refine ⟨fun q => w (x q) (y q) (z q), apply_mem hR hx hy hz, ?_⟩
              intro q hq
              change w (x q) (y q) (z q) = a q
              by_cases hqi : q = i
              · subst q
                rw [hyT i (Finset.mem_erase.mpr ⟨Ne.symm hji, hq⟩),
                  hzT i (Finset.mem_erase.mpr ⟨Ne.symm hki, hq⟩)]
                simpa [pairValue, pairOp] using hi true false false
              · rw [hxi q (hTS hq) hqi]
                by_cases hqj : q = j
                · subst q
                  rw [hzT j (Finset.mem_erase.mpr ⟨hjk, hq⟩)]
                  simpa [pairValue, pairOp] using hjmaj false true false
                · rw [hyT q (Finset.mem_erase.mpr ⟨hqj, hq⟩)]
                  by_cases hqk : q = k
                  · subst q
                    simpa [pairValue, pairOp] using hkmaj false false true
                  · rw [hzT q (Finset.mem_erase.mpr ⟨hqk, hq⟩), gmm_idem hw]
            · exact fixMinor hki hz hzT hkmin
          · exact fixMinor hji hy hyT hjmin
      · exact ⟨x, hx, fun j hj => hxi j (hTS hj) (fun h => hil (h ▸ hj))⟩
  exact recover S (fun _ h => h)

/-- The least relation containing the seed and invariant under the operation. -/
def generated (w : A → A → A → A) (seed : Set (I → A)) : Set (I → A) :=
  {t | ∀ R : Set (I → A), seed ⊆ R → IsPolymorphism (indexed w) R → t ∈ R}

theorem subset_generated (w : A → A → A → A) {seed : Set (I → A)} :
    seed ⊆ generated w seed := fun _ h _ hsub _ => hsub h

theorem generated_preserved (w : A → A → A → A) (seed : Set (I → A)) :
    IsPolymorphism (indexed w) (generated w seed) :=
  fun rows hs R hsub hR => hR rows (fun j => hs j R hsub hR)

variable {n : Nat}

/-- Two tuples with a common prefix and the specified ordered pair of values at the fork. -/
def HasFork (R : Set (Fin n → A)) (i : Fin n) (a b : A) : Prop :=
  ∃ x ∈ R, ∃ y ∈ R, x i = a ∧ y i = b ∧ ∀ j < i, x j = y j

/-- The two-coordinate projections and the minority signatures of an invariant relation. -/
structure Represents (w : A → A → A → A) (R seed : Set (Fin n → A)) : Prop where
  subset : seed ⊆ R
  small : ∀ a ∈ R, ∀ T : Finset (Fin n), T.card ≤ 2 → ∃ t ∈ seed, ∀ j ∈ T, t j = a j
  fork : ∀ (i : Fin n) (a b : A), a ≠ b → OnPair w a b .minority →
    HasFork R i a b → HasFork seed i a b

/-- Ternary case of Dalmau's reconstruction lemma. -/
theorem Represents.generated_eq {R seed : Set (Fin n → A)} (h : Represents w R seed)
    (hw : IsGMM w) (hR : IsPolymorphism (indexed w) R) : generated w seed = R := by
  classical
  apply Set.Subset.antisymm
  · intro a ha
    exact ha R h.subset hR
  · intro a ha
    have hprefix (m : Nat) (hm : m ≤ n) :
        ∃ t ∈ generated w seed, ∀ j : Fin n, j.val < m → t j = a j := by
      induction m with
      | zero =>
        obtain ⟨t, ht, _⟩ := h.small a ha ∅ (by simp)
        exact ⟨t, subset_generated w ht, fun j hj => False.elim (Nat.not_lt_zero j.val hj)⟩
      | succ m ih =>
        let i : Fin n := ⟨m, hm⟩
        obtain ⟨x, hx, hx'⟩ := ih (Nat.le_of_succ_le hm)
        have hOther (j : Fin n) (hj : j.val < m + 1) (hne : j ≠ i) : x j = a j := by
          have hneq : j.val ≠ m := fun he => hne (Fin.ext he)
          exact hx' j (by omega)
        by_cases he : x i = a i
        · refine ⟨x, hx, fun j hj => ?_⟩
          by_cases hji : j = i
          · simpa [hji] using he
          · exact hOther j hj hji
        rcases hw (a i) (x i) with hmaj | hmin
        · let S : Finset (Fin n) := Finset.univ.filter (fun j => j.val < m + 1)
          obtain ⟨t, ht, ht'⟩ := patch_majority hw (generated_preserved w seed) a x hx i S
            (fun j hj => hOther j (Finset.mem_filter.mp hj).2) hmaj (by
              intro T _ hT
              obtain ⟨t, ht, hmatch⟩ := h.small a ha T hT
              exact ⟨t, subset_generated w ht, hmatch⟩)
          exact ⟨t, ht, fun j hj => ht' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩
        · have hxR := hx R h.subset hR
          obtain ⟨y, hy, z, hz, hyi, hzi, hyz⟩ := h.fork i (a i) (x i) (Ne.symm he) hmin
            ⟨a, ha, x, hxR, rfl, rfl, fun j hj => (hx' j hj).symm⟩
          obtain ⟨t, ht, hti, ht'⟩ := patch_minority hw (generated_preserved w seed) hx
            (subset_generated w hy) (subset_generated w hz) i hzi (by rwa [hyi])
          refine ⟨t, ht, fun j hj => ?_⟩
          by_cases hji : j = i
          · subst j
            exact hti.trans hyi
          · have hneq : j.val ≠ m := fun he' => hji (Fin.ext he')
            have hjm : j.val < m := by omega
            exact (ht' j (hyz j hjm)).trans (hx' j hjm)
    obtain ⟨t, ht, hmatch⟩ := hprefix n (Nat.le_refl n)
    have hta : t = a := funext (fun j => hmatch j j.isLt)
    exact hta ▸ ht

end NspFormalization.FiniteGMM
