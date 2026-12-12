import NspFormalization.BulatovComponents

namespace NspFormalization.BulatovComponents

universe i u
variable {I : Type i} {D : I → Type u}

/-- Two indices have the same membership in the terminal box on every row. -/
def SameStrand (R : Set (∀ i, D i)) (C : ∀ i, Set (D i)) (a b : I) : Prop :=
  ∀ x ∈ R, x a ∈ C a ↔ x b ∈ C b

/-- Assemble a tuple using the second argument on the selected mask. -/
noncomputable def strandMix (M : Set I) (a b : ∀ i, D i) : ∀ i, D i := by
  classical
  exact fun i => if i ∈ M then b i else a i

@[simp] theorem strandMix_of_mem {M : Set I} (a b : ∀ i, D i) {j : I} (hj : j ∈ M) :
    strandMix M a b j = b j := by simp [strandMix,hj]

@[simp] theorem strandMix_of_notMem {M : Set I} (a b : ∀ i, D i) {j : I} (hj : j ∉ M) :
    strandMix M a b j = a j := by simp [strandMix,hj]

/-- Closure under mixtures along the outside support of every original row
    implies assembly from the projections to individual strands. -/
theorem tuple_mem_of_strand_witnesses [Finite I] {R : Set (∀ i, D i)} {C : ∀ i, Set (D i)}
    (hne : ∃ x ∈ R, ∀ i, x i ∈ C i)
    (hcut : ∀ r ∈ R, ∀ a ∈ R, (∀ i, a i ∈ C i) → ∀ b ∈ R, (∀ i, b i ∈ C i) →
      strandMix {i | r i ∉ C i} a b ∈ R)
    {t : ∀ i, D i}
    (hwitness : ∀ i, ∃ x ∈ R, (∀ j, x j ∈ C j) ∧ ∀ j, SameStrand R C i j → x j = t j) :
    t ∈ R := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let T : Set (∀ i, D i) := {x | x ∈ R ∧ ∀ i, x i ∈ C i}
  let Good (M : Set I) : Prop := ∀ a ∈ T, ∀ b ∈ T, strandMix M a b ∈ T
  have good_cut (r : ∀ i, D i) (hr : r ∈ R) : Good {i | r i ∉ C i} := by
    rintro a ⟨ha,hac⟩ b ⟨hb,hbc⟩
    refine ⟨hcut r hr a ha hac b hb hbc,fun i => ?_⟩
    by_cases hm : i ∈ ({i | r i ∉ C i} : Set I)
    · rw [strandMix_of_mem a b hm]
      exact hbc i
    · rw [strandMix_of_notMem a b hm]
      exact hac i
  have good_compl {M : Set I} (h : Good M) : Good Mᶜ := by
    intro a ha b hb
    have he : strandMix Mᶜ a b = strandMix M b a := by
      funext i
      by_cases hi : i ∈ M <;> simp [strandMix,hi]
    rw [he]
    exact h b hb a ha
  have good_inter {M N : Set I} (hM : Good M) (hN : Good N) : Good (M ∩ N) := by
    intro a ha b hb
    have he : strandMix (M ∩ N) a b = strandMix M a (strandMix N a b) := by
      funext i
      by_cases hm : i ∈ M <;> by_cases hn : i ∈ N <;> simp [strandMix,hm,hn]
    rw [he]
    exact hM a ha _ (hN a ha b hb)
  have good_univ : Good Set.univ := by
    intro a _ b hb
    have he : strandMix (Set.univ : Set I) a b = b := by funext i; simp [strandMix]
    rw [he]
    exact hb
  have good_strand (i : I) : Good {j | SameStrand R C i j} := by
    have mask (j : I) : ∃ M : Set I, Good M ∧ (∀ k, SameStrand R C i k → k ∈ M) ∧
        (¬ SameStrand R C i j → j ∉ M) := by
      by_cases hj : SameStrand R C i j
      · exact ⟨Set.univ,good_univ,fun k _ => Set.mem_univ _,fun h => (h hj).elim⟩
      · have hex : ∃ r ∈ R, ¬ (r i ∈ C i ↔ r j ∈ C j) := by
          by_contra hn
          exact hj (fun r hr => by by_contra hbad; exact hn ⟨r,hr,hbad⟩)
        obtain ⟨r,hr,hij⟩ := hex
        by_cases hi : r i ∈ C i
        · refine ⟨({k | r k ∉ C k} : Set I)ᶜ,good_compl (good_cut r hr),fun k hk => ?_,fun _ hj' => ?_⟩
          · simpa only [Set.mem_compl_iff,Set.mem_ofPred_eq,not_not] using (hk r hr).mp hi
          · have hj'' : r j ∈ C j := by simpa only [Set.mem_compl_iff,Set.mem_ofPred_eq,not_not] using hj'
            exact hij ⟨fun _ => hj'',fun _ => hi⟩
        · refine ⟨{k | r k ∉ C k},good_cut r hr,fun k hk hk' => hi ((hk r hr).mpr hk'),fun _ hj' => ?_⟩
          exact hij ⟨fun hi' => (hi hi').elim,fun hj'' => (hj' hj'').elim⟩
    choose M hM using mask
    have finite_inter (s : Finset I) : Good {j | ∀ k ∈ s, j ∈ M k} := by
      induction s using Finset.induction_on with
      | empty => simpa using good_univ
      | @insert k s hk ih =>
        have he : {j | ∀ x ∈ insert k s, j ∈ M x} = M k ∩ {j | ∀ x ∈ s, j ∈ M x} := by
          ext j
          simp
        exact he ▸ good_inter (hM k).1 ih
    have he : {j | ∀ k ∈ (Finset.univ : Finset I), j ∈ M k} = {j | SameStrand R C i j} := by
      ext j
      constructor
      · intro hj
        by_contra hn
        exact (hM j).2.2 hn (hj j (Finset.mem_univ j))
      · intro hj k _
        exact (hM k).2.1 j hj
    exact he ▸ finite_inter Finset.univ
  have assemble (s : Finset I) : ∃ x ∈ T, ∀ j ∈ s, x j = t j := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx,hxc⟩ := hne
      exact ⟨x,⟨hx,hxc⟩,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨x,hx,hagree⟩ := ih
      obtain ⟨y,hy,hyc,hyagree⟩ := hwitness i
      let M : Set I := {j | SameStrand R C i j}
      refine ⟨strandMix M x y, good_strand i x hx y ⟨hy,hyc⟩,fun j hj => ?_⟩
      by_cases hjM : j ∈ M
      · exact (strandMix_of_mem x y hjM).trans (hyagree j hjM)
      · have hjne : j ≠ i := fun he => hjM (he ▸ (fun _ _ => Iff.rfl : SameStrand R C i i))
        exact (strandMix_of_notMem x y hjM).trans (hagree j ((Finset.mem_insert.mp hj).resolve_left hjne))
  obtain ⟨x,hx,he⟩ := assemble Finset.univ
  have hxt : x = t := funext (fun j => he j (Finset.mem_univ _))
  exact hxt ▸ hx.1

end NspFormalization.BulatovComponents
