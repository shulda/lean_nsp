import NspFormalization.FineTableMajorityAggregation
import NspFormalization.FineTableDistinctMinor

namespace NspFormalization.FineTableDistinctRepair
noncomputable section
open BinaryExtraction FinitaryImplications FinitarySiteTransport RelativeOperations
open TernaryObstructionTransport BooleanTerms FineTableMinors FineTableRowAggregation
open FineTableBinaryPromotion FineTableMajorityAggregation FineTableDistinctMinor
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

/-- The typed rows and the raw edge formulation have identical tests. -/
theorem uniform_iff (W : FineWord A 3) (f : Operation X 3) :
    Uniform W f ↔ UniformAt (A := A) f W.letters := by
  constructor
  · intro h es ds he hd
    exact h ⟨es,he⟩ ⟨ds,hd⟩
  · intro h r s
    exact h r.val s.val r.property s.property

theorem realized_wordPair (W : FineWord A 3) (r : Row W) (i j : Fin 3)
    (ne : W.letters i ≠ W.letters j) : Nonempty (Test (wordPair W i j ne)) :=
  ⟨⟨r.val i,r.val j,r.property i,r.property j⟩⟩

/-- For a realized selected word, either the substitution settles it or
    every one of its actual pairs agrees with the prescribed target rule.
    An unrealized word is already uniform. -/
theorem reduce_or_agrees (ht : (full A).EdgeTransitive) (q : Word A) (W : FineWord A 3)
    {f : Operation X 3} (hf : ListPreserving A f) (hu : ∀ p : Word A, UniformPair p f)
    (b : Op (Fin 3)) (hi : Idempotent b) (hd : SelfDual b) (hq : Reads q f b) :
    (∃ g : Operation X 3, ListPreserving A g ∧ Reads q g b ∧
      (∀ p : Word A, UniformPair p g) ∧ KeepsUniform (A := A) f g ∧ Uniform W g) ∨ Agrees W f b := by
  classical
  by_cases hn : Nonempty (Row W)
  · obtain ⟨r⟩ := hn
    by_cases ha : Agrees W f b
    · exact Or.inr ha
    · have hbad : ∃ (i j : Fin 3) (ne : W.letters i ≠ W.letters j), ¬ Reads (wordPair W i j ne) f b := by
        by_contra hn'
        apply ha
        intro i j ne
        by_contra hr
        exact hn' ⟨i,j,ne,hr⟩
      obtain ⟨i,j,ne,hbad⟩ := hbad
      have hij : i ≠ j := fun e => ne (congrArg W.letters e)
      obtain ⟨g,hg,hqg,hug,hkeep,hw⟩ := distinct_repair ht (realized_wordPair W r i j ne)
        hf hu b hi hd hq hbad W.letters i j hij rfl rfl
      exact Or.inl ⟨g,hg,hqg,hug,fun V hv => (uniform_iff V g).mpr
        (hkeep V.s V.t V.letters ((uniform_iff V f).mp hv)),(uniform_iff W g).mpr hw⟩
  · exact Or.inl ⟨f,hf,hq,hu,KeepsUniform.refl f,fun r _ => (hn ⟨r⟩).elim⟩

/-- All two-colour tables are retained as uniform tables by preservation
    of the uniformity of arbitrary typed words. -/
theorem keepsUniform_pairs {f g : Operation X 3} (h : KeepsUniform (A := A) f g)
    (hu : ∀ p : Word A, UniformPair p f) : ∀ p : Word A, UniformPair p g := by
  intro p
  exact (pair_uniform_iff p g).mpr (fun b => h _ ((pair_uniform_iff p f).mp (hu p) b))

/-- A majority target can promote any selected ternary word. -/
theorem majority_step [Finite S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (q : Word A) (W : FineWord A 3)
    {f : Operation X 3} (hf : ListPreserving A f) (hu : ∀ p : Word A, UniformPair p f)
    (hq : Reads q f majority) : ∃ g : Operation X 3, ListPreserving A g ∧ Reads q g majority ∧
      (∀ p : Word A, UniformPair p g) ∧ KeepsUniform (A := A) f g ∧ Uniform W g := by
  rcases reduce_or_agrees (full_edge_transitive hh) q W hf hu majority majority_idempotent majority_selfDual hq with h | ha
  · exact h
  · obtain ⟨g,hg,hkeep,hr,hw⟩ := majority_word hh W hf hu ha
    exact ⟨g,hg,hr q hq,keepsUniform_pairs hkeep hu,hkeep,hw⟩

/-- Promote a finite list of words without undoing any earlier promotion. -/
theorem majority_family [Finite S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (q : Word A) (Ws : List (FineWord A 3))
    {f : Operation X 3} (hf : ListPreserving A f) (hu : ∀ p : Word A, UniformPair p f)
    (hq : Reads q f majority) : ∃ g : Operation X 3, ListPreserving A g ∧ Reads q g majority ∧
      (∀ p : Word A, UniformPair p g) ∧ KeepsUniform (A := A) f g ∧ ∀ W ∈ Ws, Uniform W g := by
  induction Ws generalizing f with
  | nil => exact ⟨f,hf,hq,hu,KeepsUniform.refl f,by simp⟩
  | cons W Ws ih =>
    obtain ⟨g,hg,hqg,hug,hkeep,hWs⟩ := ih hf hu hq
    obtain ⟨j,hj,hqj,huj,hkeep',hW⟩ := majority_step hh q W hg hug hqg
    refine ⟨j,hj,hqj,huj,hkeep.trans hkeep',?_⟩
    intro V hV
    rcases List.mem_cons.mp hV with rfl | hV
    · exact hW
    · exact hkeep' V (hWs V hV)

/-- The whole majority branch: one actual globally canonical operation
    retains the target majority table on every real representative. -/
theorem majority_global [Finite S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (q : Word A)
    {f : Operation X 3} (hf : ListPreserving A f) (hu : ∀ p : Word A, UniformPair p f)
    (hq : Reads q f majority) : ∃ g : Operation X 3, ListPreserving A g ∧ Reads q g majority ∧
      ∀ W : FineWord A 3, Uniform W g := by
  classical
  let : Fintype (FineWord A 3) := Fintype.ofFinite _
  obtain ⟨g,hg,hqg,_,_,hWs⟩ := majority_family hh q (Finset.univ.toList) hf hu hq
  exact ⟨g,hg,hqg,fun W => hWs W (by simp)⟩

end
end NspFormalization.FineTableDistinctRepair
