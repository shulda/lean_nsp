import NspFormalization.FineTableMinorityGlobal
import NspFormalization.FineTableMinorityRealRows

namespace NspFormalization.FineTableMinorityPromotion
noncomputable section
open BinaryExtraction FinitaryImplications FinitarySiteTransport RelativeOperations
open TernaryObstructionTransport BooleanTerms FineTableMinors FineTableRowAggregation
open FineTableBinaryPromotion FineTableMajorityAggregation FineTableMinorityThreeOutput
open FineTableMinorityRealRows FineTableMinorityGlobal
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

/-- The native three-valued row space satisfies the precise closure interface. -/
theorem flexible (ht : (full A).EdgeTransitive) (W : FineWord A 3)
    {f : Operation X 3} (hf : ListPreserving A f) (hd : Function.Injective W.letters)
    (ha : Agrees W f minority) (h3 : ThreeOutputs W f) :
    MinorityProjectionClassification.Flexible (RealRows W f) := by
  refine ⟨rows_nonempty W hf,rows_surj ht W hf hd h3,?_⟩
  intro r s t x c
  let rs : Fin 3 → {r // r ∈ RealRows W f} := Fin.cases r (Fin.cases s (fun _ => t))
  obtain ⟨z,hz,hx⟩ := rows_combine ht W hf ha hd h3 rs x c
  refine ⟨z,fun j => ⟨?_,?_,?_⟩,?_⟩
  · intro h
    exact hz j 0 1 2 (by decide) (by decide) (by decide) h
  · intro h
    exact hz j 0 2 1 (by decide) (by decide) (by decide) h
  · intro h
    exact hz j 1 2 0 (by decide) (by decide) (by decide) h
  · intro hrs hrt hst
    apply hx
    intro i j h
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first | rfl | exact (hrs h).elim | exact (hrs h.symm).elim |
        exact (hrt h).elim | exact (hrt h.symm).elim |
        exact (hst h).elim | exact (hst h.symm).elim

/-- All of the moves in the row-space argument are genuine relabellings. -/
theorem moves (ht : (full A).EdgeTransitive) (W : FineWord A 3) (f : Operation X 3) :
    MinorityTiePermutations.Moves (RealRows W f) (moveEquiv W) :=
  ⟨rows_moveEquiv W,rows_moveEquiv_inv W,moveEquiv_transitive ht W⟩

theorem three_constant [Finite S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (hp : PowerTwoWords A) :
    ThreeConstant A := by
  intro W f hf hd ha h3
  have ht := full_edge_transitive hh
  obtain ⟨x,_⟩ := h3 0
  let hflex := flexible ht W hf hd ha h3
  let hm := moves ht W f
  obtain ⟨n,hn⟩ := tie_index hp W hd (RealRows W f) (moveEquiv W) (fun _ _ => rfl) hflex hm x
  obtain ⟨c,hc⟩ := MinorityTiePermutations.constant_feasible hflex hm x n hn
  obtain ⟨g,hg,hkeep,hval⟩ := compact_constant hh W f c hc
  exact ⟨g,hg,hkeep,hval.uniform⟩

/-- Native global minority promotion conditional only on the two explicit
    geometric properties of independent fine-edge test spaces. -/
theorem minority_global_native [Finite S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (hn : NoFiniteWords A) (hp : PowerTwoWords A) (q : Word A)
    {f : Operation X 3} (hf : ListPreserving A f) (hu : ∀ p : Word A, UniformPair p f)
    (hq : Reads q f minority) : ∃ g : Operation X 3, ListPreserving A g ∧ Reads q g minority ∧
      ∀ W : FineWord A 3, Uniform W g :=
  minority_global (full_edge_transitive hh) hn (three_constant hh hp) q hf hu hq

/-- Canonical binary semilattice or canonical ternary majority/minority. -/
def CanonicalPromoted (p : Word A) : Prop :=
  (∃ f : Operation X 2, ListPreserving A f ∧ CanonicalBinary (A := A) f ∧
    (Reads p f (fun x => x 0 && x 1) ∨ Reads p f (fun x => x 0 || x 1))) ∨
  (∃ f : Operation X 3, ListPreserving A f ∧ (Reads p f majority ∨ Reads p f minority) ∧
    ∀ W : FineWord A 3, Uniform W f)

theorem finish_promotion [Finite S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (hn : NoFiniteWords A) (hp : PowerTwoWords A) (p : Word A) (h : Promoted p) :
    CanonicalPromoted p := by
  rcases h with hb | ⟨f,hf,hr,hu,_⟩
  · exact Or.inl hb
  · rcases hr with hm | hm
    · obtain ⟨g,hg,hq,hW⟩ := FineTableDistinctRepair.majority_global hh p hf hu hm
      exact Or.inr ⟨g,hg,Or.inl hq,hW⟩
    · obtain ⟨g,hg,hq,hW⟩ := minority_global_native hh hn hp p hf hu hm
      exact Or.inr ⟨g,hg,Or.inr hq,hW⟩

end
end NspFormalization.FineTableMinorityPromotion

namespace NspFormalization.FineTableMinorityPromotion
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open NativeSiteRecurrence Cslib.Complexity FineTableBinaryPromotion FineTableMinorityGlobal
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]

/-- The native first stage and both global ternary branches, with the
    two remaining geometric hypotheses exposed on actual word spaces. -/
theorem native_canonical_promotion (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hn : ∀ L : S → Type v, TriangleNormal A L) (hre : RecurrentRanks A)
    (hfinite : NoFiniteWords A) (hpow : PowerTwoWords A)
    (p : Word A) (hp : Nonempty (Test p)) : CanonicalPromoted p :=
  finish_promotion hh hfinite hpow p (native_promotion hh hno hn hre p hp)

end
end NspFormalization.FineTableMinorityPromotion
