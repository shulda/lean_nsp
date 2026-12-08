import NspFormalization.FineTableRowAggregation
import NspFormalization.FineTableMinors
import NspFormalization.RecurrentPairTables
import NspFormalization.SimultaneousBooleanTerms

namespace NspFormalization.FineTableBinaryPromotion
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open TernaryObstructionTransport BooleanTerms FineTableMinors FineTableRowAggregation
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

/-- The two formulations of uniformity have exactly the same real tests. -/
theorem pair_uniform_iff (p : Word A) {n : Nat} (f : Operation X n) :
    UniformPair p f ↔ ∀ b : Fin n → Bool, Uniform (bitWord p b) f := by
  constructor
  · intro h b r s
    exact h (bitDomain p b r) (bitDomain p b s) (fun i =>
      (congrFun (bitDomain_states p b r) i).trans (congrFun (bitDomain_states p b s) i).symm)
  · intro h xs ys he
    let b : Fin n → Bool := fun i => state (xs i)
    let r : Row (bitWord p b) := bitRow p xs
    let s : Row (bitWord p b) := ⟨fun i => (ys i).val,fun i =>
      (bitColour_state p (ys i)).trans (congrArg (bitColour p) (he i).symm)⟩
    exact h b r s

theorem keeps_pair_uniform {n : Nat} {f g : Operation X n} (h : Keeps (A := A) f g)
    (p : Word A) (hu : UniformPair p f) : UniformPair p g :=
  (pair_uniform_iff p g).mpr (fun b => h.uniform _ ((pair_uniform_iff p f).mp hu b))

/-- Retaining all constant word values retains an entire designated table. -/
theorem keeps_pair_reads {n : Nat} {f g : Operation X n} (h : Keeps (A := A) f g)
    (p : Word A) (w : Op (Fin n)) (hr : Reads p f w) : Reads p g w := by
  intro xs
  let b : Fin n → Bool := fun i => state (xs i)
  have hv : Value (bitWord p b) f (bitColour p (w b)) := by
    intro r
    have e := hr (bitDomain p b r)
    rw [bitDomain_states] at e
    exact e
  exact h _ _ hv (bitRow p xs)

/-- No hypothesis about an unrealized colour is needed for uniformity. -/
theorem unrealized_uniform (p : Word A) (hp : ¬ Nonempty (Test p))
    {n : Nat} {f : Operation X n} (hf : ListPreserving A f) : UniformPair p f := by
  have same (x y : Domain p) : state x = state y := by
    cases hx : state x <;> cases hy : state y
    · rfl
    · exact (hp ⟨⟨x.val,y.val,(state_false x).mp hx,(state_true y).mp hy⟩⟩).elim
    · exact (hp ⟨⟨y.val,x.val,(state_false y).mp hy,(state_true x).mp hx⟩⟩).elim
    · rfl
  intro xs ys _
  obtain ⟨i,hi⟩ := edgeOp_colour hf (fun i => (xs i).val)
  obtain ⟨j,hj⟩ := edgeOp_colour hf (fun j => (ys j).val)
  exact hi.trans (((state_eq _ _).mp (same (xs i) (ys j))).trans hj.symm)

theorem finite_pairs [Finite S] [∀ s t, Finite (A.Colour s t)] : Finite (Word A) := by
  let enc (p : Word A) : Σ s : S, Σ t : S, A.Colour s t × A.Colour s t :=
    ⟨p.s,p.t,p.first,p.second⟩
  apply Finite.of_injective enc
  intro ⟨s,t,a,b,hab⟩ ⟨s',t',a',b',hab'⟩ h
  have hs : s = s' := congrArg Sigma.fst h
  subst s'
  have hh : (⟨t,a,b⟩ : Σ t : S, A.Colour s t × A.Colour s t) = ⟨t',a',b'⟩ :=
    eq_of_heq (Sigma.mk.inj h).2
  have ht : t = t' := congrArg Sigma.fst hh
  subst t'
  have he : (a,b) = (a',b') := eq_of_heq (Sigma.mk.inj hh).2
  cases he
  rfl

/-- First the rigid pairs, then the nonrigid words. The designated
    self-dual table is retained exactly throughout both stages. -/
theorem all_pair_uniform [Finite S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (q : Word A)
    {f : Operation X 3} (hf : ListPreserving A f) (w : Op (Fin 3))
    (hi : Idempotent w) (hd : SelfDual w) (hq : Reads q f w) :
    ∃ g : Operation X 3, ListPreserving A g ∧ Reads q g w ∧ ∀ p : Word A, UniformPair p g := by
  classical
  let : Finite (Word A) := finite_pairs
  let : Fintype (Word A) := Fintype.ofFinite _
  let R : Finset (Word A) := Finset.univ.filter (fun p => Nonempty (Test p) ∧
    ¬ RelativeNativeTransport.MixedConstant (unrestrictedClone A) p)
  let N : Finset (Word A) := Finset.univ.filter (fun p => RelativeNativeTransport.MixedConstant (unrestrictedClone A) p)
  have hR (p : Word A) (hp : p ∈ R.toList) : Nonempty (Test p) ∧
      ¬ RelativeNativeTransport.MixedConstant (unrestrictedClone A) p :=
    (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
  have hN (p : Word A) (hp : p ∈ N.toList) : RelativeNativeTransport.MixedConstant (unrestrictedClone A) p :=
    (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
  obtain ⟨f',hf',hq',hu,_⟩ := rigid_family hh R.toList hR hf w hi hd hq
  obtain ⟨g,hg,hk,hn⟩ := nonrigid_family hh N.toList hN hf'
  refine ⟨g,hg,keeps_pair_reads hk q w hq',?_⟩
  intro p
  by_cases hm : RelativeNativeTransport.MixedConstant (unrestrictedClone A) p
  · exact (pair_uniform_iff p g).mpr (hn p (by simp [N,hm]))
  by_cases hp : Nonempty (Test p)
  · exact keeps_pair_uniform hk p (hu p (by simp [R,hp,hm]))
  · exact unrealized_uniform p hp hg

/-- A word uses at most two letters in its actual typed palette. -/
def AtMostTwo {n : Nat} (W : FineWord A n) : Prop :=
  ∃ a b : A.Colour W.s W.t, ∀ i, W.letters i = a ∨ W.letters i = b

/-- Uniform pair tables also handle every one-letter word and hence
    all words with at most two distinct letters. -/
theorem two_word_uniform {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (hu : ∀ p : Word A, UniformPair p f) (W : FineWord A n) (hw : AtMostTwo W) : Uniform W f := by
  obtain ⟨a,b,hab⟩ := hw
  by_cases he : a = b
  · apply Value.uniform (c := a)
    intro r
    obtain ⟨i,hi⟩ := eval_letter W hf r
    exact hi.trans ((hab i).elim id (fun e => e.trans he.symm))
  let p : Word A := ⟨W.s,W.t,a,b,he⟩
  let ds (r : Row W) (i : Fin n) : Domain p := ⟨r.val i,
    (hab i).elim (fun e => Or.inl ((r.property i).trans e)) (fun e => Or.inr ((r.property i).trans e))⟩
  intro r s
  exact hu p (ds r) (ds s) (fun i => (state_eq _ _).mpr ((r.property i).trans (s.property i).symm))

theorem all_two_words [Finite S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (q : Word A)
    {f : Operation X 3} (hf : ListPreserving A f) (w : Op (Fin 3))
    (hi : Idempotent w) (hd : SelfDual w) (hq : Reads q f w) :
    ∃ g : Operation X 3, ListPreserving A g ∧ Reads q g w ∧ (∀ p : Word A, UniformPair p g) ∧
      ∀ W : FineWord A 3, AtMostTwo W → Uniform W g := by
  obtain ⟨g,hg,hr,hu⟩ := all_pair_uniform hh q hf w hi hd hq
  exact ⟨g,hg,hr,hu,two_word_uniform hg hu⟩

/-- The outcome of the first promotion stage: a globally canonical
    binary semilattice on the target, or a majority/minority whose
    two-letter words are all uniform in the full fine palette. -/
def Promoted (p : Word A) : Prop :=
  (∃ f : Operation X 2, ListPreserving A f ∧ CanonicalBinary (A := A) f ∧
    (Reads p f (fun x => x 0 && x 1) ∨ Reads p f (fun x => x 0 || x 1))) ∨
  (∃ f : Operation X 3, ListPreserving A f ∧ (Reads p f majority ∨ Reads p f minority) ∧
    (∀ q : Word A, UniformPair q f) ∧ ∀ W : FineWord A 3, AtMostTwo W → Uniform W f)

theorem promote_cyclic [Finite S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (p : Word A)
    (hp : Nonempty (Test p)) (hc : RelativeNativeTransport.CyclicTable (unrestrictedClone A) p) :
    Promoted p := by
  obtain ⟨f,hf,w,hi,hcy,ht⟩ := hc
  have hr := reads_of_native p hf ht
  obtain ⟨k,rfl⟩ := SimultaneousBooleanTerms.cyclic_kind w hi hcy
  cases k with
  | meet => exact Or.inl (semilattice_promotion hh hp hf meet3 hr (Or.inl rfl))
  | join => exact Or.inl (semilattice_promotion hh hp hf join3 hr (Or.inr rfl))
  | maj =>
    obtain ⟨g,hg,hr,hu,hW⟩ := all_two_words hh p hf majority majority_idempotent majority_selfDual hr
    exact Or.inr ⟨g,hg,Or.inl hr,hu,hW⟩
  | min =>
    obtain ⟨g,hg,hr,hu,hW⟩ := all_two_words hh p hf minority minority_idempotent minority_selfDual hr
    exact Or.inr ⟨g,hg,Or.inr hr,hu,hW⟩

end
end NspFormalization.FineTableBinaryPromotion

namespace NspFormalization.FineTableBinaryPromotion
noncomputable section
open BinaryExtraction NativeSiteRecurrence Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]

/-- Native first-stage promotion from the original recurrent normal NSP
    hypotheses, with no supplied cyclic or selector table. -/
theorem native_promotion (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hn : ∀ L : S → Type v, TriangleNormal A L) (hre : RecurrentRanks A)
    (p : Word A) (hp : Nonempty (Test p)) : Promoted p :=
  promote_cyclic hh p hp (RecurrentPairTables.all_pairs hh hno hn hre p hp)

end
end NspFormalization.FineTableBinaryPromotion
