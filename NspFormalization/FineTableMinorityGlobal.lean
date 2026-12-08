import NspFormalization.FineTableDistinctRepair
import NspFormalization.FineTableMinorityThreeOutput
import NspFormalization.MinorityTiePermutations

namespace NspFormalization.FineTableMinorityGlobal
noncomputable section
open BinaryExtraction FinitaryImplications FinitarySiteTransport RelativeOperations
open TernaryObstructionTransport BooleanTerms FineTableMinors FineTableRowAggregation
open FineTableBinaryPromotion FineTableMajorityAggregation FineTableMinorityThreeOutput
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

/-- The finite-quotient premise is restricted to realized three-letter words. -/
def NoFiniteWords (A : Palette S X) : Prop :=
  ∀ W : FineWord A 3, Function.Injective W.letters → Nonempty (Row W) →
    FineTableAffineFibres.NoFinitePartition (move W)

/-- The factor in an independent fine-word test space. -/
abbrev FineEdge (s t : S) (c : A.Colour s t) := {e : Edge X s t // colour A e = c}

def moveEdge {s t : S} {c : A.Colour s t} (a : Relabelling A) (e : FineEdge s t c) :
    FineEdge s t c := ⟨mapEdge a e.val,(colour_mapEdge _ _).trans e.property⟩

/-- Factorwise finite-partition exclusion suffices for the first geometric premise. -/
def NoFiniteEdges (A : Palette S X) : Prop :=
  ∀ W : FineWord A 3, Function.Injective W.letters → Nonempty (Row W) →
    ∀ i : Fin 3, FineTableAffineFibres.NoFinitePartition (moveEdge (A := A) (c := W.letters i))

def edgeAt (W : FineWord A 3) (r : Row W) (i : Fin 3) : FineEdge W.s W.t (W.letters i) :=
  ⟨r.val i,r.property i⟩

def replaceEdge (W : FineWord A 3) (r : Row W) (i : Fin 3)
    (e : FineEdge W.s W.t (W.letters i)) : Row W :=
  ⟨fun j => if j = i then e.val else r.val j,by
    intro j
    by_cases he : j = i
    · subst j; simpa using e.property
    · simpa [he] using r.property j⟩

theorem replaceEdge_self (W : FineWord A 3) (r : Row W) (i : Fin 3) :
    replaceEdge W r i (edgeAt W r i) = r := by
  apply Subtype.ext
  funext j
  by_cases he : j = i
  · subst j; simp [replaceEdge,edgeAt]
  · simp [replaceEdge,he]

theorem replaceEdge_move (W : FineWord A 3) (r : Row W) (i : Fin 3)
    (a : Relabelling A) (e : FineEdge W.s W.t (W.letters i)) :
    replaceEdge W r i (moveEdge a e) =
      move W (fun j => if j = i then a else Relabelling.id A) (replaceEdge W r i e) := by
  apply Subtype.ext
  funext j
  by_cases he : j = i
  · subst j; simp [replaceEdge,moveEdge,move]
  · simp [replaceEdge,move,he,mapEdge,Relabelling.id]

/-- Restrict any finite invariant partition to one actual coordinate slice.
    Its quotient injects into the original finite quotient. -/
theorem finite_slice_trivial (W : FineWord A 3)
    (E : Setoid (Row W)) (hE : FineTableAffineFibres.Invariant (move W) E)
    [Finite (Quotient E)] (r : Row W) (i : Fin 3)
    (h : FineTableAffineFibres.NoFinitePartition (moveEdge (A := A) (c := W.letters i)))
    (e d : FineEdge W.s W.t (W.letters i)) :
    E.r (replaceEdge W r i e) (replaceEdge W r i d) := by
  let D := Setoid.comap (replaceEdge W r i) E
  have inv : FineTableAffineFibres.Invariant (moveEdge (A := A) (c := W.letters i)) D := by
    intro a y z he
    change E.r (replaceEdge W r i (moveEdge a y)) (replaceEdge W r i (moveEdge a z))
    rw [replaceEdge_move,replaceEdge_move]
    exact hE _ _ _ he
  let q : Quotient D → Quotient E := Quotient.lift (fun y => Quotient.mk E (replaceEdge W r i y))
    (fun _ _ he => Quotient.sound he)
  have inj : Function.Injective q := by
    intro y z he
    induction y using Quotient.inductionOn with
    | _ y =>
      induction z using Quotient.inductionOn with
      | _ z =>
        change Quotient.mk E (replaceEdge W r i y) = Quotient.mk E (replaceEdge W r i z) at he
        exact Quotient.sound (Quotient.exact (s := E) he)
  exact h D inv (Finite.of_injective q inj) e d

theorem noFiniteWords_of_edges (h : NoFiniteEdges A) : NoFiniteWords A := by
  intro W hd hr E hE hfin r s
  let : Finite (Quotient E) := hfin
  let r0 := replaceEdge W r 0 (edgeAt W s 0)
  let r1 := replaceEdge W r0 1 (edgeAt W s 1)
  let r2 := replaceEdge W r1 2 (edgeAt W s 2)
  have step (x : Row W) (i : Fin 3) : E.r x (replaceEdge W x i (edgeAt W s i)) := by
    have he := finite_slice_trivial W E hE x i (h W hd hr i) (edgeAt W x i) (edgeAt W s i)
    rwa [replaceEdge_self] at he
  have endeq : r2 = s := by
    apply Subtype.ext
    funext j
    rcases fin3_cases j with rfl | rfl | rfl <;> simp [r0,r1,r2,replaceEdge,edgeAt]
  rw [← endeq]
  exact E.iseqv.trans (step r 0) (E.iseqv.trans (step r0 1) (step r1 2))

/-- The actual refinement relation inside one class of a coarser relation. -/
def refinementClass {I : Type u} (E D : Setoid I) (x : I) : Setoid {y : I // E.r x y} :=
  Setoid.comap Subtype.val D

/-- The geometric index premise, stated on actual independent fine-word moves. -/
def PowerTwoWords (A : Palette S X) : Prop :=
  ∀ W : FineWord A 3, Function.Injective W.letters →
    ∀ E D : Setoid (Row W),
      FineTableAffineFibres.Invariant (move W) E →
      FineTableAffineFibres.Invariant (move W) D →
      (∀ x y, D.r x y → E.r x y) →
      ∀ x : Row W, Finite (Quotient (refinementClass E D x)) →
        ∃ n : Nat, Nat.card (Quotient (refinementClass E D x)) = 2 ^ n

/-- The exact identity refinement of the native tie equivalence is a finite
    refinement of invariant equivalences; its index is therefore covered by
    the geometric power-of-two premise. -/
theorem tie_index (hp : PowerTwoWords A) (W : FineWord A 3)
    (hd : Function.Injective W.letters) (R : Set (Row W → Fin 3))
    (act : (Fin 3 → Relabelling A) → Row W ≃ Row W)
    (hact : ∀ a x, act a x = move W a x)
    (h : MinorityProjectionClassification.Flexible R)
    (hm : MinorityTiePermutations.Moves R act) (x : Row W) :
    ∃ n : Nat, Nat.card (Quotient (MinorityTiePermutations.identityOnTied R x)) = 2 ^ n := by
  let E := MinorityTiePermutations.tieSetoid R
  let D := MinorityTiePermutations.identitySetoid R
  have hE : FineTableAffineFibres.Invariant (move W) E := by
    intro a y z he
    rw [← hact a y, ← hact a z]
    exact (MinorityTiePermutations.tie_invariant hm a y z).mpr he
  have hD : FineTableAffineFibres.Invariant (move W) D := by
    intro a y z he
    rw [← hact a y, ← hact a z]
    exact (MinorityTiePermutations.identity_invariant hm a y z).mpr he
  have hsub : ∀ y z, D.r y z → E.r y z := fun _ _ e => MinorityTiePermutations.identity_refines e
  have hfin : Finite (Quotient (refinementClass E D x)) := by
    exact Finite.of_injective (MinorityTiePermutations.quotientEquiv h hm x) (MinorityTiePermutations.quotientEquiv h hm x).injective
  exact hp W hd E D hE hD hsub x hfin

/-- Interface to the final three-output constant-row construction. -/
def ThreeConstant (A : Palette S X) : Prop :=
  ∀ (W : FineWord A 3) (f : Operation X 3), ListPreserving A f →
    Function.Injective W.letters → Agrees W f minority → ThreeOutputs W f →
    ∃ g : Operation X 3, ListPreserving A g ∧ Keeps (A := A) f g ∧ Uniform W g

theorem not_injective_two (W : FineWord A 3) (h : ¬ Function.Injective W.letters) :
    AtMostTwo W := by
  classical
  by_cases h01 : W.letters 0 = W.letters 1
  · refine ⟨W.letters 0,W.letters 2,fun i => ?_⟩
    rcases fin3_cases i with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl h01.symm
    · exact Or.inr rfl
  by_cases h02 : W.letters 0 = W.letters 2
  · refine ⟨W.letters 0,W.letters 1,fun i => ?_⟩
    rcases fin3_cases i with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl h02.symm
  by_cases h12 : W.letters 1 = W.letters 2
  · refine ⟨W.letters 0,W.letters 1,fun i => ?_⟩
    rcases fin3_cases i with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr h12.symm
  exfalso
  apply h
  intro i j he
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    first | rfl | exact (h01 he).elim | exact (h01 he.symm).elim |
      exact (h02 he).elim | exact (h02 he.symm).elim |
      exact (h12 he).elim | exact (h12 he.symm).elim

/-- Promote one selected word while retaining the target and previous uniformity. -/
theorem minority_step (ht : (full A).EdgeTransitive) (hn : NoFiniteWords A)
    (hc : ThreeConstant A) (q : Word A) (W : FineWord A 3)
    {f : Operation X 3} (hf : ListPreserving A f) (hu : ∀ p : Word A, UniformPair p f)
    (hq : Reads q f minority) : ∃ g : Operation X 3, ListPreserving A g ∧ Reads q g minority ∧
      (∀ p : Word A, UniformPair p g) ∧ KeepsUniform (A := A) f g ∧ Uniform W g := by
  classical
  by_cases hw : Uniform W f
  · exact ⟨f,hf,hq,hu,KeepsUniform.refl f,hw⟩
  by_cases hd : Function.Injective W.letters
  · have hrow : Nonempty (Row W) := by
      by_contra he
      exact hw (fun r _ => (he ⟨r⟩).elim)
    rcases FineTableDistinctRepair.reduce_or_agrees ht q W hf hu minority
      minority_idempotent minority_selfDual hq with h | ha
    · exact h
    · rcases uniform_or_three_output ht W hf hu ha hd (hn W hd hrow) with h | h
      · exact (hw h).elim
      obtain ⟨F,hF,hkeep,hrule,h3⟩ := h
      have haF : Agrees W F minority := fun i j ne => hrule _ (ha i j ne)
      obtain ⟨g,hg,hkg,hW⟩ := hc W F hF hd haF h3
      have hkeep' : KeepsUniform (A := A) F g := fun V hV => hkg.uniform V hV
      have keep := hkeep.trans hkeep'
      exact ⟨g,hg,keeps_pair_reads hkg q minority (hrule q hq),
        FineTableDistinctRepair.keepsUniform_pairs keep hu,keep,hW⟩
  · exact (hw (two_word_uniform hf hu W (not_injective_two W hd))).elim

/-- Iterate over a finite list of actual words. -/
theorem minority_family (ht : (full A).EdgeTransitive) (hn : NoFiniteWords A)
    (hc : ThreeConstant A) (q : Word A) (Ws : List (FineWord A 3))
    {f : Operation X 3} (hf : ListPreserving A f) (hu : ∀ p : Word A, UniformPair p f)
    (hq : Reads q f minority) : ∃ g : Operation X 3, ListPreserving A g ∧ Reads q g minority ∧
      (∀ p : Word A, UniformPair p g) ∧ KeepsUniform (A := A) f g ∧ ∀ W ∈ Ws, Uniform W g := by
  induction Ws generalizing f with
  | nil => exact ⟨f,hf,hq,hu,KeepsUniform.refl f,by simp⟩
  | cons W Ws ih =>
    obtain ⟨g,hg,hqg,hug,hkeep,hWs⟩ := ih hf hu hq
    obtain ⟨j,hj,hqj,huj,hkeep',hW⟩ := minority_step ht hn hc q W hg hug hqg
    refine ⟨j,hj,hqj,huj,hkeep.trans hkeep',?_⟩
    intro V hV
    rcases List.mem_cons.mp hV with rfl | hV
    · exact hW
    · exact hkeep' V (hWs V hV)

/-- Simultaneous uniformity on all ternary words of the finite typed palette. -/
theorem minority_global [Finite S] [∀ s t, Finite (A.Colour s t)]
    (ht : (full A).EdgeTransitive) (hn : NoFiniteWords A) (hc : ThreeConstant A) (q : Word A)
    {f : Operation X 3} (hf : ListPreserving A f) (hu : ∀ p : Word A, UniformPair p f)
    (hq : Reads q f minority) : ∃ g : Operation X 3, ListPreserving A g ∧ Reads q g minority ∧
      ∀ W : FineWord A 3, Uniform W g := by
  classical
  let : Fintype (FineWord A 3) := Fintype.ofFinite _
  obtain ⟨g,hg,hqg,_,_,hWs⟩ := minority_family ht hn hc q (Finset.univ.toList) hf hu hq
  exact ⟨g,hg,hqg,fun W => hWs W (by simp)⟩

end
end NspFormalization.FineTableMinorityGlobal
