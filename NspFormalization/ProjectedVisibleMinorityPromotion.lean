import NspFormalization.ProjectedVisibleArbitraryCopies
import NspFormalization.FineTableWNUBridge
import NspFormalization.FineOrbitFinitePartitions

set_option maxHeartbeats 1600000

namespace NspFormalization.ProjectedVisibleMinorityPromotion
noncomputable section
open BinaryExtraction FinitaryImplications FinitarySiteTransport RelativeOperations
open TernaryObstructionTransport BooleanTerms FineTableMinors FineTableRowAggregation
open FineTableBinaryPromotion FineTableMajorityAggregation FineTableMinorityThreeOutput
open FineTableMinorityRealRows FineTableMinorityGlobal
open AgeExtensionSchedule HierarchicalCopiedAge HierarchicalRankCoverage Cslib.Complexity
open SafeBandProjectedAge (Scheme Copy copyLanguage copy_finite projected_finite)
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J}
variable {normal : ∀ J : S → Type v, TriangleNormal A J}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable {n : (allHierarchy hom normal nonhard).Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable (ha : ExactAge (allHierarchy hom normal nonhard) P M)

/-- The selected word only contains visible colours of the original palette. -/
def VisibleWord {m : Nat} (W : FineWord M.palette m) : Prop :=
  ∀ i, ∃ a : A.Colour W.s.1 W.t.1, W.letters i = Sum.inl a

include ha in
/-- Three distinct realized visible letters force both original sorts to be infinite. -/
theorem original_infinite (W : FineWord M.palette 3) (hv : VisibleWord P M W)
    (hd : Function.Injective W.letters) (r : Row W) :
    Infinite (X W.s.1) ∧ Infinite (X W.t.1) := by
  have hs (i : Fin 3) : ∃ p : ProjectedComparisonMasks.Site (allHierarchy hom normal nonhard) P W.s W.t,
      p.label = W.letters i := by
    obtain ⟨a,he⟩ := hv i
    obtain ⟨p,hp⟩ := ProjectedComparisonMasks.site_of_label (allHierarchy hom normal nonhard) P M ha
      (r.val i).1 (r.val i).2 ((r.property i).trans he)
    exact ⟨p,hp.trans he.symm⟩
  choose p hp using hs
  let V : FineWord A 3 := ⟨W.s.1,W.t.1,fun i => A.colour W.s.1 W.t.1 (p i).left (p i).right⟩
  have hi : Function.Injective V.letters := by
    intro i j h
    apply hd
    exact (hp i).symm.trans ((congrArg Sum.inl h).trans (hp j))
  let seed : Row V := ⟨fun i => ((p i).left,(p i).right),fun _ => rfl⟩
  exact FineOrbitFinitePartitions.word_infinite_sorts hom nonhard V hi seed

local instance finiteCopies : Finite (Copy P) := copy_finite P
local instance finiteColours (c d : Copy P) : Finite (M.palette.Colour c d) := projected_finite c.1 d.1
variable [∀ c, Countable (M.Point c)]
variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)

include ha homM in
/-- The actual tie-permutation argument on a single visible word, using the
    finite-refinement theorem on that word rather than on hidden words. -/
theorem three_constant (W : FineWord M.palette 3) (hv : VisibleWord P M W)
    (f : Operation M.Point 3) (hf : ListPreserving M.palette f)
    (hd : Function.Injective W.letters) (ag : Agrees W f minority) (h3 : ThreeOutputs W f) :
    ∃ g : Operation M.Point 3, ListPreserving M.palette g ∧ Keeps (A := M.palette) f g ∧ Uniform W g := by
  have ht := full_edge_transitive homM
  obtain ⟨x,_⟩ := h3 0
  let hflex := FineTableMinorityPromotion.flexible ht W hf hd ag h3
  let hm := FineTableMinorityPromotion.moves ht W f
  let E := MinorityTiePermutations.tieSetoid (RealRows W f)
  let D := MinorityTiePermutations.identitySetoid (RealRows W f)
  have hE : FineTableAffineFibres.Invariant (move W) E := by
    intro a y z he
    exact (MinorityTiePermutations.tie_invariant hm a y z).mpr he
  have hD : FineTableAffineFibres.Invariant (move W) D := by
    intro a y z he
    exact (MinorityTiePermutations.identity_invariant hm a y z).mpr he
  have hsub : ∀ y z, D.r y z → E.r y z := fun _ _ e => MinorityTiePermutations.identity_refines e
  have hfin : Finite (Quotient (refinementClass E D x)) := by
    exact Finite.of_injective (MinorityTiePermutations.quotientEquiv hflex hm x)
      (MinorityTiePermutations.quotientEquiv hflex hm x).injective
  obtain ⟨k,hk⟩ := ProjectedVisibleArbitraryCopies.visible_word_finite_refinement P M W ha homM hv
    E D hE hD hsub x hfin
  obtain ⟨c,hc⟩ := MinorityTiePermutations.constant_feasible hflex hm x k hk
  obtain ⟨g,hg,hkeep,hval⟩ := compact_constant homM W f c hc
  exact ⟨g,hg,hkeep,hval.uniform⟩

include ha homM in
/-- Promote an actual visible word while retaining every previously uniform
    ambient word and the target minority table. -/
theorem minority_step (q : Word M.palette) (W : FineWord M.palette 3) (hv : VisibleWord P M W)
    {f : Operation M.Point 3} (hf : ListPreserving M.palette f)
    (hu : ∀ p : Word M.palette, UniformPair p f) (hq : Reads q f minority) :
    ∃ g : Operation M.Point 3, ListPreserving M.palette g ∧ Reads q g minority ∧
      (∀ p : Word M.palette, UniformPair p g) ∧ KeepsUniform (A := M.palette) f g ∧ Uniform W g := by
  classical
  by_cases hw : Uniform W f
  · exact ⟨f,hf,hq,hu,KeepsUniform.refl f,hw⟩
  by_cases hd : Function.Injective W.letters
  · have hrow : Nonempty (Row W) := by
      by_contra he
      exact hw (fun r _ => (he ⟨r⟩).elim)
    obtain ⟨r⟩ := hrow
    have hinf := original_infinite P M ha W hv hd r
    have hn := ProjectedVisibleArbitraryCopies.visible_word_no_finite_partition P M W ha homM hv hinf.1 hinf.2
    have ht := full_edge_transitive homM
    rcases FineTableDistinctRepair.reduce_or_agrees ht q W hf hu minority
      minority_idempotent minority_selfDual hq with h | ag
    · exact h
    · rcases uniform_or_three_output ht W hf hu ag hd hn with h | h
      · exact (hw h).elim
      obtain ⟨F,hF,hkeep,hrule,h3⟩ := h
      have haF : Agrees W F minority := fun i j ne => hrule _ (ag i j ne)
      obtain ⟨g,hg,hkg,hW⟩ := three_constant P M ha homM W hv F hF hd haF h3
      have hkeep' : KeepsUniform (A := M.palette) F g := fun V hV => hkg.uniform V hV
      have keep := hkeep.trans hkeep'
      exact ⟨g,hg,keeps_pair_reads hkg q minority (hrule q hq),
        FineTableDistinctRepair.keepsUniform_pairs keep hu,keep,hW⟩
  · exact (hw (two_word_uniform hf hu W (not_injective_two W hd))).elim

include ha homM in
/-- Iterate only the selected visible words. The operation stays in the full
    ambient list clone, so no triangle tests are lost by the restriction. -/
theorem minority_family (q : Word M.palette) (Ws : List (FineWord M.palette 3))
    (hWs : ∀ W ∈ Ws, VisibleWord P M W)
    {f : Operation M.Point 3} (hf : ListPreserving M.palette f)
    (hu : ∀ p : Word M.palette, UniformPair p f) (hq : Reads q f minority) :
    ∃ g : Operation M.Point 3, ListPreserving M.palette g ∧ Reads q g minority ∧
      (∀ p : Word M.palette, UniformPair p g) ∧ KeepsUniform (A := M.palette) f g ∧
      ∀ W ∈ Ws, Uniform W g := by
  induction Ws generalizing f with
  | nil => exact ⟨f,hf,hq,hu,KeepsUniform.refl f,by simp⟩
  | cons W Ws ih =>
    obtain ⟨g,hg,hqg,hug,hkeep,hprev⟩ := ih (fun V hV => hWs V (List.mem_cons_of_mem _ hV)) hf hu hq
    obtain ⟨j,hj,hqj,huj,hkeep',hW⟩ := minority_step P M ha homM q W (hWs W (by simp)) hg hug hqg
    refine ⟨j,hj,hqj,huj,hkeep.trans hkeep',?_⟩
    intro V hV
    rcases List.mem_cons.mp hV with rfl | hV
    · exact hW
    · exact hkeep' V (hprev V hV)

include ha homM in
/-- Simultaneous canonicality on every visible ternary word, with the
    designated minority rule retained in the ambient clone. -/
theorem minority_global (q : Word M.palette) {f : Operation M.Point 3}
    (hf : ListPreserving M.palette f) (hu : ∀ p : Word M.palette, UniformPair p f)
    (hq : Reads q f minority) :
    ∃ g : Operation M.Point 3, ListPreserving M.palette g ∧ Reads q g minority ∧
      ∀ W : FineWord M.palette 3, VisibleWord P M W → Uniform W g := by
  classical
  let : Fintype (FineWord M.palette 3) := Fintype.ofFinite _
  let Ws : Finset (FineWord M.palette 3) := Finset.univ.filter (VisibleWord P M)
  have hWs (W : FineWord M.palette 3) (hW : W ∈ Ws.toList) : VisibleWord P M W :=
    (Finset.mem_filter.mp (Finset.mem_toList.mp hW)).2
  obtain ⟨g,hg,hqg,_,_,hw⟩ := minority_family P M ha homM q Ws.toList hWs hf hu hq
  exact ⟨g,hg,hqg,fun W h => hw W (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))⟩

include ha homM in
/-- Starting with a cyclic table on a realized pair, obtain a ternary
    ambient polymorphism canonical on all visible words and retaining a
    cyclic Boolean rule on the target. No global projected normality is used. -/
theorem visible_ternary_of_cyclic (q : Word M.palette) (hq : Nonempty (Test q))
    (hc : RelativeNativeTransport.CyclicTable (unrestrictedClone M.palette) q) :
    ∃ g : Operation M.Point 3, ListPreserving M.palette g ∧
      (∀ W : FineWord M.palette 3, VisibleWord P M W → Uniform W g) ∧
      ∃ b : Op (Fin 3), Cyclic b ∧ Reads q g b := by
  rcases promote_cyclic homM q hq hc with ⟨f,hf,hcan,hr⟩ | ⟨f,hf,hr,hu,_⟩
  · let g := FineTableWNUBridge.ternarize f
    have hcan' := FineTableWNUBridge.ternarize_canonical (FineTableWNUBridge.canonical_binary hf hcan)
    refine ⟨g,FineTableWNUBridge.ternarize_preserves hf,fun W _ r s => ?_,?_⟩
    · exact hcan' W.s W.t r.val s.val (fun i => (r.property i).trans (s.property i).symm)
    · rcases hr with hm | hm
      · have h := FineTableWNUBridge.ternarize_reads hf hm
        rw [FineTableWNUBridge.fold_and] at h
        exact ⟨meet3,meet3_cyclic,h⟩
      · have h := FineTableWNUBridge.ternarize_reads hf hm
        rw [FineTableWNUBridge.fold_or] at h
        exact ⟨join3,join3_cyclic,h⟩
  · rcases hr with hm | hm
    · obtain ⟨g,hg,hread,hW⟩ := FineTableDistinctRepair.majority_global homM q hf hu hm
      exact ⟨g,hg,fun W _ => hW W,majority,majority_cyclic,hread⟩
    · obtain ⟨g,hg,hread,hW⟩ := minority_global P M ha homM q hf hu hm
      exact ⟨g,hg,hW,minority,minority_cyclic,hread⟩

end
end NspFormalization.ProjectedVisibleMinorityPromotion
