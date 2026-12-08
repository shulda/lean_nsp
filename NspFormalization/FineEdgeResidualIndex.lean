import NspFormalization.FineEdgeIntersectionAlgebraicity
import NspFormalization.FineEdgeMatchedIndex
import NspFormalization.FineEdgeHiddenSliceIndex
import NspFormalization.FineOrbitPairedPackets
import NspFormalization.FineTableMinorityPromotion

namespace NspFormalization.FineEdgeResidualIndex
noncomputable section
open BinaryExtraction CutGeometry OrbitAvoidance CoordinateForest RootedMaps TopCuts
open FineOrbitIndex FineEdgeFiniteEndpoint FineEdgeIntersectionAlgebraicity
open NativeBottomFamily NativeSiteRecurrence FineTableRowAggregation FineTableMinorityGlobal
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : RecurrentRanks A)
include hn hh hno hre

/-- The nonmatching case reduces to an actual mixed fixer at a single
    algebraic higher cut value. -/
theorem nonread_index {s t : S} [Infinite (X s)] [Infinite (X t)]
    (x : X s) (y : X t) (K H : Subgroup (Relabelling A))
    (hK : pairFix (A := A) x y ≤ K) (hKH : K ≤ H) (hfin : K.relIndex H ≠ 0)
    (hInf : Infinite ((sortAction A s).Orbit (asData K) x))
    (hfree : ∀ f : Hom (sortAction A t) ((chooseData s hh hno).index inferInstance).action,
      f y ≠ Quotient.mk (chooseData s hh hno).cut x) :
    ∃ n : Nat, K.relIndex H = 2 ^ n := by
  rcases reduce_one_slice hh hn hno x y K H hK (chooseData s hh hno) inferInstance hKH hfin hInf hfree with h | h
  · exact h
  obtain ⟨E,hE,hp,href,hstrict,halg,read⟩ := h
  have hmix : FineEdgeHiddenSliceIndex.mixedFix E hE x y ≤ K := by
    intro a ha
    exact (read a ((pointSubgroup_mem _ _ _).mp ha.2)).mpr
      (E.symm (Quotient.exact ((pointSubgroup_mem _ _ _).mp ha.1)))
  exact FineEdgeHiddenSliceIndex.algebraic_owner_index hn hh hno hre E hE x y href hstrict hp K H hmix hKH hfin halg

/-- All finite intermediate indices above the stabilizer of two actual
    real points are powers of two. This includes coinciding endpoints,
    finite sorts, and both matching and nonmatching bottom fibres. -/
theorem pair_twoIndex {s t : S} (x : X s) (y : X t) : TwoIndex (pairFix (A := A) x y) := by
  intro K H hK hKH hfin
  by_cases hx : Finite ((sortAction A s).Orbit (asData H) x)
  · exact one_finite_endpoint_power hn hh hno x y H (hK.trans hKH) hx K hK hKH hfin
  have hswap : pairFix (A := A) y x = pairFix (A := A) x y := inf_comm _ _
  by_cases hy : Finite ((sortAction A t).Orbit (asData H) y)
  · exact one_finite_endpoint_power hn hh hno y x H (hswap ▸ hK.trans hKH) hy K (hswap ▸ hK) hKH hfin
  have hs : Infinite (X s) := not_finite_iff_infinite.mp (fun h => hx (by let _ := h; exact Finite.of_injective Subtype.val Subtype.val_injective))
  have ht : Infinite (X t) := not_finite_iff_infinite.mp (fun h => hy (by let _ := h; exact Finite.of_injective Subtype.val Subtype.val_injective))
  let _ := hs
  let _ := ht
  have hxK : Infinite ((sortAction A s).Orbit (asData K) x) := not_finite_iff_infinite.mp (fun h =>
    hx ((FineEdgeAlgebraicSupport.alg_iff_finite_index (sortAction A s) hKH hfin x).mp h))
  have hyK : Infinite ((sortAction A t).Orbit (asData K) y) := not_finite_iff_infinite.mp (fun h =>
    hy ((FineEdgeAlgebraicSupport.alg_iff_finite_index (sortAction A t) hKH hfin y).mp h))
  let D := fun u => chooseData u hh hno
  by_cases hl : ∃ f : Hom (sortAction A t) ((D s).index hs).action, f y = Quotient.mk (D s).cut x
  · by_cases hr : ∃ k : Hom (sortAction A s) ((D t).index ht).action, k x = Quotient.mk (D t).cut y
    · obtain ⟨f,hf⟩ := hl
      obtain ⟨k,hk⟩ := hr
      let e : FineEdge (A := A) s t (A.colour s t x y) := ⟨(x,y),rfl⟩
      rcases FineEdgeMatchedIndex.matched_unary hn hh hno D hs ht e f k hf hk K hK hxK with h | h
      · exact unary_twoIndex hh hn hno x K H h hKH hfin
      · exact unary_twoIndex hh hn hno y K H h hKH hfin
    · exact nonread_index hn hh hno hre y x K H (hswap ▸ hK) hKH hfin hyK (fun f hf => hr ⟨f,hf⟩)
  · exact nonread_index hn hh hno hre x y K H hK hKH hfin hxK (fun f hf => hl ⟨f,hf⟩)

/-- The single-edge condition of the independent word-space argument. -/
theorem native_powerTwoEdges : PowerTwoEdges A := by
  intro W _ _ i e
  rw [pairFix_edge]
  exact pair_twoIndex hn hh hno hre e.val.1 e.val.2

/-- Every finite refinement of an invariant edge equivalence has
    power-of-two index. -/
theorem native_powerTwoEdgeRelations : PowerTwoEdgeRelations A := by
  intro W _ _ i E D hE hD href e hf
  exact power_of_twoIndex (edgeAction W i) (edge_transitive (full_edge_transitive hh) W i) e
    (by rw [pairFix_edge]; exact pair_twoIndex hn hh hno hre e.val.1 e.val.2) D E hD hE href hf

/-- The independent product argument gives the required word-space index. -/
theorem native_powerTwoWords : PowerTwoWords A :=
  powerTwoWords_of_edges (full_edge_transitive hh) (native_powerTwoEdges hn hh hno hre)

/-- Native canonical promotion on every realized two-colour word. The
    finite-partition and refinement-index premises are now theorems. -/
theorem native_canonical_promotion (p : Word A) (hp : Nonempty (Test p)) :
    FineTableMinorityPromotion.CanonicalPromoted p :=
  FineTableMinorityPromotion.native_canonical_promotion hh hno hn hre
    (FineOrbitPairedPackets.native_noFiniteWords hn hh hno)
    (native_powerTwoWords hn hh hno hre) p hp

end
end NspFormalization.FineEdgeResidualIndex
