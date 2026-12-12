import NspFormalization.FineEndpointIndexBounds
import NspFormalization.FineEdgeHiddenSliceIndex
import NspFormalization.FineEdgeIntersectionAlgebraicity
import NspFormalization.FineEdgeMatchedIndex

namespace NspFormalization.FineEdgeBoundedRefinement
noncomputable section
open BinaryExtraction CutGeometry OrbitAvoidance CoordinateForest RootedMaps TopCuts
open FineOrbitIndex FineEdgeFiniteEndpoint FineRootedRefinementIndex RootedSquares OrderPlacement RootedCuts
open NativeBottomFamily NativeSiteRecurrence FineTableRowAggregation FineTableMinorityGlobal
open HierarchicalBottomAlgebraicity HierarchicalBracketAvoidance FineEdgeHiddenSliceIndex
open FineEndpointIndexBounds Cslib.Complexity
universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : RecurrentRanks A)

section HiddenOwner

variable {s t : S} (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
variable (x : X s) (y : X t)
variable (href : Refines (chooseData s hh hno).cut E)
variable (hstrict : ¬ Refines E (chooseData s hh hno).cut)
variable [Infinite (X t)]

include hn hh hno hre href hstrict in
/-- Once a higher owner is fixed, only the other endpoint or its cut
    value can contribute to the index. -/
theorem fixed_owner_le_four (K H : Subgroup (Relabelling A)) (hK : mixedFix E hE x y ≤ K)
    (hKH : K ≤ H) (hHP : H ≤ ownerFix E hE x) (hfin : K.relIndex H ≠ 0) :
    K.relIndex H ≤ 4 := by
  have hpair := (pair_le_mixed E hE x y).trans hK
  by_cases hfy : Finite ((sortAction A t).Orbit (asData H) y)
  · let Q := pointSubgroup (sortAction A t) y
    have hle : Q ⊓ H ≤ K := fun _ ha => hK ⟨hHP ha.2,ha.1⟩
    have hb := finite_real_orbit_le_four hn hh hno x y H (hpair.trans hKH) y hfy
    have he : (Q ⊓ H).relIndex H = Q.relIndex H := by rw [Subgroup.inf_relIndex_right]
    rw [← he] at hb
    have hnz : (Q ⊓ H).relIndex H ≠ 0 := by
      let _ := hfy
      let _ := orbit_nonempty (sortAction A t) H y
      rw [he]
      change (pointSubgroup (sortAction A t) y).relIndex H ≠ 0
      rw [orbit_index]
      exact Nat.ne_of_gt Nat.card_pos
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) (Subgroup.relIndex_dvd_of_le_left H hle)).trans hb
  obtain ⟨D,hD,read⟩ := hidden_real_cut hn hh hno hre E hE x y href hstrict K hK
  let B := chooseData t hh hno
  have hnref : ¬ Refines D B.cut := by
    intro h
    let O := (sortAction A t).Orbit (asData K) y
    let f (z : O) : {u : X t // Quotient.mk B.cut u = Quotient.mk B.cut y} := ⟨z.val,by
      obtain ⟨a,ha,he⟩ := z.property
      rw [← he]
      exact Quotient.sound (B.cut.symm (h _ _ ((read a (hHP (hKH ha))).mp ha)))⟩
    let _ := bottom_finite_fibre B (inferInstance : Infinite (X t)) (Quotient.mk B.cut y)
    have hfK : Finite O := Finite.of_injective f (fun a b he => Subtype.ext (congrArg (fun z : {u : X t // Quotient.mk B.cut u = Quotient.mk B.cut y} => z.val) he))
    exact hfy ((FineEdgeAlgebraicSupport.alg_iff_finite_index (sortAction A t) hKH hfin y).mp hfK)
  have href' : Refines B.cut D := (StandardNonhard.comparable hno hh B.cut D B.invariant hD).resolve_right hnref
  by_cases hp : Proper D
  · have floor : AboveFloor A t D := fun F hF ht a b he => href' a b (B.floor F hF ht a b he)
    let d : ActualCutForest.CutIndex A := ⟨⟨t,⟨D,hD⟩⟩,floor,hp⟩
    have hd : Infinite d.Point := proper_quotient_infinite (StandardNonhard.obstructionFree hno hh)
      (BinarySections.pointAlign_of_homogeneous hh t) D hD hp
    let Q := pointSubgroup d.action (Quotient.mk D y)
    have he : K = Q ⊓ H := by
      ext a
      constructor
      · intro ha
        exact ⟨(pointSubgroup_mem _ _ _).mpr (Quotient.sound (D.symm ((read a (hHP (hKH ha))).mp ha))),hKH ha⟩
      · intro ha
        exact (read a (hHP ha.2)).mpr (D.symm (Quotient.exact ((pointSubgroup_mem _ _ _).mp ha.1)))
    have hidx : K.relIndex H = Nat.card (d.action.Orbit (asData H) (Quotient.mk D y)) := by
      rw [he,Subgroup.inf_relIndex_right,orbit_index]
    have hfinO := (Nat.card_ne_zero.mp (hidx ▸ hfin)).2
    rw [hidx]
    exact (owner_orbit_le_two hn hh hno x y H (hpair.trans hKH) d hd (Quotient.mk D y) hfinO).trans (by decide)
  · have he : K = H := le_antisymm hKH (fun a ha => (read a (hHP ha)).mpr (by
      by_contra he
      exact hp ⟨y,a.forward t y,he⟩))
    rw [he,Subgroup.relIndex_self]
    decide

variable [Infinite (X s)]

include hn hh hno hre href hstrict in
/-- The orbit of the higher owner contributes at most two choices. -/
theorem algebraic_owner_le_eight (hp : Proper E) (K H : Subgroup (Relabelling A))
    (hK : mixedFix E hE x y ≤ K) (hKH : K ≤ H) (hfin : K.relIndex H ≠ 0)
    (halg : Finite ((cutAction E hE).Orbit (asData K) (Quotient.mk E x))) :
    K.relIndex H ≤ 8 := by
  let B := chooseData s hh hno
  have floor : AboveFloor A s E := fun F hF ht a b he => href a b (B.floor F hF ht a b he)
  let d : ActualCutForest.CutIndex A := ⟨⟨s,⟨E,hE⟩⟩,floor,hp⟩
  have hd : Infinite d.Point := proper_quotient_infinite (StandardNonhard.obstructionFree hno hh)
    (BinarySections.pointAlign_of_homogeneous hh s) E hE hp
  let q : d.Point := Quotient.mk E x
  have hAlgH : Finite (d.action.Orbit (asData H) q) :=
    (FineEdgeAlgebraicSupport.alg_iff_finite_index d.action hKH hfin q).mp halg
  let P := ownerFix E hE x
  let H' := P ⊓ H
  let K' := P ⊓ K
  have hK'H' : K' ≤ H' := inf_le_inf_left P hKH
  have hindexH : H'.relIndex H = Nat.card (d.action.Orbit (asData H) q) := by
    change (P ⊓ H).relIndex H = _
    rw [Subgroup.inf_relIndex_right,orbit_index]
    rfl
  let _ := hAlgH
  let _ := orbit_nonempty d.action H q
  have hnz : H'.relIndex H ≠ 0 := by rw [hindexH]; exact Nat.ne_of_gt Nat.card_pos
  have hpair := (pair_le_mixed E hE x y).trans (hK.trans hKH)
  have hle : H'.relIndex H ≤ 2 := by
    rw [hindexH]
    exact owner_orbit_le_two hn hh hno x y H hpair d hd q hAlgH
  have hidx : K'.relIndex H' = K.relIndex H' := by
    have he : K'.subgroupOf H' = K.subgroupOf H' := by
      ext a
      exact ⟨fun h => h.2,fun h => ⟨a.property.1,h⟩⟩
    change Nat.card (H' ⧸ K'.subgroupOf H') = Nat.card (H' ⧸ K.subgroupOf H')
    rw [he]
  have hfin' : K'.relIndex H' ≠ 0 := by
    rw [hidx]
    intro hz
    exact hfin (Subgroup.relIndex_eq_zero_of_le_right (show H' ≤ H from inf_le_right) hz)
  have hK' : mixedFix E hE x y ≤ K' := fun a ha => ⟨ha.1,hK ha⟩
  have hle' := fixed_owner_le_four hn hh hno hre E hE x y href hstrict K' H' hK' hK'H' inf_le_left hfin'
  have he := Subgroup.relIndex_mul_relIndex K' H' H hK'H' (show H' ≤ H from inf_le_right)
  have hnz' : K'.relIndex H ≠ 0 := by rw [← he]; exact Nat.mul_ne_zero hfin' hnz
  have hb : K'.relIndex H ≤ 8 := by rw [← he]; exact Nat.mul_le_mul hle' hle
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hnz') (Subgroup.relIndex_dvd_of_le_left H inf_le_right)).trans hb

end HiddenOwner

include hn hh hno hre in
private theorem nonread_le_eight {s t : S} [Infinite (X s)] [Infinite (X t)]
    (x : X s) (y : X t) (K H : Subgroup (Relabelling A))
    (hK : pairFix (A := A) x y ≤ K) (hKH : K ≤ H) (hfin : K.relIndex H ≠ 0)
    (hInf : Infinite ((sortAction A s).Orbit (asData K) x))
    (hfree : ∀ f : Hom (sortAction A t) ((chooseData s hh hno).index inferInstance).action,
      f y ≠ Quotient.mk (chooseData s hh hno).cut x) :
    K.relIndex H ≤ 8 := by
  rcases FineEdgeIntersectionAlgebraicity.real_slice_support hh hn hno x y K hK
    (chooseData s hh hno) inferInstance hInf hfree with h | h
  · exact (unary_le_two hn hh hno y K H (fun a ha => h a ((pointSubgroup_mem _ _ _).mp ha)) hKH hfin).trans
      (by decide)
  obtain ⟨E,hE,hp,href,hstrict,halg,read⟩ := h
  have hmix : FineEdgeHiddenSliceIndex.mixedFix E hE x y ≤ K := by
    intro a ha
    exact (read a ((pointSubgroup_mem _ _ _).mp ha.2)).mpr
      (E.symm (Quotient.exact ((pointSubgroup_mem _ _ _).mp ha.1)))
  exact algebraic_owner_le_eight hn hh hno hre E hE x y href hstrict hp K H hmix hKH hfin halg

include hn hh hno hre in
/-- The relative index of an invariant finite refinement on a normal
    recurrent fine edge orbit is at most eight. -/
theorem pair_relIndex_le_eight {s t : S} (x : X s) (y : X t) (K H : Subgroup (Relabelling A))
    (hK : pairFix (A := A) x y ≤ K) (hKH : K ≤ H) (hfin : K.relIndex H ≠ 0) :
    K.relIndex H ≤ 8 := by
  by_cases hx : Finite ((sortAction A s).Orbit (asData H) x)
  · exact one_finite_endpoint_le_eight hn hh hno x y H (hK.trans hKH) hx K hK hKH hfin
  have hswap : pairFix (A := A) y x = pairFix (A := A) x y := inf_comm _ _
  by_cases hy : Finite ((sortAction A t).Orbit (asData H) y)
  · exact one_finite_endpoint_le_eight hn hh hno y x H (hswap ▸ hK.trans hKH) hy K (hswap ▸ hK) hKH hfin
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
      · exact (unary_le_two hn hh hno x K H h hKH hfin).trans (by decide)
      · exact (unary_le_two hn hh hno y K H h hKH hfin).trans (by decide)
    · exact nonread_le_eight hn hh hno hre y x K H (hswap ▸ hK) hKH hfin hyK (fun f hf => hr ⟨f,hf⟩)
  · exact nonread_le_eight hn hh hno hre x y K H hK hKH hfin hxK (fun f hf => hl ⟨f,hf⟩)

include hn hh hno hre in
/-- There are at most eight finer classes in a coarse class of actual fine edges. -/
theorem finite_edge_refinement_le_eight (W : FineWord A 3) (i : Fin 3) (e : EdgeTest W i)
    (E D : Setoid (EdgeTest W i)) (hE : FineTableAffineFibres.Invariant (edgeAction W i).act E)
    (hD : FineTableAffineFibres.Invariant (edgeAction W i).act D) (href : ∀ a b, D.r a b → E.r a b)
    (hf : Finite (Quotient (refinement D E e))) :
    Nat.card (Quotient (refinement D E e)) ≤ 8 := by
  let T := edgeAction W i
  let H := classSubgroup T E hE e
  let K := classSubgroup T D hD e
  have hK : pairFix (A := A) e.val.1 e.val.2 ≤ K := by
    rw [← pairFix_edge W i e]
    exact pointSubgroup_le T D hD e
  have hKH : K ≤ H := classSubgroup_mono T href e
  have he := refinement_index T (edge_transitive (full_edge_transitive hh) W i) D E hD hE e
  let _ := hf
  let _ : Nonempty (Quotient (refinement D E e)) := ⟨Quotient.mk _ ⟨e,E.refl e⟩⟩
  have hnz : K.relIndex H ≠ 0 := by
    change (classSubgroup T D hD e).relIndex (classSubgroup T E hE e) ≠ 0
    rw [he]
    exact Nat.ne_of_gt Nat.card_pos
  have h := pair_relIndex_le_eight hn hh hno hre e.val.1 e.val.2 K H hK hKH hnz
  change K.relIndex H = Nat.card (Quotient (refinement D E e)) at he
  exact he ▸ h

end
end NspFormalization.FineEdgeBoundedRefinement
