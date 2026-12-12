import NspFormalization.FineEdgeFiniteEndpoint

namespace NspFormalization.FineEndpointIndexBounds
noncomputable section
open BinaryExtraction CutGeometry OrbitAvoidance CoordinateForest RootedMaps TopCuts
open FineOrbitIndex FineEdgeFiniteEndpoint FineRootedRefinementIndex RootedSquares OrderPlacement RootedCuts
open NativeBottomFamily NativeSiteRecurrence FineTableRowAggregation FineTableMinorityGlobal
open OwnerFrameAlgebraicity HierarchicalBottomAlgebraicity HierarchicalBracketAvoidance
open Cslib.Complexity
universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

section FiniteEndpoint

variable {s t : S} (x : X s) (y : X t)
variable (H : Subgroup (Relabelling A)) (hH : pairFix (A := A) x y ≤ H)
variable {r : S}

include hn hh hno hH in
/-- At most two algebraic owners and at most two representatives per owner. -/
theorem finite_real_orbit_le_four (a : X r)
    (hf : Finite ((sortAction A r).Orbit (asData H) a)) :
    (pointSubgroup (sortAction A r) a).relIndex H ≤ 4 := by
  classical
  let R := sortAction A r
  let _ := hf
  by_cases hsmall : Finite (X r)
  · let _ := hsmall
    rw [orbit_index]
    exact (finite_sort_orbit_le_two hh hno H a).trans (by decide)
  · let hi : Infinite (X r) := not_finite_iff_infinite.mp hsmall
    let _ := hi
    let B := NativeBottomFamily.chooseData r hh hno
    let T := (B.index hi).action
    let b := Quotient.mk B.cut a
    let P := pointSubgroup R a
    let Q := pointSubgroup T b
    have hpq : P ≤ Q := by
      intro g hg
      have he := (pointSubgroup_mem R a g).mp hg
      apply (pointSubgroup_mem T b g).mpr
      change Quotient.mk B.cut (g.forward r a) = Quotient.mk B.cut a
      exact congrArg (Quotient.mk B.cut) he
    let Hq := Q ⊓ H
    have hfinq := (bottom_orbit_iff B hi (asData H) a).mp hf
    let _ := hfinq
    have hq : Q.relIndex H ≤ 2 := by
      change (pointSubgroup T b).relIndex H ≤ 2
      rw [orbit_index]
      exact bottom_orbit_le_two hn hh hno x y H hH B hi b hfinq
    have hfinp : Finite (R.Orbit (asData Hq) a) := orbit_finite_mono R (H := asData Hq) (K := asData H) (fun _ hg => hg.2) a hf
    let _ := hfinp
    have same (z : R.Orbit (asData Hq) a) : B.cut.r a z.val := by
      obtain ⟨g,hg,hz⟩ := z.property
      have he := (pointSubgroup_mem T b g).mp hg.1
      change Quotient.mk B.cut (g.forward r a) = Quotient.mk B.cut a at he
      change g.forward r a = z.val at hz
      exact B.cut.symm (Quotient.exact (hz ▸ he))
    obtain ⟨d,hd⟩ : ∃ d : X r, ∀ z, B.cut.r a z → z = a ∨ z = d := by
      rcases B.bottom hi with hm | ⟨he,_⟩
      · obtain ⟨d,_,_,hd⟩ := hm a
        exact ⟨d,hd⟩
      · exact ⟨a,fun z hz => Or.inl ((he a z).mp hz).symm⟩
    have hle : Nat.card (R.Orbit (asData Hq) a) ≤ 2 := by
      let O := R.Orbit (asData Hq) a
      exact card_le_two_of_unique (fun z : O => z.val = a) (fun z : O => z.val = d)
        (fun z => hd z.val (same z))
        (fun _ _ h₁ h₂ => Subtype.ext (h₁.trans h₂.symm))
        (fun _ _ h₁ h₂ => Subtype.ext (h₁.trans h₂.symm))
    have hp : P.relIndex Hq ≤ 2 := by
      change (pointSubgroup R a).relIndex Hq ≤ 2
      rw [orbit_index]
      exact hle
    have he := Subgroup.relIndex_inf_mul_relIndex P Q H
    rw [inf_of_le_left hpq] at he
    change P.relIndex Hq * Q.relIndex H = P.relIndex H at he
    change P.relIndex H ≤ 4
    rw [← he]
    exact Nat.mul_le_mul hp hq

include hn hh hno hH in
/-- Restricting to the algebraic endpoint costs at most four, then the
    rooted refinement has at most two classes. -/
theorem one_finite_endpoint_le_eight
    (hleft : Finite ((sortAction A s).Orbit (asData H) x))
    (K : Subgroup (Relabelling A)) (hK : pairFix (A := A) x y ≤ K)
    (hKH : K ≤ H) (hfin : K.relIndex H ≠ 0) :
    K.relIndex H ≤ 8 := by
  let P := pointSubgroup (sortAction A s) x
  let g := unaryAssignment x
  let F := frameSubgroup (A := A) g
  let K' := K.subgroupOf F
  let H' := H.subgroupOf F
  let b : Root (A := A) g y := ⟨y,fun _ _ => rfl⟩
  have heq : F = P := unaryFrame_eq x
  have hL : pointSubgroup (rootAction g y) b ≤ K' := by
    intro a ha
    change a.val ∈ K
    apply hK
    refine ⟨?_,?_⟩
    · change a.val ∈ P
      rw [← heq]
      exact a.property
    · apply (pointSubgroup_mem _ _ _).mpr
      exact congrArg (fun z : Root (A := A) g y => z.val) ((pointSubgroup_mem _ _ _).mp ha)
  have hidx : K'.relIndex H' = K.relIndex (P ⊓ H) := by
    change (K.comap F.subtype).relIndex (H.comap F.subtype) = _
    rw [Subgroup.relIndex_comap,Subgroup.map_comap_eq,F.range_subtype,heq]
  have hf : K'.relIndex H' ≠ 0 := by
    rw [hidx]
    intro hz
    exact hfin (Subgroup.relIndex_eq_zero_of_le_right inf_le_right hz)
  have hi := rooted_index_le_two hn hh hno g (refSlot_finite s) b K' H' hL (Subgroup.comap_mono hKH) hf
  have hj := finite_real_orbit_le_four hn hh hno x y H hH x hleft
  have hj0 : P.relIndex H ≠ 0 := by
    let _ := hleft
    let _ := orbit_nonempty (sortAction A s) H x
    change (pointSubgroup (sortAction A s) x).relIndex H ≠ 0
    rw [orbit_index]
    exact Nat.ne_of_gt Nat.card_pos
  rw [hidx] at hi hf
  have he := Subgroup.relIndex_inf_mul_relIndex K P H
  have hnz : (K ⊓ P).relIndex H ≠ 0 := by rw [← he]; exact Nat.mul_ne_zero hf hj0
  have hb : (K ⊓ P).relIndex H ≤ 8 := by rw [← he]; exact Nat.mul_le_mul hi hj
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) (Subgroup.relIndex_dvd_of_le_left H inf_le_left)).trans hb

end FiniteEndpoint

include hn hh hno in
/-- The unrooted special case of the rooted one-point index bound. -/
theorem unary_le_two {s : S} (x : X s) (K H : Subgroup (Relabelling A))
    (hK : pointSubgroup (sortAction A s) x ≤ K) (hKH : K ≤ H)
    (hfin : K.relIndex H ≠ 0) : K.relIndex H ≤ 2 := by
  let J : S → Type v := fun _ => PEmpty
  let g : Assignment J X := fun _ j => PEmpty.elim j
  let P := frameSubgroup (A := A) g
  let T := rootAction (A := A) g x
  let o : Root (A := A) g x := ⟨x,fun _ _ => rfl⟩
  let K' := K.subgroupOf P
  let H' := H.subgroupOf P
  have hP : P = ⊤ := by
    ext a
    exact ⟨fun _ => trivial,fun _ _ j => PEmpty.elim j⟩
  have hJ : FiniteFamily J := ⟨[],fun z => PEmpty.elim z.2⟩
  have hK' : pointSubgroup T o ≤ K' := by
    intro a ha
    apply hK
    exact (pointSubgroup_mem _ _ _).mpr (congrArg (fun z : Root (A := A) g x => z.val)
      ((pointSubgroup_mem T o a).mp ha))
  have hidx : K'.relIndex H' = K.relIndex H := by
    change (K.comap P.subtype).relIndex (H.comap P.subtype) = _
    rw [Subgroup.relIndex_comap,Subgroup.map_comap_eq,P.range_subtype,hP,top_inf_eq]
  rw [← hidx]
  exact rooted_index_le_two hn hh hno g hJ o K' H' hK'
    (Subgroup.comap_mono hKH) (hidx ▸ hfin)

end
end NspFormalization.FineEndpointIndexBounds
