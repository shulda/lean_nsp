import NspFormalization.FineEdgeAlgebraicSupport
import NspFormalization.FineEdgeFiniteEndpoint
import NspFormalization.RelativeResetDriver

namespace NspFormalization.FineEdgeHiddenSliceIndex
noncomputable section
open BinaryExtraction CutGeometry OrbitAvoidance CoordinateForest RootedMaps TopCuts
open FineOrbitIndex FineEdgeFiniteEndpoint ActualCutForest NativeSiteRecurrence NativeBottomFamily
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : RecurrentRanks A)
variable {s t : S} (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
variable (x : X s) (y : X t)

/-- The actual stabilizer of a single owner value. -/
abbrev ownerFix := pointSubgroup (cutAction E hE) (Quotient.mk E x)

/-- The mixed fixer of an owner value and a real point. -/
abbrev mixedFix := ownerFix E hE x ⊓ pointSubgroup (sortAction A t) y

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem pair_le_mixed : pairFix (A := A) x y ≤ mixedFix E hE x y := by
  intro a ha
  refine ⟨?_,ha.2⟩
  apply (pointSubgroup_mem _ _ _).mpr
  exact congrArg (Quotient.mk E) ((pointSubgroup_mem _ _ _).mp ha.1)

variable (href : Refines (chooseData s hh hno).cut E)
variable (hstrict : ¬ Refines E (chooseData s hh hno).cut)
variable [Infinite (X t)]

include hn hh hno hre href hstrict in
/-- Classification of overgroups of the mixed fixer, on the actual real
    orbit over the hidden owner parameter. The higher-cut alignment is
    supplied by the existing recurrent-ranks theorem. -/
theorem hidden_real_cut (K : Subgroup (Relabelling A)) (hK : mixedFix E hE x y ≤ K) :
    ∃ (D : Setoid (X t)), ColourInvariant (A.colour t t) D ∧
      ∀ a : Relabelling A, a ∈ ownerFix E hE x → (a ∈ K ↔ D.r y (a.forward t y)) := by
  let P := ownerFix E hE x
  let I := ULift.{v} Unit
  let σ : I → S := fun _ => s
  let C : ∀ i, Setoid (X (σ i)) := fun _ => E
  let hC : ∀ i, ColourInvariant (A.colour (σ i) (σ i)) (C i) := fun _ => hE
  let o : ∀ i, X (σ i) := fun _ => x
  let U := HiddenFrameRealization.stabilizer σ C hC o
  have mem (a : Relabelling A) : U.mem a ↔ a ∈ P := by
    rw [pointSubgroup_mem]
    exact ⟨fun h => h ⟨()⟩,fun h _ => h⟩
  let Y := HiddenRootedTransfer.Sites A U y
  let b : Y := ⟨y,1,U.one_mem,(sortAction A t).one_act y⟩
  let T : Action P Y := {
    act := fun a z => HiddenRootedTransfer.move a.val ((mem a.val).mpr a.property) z
    one_act := fun z => Subtype.ext ((sortAction A t).one_act z.val)
    mul_act := fun a a' z => Subtype.ext ((sortAction A t).mul_act a.val a'.val z.val) }
  have tr : Hom.Transitive T := by
    intro a b
    obtain ⟨g,hg,he⟩ := HiddenRootedTransfer.align a b
    exact ⟨⟨g,(mem g).mp hg⟩,he⟩
  let L := K.subgroupOf P
  have hL : pointSubgroup T b ≤ L := by
    intro a ha
    apply hK
    refine ⟨a.property,?_⟩
    exact (pointSubgroup_mem _ _ _).mpr (congrArg (fun z : Y => z.val) ((pointSubgroup_mem T b a).mp ha))
  let R := subgroupSetoid T tr b L
  have inv : HiddenRootedTransfer.Invariant R := by
    intro a ha z z' he
    exact subgroupSetoid_invariant T tr b L hL ⟨a,(mem a).mp ha⟩ z z' he
  obtain ⟨f,hf,hfc,hi,hb⟩ := NativeBottomFamily.common_of_recurrentRanks hh hno hre
  let B := fun u => chooseData u hh hno
  have align := RelativeResetDriver.alignment_of_common hn hh hno hre hf hfc hi s E hE href hstrict
  obtain ⟨D,hD,read⟩ := NativeHiddenRootedClassification.real_classification σ C hC o
    (fun u => (B u).coord) hn hh hf hfc hno (B t).invariant (B t).kernel
    ((B t).bottom inferInstance) hb (fun _ => align) R inv
  refine ⟨D,hD,?_⟩
  intro a ha
  let g : P := ⟨a,ha⟩
  have eq : R.r b (T.act g b) ↔ g ∈ L := by
    simpa only [R,T.one_act,inv_one,one_mul] using subgroupSetoid_iff T tr b L hL 1 g
  exact eq.symm.trans (read b (T.act g b))


open OwnerFrameAlgebraicity HierarchicalBottomAlgebraicity HierarchicalBracketAvoidance

omit [Infinite (X t)] in
include hn hh hno in
/-- Any finite orbit in a proper infinite owner quotient over an overgroup
    of the two-real-point fixer has at most two values. -/
theorem owner_orbit_le_two (H : Subgroup (Relabelling A)) (hH : pairFix (A := A) x y ≤ H)
    (d : CutIndex A) (hi : Infinite d.Point) (q : d.Point)
    (hfin : Finite (d.action.Orbit (asData H) q)) : Nat.card (d.action.Orbit (asData H) q) ≤ 2 := by
  let F : Fin 2 → FramePoint A := fun i => pairFrame x y (decide (i = 1))
  have fix (a : Relabelling A) (ha : (FramePoint.stabilizer F).mem a) : a ∈ H := by
    apply hH
    apply (pairFrame_mem x y a).mp
    intro b
    cases b
    · exact ha 0
    · exact ha 1
  let O := d.action.Orbit (asData H) q
  let V := FineEdgeAlgebraicSupport.AlgValues d.action H
  let f (z : O) : V := ⟨z.val,by
    obtain ⟨a,ha,he⟩ := z.property
    rw [← he]
    exact FineEdgeAlgebraicSupport.alg_move d.action H ⟨a,ha⟩ q hfin⟩
  obtain ⟨hV,hcard⟩ := FineEdgeAlgebraicSupport.alg_cut_bound hh hn hno F H fix d hi
  let _ := hV
  exact (Nat.card_le_card_of_injective f (fun a b he => Subtype.ext (congrArg (fun z : V => z.val) he))).trans hcard

include hn hh hno hre href hstrict in
/-- When both class stabilizers fix the higher owner value, the mixed
    index is already a power of two. No classification of their other
    algebraic values or global support is required. -/
theorem fixed_owner_index (K H : Subgroup (Relabelling A)) (hK : mixedFix E hE x y ≤ K)
    (hKH : K ≤ H) (hHP : H ≤ ownerFix E hE x) (hfin : K.relIndex H ≠ 0) :
    ∃ n : Nat, K.relIndex H = 2 ^ n := by
  have hpair := (pair_le_mixed E hE x y).trans hK
  by_cases hfy : Finite ((sortAction A t).Orbit (asData H) y)
  · have he : pairFix (A := A) y x = pairFix (A := A) x y := inf_comm _ _
    exact one_finite_endpoint_power hn hh hno y x H (he ▸ hpair.trans hKH) hfy K (he ▸ hpair) hKH hfin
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
    let d : CutIndex A := ⟨⟨t,⟨D,hD⟩⟩,floor,hp⟩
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
    exact power_of_small hfin (hidx ▸ owner_orbit_le_two hn hh hno x y H (hpair.trans hKH) d hd (Quotient.mk D y) hfinO)
  · have he : K = H := le_antisymm hKH (fun a ha => (read a (hHP ha)).mpr (by
      by_contra he
      exact hp ⟨y,a.forward t y,he⟩))
    exact ⟨0,by rw [he,Subgroup.relIndex_self]; rfl⟩

variable [Infinite (X s)]

include hn hh hno hre href hstrict in
/-- A single algebraic strict owner value suffices: restrict to its
    stabilizer, use the fixed-owner theorem, and take a divisor of a
    power of two. No simultaneous support fixation is necessary. -/
theorem algebraic_owner_index (hp : Proper E) (K H : Subgroup (Relabelling A))
    (hK : mixedFix E hE x y ≤ K) (hKH : K ≤ H) (hfin : K.relIndex H ≠ 0)
    (halg : Finite ((cutAction E hE).Orbit (asData K) (Quotient.mk E x))) :
    ∃ n : Nat, K.relIndex H = 2 ^ n := by
  let B := chooseData s hh hno
  have floor : AboveFloor A s E := fun F hF ht a b he => href a b (B.floor F hF ht a b he)
  let d : CutIndex A := ⟨⟨s,⟨E,hE⟩⟩,floor,hp⟩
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
  obtain ⟨n,hn'⟩ := power_of_small hnz (by
    rw [hindexH]
    exact owner_orbit_le_two hn hh hno x y H hpair d hd q hAlgH)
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
  obtain ⟨m,hm⟩ := fixed_owner_index hn hh hno hre E hE x y href hstrict K' H' hK' hK'H' inf_le_left hfin'
  have hpow : K'.relIndex H = 2 ^ (m+n) := by
    rw [← Subgroup.relIndex_mul_relIndex K' H' H hK'H' (show H' ≤ H from inf_le_right),hm,hn',Nat.pow_add]
  have dvd := Subgroup.relIndex_dvd_of_le_left H (show K' ≤ K from inf_le_right)
  rw [hpow] at dvd
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  exact ⟨j,hj⟩

end
end NspFormalization.FineEdgeHiddenSliceIndex
