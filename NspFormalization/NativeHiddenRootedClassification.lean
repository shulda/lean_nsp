import NspFormalization.NativeHiddenRootedTransfer
import NspFormalization.HiddenFrameRealization
import NspFormalization.HiddenFrameOrbitSize
import NspFormalization.RootedQuotientDescent
import NspFormalization.NativeResetAlignment

namespace NspFormalization.NativeHiddenRootedClassification
open Cslib.Complexity BinaryExtraction CutGeometry RootedSquares RootedCuts RootedMaps OrbitAvoidance
open CoordinateCharts HiddenFrameRealization HiddenRootedTransfer PacketSwaps
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {I : Type v} (σ : I → S) (E : ∀ i, Setoid (X (σ i)))
variable (hE : ∀ i, ColourInvariant (A.colour (σ i) (σ i)) (E i)) (o : ∀ i, X (σ i))
variable {s : S} {F : Setoid (X s)} {b : X s}
variable {Y : S → Type y} {B : ∀ t, Palette Unit (fun _ => Y t)}
variable (Q : ∀ t, Coordinate A t (B t))
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)

abbrev H := stabilizer σ E hE o

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

section Frame
variable [Finite I] [∀ t r, Finite (A.Colour t r)]

include hn hh hf hc in
/-- The four-frame hypothesis follows from real representatives of the
    actual hidden values, under alignment of each parameter. -/
theorem four_frame (hker : ∀ x y : X s, F.r x y ↔ (Q s).value x = (Q s).value y)
    (hi : ∀ t, Function.Injective ((Q t).induced f ()))
    (hAlign : ∀ i, HiddenSpokeRepresentatives.Aligns A (E i)) :
    FourFrame F A (H σ E hE o) b := by
  intro a c x y hac hax hay hcx hcy hxy
  let q (j : Fin 4) : Sites A (H σ E hE o) b :=
    if j = 0 then a else if j = 1 then c else if j = 2 then x else y
  let g (j : ULift.{v} (Fin 4)) : X s := (q j.down).val
  have orbit (j : ULift.{v} (Fin 4)) : ∃ e : Relabelling A,
      (stabilizer σ E hE o).mem e ∧ e.forward s (g ⟨0⟩) = g j := by
    obtain ⟨e,he,hq⟩ := align a (q j.down)
    exact ⟨e,he,congrArg Subtype.val hq⟩
  have sep (i j : Fin 4) (hne : i ≠ j) : ¬ F.r (q i).val (q j).val := by
    rcases fin4_cases i with rfl|rfl|rfl|rfl <;> rcases fin4_cases j with rfl|rfl|rfl|rfl <;> try contradiction
    all_goals first | exact hac | exact hax | exact hay | exact hcx | exact hcy | exact hxy |
      exact fun he => hac (F.iseqv.symm he) | exact fun he => hax (F.iseqv.symm he) |
      exact fun he => hay (F.iseqv.symm he) | exact fun he => hcx (F.iseqv.symm he) |
      exact fun he => hcy (F.iseqv.symm he) | exact fun he => hxy (F.iseqv.symm he)
  have ext (i j : ULift.{v} (Fin 4)) (hne : g i ≠ g j) : (Q s).value (g i) ≠ (Q s).value (g j) := by
    have hij : i.down ≠ j.down := fun he => hne (congrArg (fun k : Fin 4 => (q k).val) he)
    exact fun he => sep i.down j.down hij ((hker _ _).mpr he)
  obtain ⟨J,p,hJ,hfix,hr⟩ := real_frame σ E hE o Q hn hh hf hc g ⟨0⟩ orbit ext hi hAlign
  exact ⟨J,p,hJ,hfix,hr ⟨1⟩,hr ⟨2⟩,hr ⟨3⟩⟩

end Frame

section Native
variable [Finite I] [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)]
variable [∀ t, Countable (X t)] [Infinite (X s)]
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hh hno in
omit [∀ t, Countable (X t)] [Infinite (X s)] in
/-- An actual bottom cut is equality in the matching-free case, or the
    two-point cut. It is above the floor and has unique distinct mates. -/
theorem bottom_inputs (hF : ColourInvariant (A.colour s s) F)
    (bottom : TwoPointClasses F ∨ ((∀ x y : X s, F.r x y ↔ x = y) ∧
      ∀ D : Setoid (X s), ColourInvariant (A.colour s s) D → ¬ TwoPointClasses D)) :
    TopCuts.AboveFloor A s F ∧ (∀ x y z : X s, F.r x y → F.r x z → y ≠ x → z ≠ x → y = z) := by
  rcases bottom with two | ⟨eq,hm⟩
  · constructor
    · intro D hD td
      rcases StandardNonhard.comparable hno hh D F hD hF with h | h
      · exact h
      · intro x y he
        obtain ⟨m,hxm,hmx,_⟩ := two x
        obtain ⟨z,_,hzx,hall⟩ := td x
        have hmz : m = z := (hall m (h x m hxm)).resolve_left hmx
        rcases hall y he with rfl | hy
        · exact F.iseqv.refl _
        · rw [hy, ← hmz]
          exact hxm
    · intro x y z hxy hxz hny hnz
      obtain ⟨m,_,_,hall⟩ := two x
      exact ((hall y hxy).resolve_left hny).trans ((hall z hxz).resolve_left hnz).symm
  · exact ⟨fun D hD ht => (hm D hD ht).elim,
      fun x y _ hxy _ hny _ => (hny ((eq x y).mp hxy).symm).elim⟩

include hn hh hf hc hno in
/-- Actual invariant equivalences over a finite mixed quotient frame are
    real cut restrictions. Neither a four-point frame premise nor an
    infinite orbit premise is needed separately. -/
theorem real_classification (hF : ColourInvariant (A.colour s s) F)
    (hker : ∀ x y : X s, F.r x y ↔ (Q s).value x = (Q s).value y)
    (bottom : TwoPointClasses F ∨ ((∀ x y : X s, F.r x y ↔ x = y) ∧
      ∀ D : Setoid (X s), ColourInvariant (A.colour s s) D → ¬ TwoPointClasses D))
    (hi : ∀ t, Function.Injective ((Q t).induced f ()))
    (hAlign : ∀ i, HiddenSpokeRepresentatives.Aligns A (E i))
    (K : Setoid (Sites A (H σ E hE o) b)) (hK : Invariant K) :
    ∃ D : Setoid (X s), ColourInvariant (A.colour s s) D ∧
      ∀ x y : Sites A (H σ E hE o) b, K.r x y ↔ D.r x.val y.val := by
  obtain ⟨floor,small⟩ := bottom_inputs hh hno hF bottom
  exact HiddenRootedTransfer.native hn hh hno hF hK
    (four_frame σ E hE o Q hn hh hf hc hker hi hAlign) small
    (HiddenFrameOrbitSize.infinite_orbits hn hh hno σ E hE (fun i => Quotient.mk (E i) (o i)) F hF floor b)

include hn hh hf hc hno in
/-- The corresponding statement for a varying quotient slot: its
    invariant equivalence is the kernel of an actual coarser cut map. -/
theorem quotient_classification (hF : ColourInvariant (A.colour s s) F)
    (hker : ∀ x y : X s, F.r x y ↔ (Q s).value x = (Q s).value y)
    (bottom : TwoPointClasses F ∨ ((∀ x y : X s, F.r x y ↔ x = y) ∧
      ∀ D : Setoid (X s), ColourInvariant (A.colour s s) D → ¬ TwoPointClasses D))
    (hi : ∀ t, Function.Injective ((Q t).induced f ()))
    (hAlign : ∀ i, HiddenSpokeRepresentatives.Aligns A (E i))
    (U : Setoid (X s)) (hU : ColourInvariant (A.colour s s) U)
    (K : Setoid ((cutAction U hU).Orbit (H σ E hE o) (Quotient.mk U b)))
    (hK : RootedQuotientDescent.OrbitInvariant (cutAction U hU) (H σ E hE o) (Quotient.mk U b) K) :
    ∃ (D : Setoid (X s)) (hD : ColourInvariant (A.colour s s) D) (hUD : Refines U D),
      ∀ x y : (cutAction U hU).Orbit (H σ E hE o) (Quotient.mk U b),
        K.r x y ↔ TopCuts.project hU hD hUD x.val = TopCuts.project hU hD hUD y.val := by
  apply RootedQuotientDescent.descend U hU K hK
  · intro L hL
    apply real_classification σ E hE o Q hn hh hf hc hno hF hker bottom hi hAlign L
    intro a ha x y he
    exact hL a ha x y (move a ha x) (move a ha y) rfl rfl he
  · intro D hD
    exact StandardNonhard.comparable hno hh U D hU hD

end Native
end NspFormalization.NativeHiddenRootedClassification
