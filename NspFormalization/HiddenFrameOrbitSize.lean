import NspFormalization.UnaryOwnerAlgebraicity

namespace NspFormalization.HiddenFrameOrbitSize
open Cslib.Complexity BinaryExtraction CutGeometry RootedSquares RootedCuts RootedMaps OrbitAvoidance CoordinateForest OwnerFrameAlgebraicity
universe v i
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {I : Type i} [Finite I] {s : S} [Infinite (X s)]

/-- A finite owner orbit over a finite mixed quotient frame is a singleton
    above the matching floor. The empty-frame branch is also fixed, by
    transitivity and exclusion of proper finite quotients. -/
theorem finite_fixed (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (σ : I → S) (E : ∀ i, Setoid (X (σ i)))
    (hE : ∀ i, ColourInvariant (A.colour (σ i) (σ i)) (E i)) (z : ∀ i, Quotient (E i))
    (F : Setoid (X s)) (hF : ColourInvariant (A.colour s s) F) (floor : TopCuts.AboveFloor A s F)
    (y : Quotient F) (fin : Finite ((cutAction F hF).Orbit (fixingTuple (fun i => cutAction (E i) (hE i)) z) y)) :
    ∀ a : Relabelling A, (fixingTuple (fun i => cutAction (E i) (hE i)) z).mem a → (cutAction F hF).act a y = y := by
  rcases UnaryOwnerAlgebraicity.unary_algebraicity hn hh hno σ E hE F hF z y fin with htop | ⟨j,hj⟩
  · intro a _
    by_contra hne
    have trans := TopCuts.quotient_transitive (full_edge_transitive hh) F hF
    let T := cutAction F hF
    let pick (b : Quotient F) : T.Orbit SubgroupData.top y := ⟨b,by
      obtain ⟨g,hg⟩ := trans y b
      exact ⟨g,trivial,hg⟩⟩
    have finite : Finite (Quotient F) := @Finite.of_injective _ _ htop pick (fun x z h => congrArg Subtype.val h)
    obtain ⟨x,hx⟩ := Quotient.mk_surjective y
    have proper : TopCuts.Proper F := ⟨a.forward s x,x,fun he => hne (by rw [← hx]; exact Quotient.sound he)⟩
    have point : PointAlign (A.colour s s) := PointAlign.of_pair (pair_align hh)
      (fun x y => ((A.identity_iff s _ _).mpr rfl).trans (((A.identity_iff s _ _).mpr rfl).symm))
    exact (TopCuts.proper_quotient_infinite (StandardNonhard.obstructionFree hno hh) point F hF proper).not_finite finite
  · obtain ⟨f,hf⟩ := (unary_owner_iff_map hn hh hno (E j) (hE j) F hF floor (z j) y).mp hj
    intro a ha
    rw [← hf]
    exact f.fixed (z j) a (ha j)

/-- In particular, if a hidden-frame orbit of real points has at least
    two distinct bottom values then each bottom-value orbit is infinite. -/
theorem infinite_if_moved (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (σ : I → S) (E : ∀ i, Setoid (X (σ i)))
    (hE : ∀ i, ColourInvariant (A.colour (σ i) (σ i)) (E i)) (z : ∀ i, Quotient (E i))
    (F : Setoid (X s)) (hF : ColourInvariant (A.colour s s) F) (floor : TopCuts.AboveFloor A s F)
    (x : X s) (a : Relabelling A) (ha : (fixingTuple (fun i => cutAction (E i) (hE i)) z).mem a)
    (hm : ¬ F.r (a.forward s x) x) :
    Infinite ((cutAction F hF).Orbit (fixingTuple (fun i => cutAction (E i) (hE i)) z) (Quotient.mk F x)) := by
  apply not_finite_iff_infinite.mp
  intro hfin
  exact hm (Quotient.exact (finite_fixed hn hh hno σ E hE z F hF floor (Quotient.mk F x) hfin a ha))

/-- The nontriviality premise for the actual hidden rooted orbit supplies
    infinite bottom-owner orbits at every one of its points. -/
theorem infinite_orbits (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (σ : I → S) (E : ∀ i, Setoid (X (σ i)))
    (hE : ∀ i, ColourInvariant (A.colour (σ i) (σ i)) (E i)) (z : ∀ i, Quotient (E i))
    (F : Setoid (X s)) (hF : ColourInvariant (A.colour s s) F) (floor : TopCuts.AboveFloor A s F)
    (o : X s) :
    let H := fixingTuple (fun i => cutAction (E i) (hE i)) z
    let O := (sortAction A s).Orbit H o
    (∃ a b : O, ¬ F.r a.val b.val) → ∀ x : O,
      Infinite ((cutAction F hF).Orbit H (Quotient.mk F x.val)) := by
  dsimp only
  let H := fixingTuple (fun i => cutAction (E i) (hE i)) z
  let T := sortAction A s
  let O := T.Orbit H o
  intro nontriv x
  obtain ⟨a,b,hab⟩ := nontriv
  have hy : ∃ y : O, ¬ F.r y.val x.val := by
    by_cases ha : F.r a.val x.val
    · exact ⟨b,fun hb => hab (F.iseqv.trans ha (F.iseqv.symm hb))⟩
    · exact ⟨a,ha⟩
  obtain ⟨y,hy⟩ := hy
  obtain ⟨g,hg,hx⟩ := x.property
  obtain ⟨h,hh',hy'⟩ := y.property
  have hmove : T.act (h*g⁻¹) x.val = y.val := by
    rw [← hx,T.mul_act,T.inv_act,hy']
  exact infinite_if_moved hn hh hno σ E hE z F hF floor x.val (h*g⁻¹)
    (H.mul_mem hh' (H.inv_mem hg)) (fun he => hy (by change F.r (T.act (h*g⁻¹) x.val) x.val at he; rwa [hmove] at he))

end NspFormalization.HiddenFrameOrbitSize
