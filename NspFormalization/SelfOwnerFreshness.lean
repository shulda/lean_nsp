import NspFormalization.UnaryRealAlgebraicity
import NspFormalization.RealFrameActions
import NspFormalization.OwnerFrameAlgebraicity

namespace NspFormalization.SelfOwnerFreshness
open Cslib.Complexity OrbitAvoidance CoordinateForest CutGeometry RootedMaps BinaryExtraction
open OwnerFrameAlgebraicity
universe v i
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {s : S} [Infinite (X s)]

/-- In a single real sort, a proper owner above the matching floor is
    algebraic over a finite real frame in that sort exactly when its
    value is already the owner of one of the frame points. -/
theorem algebraic_iff_frame {I : Type i} [Finite I]
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (floor : TopCuts.AboveFloor A s E) (proper : TopCuts.Proper E) (b : I → X s) (x : X s) :
    Finite ((cutAction E hE).Orbit (fixingTuple (fun _ : I => sortAction A s) b) (Quotient.mk E x)) ↔
      ∃ j, E.r (b j) x := by
  let T := cutAction E hE
  let H := fixingTuple (fun _ : I => sortAction A s) b
  let y := Quotient.mk E x
  constructor
  · intro alg
    have he := full_edge_transitive hh
    have hob := StandardNonhard.obstructionFree hno hh
    let : Infinite (Quotient E) := TopCuts.proper_quotient_infinite hob
      (BinarySections.pointAlign_of_homogeneous hh s) E hE proper
    rcases RealFrameActions.tuple_unary (fun _ : I => s) b E hE x H (fun _ => Iff.rfl)
      (fun L h => UnaryRealAlgebraicity.unary_algebraicity A hn hh hno L s E hE x h) alg with h | ⟨j,h⟩
    · have hzero := (RealFrameActions.alg_iff_orbit ∅ E hE x SubgroupData.top
        (by intro g; simp [SubgroupData.top,RealAlgebraicity.Fixes])).mpr h
      exact (RealAlgebraicity.not_alg_empty he E x hzero).elim
    · have hfix := real_anchor_fixed hn hh hno E hE floor (b j) y h
      obtain ⟨f,hf⟩ := (Hom.exists_map_iff_fixed (sort_transitive he s) (b j) y).mpr hfix
      have heq := real_map_unique he hob E hE floor (b j) f (TopCuts.toCut E hE)
      have hxy : Quotient.mk E (b j) = y := (congrArg (fun m : Hom (sortAction A s) T => m (b j)) heq).symm.trans hf
      exact ⟨j,Quotient.exact hxy⟩
  · rintro ⟨j,hj⟩
    have he : Quotient.mk E (b j) = y := Quotient.sound hj
    have fixed (g : Relabelling A) (hg : H.mem g) : T.act g y = y := by
      rw [← he]
      exact congrArg (Quotient.mk E) (hg j)
    apply Finite.of_injective (fun _ : T.Orbit H y => ())
    intro u v _
    have read (q : T.Orbit H y) : q.val = y := by
      obtain ⟨g,hg,hq⟩ := q.property
      exact hq.symm.trans (fixed g hg)
    exact Subtype.ext ((read u).trans (read v).symm)

/-- Owners different from the frame owners have infinite orbits. -/
theorem infinite_owner_orbit {I : Type i} [Finite I]
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (floor : TopCuts.AboveFloor A s E) (proper : TopCuts.Proper E) (b : I → X s) (x : X s)
    (outside : ∀ j, ¬ E.r (b j) x) :
    Infinite ((cutAction E hE).Orbit (fixingTuple (fun _ : I => sortAction A s) b) (Quotient.mk E x)) := by
  apply not_finite_iff_infinite.mp
  intro h
  obtain ⟨j,hj⟩ := (algebraic_iff_frame hn hh hno E hE floor proper b x).mp h
  exact outside j hj

/-- One actual automorphism fixing the real frame avoids all the finitely
    many forbidden owner equalities. This uses finite coset avoidance,
    not independent choices of embeddings or a quotient amalgamation. -/
theorem avoid_owners {I : Type i} [Finite I]
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (floor : TopCuts.AboveFloor A s E) (proper : TopCuts.Proper E) (b : I → X s)
    (bad : List (X s × Quotient E))
    (outside : ∀ p ∈ bad, ∀ j, ¬ E.r (b j) p.1) :
    ∃ g : Relabelling A, (∀ j, g.forward s (b j) = b j) ∧
      ∀ p ∈ bad, Quotient.mk E (g.forward s p.1) ≠ p.2 := by
  let T := cutAction E hE
  let H := fixingTuple (fun _ : I => sortAction A s) b
  let f (p : X s × Quotient E) : Quotient E × Quotient E := (Quotient.mk E p.1,p.2)
  have hinf (p : Quotient E × Quotient E) (hp : p ∈ bad.map f) : Infinite (T.Orbit H p.1) := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact infinite_owner_orbit hn hh hno E hE floor proper b q.1 (outside q hq)
  obtain ⟨g,hg,havoid⟩ := T.avoid H (bad.map f) hinf
  exact ⟨g,hg,fun p hp => havoid (f p) (List.mem_map.mpr ⟨p,hp,rfl⟩)⟩

end NspFormalization.SelfOwnerFreshness
