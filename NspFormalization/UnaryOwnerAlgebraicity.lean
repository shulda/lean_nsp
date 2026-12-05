import NspFormalization.UnaryRealAlgebraicity
import NspFormalization.RealFrameActions
import NspFormalization.OwnerFrameAlgebraicity

namespace NspFormalization.UnaryOwnerAlgebraicity
open Cslib.Complexity OrbitAvoidance CoordinateForest CutGeometry RootedMaps BinaryExtraction
open OwnerFrameAlgebraicity
universe v i
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]

/-- Algebraicity over any finite mixed frame of actual quotient values
    is algebraicity over the empty frame or over one value of the frame. -/
theorem unary_algebraicity {I : Type i} [Finite I]
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (σ : I → S) (F : ∀ i, Setoid (X (σ i)))
    (hF : ∀ i, ColourInvariant (A.colour (σ i) (σ i)) (F i))
    {s : S} (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (z : ∀ i, Quotient (F i)) (y : Quotient E)
    (alg : Finite ((cutAction E hE).Orbit (fixingTuple (fun i => cutAction (F i) (hF i)) z) y)) :
    Finite ((cutAction E hE).Orbit SubgroupData.top y) ∨
      ∃ i, Finite ((cutAction E hE).Orbit ((cutAction (F i) (hF i)).stabilizer (z i)) y) := by
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective y
  exact owner_frame_unary σ F hF E hE (full_edge_transitive hh) z (Quotient.mk E a)
    (fun b _ ha => RealFrameActions.tuple_unary σ b E hE a
      (fixingTuple (fun i => sortAction A (σ i)) b) (fun _ => Iff.rfl)
      (fun L h => UnaryRealAlgebraicity.unary_algebraicity A hn hh hno L s E hE a h) ha) alg

/-- A value of infinite orbit over a frame, fixed upon adding one
    owner to the frame, is the value of a global equivariant map
    at that owner. The above-floor restriction is on the target only. -/
theorem global_map_of_frame_fixed {I : Type i} [Finite I]
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (σ : I → S) (F : ∀ i, Setoid (X (σ i)))
    (hF : ∀ i, ColourInvariant (A.colour (σ i) (σ i)) (F i))
    {t s : S} [Infinite (X s)]
    (D : Setoid (X t)) (hD : ColourInvariant (A.colour t t) D)
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (floor : TopCuts.AboveFloor A s E) (z : ∀ i, Quotient (F i))
    (x : Quotient D) (y : Quotient E)
    (hinf : Infinite ((cutAction E hE).Orbit (fixingTuple (fun i => cutAction (F i) (hF i)) z) y))
    (fixed : ∀ g, (fixingTuple (fun i => cutAction (F i) (hF i)) z).mem g →
      (cutAction D hD).act g x = x → (cutAction E hE).act g y = y) :
    ∃ f : Hom (cutAction D hD) (cutAction E hE), f x = y := by
  let T := cutAction E hE
  let H := fixingTuple (fun i => cutAction (F i) (hF i)) z
  let σ' : I ⊕ Unit → S := Sum.elim σ (fun _ => t)
  let F' (j : I ⊕ Unit) : Setoid (X (σ' j)) := by
    cases j with
    | inl i => exact F i
    | inr _ => exact D
  let hF' (j : I ⊕ Unit) : ColourInvariant (A.colour (σ' j) (σ' j)) (F' j) := by
    cases j with
    | inl i => exact hF i
    | inr _ => exact hD
  let z' (j : I ⊕ Unit) : Quotient (F' j) := by
    cases j with
    | inl i => exact z i
    | inr _ => exact x
  let H' := fixingTuple (fun j => cutAction (F' j) (hF' j)) z'
  have halg : Finite (T.Orbit H' y) := by
    apply Finite.of_injective (fun _ : T.Orbit H' y => ())
    intro u v _
    apply Subtype.ext
    have read (u : T.Orbit H' y) : u.val = y := by
      obtain ⟨g,hg,he⟩ := u.property
      exact he.symm.trans (fixed g (fun i => hg (Sum.inl i)) (hg (Sum.inr ())))
    exact (read u).trans (read v).symm
  have nofin : ¬ Finite (T.Orbit H y) := not_finite_iff_infinite.mpr hinf
  rcases unary_algebraicity hn hh hno σ' F' hF' E hE z' y halg with he | ⟨j,hj⟩
  · exact (nofin (orbit_finite_mono T (fun _ _ => trivial) y he)).elim
  cases j with
  | inl i =>
    have incl (g : Relabelling A) (hg : H.mem g) :
        ((cutAction (F i) (hF i)).stabilizer (z i)).mem g := hg i
    exact (nofin (orbit_finite_mono T incl y hj)).elim
  | inr _ => exact (unary_owner_iff_map hn hh hno D hD E hE floor x y).mp hj

/-- A rooted equivariant map on the orbit of an actual owner under a
    finite owner-frame stabilizer extends globally if its based image
    orbit is infinite. The hypothesis records equivariance at the
    base point, which suffices because the domain is one orbit. -/
theorem rooted_map_extends {I : Type i} [Finite I]
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (σ : I → S) (F : ∀ i, Setoid (X (σ i)))
    (hF : ∀ i, ColourInvariant (A.colour (σ i) (σ i)) (F i))
    {t s : S} [Infinite (X s)]
    (D : Setoid (X t)) (hD : ColourInvariant (A.colour t t) D)
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (floor : TopCuts.AboveFloor A s E) (z : ∀ i, Quotient (F i))
    (x : Quotient D) (y : Quotient E)
    (f : (cutAction D hD).Orbit (fixingTuple (fun i => cutAction (F i) (hF i)) z) x → Quotient E)
    (hinf : Infinite ((cutAction E hE).Orbit (fixingTuple (fun i => cutAction (F i) (hF i)) z) y))
    (read : ∀ g (hg : (fixingTuple (fun i => cutAction (F i) (hF i)) z).mem g),
      f ⟨(cutAction D hD).act g x,g,hg,rfl⟩ = (cutAction E hE).act g y) :
    ∃ k : Hom (cutAction D hD) (cutAction E hE), k x = y ∧ ∀ u, k u.val = f u := by
  let H := fixingTuple (fun i => cutAction (F i) (hF i)) z
  let Q := cutAction D hD
  let T := cutAction E hE
  have fixed (g : Relabelling A) (hg : H.mem g) (hx : Q.act g x = x) : T.act g y = y := by
    have he : (⟨Q.act g x,g,hg,rfl⟩ : Q.Orbit H x) = ⟨Q.act 1 x,1,H.one_mem,rfl⟩ :=
      Subtype.ext (hx.trans (Q.one_act x).symm)
    calc
      T.act g y = f ⟨Q.act g x,g,hg,rfl⟩ := (read g hg).symm
      _ = f ⟨Q.act 1 x,1,H.one_mem,rfl⟩ := congrArg f he
      _ = T.act 1 y := read 1 H.one_mem
      _ = y := T.one_act y
  obtain ⟨k,hk⟩ := global_map_of_frame_fixed hn hh hno σ F hF D hD E hE floor z x y hinf fixed
  refine ⟨k,hk,?_⟩
  intro u
  obtain ⟨g,hg,he⟩ := u.property
  calc
    k u.val = k (Q.act g x) := congrArg k he.symm
    _ = T.act g (k x) := k.equivariant g x
    _ = T.act g y := congrArg (T.act g) hk
    _ = f ⟨Q.act g x,g,hg,rfl⟩ := (read g hg).symm
    _ = f u := congrArg f (Subtype.ext he)

end NspFormalization.UnaryOwnerAlgebraicity
