import NspFormalization.DenseFrameInduction
import NspFormalization.PrimitiveForkSigns
import NspFormalization.StandardRootedInduced

namespace NspFormalization.DensePrimitiveOrder
open CutRigidity OrderedRootActions DenseFrameInduction RootedSquares CutGeometry
open Cslib.Complexity
universe v
variable {D : Type v} [LinearOrder D] {A : Palette.{0,v,0} Unit (fun _ => D)}
variable [∀ s t, Finite (A.Colour s t)] [Countable D]
variable (ho : OrderReads A ())
variable (hn : ∀ I : Unit → Type v, TriangleNormal A I)
variable (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
variable (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hp : PrimitiveForks.Primitive A)

include hn hh h hp in
/-- FORK on the actual induced rooted palette supplies the unique-order
    hypothesis of the gap induction. Singleton types are included: a
    witnessed strict edge itself proves that the rooted carrier is infinite. -/
theorem unique_root (L : Finset D) (o : D) :
    UniqueOrder (rootAction (A := A) (s := ()) (frame L) o ho) := by
  apply unique_order_of_partial_total
  intro P hi ht inv he a b hne
  let R := Root (A := A) (s := ()) (frame L) o
  let B := RootedInduced.palette (A := A) (s := ()) (frame L) o
  let : Countable R := Function.Injective.countable Subtype.val_injective
  obtain ⟨u,w,huw⟩ := he
  have hu : u ≠ w := fun he => hi u (he ▸ huw)
  let : Infinite R := root_infinite (s := ()) (frame L) o ho (frame_finite L) hh ⟨u,w,hu⟩
  have hprim : PrimitiveForks.Primitive B := RootedInduced.primitive (s := ()) (frame L) o (frame_finite L) hn hh h hp
  have hs : PrimitiveForks.Strict P := ⟨hi,fun h h' => ht _ _ _ h h'⟩
  have hinv : PrimitiveForks.Invariant P B := by
    intro x y z t he
    obtain ⟨g,hg,hg'⟩ := pair_align (s := ()) (frame L) o ho (frame_finite L) hh x y z t he
    have he := inv g x y
    rw [hg,hg'] at he
    exact he.symm
  have total := PrimitiveForkSigns.partial_order_total
    (RootedInduced.normal (s := ()) (frame L) o (frame_finite L) hn hh)
    (RootedInduced.homogeneous (s := ()) (frame L) o (frame_finite L) hh)
    (StandardRootedInduced.nonhard (s := ()) (frame L) o (frame_finite L) hh h)
    hprim hs hinv ⟨u,w,huw⟩ a b
  exact total.resolve_left hne

omit [Countable D] in
include ho hh in
/-- The ambient order is dense and has no endpoints. Use the actual rooted
    action over the empty frame, where every point has the same rooted type. -/
theorem ambient_order [Infinite D] : DenselyOrdered D ∧ NoMinOrder D ∧ NoMaxOrder D := by
  let L : Finset D := ∅
  let o : D := Infinite.natEmbedding D 0
  let R := Root (A := A) (s := ()) (frame L) o
  let lift (a : D) : R := ⟨a,root_iff.mpr (by simp [L])⟩
  have hne : ∃ a b : R, a ≠ b := by
    refine ⟨lift o,lift (Infinite.natEmbedding D 1),?_⟩
    intro he
    have he' : o = Infinite.natEmbedding D 1 := congrArg Subtype.val he
    exact Nat.zero_ne_one ((Infinite.natEmbedding D).injective he')
  have hd := root_intrinsic_dense (s := ()) (frame L) o ho (frame_finite L) hh
  have ends := root_no_endpoints (s := ()) (frame L) o ho (frame_finite L) hh hne
  let : DenselyOrdered R := hd
  let : NoMinOrder R := ends.1
  let : NoMaxOrder R := ends.2
  refine ⟨⟨fun a b hab => ?_⟩,⟨fun a => ?_⟩,⟨fun a => ?_⟩⟩
  · obtain ⟨c,hac,hcb⟩ := exists_between (show lift a < lift b from hab)
    exact ⟨c.val,hac,hcb⟩
  · obtain ⟨b,hb⟩ := exists_lt (lift a)
    exact ⟨b.val,hb⟩
  · obtain ⟨b,hb⟩ := exists_gt (lift a)
    exact ⟨b.val,hb⟩

include ho hn hh h hp in
/-- A realized one-point type over a finite real frame is dense in its
    ambient order gap. The hypotheses are exactly the primitive ordered
    nonhard input; no extra order-geometric premise remains. -/
theorem density [Infinite D] (L : Finset D) (x : D) (hx : x ∉ L) : DenseAt A L x := by
  obtain ⟨hd,hmin,hmax⟩ := ambient_order (A := A) ho hh
  let : DenselyOrdered D := hd
  let : NoMinOrder D := hmin
  let : NoMaxOrder D := hmax
  exact density_of_unique ho hn hh h hp (unique_root ho hn hh h hp) L x hx

end NspFormalization.DensePrimitiveOrder
