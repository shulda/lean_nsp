import NspFormalization.PrimitiveAcyclicOrder
import NspFormalization.DensePrimitiveOrder
import NspFormalization.PrimitiveOrderPlacement

namespace NspFormalization.PrimitiveOrdered
open PrimitiveForks PrimitiveAcyclicOrder OrderedRootActions Cslib.Complexity
open OrderPlacement.LocalOrder
universe v
variable {D : Type v} {A : Palette.{0,v,0} Unit (fun _ => D)}
variable [Countable D] [Infinite D] [∀ s t, Finite (A.Colour s t)]
variable (hn : ∀ I : Unit → Type v, TriangleNormal A I)
variable (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hp : Primitive A)
include hn hh hno hp

/-- The order on the whole primitive sort is freely coloured, without
    any additional density, placement or uniqueness assumptions. -/
theorem free_of_order [LinearOrder D] (ho : OrderReads A ()) : Free A := by
  obtain ⟨hd,hmin,hmax⟩ := DensePrimitiveOrder.ambient_order ho hh
  let : DenselyOrdered D := hd
  let : NoMinOrder D := hmin
  let : NoMaxOrder D := hmax
  have hfree := PrimitiveOrderPlacement.triangleFreedom ho hh hno
    (DensePrimitiveOrder.density ho hn hh hno hp)
  have fw (p : A.Colour () ()) (h : PrimitiveAcyclicOrder.Forward p) :
      (PrimitiveOrderPlacement.localOrder ho).Forward p := by
    obtain ⟨a,b,hab,hc⟩ := h
    exact ⟨a,b,(fun _ _ => trivial),(fun _ _ => trivial),hab,hc⟩
  intro p q d hp' hq hd'
  exact hfree p q d (fw p hp') (fw q hq) (fw d hd')

/-- ORDERED: every realized acyclic fine colour in a primitive nonhard
    one-sort template generates an actual freely coloured linear order. -/
theorem ordered_of_acyclic (p : A.Colour () ()) (hr : SelfSquares.Occurs p) (ha : Acyclic p) :
    ∃ O : LinearOrder D, (∀ a b, @LT.lt D O.toLT a b ↔ closure p a b) ∧
      @OrderReads Unit (fun _ => D) A () O ∧ @Free D O A := by
  obtain ⟨O,hlt,hread⟩ := order_of_acyclic hn hh hno hp p hr ha
  let : LinearOrder D := O
  exact ⟨O,hlt,hread,free_of_order hn hh hno hp hread⟩

end NspFormalization.PrimitiveOrdered
