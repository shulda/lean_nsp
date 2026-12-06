import NspFormalization.PrimitiveDefectConeBase
import NspFormalization.PrimitiveDefectSigns

namespace NspFormalization.PrimitiveDefectCones
open PrimitiveForks PrimitiveDefectConeBase Cslib.Complexity
universe v
variable {D : Type v} {A : Palette.{0,v,0} Unit (fun _ => D)}
variable [Countable D] [Infinite D] [∀ s t, Finite (A.Colour s t)]

/-- Actual incoming and outgoing cones of a maximal deficient recurrent
    colour satisfy the exact input of the sign obstruction. -/
theorem connected
    (hn : ∀ I : Unit → Type v, TriangleNormal A I)
    (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hp : Primitive A) {p : A.Colour () ()} (hm : Maximal p)
    (hr : ∃ x : D, closure p x x) : PrimitiveDefectSigns.ConesConnected p :=
  fun a => ⟨outgoing_connected hn hh hno hp hm hr a,incoming_connected hn hh hno hp hm hr a⟩

end NspFormalization.PrimitiveDefectCones
