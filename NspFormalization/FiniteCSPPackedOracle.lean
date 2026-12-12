import NspFormalization.FiniteCSPPackedRelabel

namespace NspFormalization.FiniteCSPPackedDriver

open FiniteCSPPackedLists

abbrev Oracle (A : Type) := (V : Type) → [DecidableEq V] → State V A → Bool

end NspFormalization.FiniteCSPPackedDriver

namespace NspFormalization.FiniteCSPNativeEndpoint

open FiniteCSPPackedDriver FiniteCSPPackedLists

/-- Changing only variable names along an embedding leaves the oracle answer unchanged. -/
def RelabelInvariant {A : Type} (solve : Oracle A) : Prop :=
  ∀ (V W : Type) [DecidableEq V] [DecidableEq W] (f : V ↪ W) (s : State V A),
    solve W (relabelState f s) = solve V s

end NspFormalization.FiniteCSPNativeEndpoint
