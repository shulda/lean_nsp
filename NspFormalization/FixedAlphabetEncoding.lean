import Cslib.Computability.Encoding.Basic
import Mathlib.Data.Fintype.EquivFin

namespace NspFormalization.FixedAlphabetEncoding

open Cslib.Encoding

/-- Choose an injective bit encoding once for a fixed finite alphabet. -/
noncomputable def encFinite (B : Type) [Finite B] : B ↪ List Bool := by
  classical
  let : Fintype B := Fintype.ofFinite B
  exact (Fintype.equivFin B).toEmbedding.trans (encFin (Fintype.card B))

end NspFormalization.FixedAlphabetEncoding
