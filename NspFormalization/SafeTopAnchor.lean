import NspFormalization.CutRigidity
import Mathlib.Data.Finset.Max

namespace NspFormalization.SafeTopAnchor
universe u v w
variable {Y : Type u} {Q : Type v} {G : Type w} [LinearOrder Q]

/-- A nonempty domain with a cut reading equivariant for a transitive
    reference order action is infinite. -/
theorem reading_domain_infinite (act : CutRigidity.Action G Q) (move : G → Y → Y)
    (ht : CutRigidity.Transitive act) (y : Y) (f : Y → OpenCut Q)
    (ef : ∀ g z, f (move g z) = CutRigidity.cutAction act g (f z)) : Infinite Y := by
  apply not_finite_iff_infinite.mp
  intro hf
  let : Finite Y := hf
  let : Nonempty Y := ⟨y⟩
  let : Fintype Y := Fintype.ofFinite _
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  obtain ⟨a,ha⟩ := (f z).nonempty
  obtain ⟨b,hb⟩ := (f z).proper
  obtain ⟨g,hg⟩ := ht a b
  have hm : b ∈ f (move g z) := by
    rw [ef g z,← hg]
    change act g a ∈ OpenCut.map (act g) (f z)
    rw [OpenCut.mem_map,(act g).symm_apply_apply]
    exact ha
  exact hb ((hz (move g z) (Finset.mem_univ _)) b hm)

end NspFormalization.SafeTopAnchor
