import NspFormalization.FiniteCSPPackedMaroti
import NspFormalization.FiniteCSPMarotiLevel

namespace NspFormalization.FiniteCSPPackedMaroti

open FiniteCSPMarotiLevel FiniteCSPMarotiRows
open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3)

variable {A V : Type} [DecidableEq A] [Fintype A] [Fintype V]
variable {w : A → A → A → A}

/-- Singleton domains on unused labels leave the strict decrease of the auxiliary level intact. -/
theorem padded_semilatticeLevel_lt (hc : Term.Conservative w) (hw : WNU3 w)
    (fallback : A) (D : V → Finset A) (z : Expanded D)
    (hconn : MaximalNonfreeConnected w D) (hn : 0 < semilatticeLevel w D) :
    semilatticeLevel w (paddedDomain (binary w) fallback D) < semilatticeLevel w D := by
  let toActive (p : Label V A) : Expanded D := if h : p.2 ∈ D p.1 then ⟨p.1,⟨p.2,h⟩⟩ else z
  have hle : semilatticeLevel w (paddedDomain (binary w) fallback D) ≤
      semilatticeLevel w (expandedDomains (binary w) D) := by
    apply semilatticeLevel_le_of_subsets_or_small toActive
    intro p
    by_cases h : p.2 ∈ D p.1
    · left
      have hmap : toActive p = ⟨p.1,⟨p.2,h⟩⟩ := dite_eq_left h
      rw [hmap]
      simp [paddedDomain,h,expandedDomains]
    · right
      simp [paddedDomain,h]
  exact hle.trans_lt (semilatticeLevel_expanded_lt_of_maximal hc hw D hconn hn)

theorem padded_branchRank_lt (hc : Term.Conservative w) (hw : WNU3 w)
    (fallback : A) (D : V → Finset A) (z : Expanded D)
    (hconn : MaximalNonfreeConnected w D) (hn : 0 < semilatticeLevel w D) :
    branchRank w (paddedDomain (binary w) fallback D) < branchRank w D :=
  branchRank_lt_of_level_lt (padded_semilatticeLevel_lt hc hw fallback D z hconn hn)

/-- Further unary pins used to recover a solution are still valid recursive calls. -/
theorem padded_restriction_branchRank_lt (hc : Term.Conservative w) (hw : WNU3 w)
    (fallback : A) (D : V → Finset A) (z : Expanded D)
    (hconn : MaximalNonfreeConnected w D) (hn : 0 < semilatticeLevel w D)
    (E : Label V A → Finset A) (hsub : ∀ p, E p ⊆ paddedDomain (binary w) fallback D p) :
    branchRank w E < branchRank w D :=
  (branchRank_restriction_le hsub).trans_lt (padded_branchRank_lt hc hw fallback D z hconn hn)

end NspFormalization.FiniteCSPPackedMaroti
