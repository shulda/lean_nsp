import NspFormalization.FineTableSiggersObstruction
import NspFormalization.ZeroRankSiggers
import NspFormalization.FineWNUCertificate

namespace NspFormalization.FineTableObstructionClassification

open Cslib.Complexity Cslib.Logic.PL BinaryExtraction FineTableSiggersObstruction
open FineTableWNUBridge FiniteTermTheorem HierarchicalRankCoverage
open FineCycleTriangle (NoDirectedTriangle)
open HierarchicalProjectionReadout TransversalRecurrence

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}

/-- A test using only the two indicated entries of the realized triangle table. -/
def HasObstruction (A : Palette.{0, v, 0} S X) : Prop :=
  ∃ (s : S) (r : A.Colour s s),
    Triangle A s s s r r r ∧ NoDirectedTriangle (A := A) (s := s) (r := r)

theorem no_siggers (ht : HasObstruction A) :
    ¬ ∃ g : (p : S × S) → (Fin 4 → Colour A p) → Colour A p,
      (∀ p, Siggers (g p)) ∧ (∀ p (x : Fin 4 → Colour A p), ∃ k, g p x = x k) ∧
      ∀ rel (x : Fin 4 → ∀ j : (table A).Position rel, Colour A ((table A).sort rel j)),
        (∀ k, (table A).holds rel (x k)) →
        (table A).holds rel (fun j => g ((table A).sort rel j) (fun k => x k j)) := by
  obtain ⟨_,_,hmono,hcycle⟩ := ht
  exact no_siggers_of_no_directed_triangle hmono hcycle

/-- The conservative ternary WNU certificate on the realized finite table. -/
def HasWNU (A : Palette.{0, v, 0} S X) : Prop :=
  ∃ g : FineCertificateRestriction.Domain A → FineCertificateRestriction.Domain A →
        FineCertificateRestriction.Domain A → FineCertificateRestriction.Domain A,
      (∀ a b c, g a b c = a ∨ g a b c = b ∨ g a b c = c) ∧
      StandardLeafTable.WNU3 g ∧
      CSP.HasPolymorphism (StandardCertificate.arity A) (FineCertificateRestriction.sem A)
        (StandardLeafTable.indexed g)

section Native

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

/-- The order boundary in the nonhard branch is an explicit test on the fine table. -/
theorem obstruction_iff_has_rank :
    HasObstruction A ↔ Nonempty (allHierarchy hom normal nonhard).Rank := by
  classical
  constructor
  · intro ht
    by_contra hz
    exact no_siggers ht (ZeroRankSiggers.native_siggers_of_no_ranks hom normal nonhard hz)
  · rintro ⟨k⟩
    let H := allHierarchy hom normal nonhard
    rcases k with k | ⟨p,k⟩
    · obtain ⟨r,ht,ha⟩ := selected_rank_triangle hom normal nonhard (H.rootRanks k)
      exact ⟨_,r,ht,noDirectedTriangle_of_no_returns ha⟩
    · obtain ⟨r,ht,ha⟩ := selected_rank_triangle hom normal nonhard (H.properRanks p k)
      exact ⟨_,r,ht,noDirectedTriangle_of_no_returns ha⟩

omit [∀ s : S, Countable (X s)] in
include normal in
/-- A positive certificate gives the fixed-template polynomial algorithm. -/
theorem mem_P_of_wnu (hfinite : FineWNUCertificate.FiniteWNUTractability) (hw : HasWNU A) :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) :=
  (FineCertificateRestriction.polyTimeReducible normal).mem_P
    (hfinite (FineCertificateRestriction.Domain A) (StandardCertificate.Rel A)
      (StandardCertificate.arity A) (FineCertificateRestriction.sem A) (StandardCertificate.encRel A) hw)

include normal hom in
/-- If the finite triangle test is negative, failure of the finite WNU
    certificate is already sufficient for NP-completeness. -/
theorem np_complete_of_no_obstruction_no_wnu (hn : ¬ HasObstruction A) (hw : ¬ HasWNU A) :
    NPComplete (StandardNetwork.encoding A) (StandardNetwork.problem A) := by
  refine ⟨StandardCertificateTime.mem_NP A normal,?_⟩
  by_contra hno
  have hr : ¬ Nonempty (allHierarchy hom normal hno).Rank :=
    fun h => hn ((obstruction_iff_has_rank hom normal hno).mpr h)
  exact hw (FineWNUCertificate.native_wnu normal hom
    (ZeroRankSiggers.recurrent_of_no_ranks hom normal hno hr) hno)

end Native
end NspFormalization.FineTableObstructionClassification
