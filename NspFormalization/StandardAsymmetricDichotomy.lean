import NspFormalization.StandardCopiedLeaf
import NspFormalization.StandardGroupedSearch
import NspFormalization.StandardFiniteDetachmentEndgame
import NspFormalization.ZeroRankSiggers
import NspFormalization.FineTableSiggersObstruction

namespace NspFormalization.StandardAsymmetricDichotomy

open BinaryExtraction Cslib.Complexity
open HierarchicalRankCoverage
open StandardFiniteDetachmentEndgame (Side sidePalette)
open StandardGroupedSearch (GeometricAssumptions DisplaySchedule)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable [∀ s, Nonempty (X s)]

open FineTableWNUBridge FiniteTermTheorem

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)]
  [∀ s, Countable (X s)] [∀ s, Nonempty (X s)] in
/-- A common Siggers polymorphism of the realized fine table. Preserving
    all unary lists is expressed by conservativity on each typed palette. -/
def HasFineSiggers (A : Palette.{0, v, 0} S X) : Prop :=
  ∃ g : (p : S × S) → (Fin 4 → Colour A p) → Colour A p,
    (∀ p, Siggers (g p)) ∧ (∀ p (x : Fin 4 → Colour A p), ∃ i, g p x = x i) ∧
    ∀ r (x : Fin 4 → ∀ i : (table A).Position r, Colour A ((table A).sort r i)),
      (∀ k, (table A).holds r (x k)) →
      (table A).holds r (fun i => g ((table A).sort r i) (fun k => x k i))

omit [∀ s, Nonempty (X s)] in
/-- For a nonhard template, the absence of ordered ranks characterizes
    conservative Siggers polymorphisms of its original fine table. -/
theorem fine_siggers_iff_no_ranks
    (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (normal : ∀ I : S → Type v, TriangleNormal A I)
    (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    HasFineSiggers A ↔ ¬ Nonempty (allHierarchy hom normal nonhard).Rank := by
  constructor
  · intro hs hr
    exact FineTableSiggersObstruction.no_siggers_of_nonempty_rank (allHierarchy hom normal nonhard) hr hs
  · exact ZeroRankSiggers.native_siggers_of_no_ranks hom normal nonhard

/-- Under nonhardness, the rank-free case uses the recurrent fine table.
    With a rank, the protected grouped recursion uses the two geometric
    obligations expressed by `GeometricAssumptions`. -/
theorem native_mem_P (hp : Nonempty (Sigma X))
    (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (normal : ∀ I : S → Type v, TriangleNormal A I)
    (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hfinite : FineWNUCertificate.FiniteWNUTractability)
    (hgeometry : GeometricAssumptions hom normal nonhard) :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) := by
  by_cases hr : Nonempty (allHierarchy hom normal nonhard).Rank
  · obtain ⟨⟨L,ho,hall,hd⟩,hc⟩ := hgeometry hr
    exact StandardGroupedSearch.actual_mem_P hom normal nonhard hp L ho hall hd hfinite hc
  · exact FineWNUCertificate.native_mem_P normal hom
      (ZeroRankSiggers.recurrent_of_no_ranks hom normal nonhard hr) hfinite nonhard

/-- Complexity dichotomy for the original encoded network problem, with
    finite CSP tractability and the remaining nonzero-rank geometry explicit.
    Geometric contracts are required only on the actual infinite restriction. -/
theorem dichotomy
    (normal : ∀ I : S → Type v, TriangleNormal A I)
    (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hfinite : FineWNUCertificate.FiniteWNUTractability)
    (hgeometry :
      ∀ (hom' : ∀ I : Side X false → Type v,
        ExtendsFiniteIsomorphisms (sidePalette A false) I)
      (normal' : ∀ I : Side X false → Type v, TriangleNormal (sidePalette A false) I)
      (nonhard' : ¬ NPHard (StandardNetwork.encoding (sidePalette A false))
        (StandardNetwork.problem (sidePalette A false))),
        GeometricAssumptions hom' normal' nonhard') :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) ∨
    NPComplete (StandardNetwork.encoding A) (StandardNetwork.problem A) := by
  apply StandardFiniteDetachmentEndgame.dichotomy_of_infinite normal hom
  intro hne _ normal' hom' nonhard'
  obtain ⟨s⟩ := hne
  exact native_mem_P ⟨⟨s, Classical.choice (inferInstance : Nonempty (X s.val))⟩⟩
    hom' normal' nonhard' hfinite (hgeometry hom' normal' nonhard')

/-- With the actual leaf discharged, only display correctness on the
    nonzero-rank infinite restriction and finite CSP tractability remain. -/
theorem dichotomy_of_display
    (normal : ∀ I : S → Type v, TriangleNormal A I)
    (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hfinite : FineWNUCertificate.FiniteWNUTractability)
    (hdisplay :
      ∀ (hom' : ∀ I : Side X false → Type v,
        ExtendsFiniteIsomorphisms (sidePalette A false) I)
      (normal' : ∀ I : Side X false → Type v, TriangleNormal (sidePalette A false) I)
      (nonhard' : ¬ NPHard (StandardNetwork.encoding (sidePalette A false))
        (StandardNetwork.problem (sidePalette A false))),
        Nonempty (allHierarchy hom' normal' nonhard').Rank → DisplaySchedule hom' normal' nonhard') :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) ∨
    NPComplete (StandardNetwork.encoding A) (StandardNetwork.problem A) := by
  apply dichotomy normal hom hfinite
  intro hom' normal' nonhard' hr
  exact ⟨hdisplay hom' normal' nonhard' hr,StandardCopiedLeaf.copies_available hom' normal' nonhard'⟩

end NspFormalization.StandardAsymmetricDichotomy
