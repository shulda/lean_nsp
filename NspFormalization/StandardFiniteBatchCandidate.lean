import NspFormalization.StandardFiniteBatchEnumeration
import NspFormalization.StandardFiniteBatchLeaf
import NspFormalization.StandardFiniteReadoutBounds
import NspFormalization.FineTableEffective

namespace NspFormalization.StandardFiniteBatchCandidate

open StandardFiniteBatchEnumeration (Candidate)
open StandardHierarchyPrefix HierarchicalProjectionReadout BinaryExtraction
open Cslib.Complexity
open Cslib.Logic.PL (CSP)
open StandardIndexedTableReadout (Data Domain Exact sem)

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable [DecidableEq S]

/-- The procedure attached to one candidate and its finite leaf oracle. -/
noncomputable def solve (Q : Candidate A)
    (query : CSP (StandardIndexedCertificate.Rel A Q.rankCount) Nat → Bool)
    (F : StandardCertificateTime.Input A) : Bool :=
  StandardFiniteBatchSchedule.solve (StandardFiniteBatchLeaf.leaf Q.slot query) 0 Q.levels
    (StandardSearchRecursion.inputPacket (StandardSearchRecursion.rootInput F))

variable [Fintype S] [∀ s t, Fintype (A.Colour s t)] [∀ s t, DecidableEq (A.Colour s t)]
variable [∀ s, Countable (X s)] [∀ s, Nonempty (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

local notation "H" => HierarchicalRankCoverage.allHierarchy hom normal nonhard
variable (L : List (Level (A := A)))
local notation "ls" => StandardGroupedSearch.processed L L.length
variable {m : Nat}

/-- The actual hierarchy gives one candidate of the same syntactic form. -/
noncomputable def actual (hall : ∀ p, p ∈ L) (e : Fin m ≃ (H).Rank) (D : Covers H ls)
    (B : Data A m) : Candidate A where
  levels := L.map (StandardFiniteBatchSchedule.readout hom normal nonhard)
  nonempty := by simpa only [List.length_map] using List.length_pos_of_mem (hall none)
  rankCount := m
  slot := fun i => (D.slot (e i)).cast List.length_map.symm
  leaf := B

/-- Whenever the data read the actual hierarchy and leaf, this candidate's
    procedure decides the original problem on every input. -/
theorem actual_correct (hp : Nonempty (Sigma X)) (ho : L.Pairwise Before) (hall : ∀ p, p ∈ L)
    (e : Fin m ≃ (H).Rank) (D : Covers H ls) (B : Data A m)
    (hB : Exact B (HierarchicalIndexReindex.mask H e))
    (query : CSP (StandardIndexedCertificate.Rel A m) Nat → Bool)
    (hQuery : ∀ F, query F = true ↔
      F ∈ ExactCSPSAT (Domain B) StandardIndexedCertificate.arity (sem B))
    (F : StandardCertificateTime.Input A) :
    solve (actual hom normal nonhard L hall e D B) query F = true ↔ F ∈ StandardNetwork.problem A := by
  let slot := fun i => D.slot (e i)
  let oracle := StandardFiniteBatchLeaf.leaf slot query
  have hleaf := StandardFiniteBatchLeaf.leaf_correct H ls e D hp B hB query hQuery
  have hcast {d d' : Nat} (h : d = d') (sl : Fin m → Fin d) :
      StandardFiniteBatchLeaf.leaf (fun i => (sl i).cast h) query =
        StandardFiniteBatchLeaf.leaf sl query := by
    subst d'
    rfl
  unfold solve actual
  change StandardFiniteBatchSchedule.solve
    (StandardFiniteBatchLeaf.leaf (fun i => (slot i).cast List.length_map.symm) query) 0
    (L.map (StandardFiniteBatchSchedule.readout hom normal nonhard))
    (StandardSearchRecursion.inputPacket (StandardSearchRecursion.rootInput F)) = true ↔ _
  rw [hcast]
  exact StandardFiniteBatchSchedule.solve_native hom normal nonhard hp L ho hall oracle hleaf F


include hom normal nonhard in
/-- The finite list built from the triangle table contains a correct candidate
    with a conservative WNU on its leaf. The numerical bounds depend only on
    the table dimensions. -/
theorem coverage (hp : Nonempty (Sigma X)) (sorts : List S) (C : PaletteEnumeration A)
    (hs : ∀ s, s ∈ sorts)
    (triangle : (s t u : S) → A.Colour s t → A.Colour t u → A.Colour s u → Bool)
    (hTriangle : ∀ s t u p q r, triangle s t u p q r = true ↔ Triangle A s t u p q r) :
    ∃ Q ∈ StandardFiniteBatchEnumeration.candidates sorts C (Nat.card S)
        (1+Nat.card (Σ s : S, A.Colour s s → Bool))
        ((1+Nat.card (Σ s : S, A.Colour s s → Bool))*Nat.card S) triangle,
      (∃ g : Domain Q.leaf → Domain Q.leaf → Domain Q.leaf → Domain Q.leaf,
        (∀ a b c, g a b c = a ∨ g a b c = b ∨ g a b c = c) ∧
        StandardLeafTable.WNU3 g ∧
        CSP.HasPolymorphism StandardIndexedCertificate.arity (sem Q.leaf)
          (StandardLeafTable.indexed g)) ∧
      ∀ query : CSP (StandardIndexedCertificate.Rel A Q.rankCount) Nat → Bool,
        (∀ F, query F = true ↔
          F ∈ ExactCSPSAT (Domain Q.leaf) StandardIndexedCertificate.arity (sem Q.leaf)) →
        ∀ F, solve Q query F = true ↔ F ∈ StandardNetwork.problem A := by
  classical
  obtain ⟨L,hall,ho,hn⟩ := exists_schedule (A := A)
  let : Finite (H).Rank := HierarchicalRankCoverage.all_rank_finite hom normal nonhard
  let : Fintype (H).Rank := Fintype.ofFinite _
  let e := (Fintype.equivFin (H).Rank).symm
  let l := StandardGroupedSearch.processed L L.length
  let D := coversOfEquiv (H) (Equiv.ofBijective l
    ⟨StandardGroupedSearch.processed_injective L hn,
      fun k => (StandardGroupedSearch.processed_image L k).mpr (hall k)⟩)
  let M := HierarchicalIndexReindex.mask (H) e
  let read (s t : S) (p : StandardIndexEncoding.Pattern (Fintype.card (H).Rank)) (c : A.Colour s t) :=
    decide (M s t p c)
  let B := StandardIndexedTableReadout.fromTriangles read triangle
  have hB : Exact B M := StandardIndexedTableReadout.fromTriangles_exact M read triangle
    (fun s t p c => by simp [read]) hTriangle
  let Q := actual hom normal nonhard L hall e D B
  have hlevels : Q.levels.length ≤ 1 + Nat.card (Σ s : S, A.Colour s s → Bool) := by
    simpa only [Q,actual,List.length_map] using StandardFiniteReadoutBounds.schedule_length L hn
  have hranks : Q.rankCount ≤ (1 + Nat.card (Σ s : S, A.Colour s s → Bool))*Nat.card S := by
    have he := Nat.card_congr e
    rw [Nat.card_fin] at he
    change Fintype.card (H).Rank ≤ _
    rw [he]
    exact StandardFiniteReadoutBounds.rank_card hom normal nonhard
  have hcomponents (r : StandardFiniteBatchReadout.Readout A) (hr : r ∈ Q.levels) (s : S) :
      r.component s ≤ Nat.card S := by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
    exact StandardFiniteReadoutBounds.levelComponent_le hom normal nonhard p s
  refine ⟨Q,StandardFiniteBatchEnumeration.mem_candidates sorts C hs _ _ _ triangle Q
    hlevels hranks hcomponents ⟨read,rfl⟩,?_⟩
  constructor
  · obtain ⟨f,hf,hw,hh⟩ := StandardHierarchicalIndex.native_wnu (H) e
      (StandardCopiedLeaf.copies_available hom normal nonhard)
    exact StandardIndexedTableReadout.wnu_of_native B M hB f hf hw hh
  · intro query hQuery F
    exact actual_correct hom normal nonhard L hp ho hall e D B hB query hQuery F


section Certificates

/-- The conservative ternary WNU condition on a candidate's finite leaf. -/
def HasLeafWNU (Q : Candidate A) : Prop :=
  ∃ g : Domain Q.leaf → Domain Q.leaf → Domain Q.leaf → Domain Q.leaf,
    (∀ a b c, g a b c = a ∨ g a b c = b ∨ g a b c = c) ∧
    StandardLeafTable.WNU3 g ∧ CSP.HasPolymorphism StandardIndexedCertificate.arity
      (sem Q.leaf) (StandardLeafTable.indexed g)

/-- Search the actual decorated domain and retain an explicit operation. -/
def certificate (sorts : List S) (C : PaletteEnumeration A) (hs : ∀ s, s ∈ sorts) (Q : Candidate A) :
    Option (Domain Q.leaf → Domain Q.leaf → Domain Q.leaf → Domain Q.leaf) := by
  letI : DecidableEq (StandardIndexEncoding.Pattern Q.rankCount) := fun p q =>
    decidable_of_iff (∀ k, p k = q k) ⟨funext,fun h k => congrFun h k⟩
  letI : Fintype (Domain Q.leaf) := StandardIndexedTableReadout.domainFintype Q.leaf sorts C hs
  letI : Fintype (StandardIndexedCertificate.Rel A Q.rankCount) :=
    StandardIndexedTableReadout.relationFintype
  exact FineTableEffective.wnuSearch StandardIndexedCertificate.arity (sem Q.leaf)
    (StandardIndexedTableReadout.values Q.leaf sorts C) ⟨none,rfl⟩

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem certificate_iff (sorts : List S) (C : PaletteEnumeration A) (hs : ∀ s, s ∈ sorts) (Q : Candidate A) :
    (certificate sorts C hs Q).isSome ↔ HasLeafWNU Q := by
  unfold certificate HasLeafWNU
  refine FineTableEffective.wnuSearch_isSome (D := Domain Q.leaf)
    (R := StandardIndexedCertificate.Rel A Q.rankCount) StandardIndexedCertificate.arity (sem Q.leaf)
    (StandardIndexedTableReadout.values Q.leaf sorts C) ⟨none,rfl⟩
    (StandardIndexedTableReadout.mem_values Q.leaf sorts C hs)

end Certificates

end NspFormalization.StandardFiniteBatchCandidate
