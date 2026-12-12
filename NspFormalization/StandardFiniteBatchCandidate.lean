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
  slot := fun i => (D.slot (e i)).cast (by simp only [List.length_map])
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
    (StandardFiniteBatchLeaf.leaf (fun i => (slot i).cast (by simp only [List.length_map])) query) 0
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

private def domainDecidableEq (Q : Candidate A) : DecidableEq (Domain Q.leaf) := by
  letI : DecidableEq (StandardIndexEncoding.Pattern Q.rankCount) := fun p q =>
    decidable_of_iff (∀ k, p k = q k) ⟨funext,fun h k => congrFun h k⟩
  infer_instance

/-- Search the actual decorated domain and retain an explicit operation. -/
def certificate (sorts : List S) (C : PaletteEnumeration A) (hs : ∀ s, s ∈ sorts) (Q : Candidate A) :
    Option (Domain Q.leaf → Domain Q.leaf → Domain Q.leaf → Domain Q.leaf) :=
  @FineTableEffective.wnuSearch (Domain Q.leaf) (StandardIndexedCertificate.Rel A Q.rankCount)
    (StandardIndexedTableReadout.domainFintype Q.leaf sorts C hs) (domainDecidableEq Q)
    StandardIndexedTableReadout.relationFintype StandardIndexedCertificate.arity (sem Q.leaf)
    (StandardIndexedTableReadout.values Q.leaf sorts C) ⟨none,rfl⟩

omit [∀ s, Countable (X s)] [∀ s, Nonempty (X s)] in
theorem certificate_iff (sorts : List S) (C : PaletteEnumeration A) (hs : ∀ s, s ∈ sorts) (Q : Candidate A) :
    (certificate sorts C hs Q).isSome ↔ HasLeafWNU Q := by
  exact @FineTableEffective.wnuSearch_isSome (Domain Q.leaf) (StandardIndexedCertificate.Rel A Q.rankCount)
    (StandardIndexedTableReadout.domainFintype Q.leaf sorts C hs) (domainDecidableEq Q)
    StandardIndexedTableReadout.relationFintype StandardIndexedCertificate.arity (sem Q.leaf)
    (StandardIndexedTableReadout.values Q.leaf sorts C) ⟨none,rfl⟩
    (StandardIndexedTableReadout.mem_values Q.leaf sorts C hs)

omit [∀ s, Countable (X s)] [∀ s, Nonempty (X s)] in
/-- The operation retained by the finite search preserves the candidate table. -/
theorem certificate_some (sorts : List S) (C : PaletteEnumeration A) (hs : ∀ s, s ∈ sorts)
    (Q : Candidate A) {g : Domain Q.leaf → Domain Q.leaf → Domain Q.leaf → Domain Q.leaf}
    (h : certificate sorts C hs Q = some g) :
    (∀ a b c, g a b c = a ∨ g a b c = b ∨ g a b c = c) ∧
    StandardLeafTable.WNU3 g ∧ CSP.HasPolymorphism StandardIndexedCertificate.arity
      (sem Q.leaf) (StandardLeafTable.indexed g) :=
  @FineTableEffective.wnuSearch_some (Domain Q.leaf) (StandardIndexedCertificate.Rel A Q.rankCount)
    (StandardIndexedTableReadout.domainFintype Q.leaf sorts C hs) (domainDecidableEq Q)
    StandardIndexedTableReadout.relationFintype StandardIndexedCertificate.arity (sem Q.leaf)
    (StandardIndexedTableReadout.values Q.leaf sorts C) ⟨none,rfl⟩ g h

/-- The finite data and explicit operation carried by a surviving candidate. -/
structure Certified (sorts : List S) (C : PaletteEnumeration A) (hs : ∀ s, s ∈ sorts) where
  data : Candidate A
  operation : Domain data.leaf → Domain data.leaf → Domain data.leaf → Domain data.leaf
  checked : certificate sorts C hs data = some operation

/-- Exhaust the bounded finite tables and discard those without a certificate. -/
def survivors (sorts : List S) (C : PaletteEnumeration A) (hs : ∀ s, s ∈ sorts)
    (triangle : FineTableEffective.Triangles A) : List (Certified sorts C hs) :=
  let componentBound := Fintype.card S
  let levelBound := 1 + Fintype.card (Σ s : S, A.Colour s s → Bool)
  (StandardFiniteBatchEnumeration.candidates sorts C componentBound levelBound
    (levelBound * componentBound) triangle).filterMap fun Q =>
      match h : certificate sorts C hs Q with
      | none => none
      | some g => some ⟨Q,g,h⟩

include hom normal nonhard in
/-- Under nonhardness one surviving candidate decides all native inputs. -/
theorem survivors_coverage (hp : Nonempty (Sigma X)) (sorts : List S) (C : PaletteEnumeration A)
    (hs : ∀ s, s ∈ sorts) (triangle : FineTableEffective.Triangles A)
    (hTriangle : ∀ s t u p q r, triangle s t u p q r = true ↔ Triangle A s t u p q r) :
    ∃ Q ∈ survivors sorts C hs triangle,
      ∀ query : CSP (StandardIndexedCertificate.Rel A Q.data.rankCount) Nat → Bool,
        (∀ F, query F = true ↔ F ∈ ExactCSPSAT (Domain Q.data.leaf)
          StandardIndexedCertificate.arity (sem Q.data.leaf)) →
        ∀ F, solve Q.data query F = true ↔ F ∈ StandardNetwork.problem A := by
  obtain ⟨Q,hQ,hW,hsolve⟩ := coverage hom normal nonhard hp sorts C hs triangle hTriangle
  have hw := (certificate_iff sorts C hs Q).mpr hW
  cases h : certificate sorts C hs Q with
  | none => simp [h] at hw
  | some g =>
    refine ⟨⟨Q,g,h⟩,List.mem_filterMap.mpr ⟨Q,?_,?_⟩,hsolve⟩
    · simpa only [Nat.card_eq_fintype_card] using hQ
    · change (match hg : certificate sorts C hs Q with
        | none => none
        | some f => some (⟨Q,f,hg⟩ : Certified sorts C hs)) = some ⟨Q,g,h⟩
      split
      · rename_i hn
        rw [h] at hn
        cases hn
      · rename_i f hf
        have he : f = g := Option.some.inj (hf.symm.trans h)
        subst f
        rfl

end Certificates

end NspFormalization.StandardFiniteBatchCandidate
