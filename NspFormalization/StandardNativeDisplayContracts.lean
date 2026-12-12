import NspFormalization.StandardNativeWeakPlacement
import NspFormalization.StandardNativeFinalSemantics
import NspFormalization.StandardNativeChildMerge
import NspFormalization.StandardNativeInitialAssembly
import NspFormalization.StandardGroupedSearch

namespace NspFormalization.StandardNativeDisplayContracts

open Cslib.Complexity BinaryExtraction HierarchicalProjectionReadout
open StandardIndexEncoding StandardIndexedCertificate StandardParentQueries StandardHierarchyPrefix
open StandardNativeRowFamily
open StandardChildController (LocalContracts)
open StandardRowStateSize (ChildState)
open Cslib.Logic.PL (Constraint)
open StandardSearchRecursion (DisplayGeometry semanticOracle semanticOracle_correct)
open StandardProtectedLevelMotion (config)
open StandardWindowAudit (Protected ProtectedRel)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable {n : Nat} (ls : Fin n → Level (A := A))

/-- The outstanding strict assembly rules, on valid reachable packets and
    the orders passed to the definitive controller query. -/
def StrictRules (J : Packet A) : Prop :=
  ∀ I, ChildState J I → valid (n+2) (I.1 ++ I.2) = true →
    ∀ os : StandardRowOrder.Order, StandardRowOrder.guard I os = true →
      let G := assembly H p ls I
      let o := StandardChildRound.orderAt os
      G.Valid o → G.PrependRule o ∧ G.ProductRule o

variable [∀ s, Nonempty (X s)] [Nonempty (Sigma X)]

/-- The native local controller contract follows from the strict rules.
    All other fields use the checked literal compilers and placements. -/
theorem local_contracts (P : Packet A) (hv : valid (n+1) (P.1 ++ P.2) = true)
    (extra : Input A) (hc : valid n (relaxed (levelScope H p) P ++ extra) = true)
    (he : ∀ a ∈ tags extra, a ∈ tags (original P))
    (done : List (Level (A := A))) (hb : ∀ q ∈ done, Before q p) (hprefix : ∀ i, ls i ∈ done)
    (hP : Protected (done.map (config H)) P)
    (hE : ∀ b ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) b)
    (hstrict : StrictRules H p ls (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra))
    (I : Packet A)
    (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)
    (hI : valid (n+2) (I.1 ++ I.2) = true) :
    LocalContracts (assembly H p ls) I n (semanticOracle (mask H (prepend p ls))) := by
  let M := mask H (prepend p ls)
  have hn (J : Packet A) : semanticOracle M J = true ↔ J.1 ++ J.2 ∈ problem M :=
    semanticOracle_correct M J
  refine ⟨assembly_matches H p ls I, assembly_scoped H p ls I hI, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d _ c ha
    exact StandardNativeWeakPlacement.weak_placement H p ls I P hv extra hc he hs done hb hprefix hP hE d c ha
  · intro d _ c ha
    exact StandardNativeRowSignWindow.row_combination H p ls I P hv done hb hprefix extra hc he hs hP hE d c ha
  · exact legal_exact H p ls I P hv extra hc he hs hI done hb hprefix hP hE _ hn
  · exact base_exact H p ls I P hv extra hs hI done hb hprefix hP hE _ hn
  · intro os hg ho hrows
    rw [hn]
    change StandardRowOrder.query (os,I) ∈ problem M ↔ _
    rw [StandardNativeFinalSemantics.query_full_iff H p ls I P hv extra hc he hs os hI hg ho
      done hb hprefix hP hE]
    constructor
    · rintro ⟨_,g,hg',_⟩
      exact ⟨g,hg'⟩
    · rintro ⟨g,hg'⟩
      obtain ⟨hpre,hprod⟩ := hstrict I hs hI os hg ho
      exact ⟨inferInstance,(assembly H p ls I).assemble _ ho ⟨g,hg'.1⟩
        (StandardNativeRowOrderPlacement.base_placement H p ls I P hv extra hc he hs done hb hprefix hP hE)
        (StandardNativeRowOrderPlacement.row_placement H p ls I P hv extra hc he hs done hb hprefix hP hE)
        hpre hprod hrows⟩
  · intro C _ hcert
    exact StandardNativeChildMerge.merge_exact H p ls I P hv extra hc he hs hI C hcert

variable (P : Packet A) (hv : valid (n+1) (P.1 ++ P.2) = true)
variable (done : List (Level (A := A))) (hb : ∀ q ∈ done, Before q p) (hprefix : ∀ i, ls i ∈ done)
variable (hP : Protected (done.map (config H)) P)

include hv hb hprefix hP in
/-- Base display correctness requires just the strict rules on its reachable states. -/
theorem base_geometry
    (hstrict : StrictRules H p ls (StandardDisplayPacket.base (levelScope H p) (levelComponent H p) P)) :
    DisplayGeometry n (mask H ls) (mask H (prepend p ls))
      (StandardDisplayPacket.base (levelScope H p) (levelComponent H p) P)
      (relaxed (levelScope H p) P) := by
  refine ⟨assembly H p ls, ?_, StandardNativeInitialAssembly.base_exact H p ls P hv done hb hprefix hP inferInstance⟩
  intro I hs hI
  apply local_contracts H p ls P hv [] _ _ done hb hprefix hP _ hstrict I hs hI
  · simpa using relaxed_valid (levelScope H p) n P hv
  · simp [tags]
  · simp

include hv hb hprefix hP in
/-- The parent-separation query has the same strict rules, with the
    requested native parent disequality in the preserved literals. -/
theorem separation_geometry (a b : Tag S) (ha : a ∈ occurrences P) (hab : b ∈ occurrences P)
    (hstrict : StrictRules H p ls (StandardDisplayPacket.separation (levelScope H p) (levelComponent H p) P a b)) :
    DisplayGeometry n (mask H ls) (mask H (prepend p ls))
      (StandardDisplayPacket.separation (levelScope H p) (levelComponent H p) P a b)
      (separated (levelScope H p) P a b) := by
  let R := levelScope H p
  let c := testC R false a b
  have hperm : (relaxed R P ++ [c]).Perm (separated R P a b) := by
    simpa only [separated,List.append_nil] using
      (List.perm_middle (a := c) (l₁ := relaxed R P) (l₂ := []))
  have hc := (StandardDisplayPacket.valid_perm n _ _ hperm).mpr (separated_valid R n P a b ha hab hv)
  have he : ∀ q ∈ tags [c], q ∈ tags (original P) := by
    intro q hq
    apply (mem_tags_separated R P a b q ha hab).mp
    change q ∈ tagsC c ++ tags (relaxed R P)
    exact List.mem_append_left _ (by simpa [tags] using hq)
  have hE : ∀ l ∈ [c].map Constraint.rel, ProtectedRel ((p :: done).map (config H)) l := by
    intro l hl
    have hlc : l = c.rel := by simpa using hl
    subst l
    exact ⟨config H p, by simp, false, a.1, b.1, rfl⟩
  refine ⟨assembly H p ls, local_contracts H p ls P hv [c] hc he done hb hprefix hP hE hstrict,
    StandardNativeInitialAssembly.separation_exact H p ls P hv done hb hprefix hP a b ha hab inferInstance⟩

open StandardGroupedSearch (DisplayStep processed prefix_mem)
open StandardProtectedOracle (HardOK)
open StandardSearchRecursion (flat)

variable (L : List (Level (A := A)))

/-- The strict rules for the base and separation calls actually made along
    the grouped schedule. -/
def ScheduledStrictRules : Prop :=
  ∀ (done todo : List (Level (A := A))) (p : Level (A := A)), L = done ++ p :: todo →
    ∀ I : Packet A, HardOK (ProtectedRel (done.map (config H))) I →
      valid (done.length + 1) (flat I) = true →
    let ls := processed L done.length
    let r := config H p
    StrictRules H p ls (StandardDisplayPacket.base r.scope r.component I) ∧
      ∀ q ∈ StandardParentPartitionState.pairs r.scope I,
        StrictRules H p ls (StandardDisplayPacket.separation r.scope r.component I q.1 q.2)

/-- The native strict rules suffice for both display correctness contracts
    along the grouped search. -/
theorem display_step_of_strict (ho : L.Pairwise Before)
    (hs : ScheduledStrictRules H L) : DisplayStep H L := by
  intro done todo p he I hI hv
  have hb (q : Level (A := A)) (hq : q ∈ done) : Before q p :=
    (List.pairwise_append.mp (he ▸ ho)).2.2 q hq p List.mem_cons_self
  have hprefix (i : Fin done.length) : processed L done.length i ∈ done := by
    rw [he]
    exact prefix_mem done (p :: todo) i
  have hd := hs done todo p he I hI hv
  refine ⟨base_geometry H p _ I hv done hb hprefix hI hd.1, ?_⟩
  intro q hq
  have hpair := (StandardParentPartitionState.pairs_iff (config H p).scope I q).mp hq
  have ha := ((StandardParentPartitionState.selected_iff (config H p).scope I q.1).mp hpair.1).1
  have hb' := ((StandardParentPartitionState.selected_iff (config H p).scope I q.2).mp hpair.2).1
  exact separation_geometry H p _ I hv done hb hprefix hI _ _ ha hb' (hd.2 q hq)

end NspFormalization.StandardNativeDisplayContracts
