import NspFormalization.StandardParentBatch
import NspFormalization.StandardNativeOrientedDisplayContracts

namespace NspFormalization.StandardParentBatchDisplay

open Cslib.Complexity BinaryExtraction HierarchicalProjectionReadout
open StandardIndexEncoding StandardIndexedCertificate StandardParentQueries StandardHierarchyPrefix
open StandardNativeWindowSemantics (headerName compiled_tags oldAnnotated_transfer all_compile_transfer compiled_witness_iff)
open StandardNativeWindowCompleteness (windowed_assignment)
open StandardNativeInitialAssembly (full_iff of_display_witness)
open StandardNativeOrientedDisplayContracts (PlacementRules ProductRules local_contracts)
open StandardNativeOrientedSearchRecursion (DisplayGeometry)
open StandardNativeDisplayUniformOrientation (sortDirection)
open StandardProtectedLevelMotion (config)
open StandardWindowAudit (Protected ProtectedRel)
open StandardNativeOrientedAssembly (assembly)
open StandardRowState (initial initName)
open Cslib.Logic.PL (Constraint)

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable [∀ s, Nonempty (X s)] [Nonempty (Sigma X)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable {n : Nat} (ls : Fin n → Level (A := A))

variable (I : Packet A) (E : StandardParentBatch.Tests S)

noncomputable def compiled : Packet A :=
  StandardParentBatch.compile (levelScope H p) (levelComponent H p) I E

variable (hv : valid (n+1) (I.1 ++ I.2) = true)
variable (hE : StandardParentBatch.ValidTests (levelScope H p) I E)
variable (done : List (Level (A := A))) (hb : ∀ q ∈ done, Before q p)
variable (hprefix : ∀ i, ls i ∈ done) (hI : Protected (done.map (config H)) I)

omit [∀ s, Nonempty (X s)] [Nonempty (Sigma X)] in
private theorem parent_tests_protected :
    ∀ c ∈ (StandardParentBatch.extra (levelScope H p) (A := A) E).map Constraint.rel,
      ProtectedRel ((p :: done).map (config H)) c := by
  intro c hc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
  exact ⟨config H p,by simp,false,q.1.1,q.2.1,rfl⟩

include hv hE hb hprefix hI in
/-- All additional parent tests survive one window placement. -/
theorem full_exact :
    (∃ h, (StandardNativeRowFamily.assembly H p ls (initial (compiled H p I E))).Full h) ↔
      StandardParentBatch.query (levelScope H p) I E ∈ problem (mask H ls) := by
  let R := levelScope H p
  let extra := StandardParentBatch.extra R E
  let J := compiled H p I E
  have hc : valid n (relaxed R I ++ extra) = true :=
    StandardParentBatch.query_valid R hE hv
  have hj : valid (n+1) (J.1 ++ J.2) = true :=
    StandardParentBatch.compile_valid R _ hE hv
  have he := StandardParentBatch.tags_extra R hE
  have ht := compiled_tags H p I extra hc he
  constructor
  · rintro ⟨h,hh⟩
    let g : Values X := fun s a => h s (initName a)
    obtain ⟨hm,hl⟩ := (full_iff H p ls J hj g h (fun _ _ => rfl)).mp hh
    let f : Values X := fun s a => g s (headerName H p I a)
    have ha : ∀ a ∈ occurrences I, g a.1 (headerName H p I (strip a.2)) = f a.1 (strip a.2) :=
      fun _ _ => rfl
    have hm' := (oldAnnotated_transfer H p I _ J f g ht ha).mp hm
    have htags (a : Tag S) : a ∈ tags (relaxed R I ++ extra) ↔ a ∈ tags (original I) := by
      rw [tags_append,List.mem_append,mem_tags_relaxed R I]
      exact ⟨fun h => h.elim id (he a), Or.inl⟩
    have hm'' : Annotated (mask H ls) f (relaxed R I ++ extra) := by
      simpa only [Annotated,htags] using hm'
    exact (native_iff _ _ hc).mpr ⟨inferInstance,f,hm'',(all_compile_transfer H p I extra f g he ha).mp hl⟩
  · intro hq
    obtain ⟨_,g,hm,hl⟩ := (native_iff _ _ hc).mp hq
    obtain ⟨h,_,ha,hb',hw⟩ := windowed_assignment H p I ls hv done hb hprefix extra hI
      (parent_tests_protected H p E done) g
    have hg : Annotated (mask H ls) g (original I) := by
      intro a ha b hb
      exact hm a (by rw [tags_append]; exact List.mem_append_left _ ((mem_tags_relaxed R I a).mpr ha))
        b (by rw [tags_append]; exact List.mem_append_left _ ((mem_tags_relaxed R I b).mpr hb))
    obtain ⟨f,hf⟩ := (compiled_witness_iff H p I ls extra hv hc he).mpr ⟨h,ha.mp hg,hb'.mp hl,hw⟩
    exact ⟨_,of_display_witness H p ls J hj hf⟩

include hv hE hb hprefix hI in
/-- The display solver contract for a literal batch. Window completeness
handles all protected tests together. Placement and product remain the
same geometric premises as for the original display solver. -/
theorem geometry
    (hplace : PlacementRules H p ls (compiled H p I E))
    (hproduct : ProductRules H p ls (compiled H p I E)) :
    DisplayGeometry (sortDirection H p) n (mask H ls) (mask H (prepend p ls))
      (compiled H p I E) (StandardParentBatch.query (levelScope H p) I E) := by
  let R := levelScope H p
  let extra := StandardParentBatch.extra R E
  have hc : valid n (relaxed R I ++ extra) = true := StandardParentBatch.query_valid R hE hv
  have he := StandardParentBatch.tags_extra R hE
  refine ⟨assembly H p ls,?_,full_exact H p ls I E hv hE done hb hprefix hI⟩
  intro J hJ hvJ
  exact local_contracts H p ls I hv extra hc he done hb hprefix hI
    (parent_tests_protected H p E done) hplace hproduct J hJ hvJ

end NspFormalization.StandardParentBatchDisplay
