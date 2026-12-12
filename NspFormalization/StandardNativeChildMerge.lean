import NspFormalization.StandardNativeRowFamily

namespace NspFormalization.StandardNativeChildMerge

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowReadout StandardNativeRowSemantics StandardNativeRowFamily
open StandardParentQueries (Values All)
open StandardRowState (legal rename merge)
open StandardRowStateSize (ChildState)
open HierarchicalProjectionReadout BinaryExtraction Cslib.Complexity
open Cslib.Logic.PL hiding occurrences

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [DecidableEq S]

variable [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)

private theorem full_fields (hv : valid (n+2) (I.1 ++ I.2) = true) (g : Values X) :
    (assembly H p ls I).Full g ↔ ChildTies H p I g ∧ OldMask I (mask H ls) g ∧
      All g (I.1 ++ I.2) := by
  rw [full_iff H p ls I hv g]
  simp only [Full,Base,RowLists,All,List.forall_mem_append]
  constructor
  · rintro ⟨⟨ht,hm,_,hl₂⟩,hl₁⟩
    exact ⟨ht,hm,hl₁,hl₂⟩
  · rintro ⟨ht,hm,hl₁,hl₂⟩
    exact ⟨⟨ht,hm,fun c hc => Or.inr (hl₁ c hc),hl₂⟩,hl₁⟩

private def MergeTies (d : Nat) (C : List Nat) (g : Values X) : Prop :=
  ∀ k : Component H p, ∀ a ∈ occurrences I, ∀ b ∈ occurrences I,
    display a.2 = display b.2 →
    (child a.2 = child b.2 ∨
      (d ≠ 0 ∧ display a.2 = d ∧ child a.2 ∈ legal I d C ∧ child b.2 ∈ legal I d C)) →
    ¬ H.Strict (atRank H p k) (g a.1 a.2) (g b.1 b.2)

private theorem merge_transport (hv : valid (n+2) (I.1 ++ I.2) = true)
    (d : Nat) (C : List Nat) (g h : Values X)
    (ha : ∀ a ∈ occurrences I, h a.1 (rename d (legal I d C) a.2) = g a.1 a.2) :
    (assembly H p ls (merge I d C)).Full h ↔ MergeTies H p I d C g ∧
      OldMask I (mask H ls) g ∧ All g (I.1 ++ I.2) := by
  let f := rename d (legal I d C)
  let reindex (a : Tag S) : Tag S := (a.1,f a.2)
  have ho : occurrences (merge I d C) = (occurrences I).map reindex :=
    StandardRowState.occurrences_merge I d C ((valid_iff _ _).mp hv).1
  have hm (a : Tag S) (ham : a ∈ occurrences I) : reindex a ∈ occurrences (merge I d C) := by
    rw [ho]
    exact List.mem_map.mpr ⟨a,ham,rfl⟩
  have masks : OldMask (merge I d C) (mask H ls) h ↔ OldMask I (mask H ls) g := by
    constructor
    · intro hx a ham b hbm
      simpa only [reindex,f,StandardRowState.rename_old,ha a ham,ha b hbm] using
        hx (reindex a) (hm a ham) (reindex b) (hm b hbm)
    · intro hx a ham b hbm
      rw [ho] at ham hbm
      obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ham
      obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hbm
      simpa only [reindex,f,StandardRowState.rename_old,ha a' ha',ha b' hb'] using hx a' ha' b' hb'
  have lists : All h ((merge I d C).1 ++ (merge I d C).2) ↔ All g (I.1 ++ I.2) := by
    change (All h (I.1.map (Constraint.relabel f) ++ I.2.map (Constraint.relabel f)) ↔ _)
    rw [← List.map_append]
    exact all_relabel f g h _ ha
  have ties : ChildTies H p (merge I d C) h ↔ MergeTies H p I d C g := by
    constructor
    · intro ht k a ham b hbm hd he
      have hdisplay : display (reindex a).2 = display (reindex b).2 := by
        simpa only [reindex,f,StandardRowState.rename_display] using hd
      have hchild := (StandardRowState.merge_eq_iff n I d C hv a b ham hbm hd).mpr he
      simpa only [reindex,f,ha a ham,ha b hbm] using
        ht k (reindex a) (hm a ham) (reindex b) (hm b hbm) hdisplay hchild
    · intro ht k a ham b hbm hd he
      rw [ho] at ham hbm
      obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ham
      obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hbm
      have hdisplay : display a'.2 = display b'.2 := by
        simpa only [reindex,f,StandardRowState.rename_display] using hd
      have hchild := (StandardRowState.merge_eq_iff n I d C hv a' b' ha' hb' hdisplay).mp he
      simpa only [reindex,f,ha a' ha',ha b' hb'] using ht k a' ha' b' hb' hdisplay hchild
  rw [full_fields H p ls _ (StandardRowState.merge_valid n I d C hv) h,ties,masks,lists]

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]

/-- A certified literal merger preserves satisfiability of the full native row assembly. -/
theorem merge_exact (P : Packet A) (hv : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
    (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
    (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
    (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)
    (hI : valid (n+2) (I.1 ++ I.2) = true) (C : StandardRowOrder.Order)
    (hcert : (assembly H p ls I).MergeCertificate (StandardChildController.moveDisplay C)
      (StandardChildController.moveLabels C)) :
    (∃ h, (assembly H p ls (StandardChildController.merged I C)).Full h) ↔
      ∃ g, (assembly H p ls I).Full g := by
  let d := StandardChildController.moveDisplay C
  let labels := StandardChildController.moveLabels C
  let f := rename d (legal I d labels)
  change (∃ h, (assembly H p ls (merge I d labels)).Full h) ↔ _
  constructor
  · rintro ⟨h,hh⟩
    let g : Values X := fun s a => h s (f a)
    obtain ⟨ht,hm,hl⟩ := (merge_transport H p ls I hI d labels g h (fun _ _ => rfl)).mp hh
    exact ⟨g,(full_fields H p ls I hI g).mpr
      ⟨fun k a ha b hb hd heq => ht k a ha b hb hd (Or.inl heq),hm,hl⟩⟩
  · rintro ⟨g,hg⟩
    let h : Values X := fun s a => g s (recover (I.1 ++ I.2) a)
    have hagree (a : Tag S) (ha : a ∈ occurrences I) : h a.1 (f a.2) = g a.1 a.2 := by
      change g a.1 (recover (I.1 ++ I.2) (f a.2)) = g a.1 a.2
      rw [recover_relabel f (StandardRowState.rename_id d (legal I d labels)) _ hI a ha]
    obtain ⟨ht,hm,hl⟩ := (full_fields H p ls I hI g).mp hg
    refine ⟨h,(merge_transport H p ls I hI d labels g h hagree).mpr ⟨?_,hm,hl⟩⟩
    intro k a ha b hb hd heq
    rcases heq with heq | ⟨_,had,hax,hby⟩
    · exact ht k a ha b hb hd heq
    · have hax' := ((StandardRowState.legal_iff I d labels _).mp hax).1
      have hby' := ((StandardRowState.legal_iff I d labels _).mp hby).1
      have hbase := ((full_iff H p ls I hI g).mp hg).1
      obtain ⟨R,hR⟩ := base_read H p ls I P hv extra hc he hs g hbase d (child a.2) (hcert.1 hax')
      have hsign := hcert.2.2 g hg (child a.2) hax' (child b.2) hby'
      exact (signAt_eq H p I g d R hR a b ha hb had (hd.symm.trans had)).mp hsign k

end NspFormalization.StandardNativeChildMerge
