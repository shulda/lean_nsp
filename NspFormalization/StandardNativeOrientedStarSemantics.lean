import NspFormalization.StandardNativeReflectedMembership
import NspFormalization.StandardNativeRowOrderPlacement
import NspFormalization.StandardNativeOrientedAssembly

namespace NspFormalization.StandardNativeOrientedStarSemantics

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowSemantics StandardNativeRowCompleteness StandardNativeRowFamily
open StandardNativeReflectedMembership
open StandardNativeOrientedQueries (reflectName reflectPacket reflect_valid reflectName_id reflectName_tail
  reflectName_head reflectedIndex reflectedIndex_bound compiled_comparisons)
open StandardParentQueries (Values All Annotated native_iff)
open StandardIndexedCertificate (varOf var_finite Mask problem)
open StandardRowStateSize (ChildState)
open StandardProtectedLevelMotion (WithinValues config keeps_parent_tests)
open StandardWindowAudit (Protected ProtectedRel protected_all)
open HierarchicalProjectionReadout BinaryExtraction Cslib.Complexity
open Cslib.Logic.PL hiding occurrences

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (J I K : Packet A)
variable (D : S → Bool) (f : Name → Name)

private theorem fits_relabel
    (hf : ∀ a ∈ occurrences I, (f a.2).2 = display (f a.2) :: old a.2)
    (g : Values X) :
    MappedAnnotations (mask H (prepend p ls)) f (occurrences I) g ↔
      (∀ a ∈ occurrences I, ∀ b ∈ occurrences I,
        FitsLevel H p (StandardIndexEncoding.cmp (display (f a.2)) (display (f b.2))) (g a.1 a.2) (g b.1 b.2)) ∧
        OldMask I (mask H ls) g := by
  have pair (a : Tag S) (ha : a ∈ occurrences I) (b : Tag S) (hb : b ∈ occurrences I) :
      mask H (prepend p ls) a.1 b.1 (compareIndices (n+1) (f a.2).2 (f b.2).2)
        (A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2)) ↔
      FitsLevel H p (StandardIndexEncoding.cmp (display (f a.2)) (display (f b.2))) (g a.1 a.2) (g b.1 b.2) ∧
      mask H ls a.1 b.1 (compareIndices n (old a.2) (old b.2))
        (A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2)) := by
    rw [hf a ha,hf b hb]
    apply mask_prepend H ls p
  exact ⟨fun h => ⟨fun a ha b hb => ((pair a ha b hb).mp (h a ha b hb)).1,
    fun a ha b hb => ((pair a ha b hb).mp (h a ha b hb)).2⟩,
    fun h a ha b hb => (pair a ha b hb).mpr ⟨h.1 a ha b hb,h.2 a ha b hb⟩⟩

omit [Finite S] [∀ s, Countable (X s)] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] in
private theorem reflect_tail_retain
    (hf : ∀ a ∈ occurrences I, (f a.2).2 = display (f a.2) :: old a.2) :
    ∀ a ∈ occurrences I,
      (reflectName D J K (f a.2)).2 = reflectedIndex D J K (f a.2) :: old a.2 := by
  intro a ha
  unfold reflectName
  simp [hf a ha]

variable [∀ s, Nonempty (X s)]

/-- The reflected compiler reads all old lists and masks through the original
    occurrence names. Only the leading numeric label changes. -/
theorem reflected_query_exact (hv : valid (n+2) (I.1 ++ I.2) = true)
    (hK : valid (n+1) (K.1 ++ K.2) = true)
    (htags : occurrences K = (occurrences I).map (fun a => (a.1,f a.2)))
    (hf : ∀ a, (f a).1 = a.1)
    (htail : ∀ a ∈ occurrences I, (f a.2).2 = display (f a.2) :: old a.2)
    (Tests : Values X → Prop)
    (hlists : ∀ g h : Values X, (∀ a ∈ occurrences I, h a.1 (f a.2) = g a.1 a.2) →
      (All h (K.1 ++ K.2) ↔ Tests g)) :
    ((reflectPacket D J K).1 ++ (reflectPacket D J K).2) ∈ StandardIndexedCertificate.problem (mask H (prepend p ls)) ↔
      Nonempty (Sigma X) ∧ ∃ g : Values X,
        (∀ a ∈ occurrences I, ∀ b ∈ occurrences I,
          FitsLevel H p (StandardIndexEncoding.cmp (reflectedIndex D J K (f a.2)) (reflectedIndex D J K (f b.2)))
            (g a.1 a.2) (g b.1 b.2)) ∧
        OldMask I (mask H ls) g ∧ Tests g := by
  let f' := reflectName D J K
  let G := fun a => f' (f a)
  simp only [reflectPacket,StandardParentPartitionState.relabel,← List.map_append]
  change ((K.1 ++ K.2).map (Constraint.relabel f')) ∈ StandardIndexedCertificate.problem (mask H (prepend p ls)) ↔ _
  rw [relabel_exact _ _ _ (reflectName_id D J K) hK (by
    simpa only [reflectPacket,StandardParentPartitionState.relabel,List.map_append] using reflect_valid D J K (n+1) hK)]
  have tG (a : Tag S) (ha : a ∈ occurrences I) : (G a.2).2 = display (G a.2) :: old a.2 := by
    have hh := reflect_tail_retain J I K D f htail a ha
    change (G a.2).2 = _ at hh
    simp [display,hh]
  have ann (g h : Values X) (hm : ∀ a ∈ occurrences I, h a.1 (f a.2) = g a.1 a.2) :
      MappedAnnotations (mask H (prepend p ls)) f' (occurrences K) h ↔
      (∀ a ∈ occurrences I, ∀ b ∈ occurrences I,
          FitsLevel H p (StandardIndexEncoding.cmp (reflectedIndex D J K (f a.2)) (reflectedIndex D J K (f b.2)))
            (g a.1 a.2) (g b.1 b.2)) ∧ OldMask I (mask H ls) g := by
    have hh : MappedAnnotations (mask H (prepend p ls)) f' (occurrences K) h ↔
        MappedAnnotations (mask H (prepend p ls)) G (occurrences I) g := by
      constructor
      · intro hp a ha b hb
        have h := hp (a.1,f a.2) (htags.symm ▸ List.mem_map.mpr ⟨a,ha,rfl⟩)
          (b.1,f b.2) (htags.symm ▸ List.mem_map.mpr ⟨b,hb,rfl⟩)
        simpa only [G,hm a ha,hm b hb] using h
      · intro hp a ha b hb
        rw [htags] at ha hb
        obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
        obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hb
        simpa only [G,hm a' ha',hm b' hb'] using hp a' ha' b' hb'
    rw [hh,fits_relabel H p ls I G tG]
    have e (a : Tag S) (ha : a ∈ occurrences I) : display (G a.2) = reflectedIndex D J K (f a.2) := by
      have hh := reflect_tail_retain J I K D f htail a ha
      change (G a.2).2 = _ at hh
      simp [display,hh]
    apply and_congr_left
    intro _
    constructor <;> intro H a ha b hb
    · rw [← e a ha,← e b hb]; exact H a ha b hb
    · rw [e a ha,e b hb]; exact H a ha b hb
  constructor
  · rintro ⟨hn,h,hm,hl⟩
    let g : Values X := fun s a => h s (f a)
    have hgh : ∀ a ∈ occurrences I, h a.1 (f a.2) = g a.1 a.2 := fun _ _ => rfl
    exact ⟨hn,g,((ann g h hgh).mp hm).1,((ann g h hgh).mp hm).2,(hlists g h hgh).mp hl⟩
  · rintro ⟨hn,g,hm,ho,hl⟩
    let h : Values X := fun s a => g s (recover (I.1 ++ I.2) a)
    have hgh (a : Tag S) (ha : a ∈ occurrences I) : h a.1 (f a.2) = g a.1 a.2 := by
      change g a.1 (recover (I.1 ++ I.2) (f a.2)) = _
      rw [recover_relabel f hf _ hv a ha]
    exact ⟨hn,h,(ann g h hgh).mpr ⟨hm,ho⟩,(hlists g h hgh).mpr hl⟩

section Base

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (P : Packet A) (hv : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)
variable (hI : valid (n+2) (I.1 ++ I.2) = true)
variable (done : List (Level (A := A))) (hb : ∀ t ∈ done, Before t p) (hprefix : ∀ i, ls i ∈ done)
variable (hP : Protected (done.map (config H)) P)
variable (hE : ∀ c ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) c)

include hv hc hs hI hb hprefix hP hE in
/-- The oriented base query recognizes the original base witness space.
    Its arbitrary oriented label order can be realized without tested spokes. -/
theorem reflected_base_exact :
    let K := compiled baseRow I
    let J := StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra
    ((reflectPacket D J K).1 ++ (reflectPacket D J K).2) ∈ StandardIndexedCertificate.problem (mask H (prepend p ls)) ↔
      Nonempty (Sigma X) ∧ ∃ g, Base H p ls I g := by
  dsimp only
  let K := compiled baseRow I
  let J := StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra
  let f := rename baseRow (occurrences I)
  have tail (a : Tag S) (ha : a ∈ occurrences I) : (f a.2).2 = display (f a.2) :: old a.2 := by
    have e := rename_nonempty baseRow (occurrences I) a.2 (name_ne_nil I n hI a ha)
    simp [f,e,display]
  have hK := query_valid n baseRow I hI
  have hJ := StandardDisplayPacket.compile_valid (levelScope H p) (levelComponent H p) n P extra hc
  have htags := StandardNativeOrientedQueries.base_provenance I
  rw [reflected_query_exact H p ls J I K D f hI hK htags (rename_name _ _) tail (RowLists I baseRow)
    (fun g h hgh => lists_transfer I baseRow g h ((valid_iff _ _).mp hI).1 hgh)]
  have heq (a : Tag S) (ha : a ∈ occurrences I) (b : Tag S) (hb : b ∈ occurrences I) :
      reflectedIndex D J K (f a.2) = reflectedIndex D J K (f b.2) ↔
        display a.2 = display b.2 ∧ child a.2 = child b.2 := by
    have nonnil (c : Tag S) (hc : c ∈ occurrences I) : (f c.2).2 ≠ [] := by rw [tail c hc]; simp
    have h := (compiled_comparisons D (n+1) J I K hJ hs f (rename_name _ _) htags
      a b ha hb (nonnil a ha) (nonnil b hb)).1
    rw [reflectName_head _ _ _ _ (nonnil a ha),reflectName_head _ _ _ _ (nonnil b hb)] at h
    have heads (c : Tag S) (hc : c ∈ occurrences I) : display (f c.2) = index baseRow (occurrences I) c.2 := by
      change display (rename baseRow (occurrences I) c.2) = _
      rw [rename_nonempty _ _ _ (name_ne_nil I n hI c hc)]
      rfl
    rw [heads a ha,heads b hb,index_eq_blocks _ _ _ _ _ _ ha hb] at h
    simpa only [← and_assoc, and_self] using h
  constructor
  · rintro ⟨hn,g,hf,ho,hl⟩
    refine ⟨hn,g,?_,ho,hl⟩
    intro k a ha b hb hd hc
    have h := hf a ha b hb (atRank H p k) (rankLevel_atRank H p k)
    rw [(heq a ha b hb).mpr ⟨hd,hc⟩,StandardIndexEncoding.cmp_self] at h
    exact fun hs => h.2.2 hs rfl
  · rintro ⟨hn,g,hg⟩
    let l (i : Sigma (RowVar I)) : Fin ((occurrences K).length+1) :=
      ⟨reflectedIndex D J K (f (tag I i).2),Nat.lt_succ_of_le (reflectedIndex_bound _ _ _ _)⟩
    have el (i j : Sigma (RowVar I)) : l i = l j ↔ label I baseRow i = label I baseRow j := by
      rw [label_eq,Fin.ext_iff]
      exact heq _ (tag_mem I i) _ (tag_mem I j)
    obtain ⟨z,_,hz,hl,hor⟩ := StandardNativeRowOrderPlacement.place_with_labels
      H p ls I P hv done hb hprefix extra hs hP hE baseRow l none (fun _ => False)
      el (fun i he => False.elim (by
        have hci := (centre_label_iff I baseRow i).mp he
        simp [centre,inDisplay,baseRow] at hci))
      (fun i hi => False.elim (by
        have hti := (tested_label_iff I baseRow i).mp hi
        simp [target,inDisplay,baseRow] at hti))
      g hg hg.2.2 (fun _ _ _ _ hn => nomatch hn)
    refine ⟨hn,z,?_,hz.2.1,hl⟩
    intro a ha b hb
    let i : Sigma (RowVar I) := ⟨a.1,varOf (I.1 ++ I.2) a.1 a.2 ha⟩
    let j : Sigma (RowVar I) := ⟨b.1,varOf (I.1 ++ I.2) b.1 b.2 hb⟩
    have ht (k : Component H p) (u v : Sigma (RowVar I)) (h : l u = l v) :=
      (base_ties H p I z).mpr hz.1 k u v ((el u v).mp h)
    exact StandardNativeRowAtlas.fits_of_orders H l p (values I z) ht hor i j

end Base

end NspFormalization.StandardNativeOrientedStarSemantics
