import NspFormalization.StandardDisplayPacket
import NspFormalization.StandardHierarchyPrefix

namespace NspFormalization.StandardNativeWindowSemantics

open StandardIndexEncoding StandardParentQueries StandardHierarchyPrefix
open StandardIndexedCertificate (Var varOf Mask problem)
open HierarchicalProjectionReadout SafeBandProjectedAP
open BinaryExtraction Cslib.Complexity
open Cslib.Logic.PL hiding occurrences

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Reassembly
variable (I : Packet A)

/-- The stripped names of actual occurrences are injective on each sort.
    Validity rules out different annotations with the same numeric name. -/
theorem stripped_injective [DecidableEq S] (d : Nat)
    (hv : valid (d+1) (I.1 ++ I.2) = true) (s : S) :
    Function.Injective (fun i : Var (I.1 ++ I.2) s => strip i.down.val) := by
  intro i j h
  have hn := congrArg (fun a : Name => a.1) h
  change i.down.val.1 = j.down.val.1 at hn
  have he := ((valid_iff _ _).mp hv).2.2 (s,i.down.val) i.down.property
    (s,j.down.val) j.down.property hn
  cases i with | up i => cases j with | up j =>
    exact congrArg ULift.up (Subtype.ext (congrArg Prod.snd he))

/-- Read a finite moved occurrence diagram on stripped names. Names not
    present in this input retain their old values. -/
noncomputable def reassemble (g : Values X) (z : Assignment (Var (I.1 ++ I.2)) X) : Values X := by
  classical
  exact fun s a => if h : ∃ i : Var (I.1 ++ I.2) s, strip i.down.val = a then z s (Classical.choose h) else g s a

theorem reassemble_on [DecidableEq S] (d : Nat) (hv : valid (d+1) (I.1 ++ I.2) = true)
    (g : Values X) (z : Assignment (Var (I.1 ++ I.2)) X) (s : S) (i : Var (I.1 ++ I.2) s) :
    reassemble I g z s (strip i.down.val) = z s i := by
  classical
  let h : ∃ j : Var (I.1 ++ I.2) s, strip j.down.val = strip i.down.val := ⟨i,rfl⟩
  unfold reassemble
  rw [dite_eq_left h]
  rw [stripped_injective I d hv s (Classical.choose_spec h)]

theorem reassemble_off (g : Values X) (z : Assignment (Var (I.1 ++ I.2)) X) (s : S) (a : Name)
    (hn : ¬ ∃ i : Var (I.1 ++ I.2) s, strip i.down.val = a) :
    reassemble I g z s a = g s a := by
  classical
  simp [reassemble,hn]

end Reassembly

section Semantics
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (p : Level (A := A)) (I : Packet A)

/-- Actual conditional window comparisons on the original provisional packet.
    Equal display labels impose no equality on child values. -/
def ParentWindows (g : Values X) : Prop :=
  ∀ k : Component H p, ∀ a ∈ occurrences I, ∀ b ∈ occurrences I,
    H.Together (atRank H p k) (g a.1 (strip a.2)) (g b.1 (strip b.2)) →
    StandardDisplayPacket.labelTag (levelComponent H p) (occurrences I) a <
      StandardDisplayPacket.labelTag (levelComponent H p) (occurrences I) b →
    H.Oriented (atRank H p k) (g a.1 (strip a.2)) (g b.1 (strip b.2))

/-- The actual literal name of an occurrence after adding a display header. -/
noncomputable def headerName (a : Name) : Name :=
  StandardDisplayPacket.addHeader (StandardDisplayPacket.table (levelComponent H p) (occurrences I)) a

@[simp] theorem strip_headerName (a : Name) : strip (headerName H p I a) = a := rfl

/-- The compiled packet uses these names, without treating its provisional
    display header as a prescribed order index within a display. -/
def ChildWindows (J : Packet A) (g : Values X) : Prop :=
  ∀ k : Component H p, ∀ a ∈ occurrences J, ∀ b ∈ occurrences J,
    H.Together (atRank H p k) (g a.1 a.2) (g b.1 b.2) →
    StandardRowQueries.display a.2 < StandardRowQueries.display b.2 →
    H.Oriented (atRank H p k) (g a.1 a.2) (g b.1 b.2)

/-- Only the old annotations are prescribed; the leading header marks a window. -/
def OldAnnotated {d : Nat} (M : Mask A d) (J : Packet A) (g : Values X) : Prop :=
  ∀ a ∈ occurrences J, ∀ b ∈ occurrences J,
    M a.1 b.1 (compareIndices d (strip a.2).2 (strip b.2).2)
      (A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2))

def DisplayWitness {d : Nat} (ls : Fin d → Level (A := A)) (J : Packet A) (g : Values X) : Prop :=
  OldAnnotated (mask H ls) J g ∧ All g (J.1 ++ J.2) ∧ ChildWindows H p J g

variable {d : Nat} (ls : Fin d → Level (A := A)) (extra : Input A)

/-- A semantic assignment on the protected names and a semantic assignment
    on the actual display names agree on the source tags. -/
theorem windows_transfer (J : Packet A) (g h : Values X)
    (hv : valid (d+1) (I.1 ++ I.2) = true)
    (htags : ∀ a : Tag S, a ∈ occurrences J ↔
      ∃ b ∈ occurrences I, a = (b.1,headerName H p I (strip b.2)))
    (ha : ∀ a ∈ occurrences I, h a.1 (headerName H p I (strip a.2)) = g a.1 (strip a.2)) :
    ChildWindows H p J h ↔ ParentWindows H p I g := by
  have hlabel (a : Tag S) (hm : a ∈ occurrences I) :
      StandardRowQueries.display (headerName H p I (strip a.2)) =
        StandardDisplayPacket.labelTag (levelComponent H p) (occurrences I) a :=
    StandardDisplayPacket.header_of_occurrence _ d I hv a hm
  constructor
  · intro hw k a ham b hbm ht hl
    have ham' := (htags (a.1,headerName H p I (strip a.2))).mpr ⟨a,ham,rfl⟩
    have hbm' := (htags (b.1,headerName H p I (strip b.2))).mpr ⟨b,hbm,rfl⟩
    have hh := hw k _ ham' _ hbm'
    change (H.Together (atRank H p k) (h a.1 (headerName H p I (strip a.2))) (h b.1 (headerName H p I (strip b.2))) →
      StandardRowQueries.display (headerName H p I (strip a.2)) < StandardRowQueries.display (headerName H p I (strip b.2)) →
      H.Oriented (atRank H p k) (h a.1 (headerName H p I (strip a.2))) (h b.1 (headerName H p I (strip b.2)))) at hh
    rw [ha a ham,ha b hbm,hlabel a ham,hlabel b hbm] at hh
    exact hh ht hl
  · intro hw k a ham b hbm ht hl
    obtain ⟨a',ha',rfl⟩ := (htags a).mp ham
    obtain ⟨b',hb',rfl⟩ := (htags b).mp hbm
    change H.Together _ (h a'.1 _) (h b'.1 _) at ht
    change StandardRowQueries.display (headerName H p I (strip a'.2)) <
      StandardRowQueries.display (headerName H p I (strip b'.2)) at hl
    change H.Oriented _ (h a'.1 _) (h b'.1 _)
    rw [ha a' ha',ha b' hb'] at ht ⊢
    rw [hlabel a' ha',hlabel b' hb'] at hl
    exact hw k a' ha' b' hb' ht hl

/-- The old index comparisons are exactly those read on the stripped original
    packet, independently of the choice of display headers. -/
theorem oldAnnotated_transfer (M : Mask A d) (J : Packet A) (g h : Values X)
    (htags : ∀ a : Tag S, a ∈ occurrences J ↔
      ∃ b ∈ occurrences I, a = (b.1,headerName H p I (strip b.2)))
    (ha : ∀ a ∈ occurrences I, h a.1 (headerName H p I (strip a.2)) = g a.1 (strip a.2)) :
    OldAnnotated M J h ↔ Annotated M g (original I) := by
  unfold Annotated
  rw [tags_original]
  constructor
  · intro hm a ha' b hb'
    obtain ⟨a',ham,rfl⟩ := List.mem_map.mp ha'
    obtain ⟨b',hbm,rfl⟩ := List.mem_map.mp hb'
    have hh := hm _ ((htags _).mpr ⟨a',ham,rfl⟩) _ ((htags _).mpr ⟨b',hbm,rfl⟩)
    simpa only [strip_headerName,ha a' ham,ha b' hbm,stripTag] using hh
  · intro hm a ham b hbm
    obtain ⟨a',ha',rfl⟩ := (htags a).mp ham
    obtain ⟨b',hb',rfl⟩ := (htags b).mp hbm
    have hh := hm (stripTag a') (List.mem_map.mpr ⟨a',ha',rfl⟩)
      (stripTag b') (List.mem_map.mpr ⟨b',hb',rfl⟩)
    simpa only [strip_headerName,ha a' ha',ha b' hb',stripTag] using hh

/-- The extra constraints use only variables already present in the packet;
    in particular this covers the single separation test. -/
theorem compiled_tags (hv : valid d (relaxed (levelScope H p) I ++ extra) = true)
    (he : ∀ a ∈ tags extra, a ∈ tags (original I)) (a : Tag S) :
    a ∈ occurrences (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) I extra) ↔
      ∃ b ∈ occurrences I, a = (b.1,headerName H p I (strip b.2)) :=
  StandardDisplayPacket.occurrences_compile (levelScope H p) _ d I extra hv he a

/-- The literal compiled lists are exactly the relaxed lists plus the extra
    tests, with no change other than the display header. -/
theorem all_compile_transfer (g h : Values X)
    (he : ∀ a ∈ tags extra, a ∈ tags (original I))
    (ha : ∀ a ∈ occurrences I, h a.1 (headerName H p I (strip a.2)) = g a.1 (strip a.2)) :
    All h ((StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) I extra).1 ++
      (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) I extra).2) ↔
    All g (relaxed (levelScope H p) I ++ extra) := by
  have hh (a : Tag S) (hm : a ∈ tags (relaxed (levelScope H p) I ++ extra)) :
      h a.1 (headerName H p I a.2) = g a.1 a.2 := by
    rw [tags_append,List.mem_append] at hm
    have hm' := hm.elim ((mem_tags_relaxed (levelScope H p) I a).mp) (he a)
    rw [tags_original] at hm'
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm'
    exact ha b hb
  change All h (((StandardDisplayPacket.splitPacket (levelScope H p) I extra).1.map
    (Constraint.relabel (headerName H p I))) ++ ((StandardDisplayPacket.splitPacket (levelScope H p) I extra).2.map
    (Constraint.relabel (headerName H p I)))) ↔ _
  rw [← List.map_append,StandardDisplayPacket.split_flat]
  exact all_relabel (headerName H p I) g h _ hh

/-- Exact semantics of the display packet, before its child labels are
    introduced. The old prefix and literal lists are not weakened. -/
theorem compiled_witness_iff (hv : valid (d+1) (I.1 ++ I.2) = true)
    (hc : valid d (relaxed (levelScope H p) I ++ extra) = true)
    (he : ∀ a ∈ tags extra, a ∈ tags (original I)) :
    (∃ h : Values X, DisplayWitness H p ls
      (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) I extra) h) ↔
    (∃ g : Values X, Annotated (mask H ls) g (original I) ∧
      All g (relaxed (levelScope H p) I ++ extra) ∧ ParentWindows H p I g) := by
  let J := StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) I extra
  have ht := compiled_tags H p I extra hc he
  constructor
  · rintro ⟨h,hm,hl,hw⟩
    let g : Values X := fun s a => h s (headerName H p I a)
    have ha : ∀ a ∈ occurrences I, h a.1 (headerName H p I (strip a.2)) = g a.1 (strip a.2) := fun _ _ => rfl
    exact ⟨g,(oldAnnotated_transfer H p I _ J g h ht ha).mp hm,
      (all_compile_transfer H p I extra g h he ha).mp hl,
      (windows_transfer H p I J g h hv ht ha).mp hw⟩
  · rintro ⟨g,hm,hl,hw⟩
    let h : Values X := fun s a => g s (strip a)
    have ha : ∀ a ∈ occurrences I, h a.1 (headerName H p I (strip a.2)) = g a.1 (strip a.2) := fun _ _ => rfl
    exact ⟨h,(oldAnnotated_transfer H p I _ J g h ht ha).mpr hm,
      (all_compile_transfer H p I extra g h he ha).mpr hl,
      (windows_transfer H p I J g h hv ht ha).mpr hw⟩

/-- Base display packets have exactly the windowed relaxation semantics. -/
theorem base_witness_iff (hv : valid (d+1) (I.1 ++ I.2) = true) :
    (∃ h : Values X, DisplayWitness H p ls
      (StandardDisplayPacket.base (levelScope H p) (levelComponent H p) I) h) ↔
    (∃ g : Values X, Annotated (mask H ls) g (original I) ∧
      All g (relaxed (levelScope H p) I) ∧ ParentWindows H p I g) := by
  simpa only [StandardDisplayPacket.base,List.append_nil] using
    (compiled_witness_iff H p I ls [] hv (by simpa using relaxed_valid (levelScope H p) d I hv)
      (by simp [tags]))

/-- Separation packets retain the same windows and exactly the additional
    disequality test requested by the parent algorithm. -/
theorem separation_witness_iff (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (hv : valid (d+1) (I.1 ++ I.2) = true) :
    (∃ h : Values X, DisplayWitness H p ls
      (StandardDisplayPacket.separation (levelScope H p) (levelComponent H p) I a b) h) ↔
    (∃ g : Values X, Annotated (mask H ls) g (original I) ∧
      All g (separated (levelScope H p) I a b) ∧ ParentWindows H p I g) := by
  let R := levelScope H p
  let c := testC R false a b
  have hp : (relaxed R I ++ [c]).Perm (separated R I a b) := by
    simpa only [StandardParentQueries.separated,List.append_nil] using
      (List.perm_middle (a := c) (l₁ := relaxed R I) (l₂ := []))
  have he : ∀ q ∈ tags [c], q ∈ tags (original I) := by
    intro q hq
    apply (mem_tags_separated R I a b q ha hb).mp
    change q ∈ tagsC c ++ tags (relaxed R I)
    exact List.mem_append_left _ (by simpa [tags] using hq)
  have hc := (StandardDisplayPacket.valid_perm d _ _ hp).mpr (separated_valid R d I a b ha hb hv)
  rw [StandardDisplayPacket.separation,compiled_witness_iff H p I ls [c] hv hc he]
  have hall (g : Values X) : All g (relaxed R I ++ [c]) ↔ All g (separated R I a b) := by
    simp only [All,hp.mem_iff]
  constructor <;> rintro ⟨g,hm,hl,hw⟩
  · exact ⟨g,hm,(hall g).mp hl,hw⟩
  · exact ⟨g,hm,(hall g).mpr hl,hw⟩

/-- Windowed base witnesses are necessarily witnesses of the original
    relaxation. This direction needs no placement theorem. -/
theorem base_witness_sound [∀ s, Nonempty (X s)]
    (hv : valid (d+1) (I.1 ++ I.2) = true) (hp : Nonempty (Sigma X))
    (hs : ∃ h : Values X, DisplayWitness H p ls
      (StandardDisplayPacket.base (levelScope H p) (levelComponent H p) I) h) :
    relaxed (levelScope H p) I ∈ problem (mask H ls) := by
  obtain ⟨g,hm,hl,_⟩ := (base_witness_iff H p I ls hv).mp hs
  exact (native_iff _ _ (relaxed_valid (levelScope H p) d I hv)).mpr
    ⟨hp,g,(annotated_relaxed (levelScope H p) _ g I).mpr hm,hl⟩

/-- The extra disequality in a separation witness is preserved literally. -/
theorem separation_witness_sound [∀ s, Nonempty (X s)]
    (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (hv : valid (d+1) (I.1 ++ I.2) = true) (hp : Nonempty (Sigma X))
    (hs : ∃ h : Values X, DisplayWitness H p ls
      (StandardDisplayPacket.separation (levelScope H p) (levelComponent H p) I a b) h) :
    StandardParentQueries.separated (levelScope H p) I a b ∈ problem (mask H ls) := by
  obtain ⟨g,hm,hl,_⟩ := (separation_witness_iff H p I ls a b ha hb hv).mp hs
  exact (native_iff _ _ (separated_valid (levelScope H p) d I a b ha hb hv)).mpr
    ⟨hp,g,(annotated_separated (levelScope H p) _ g I a b ha hb).mpr hm,hl⟩

end Semantics
end NspFormalization.StandardNativeWindowSemantics
