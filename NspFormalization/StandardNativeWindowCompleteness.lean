import NspFormalization.StandardNativeDisplayWindows
import NspFormalization.StandardProtectedLevelMotion
import NspFormalization.StandardNativeWindowSemantics

namespace NspFormalization.StandardNativeWindowCompleteness

open StandardIndexEncoding StandardParentQueries StandardHierarchyPrefix
open StandardIndexedCertificate (Var varOf Mask problem left_mem right_mem)
open HierarchicalProjectionReadout SafeBandProjectedAP
open StandardNativeDisplayWindows StandardProtectedLevelMotion StandardWindowAudit
open BinaryExtraction Cslib.Complexity
open Cslib.Logic.PL hiding occurrences

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (p : Level (A := A)) (I : Packet A)

/-- A finite move, read on the stripped names and extended by the original
    values on unused names, moves points only within actual parents. -/
theorem within_of_agreement {g h : Values X} {z : Assignment (PacketVar I) X}
    (hm : LevelMove (levelAtlas H p) (packetLabel H p I) (packetValues I g) z)
    (hon : ∀ s (i : PacketVar I s), h s (strip i.down.val) = z s i)
    (hoff : ∀ s a, (¬ ∃ i : PacketVar I s, strip i.down.val = a) → h s a = g s a) :
    WithinValues H p g h := by
  classical
  intro s a
  by_cases he : ∃ i : PacketVar I s, strip i.down.val = a
  · obtain ⟨i,rfl⟩ := he
    rw [hon s i]
    have hp := hm.parent s i
    change (levelChart H p).value s (z s i) = (levelChart H p).value s (g s (strip i.down.val)) at hp
    cases hv : (levelChart H p).value s (g s (strip i.down.val)) with
    | none =>
      exact Or.inl (hm.absent s i hv).symm
    | some q => exact Or.inr ⟨q,hv,hp.trans hv⟩
  · exact Or.inl (hoff s a he).symm

/-- The actual parent relaxation is invariant under the finite window move
    read on the very same occurring names. -/
theorem source_kept {d : Nat} (hv : valid (d+1) (I.1 ++ I.2) = true)
    {g h : Values X} {z : Assignment (PacketVar I) X}
    (hm : LevelMove (levelAtlas H p) (packetLabel H p I) (packetValues I g) z)
    (hon : ∀ s (i : PacketVar I s), h s (strip i.down.val) = z s i)
    (c : InConstraint A) (hc : c ∈ I.1) :
    Holds g (relaxC (levelScope H p) c) ↔ Holds h (relaxC (levelScope H p) c) := by
  have hc' := List.mem_append_left I.2 hc
  have hw := ((valid_iff _ _).mp hv).1 c hc'
  rcases c with ⟨r,l⟩
  cases r with
  | inl s =>
    cases l with
    | nil => simp [StandardNetwork.arity] at hw
    | cons a rest =>
      cases rest with
      | nil => simp [relaxC,chooseRel,relaxRel,Holds]
      | cons b rest => simp [StandardNetwork.arity] at hw
  | inr r =>
    rcases r with ⟨s,t,L⟩
    cases l with
    | nil => simp [StandardNetwork.arity] at hw
    | cons a rest =>
      cases rest with
      | nil => simp [StandardNetwork.arity] at hw
      | cons b rest =>
        cases rest with
        | cons e rest => simp [StandardNetwork.arity] at hw
        | nil =>
          let i := varOf (I.1 ++ I.2) s a (left_mem hc')
          let j := varOf (I.1 ++ I.2) t b (right_mem hc')
          rw [relaxed_pair_iff H p,relaxed_pair_iff H p]
          have hi := hon s i
          have hj := hon t j
          change h s (strip a) = z s i at hi
          change h t (strip b) = z t j at hj
          rw [hi,hj]
          exact packet_relaxed_list H p I hm ⟨s,i⟩ ⟨t,j⟩ L

/-- The hard list of the split compiler packet contains only earlier tests
    and current equality/disequality tests, with no arbitrary source list. -/
theorem split_protected (done : List (Level (A := A))) (extra : Input A)
    (hI : Protected (done.map (config H)) I)
    (he : ∀ c ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) c) :
    Protected ((p :: done).map (config H)) (StandardDisplayPacket.splitPacket (levelScope H p) I extra) := by
  have hp := protected_compile (done.map (config H)) (config H p) I extra hI he
  have hq := (protected_relabel _ _ strip).mpr hp
  change Protected ((p :: done).map (config H))
    (StandardDisplayPacket.stripped (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) I extra)) at hq
  rwa [StandardDisplayPacket.stripped_compile] at hq

/-- All source lists and all protected lists survive simultaneously, including
    any additional equality/disequality test at a processed level. -/
theorem lists_kept {d : Nat} (hv : valid (d+1) (I.1 ++ I.2) = true)
    (done : List (Level (A := A))) (hb : ∀ q ∈ done, Before q p) (extra : Input A)
    (hI : Protected (done.map (config H)) I)
    (he : ∀ c ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) c)
    {g h : Values X} {z : Assignment (PacketVar I) X}
    (hm : LevelMove (levelAtlas H p) (packetLabel H p I) (packetValues I g) z)
    (hon : ∀ s (i : PacketVar I s), h s (strip i.down.val) = z s i)
    (hw : WithinValues H p g h) :
    All g (relaxed (levelScope H p) I ++ extra) ↔ All h (relaxed (levelScope H p) I ++ extra) := by
  let J := StandardDisplayPacket.splitPacket (levelScope H p) I extra
  have hj : J.1 ++ J.2 = relaxed (levelScope H p) I ++ extra := StandardDisplayPacket.split_flat _ _ _
  have hs : All g J.1 ↔ All h J.1 := by
    constructor <;> intro ha c hc
    · obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hc
      exact (source_kept H p I hv hm hon b hb').mp (ha _ (List.mem_map.mpr ⟨b,hb',rfl⟩))
    · obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hc
      exact (source_kept H p I hv hm hon b hb').mpr (ha _ (List.mem_map.mpr ⟨b,hb',rfl⟩))
  have ht := protected_all _ (keeps_parent_tests H done hb hw) J (split_protected H p I done extra hI he)
  rw [← hj]
  constructor <;> intro ha c hc
  · rcases List.mem_append.mp hc with hc | hc
    · exact hs.mp (fun b hb' => ha b (List.mem_append_left _ hb')) c hc
    · exact ht.mp (fun b hb' => ha b (List.mem_append_right _ hb')) c hc
  · rcases List.mem_append.mp hc with hc | hc
    · exact hs.mpr (fun b hb' => ha b (List.mem_append_left _ hb')) c hc
    · exact ht.mpr (fun b hb' => ha b (List.mem_append_right _ hb')) c hc


open StandardNativeWindowSemantics

/-- The windowed witness has exactly the same parent assignment and earlier
    annotation constraints as the given witness, and preserves every list
    of the relaxation with protected background. -/
theorem windowed_assignment {d : Nat} (ls : Fin d → Level (A := A))
    (hv : valid (d+1) (I.1 ++ I.2) = true)
    (done : List (Level (A := A))) (hb : ∀ q ∈ done, Before q p)
    (hprefix : ∀ i, ls i ∈ done) (extra : Input A)
    (hI : Protected (done.map (config H)) I)
    (he : ∀ c ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) c)
    (g : Values X) :
    ∃ h : Values X, WithinValues H p g h ∧
      (Annotated (mask H ls) g (original I) ↔ Annotated (mask H ls) h (original I)) ∧
      (All g (relaxed (levelScope H p) I ++ extra) ↔ All h (relaxed (levelScope H p) I ++ extra)) ∧
      ParentWindows H p I h := by
  obtain ⟨z,hm,hwin⟩ := packet_windows H p I g
  let h := reassemble I g z
  have hon (s : S) (i : PacketVar I s) : h s (strip i.down.val) = z s i := reassemble_on I d hv g z s i
  have hoff (s : S) (a : Name) (hn : ¬ ∃ i : PacketVar I s, strip i.down.val = a) : h s a = g s a :=
    reassemble_off I g z s a hn
  have hw := within_of_agreement H p I hm hon hoff
  refine ⟨h,hw,annotated_kept H ls (fun i => hb _ (hprefix i)) hw _,
    lists_kept H p I hv done hb extra hI he hm hon hw,?_⟩
  intro k a ha b hba ht hl
  let i := varOf (I.1 ++ I.2) a.1 a.2 ha
  let j := varOf (I.1 ++ I.2) b.1 b.2 hba
  have hi := hon a.1 i
  have hj := hon b.1 j
  change h a.1 (strip a.2) = z a.1 i at hi
  change h b.1 (strip b.2) = z b.1 j at hj
  rw [hi,hj] at ht ⊢
  exact hwin k ⟨a.1,i⟩ ⟨b.1,j⟩ ht hl

variable [∀ s, Nonempty (X s)] {d : Nat} (ls : Fin d → Level (A := A))
variable (hv : valid (d+1) (I.1 ++ I.2) = true)
variable (done : List (Level (A := A))) (hb : ∀ q ∈ done, Before q p)
variable (hprefix : ∀ i, ls i ∈ done) (hI : Protected (done.map (config H)) I)

include hv done hb hprefix hI
/-- The actual base compiler is complete and sound for its window semantics
    on the protected domain. The arbitrary-hard-list counterexample is
    excluded precisely by the processed-level condition. -/
theorem base_witness_exact (hp : Nonempty (Sigma X)) :
    (∃ h : Values X, DisplayWitness H p ls
      (StandardDisplayPacket.base (levelScope H p) (levelComponent H p) I) h) ↔
    relaxed (levelScope H p) I ∈ problem (mask H ls) := by
  refine ⟨base_witness_sound H p I ls hv hp,?_⟩
  intro hs
  obtain ⟨_,g,hm,hl⟩ := (native_iff _ _ (relaxed_valid (levelScope H p) d I hv)).mp hs
  obtain ⟨h,_,ha,hb',hw⟩ := windowed_assignment H p I ls hv done hb hprefix [] hI (by simp) g
  exact (base_witness_iff H p I ls hv).mpr ⟨h,ha.mp ((annotated_relaxed _ _ g I).mp hm),
    by simpa using hb'.mp (by simpa using hl),hw⟩

/-- The same argument gives completeness of every actually selected
    separation query, retaining the current disequality as a hard test. -/
theorem separation_witness_exact (a b : Tag S) (ha : a ∈ occurrences I) (hab : b ∈ occurrences I)
    (hp : Nonempty (Sigma X)) :
    (∃ h : Values X, DisplayWitness H p ls
      (StandardDisplayPacket.separation (levelScope H p) (levelComponent H p) I a b) h) ↔
    separated (levelScope H p) I a b ∈ problem (mask H ls) := by
  refine ⟨separation_witness_sound H p I ls a b ha hab hv hp,?_⟩
  intro hs
  let R := levelScope H p
  let c := testC R false a b
  have hperm : (relaxed R I ++ [c]).Perm (separated R I a b) := by
    simpa only [StandardParentQueries.separated,List.append_nil] using
      (List.perm_middle (a := c) (l₁ := relaxed R I) (l₂ := []))
  have he : ∀ r ∈ ([c] : Input A).map Constraint.rel, ProtectedRel ((p :: done).map (config H)) r := by
    intro r hr
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hr
    exact ⟨config H p,List.mem_map.mpr ⟨p,List.mem_cons_self,rfl⟩,false,a.1,b.1,hr⟩
  obtain ⟨_,g,hm,hl⟩ := (native_iff _ _ (separated_valid R d I a b ha hab hv)).mp hs
  obtain ⟨h,_,hm',hl',hw⟩ := windowed_assignment H p I ls hv done hb hprefix [c] hI he g
  have hl₀ : All g (relaxed R I ++ [c]) := fun e he' => hl e (hperm.mem_iff.mp he')
  have hl₁ : All h (separated R I a b) := fun e he' => hl'.mp hl₀ e (hperm.mem_iff.mpr he')
  exact (separation_witness_iff H p I ls a b ha hab hv).mpr
    ⟨h,hm'.mp ((annotated_separated R _ g I a b ha hab).mp hm),hl₁,hw⟩

end NspFormalization.StandardNativeWindowCompleteness
