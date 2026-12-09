import NspFormalization.StandardRowQueries
import NspFormalization.StandardParentPartitionState

namespace NspFormalization.StandardDisplayPacket

open StandardIndexEncoding StandardParentQueries
open Cslib.Logic.PL hiding occurrences
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime

universe v p
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- The fixed component readout is zero on nonparticipating sorts. -/
def keyTag (component : S → Nat) (a : Tag S) : Tag S :=
  (a.1, (a.2.1, [block a.2, component a.1]))

def keyTags (component : S → Nat) (ts : List (Tag S)) : List (Tag S) := ts.map (keyTag component)

def rank (component : S → Nat) (ts : List (Tag S)) (a : Tag S) : Nat :=
  StandardRowQueries.index StandardRowQueries.baseRow (keyTags component ts) (keyTag component a).2

def labelTag (component : S → Nat) (ts : List (Tag S)) (a : Tag S) : Nat :=
  if component a.1 = 0 then 0 else rank component ts a + 1

@[simp] theorem labelTag_zero (component : S → Nat) (ts : List (Tag S)) (a : Tag S) :
    labelTag component ts a = 0 ↔ component a.1 = 0 := by
  by_cases h : component a.1 = 0 <;> simp [labelTag,h]

theorem labelTag_bound (component : S → Nat) (ts : List (Tag S)) (a : Tag S) :
    labelTag component ts a ≤ ts.length + 1 := by
  have h := StandardRowQueries.index_bound StandardRowQueries.baseRow (keyTags component ts) (keyTag component a).2
  change rank component ts a ≤ (keyTags component ts).length at h
  simp only [keyTags,List.length_map] at h
  by_cases he : component a.1 = 0
  · simp [labelTag,he]
  · simp only [labelTag,he,ite_false]; omega

theorem rank_eq_iff (component : S → Nat) (ts : List (Tag S)) (a b : Tag S)
    (ha : a ∈ ts) (hb : b ∈ ts) : rank component ts a = rank component ts b ↔
    block a.2 = block b.2 ∧ component a.1 = component b.1 := by
  have h := StandardRowQueries.index_eq_blocks StandardRowQueries.baseRow (keyTags component ts)
    (keyTag component a).2 (keyTag component b).2 a.1 b.1
    (List.mem_map.mpr ⟨a,ha,rfl⟩) (List.mem_map.mpr ⟨b,hb,rfl⟩)
  exact h

theorem rank_lt_iff (component : S → Nat) (ts : List (Tag S)) (a b : Tag S)
    (ha : a ∈ ts) (hb : b ∈ ts) : rank component ts a < rank component ts b ↔
    block a.2 < block b.2 ∨ (block a.2 = block b.2 ∧ component a.1 < component b.1) := by
  have h := StandardRowQueries.index_lt_iff StandardRowQueries.baseRow (keyTags component ts)
    (keyTag component a).2 (keyTag component b).2 a.1 b.1
    (List.mem_map.mpr ⟨a,ha,rfl⟩) (List.mem_map.mpr ⟨b,hb,rfl⟩)
  rw [rank,rank,h,StandardRowQueries.keyLT_iff]
  simp [StandardRowQueries.key,StandardRowQueries.centre,StandardRowQueries.inDisplay,
    StandardRowQueries.baseRow,keyTag,StandardRowQueries.display,StandardRowQueries.child]

theorem labelTag_eq_iff (component : S → Nat) (ts : List (Tag S)) (a b : Tag S)
    (ha : a ∈ ts) (hb : b ∈ ts) :
    labelTag component ts a = labelTag component ts b ↔
    (component a.1 = 0 ∧ component b.1 = 0) ∨
    (component a.1 ≠ 0 ∧ block a.2 = block b.2 ∧ component a.1 = component b.1) := by
  by_cases h₁ : component a.1 = 0 <;> by_cases h₂ : component b.1 = 0
  · simp [labelTag,h₁,h₂]
  · simp [labelTag,h₁,h₂]
  · simp [labelTag,h₁,h₂]
  · simp [labelTag,h₁,h₂,rank_eq_iff component ts a b ha hb]

theorem labelTag_window (component : S → Nat) (ts : List (Tag S)) (a b : Tag S)
    (ha : a ∈ ts) (hb : b ∈ ts) (ca : component a.1 ≠ 0) (cb : component b.1 ≠ 0) :
    labelTag component ts a < labelTag component ts b ↔
    block a.2 < block b.2 ∨ (block a.2 = block b.2 ∧ component a.1 < component b.1) := by
  simpa [labelTag,ca,cb] using rank_lt_iff component ts a b ha hb

abbrev Table := List (Nat × Nat)

def table (component : S → Nat) (ts : List (Tag S)) : Table :=
  ts.map fun a => (a.2.1,labelTag component ts a)

def lookup (T : Table) (i : Nat) : Nat :=
  ((T.filter fun x => decide (x.1 = i)).map Prod.snd).headD 0

private theorem headD_const {l : List Nat} {n : Nat} (hn : n ∈ l) (h : ∀ m ∈ l, m = n) :
    l.headD 0 = n := by
  cases l with
  | nil => simp at hn
  | cons a t => exact h a (by simp)

theorem lookup_table (component : S → Nat) (ts : List (Tag S)) (a : Tag S) (ha : a ∈ ts)
    (h : ∀ x ∈ ts, ∀ y ∈ ts, x.2.1 = y.2.1 → x = y) :
    lookup (table component ts) a.2.1 = labelTag component ts a := by
  apply headD_const
  · apply List.mem_map.mpr
    exact ⟨(a.2.1,labelTag component ts a),List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a,ha,rfl⟩,by simp⟩,rfl⟩
  · intro m hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hx,he⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have e : y = a := h y hy a ha (of_decide_eq_true he)
    rw [e]

def addHeader (T : Table) (a : Name) : Name := (a.1,lookup T a.1 :: a.2)

@[simp] theorem strip_addHeader (T : Table) (a : Name) : strip (addHeader T a) = a := rfl
@[simp] theorem addHeader_id (T : Table) (a : Name) : (addHeader T a).1 = a.1 := rfl
@[simp] theorem addHeader_len (T : Table) (a : Name) : (addHeader T a).2.length = a.2.length+1 := rfl

theorem header_of_occurrence [DecidableEq S] (component : S → Nat) (d : Nat) (I : Packet A)
    (hI : valid (d+1) (I.1 ++ I.2) = true) (a : Tag S) (ha : a ∈ occurrences I) :
    StandardRowQueries.display (addHeader (table component (occurrences I)) (strip a.2)) =
      labelTag component (occurrences I) a :=
  lookup_table component (occurrences I) a ha ((valid_iff _ _).mp hI).2.2

variable {P : Type p} (R : ParentSearch.Scope A P)

/-- Generated parent tests always enter the hard list, never the relaxable list. -/
noncomputable def splitPacket (I : Packet A) (extra : Input A) : Packet A :=
  (I.1.map (relaxC R), I.2.map stripC ++ equalities R I ++ extra)

noncomputable def compile (component : S → Nat) (I : Packet A) (extra : Input A) : Packet A :=
  StandardParentPartitionState.relabel (addHeader (table component (occurrences I))) (splitPacket R I extra)

noncomputable def base (component : S → Nat) (I : Packet A) : Packet A := compile R component I []

noncomputable def separation (component : S → Nat) (I : Packet A) (a b : Tag S) : Packet A :=
  compile R component I [testC R false a b]

def stripped (I : Packet A) : Packet A := StandardParentPartitionState.relabel strip I

theorem stripped_compile (component : S → Nat) (I : Packet A) (extra : Input A) :
    stripped (compile R component I extra) = splitPacket R I extra := by
  simp [stripped,compile,StandardParentPartitionState.relabel,Constraint.relabel,List.map_map,Function.comp_def]

theorem stripped_base (component : S → Nat) (I : Packet A) :
    (stripped (base R component I)).1 ++ (stripped (base R component I)).2 = relaxed R I := by
  simp [base,stripped_compile,splitPacket,relaxed,List.append_assoc]

theorem stripped_separation (component : S → Nat) (I : Packet A) (a b : Tag S) :
    ((stripped (separation R component I a b)).1 ++ (stripped (separation R component I a b)).2).Perm
      (separated R I a b) := by
  rw [separation,stripped_compile]
  simpa [splitPacket,separated,relaxed,List.append_assoc] using
    (List.perm_middle (a := testC R false a b) (l₁ := relaxed R I) (l₂ := []))

theorem hard_contains (component : S → Nat) (I : Packet A) (extra : Input A) (c : InConstraint A)
    (hc : c ∈ I.2.map stripC ++ equalities R I ++ extra) :
    c.relabel (addHeader (table component (occurrences I))) ∈ (compile R component I extra).2 :=
  List.mem_map.mpr ⟨c,hc,rfl⟩

theorem split_flat (I : Packet A) (extra : Input A) :
    (splitPacket R I extra).1 ++ (splitPacket R I extra).2 = relaxed R I ++ extra := by
  simp [splitPacket,relaxed,List.append_assoc]

theorem compile_valid [DecidableEq S] (component : S → Nat) (d : Nat) (I : Packet A) (extra : Input A)
    (h : valid d (relaxed R I ++ extra) = true) :
    valid (d+1) ((compile R component I extra).1 ++ (compile R component I extra).2) = true := by
  apply StandardParentPartitionState.relabel_valid (addHeader (table component (occurrences I))) d (d+1) (splitPacket R I extra) (by rwa [split_flat]) (fun _ => rfl)
  intro a ha
  have hl := ((valid_iff d _).mp h).2.1 a (by simpa only [occurrences,split_flat] using ha)
  simp [hl]

theorem base_valid [DecidableEq S] (component : S → Nat) (d : Nat) (I : Packet A)
    (hI : valid (d+1) (I.1 ++ I.2) = true) :
    valid (d+1) ((base R component I).1 ++ (base R component I).2) = true :=
  compile_valid R component d I [] (by simpa using relaxed_valid R d I hI)

theorem valid_perm [DecidableEq S] (d : Nat) (F G : Input A) (hp : F.Perm G) :
    valid d F = true ↔ valid d G = true := by
  have ht : (tags F).Perm (tags G) := hp.flatMap (fun _ _ => List.Perm.refl _)
  simp only [valid_iff, hp.mem_iff, ht.mem_iff, CSP.WellFormed]

theorem separation_valid [DecidableEq S] (component : S → Nat) (d : Nat) (I : Packet A) (a b : Tag S)
    (ha : a ∈ occurrences I) (hb : b ∈ occurrences I) (hI : valid (d+1) (I.1 ++ I.2) = true) :
    valid (d+1) ((separation R component I a b).1 ++ (separation R component I a b).2) = true := by
  apply compile_valid
  apply (valid_perm d (relaxed R I ++ [testC R false a b]) (separated R I a b) (by simpa only [separated,List.append_nil] using
    (List.perm_middle (a := testC R false a b) (l₁ := relaxed R I) (l₂ := [])))).mpr
  exact separated_valid R d I a b ha hb hI

/-- All generated tagged occurrences come from the original parent packet.
    The extra tests must use existing stripped variables. -/
theorem occurrences_compile [DecidableEq S] (component : S → Nat) (d : Nat) (I : Packet A) (extra : Input A)
    (h : valid d (relaxed R I ++ extra) = true)
    (he : ∀ a ∈ tags extra, a ∈ tags (original I)) (p : Tag S) :
    p ∈ occurrences (compile R component I extra) ↔
      ∃ a ∈ occurrences I, p = (a.1,addHeader (table component (occurrences I)) (strip a.2)) := by
  have hw : ((splitPacket R I extra).1 ++ (splitPacket R I extra).2).WellFormed (StandardNetwork.arity A) := by
    rw [split_flat]
    exact ((valid_iff _ _).mp h).1
  have hs : ∀ a : Tag S, a ∈ occurrences (splitPacket R I extra) ↔ a ∈ tags (original I) := by
    intro a
    rw [occurrences,split_flat,tags_append,List.mem_append,mem_tags_relaxed R I]
    exact ⟨fun h => h.elim id (he a),Or.inl⟩
  rw [compile,StandardParentPartitionState.occurrences_relabel _ _ hw,List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    have hm := (hs a).mp ha
    rw [tags_original] at hm
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    exact ⟨b,hb,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    refine ⟨stripTag a,(hs _).mpr ?_,rfl⟩
    rw [tags_original]
    exact List.mem_map.mpr ⟨a,ha,rfl⟩

theorem occurrences_base [DecidableEq S] (component : S → Nat) (d : Nat) (I : Packet A)
    (hI : valid (d+1) (I.1 ++ I.2) = true) (p : Tag S) :
    p ∈ occurrences (base R component I) ↔
      ∃ a ∈ occurrences I, p = (a.1,addHeader (table component (occurrences I)) (strip a.2)) := by
  apply occurrences_compile R component d I [] (by simpa using relaxed_valid R d I hI)
  simp [tags]

theorem occurrences_separation [DecidableEq S] (component : S → Nat) (d : Nat) (I : Packet A)
    (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (hI : valid (d+1) (I.1 ++ I.2) = true) (p : Tag S) :
    p ∈ occurrences (separation R component I a b) ↔
      ∃ q ∈ occurrences I, p = (q.1,addHeader (table component (occurrences I)) (strip q.2)) := by
  apply occurrences_compile R component d I [testC R false a b]
  · apply (valid_perm d (relaxed R I ++ [testC R false a b]) (separated R I a b) (by simpa only [separated,List.append_nil] using
      (List.perm_middle (a := testC R false a b) (l₁ := relaxed R I) (l₂ := [])))).mpr
    exact separated_valid R d I a b ha hb hI
  · intro q hq
    have ht : q ∈ tags (separated R I a b) := by
      change q ∈ tagsC (testC R false a b) ++ tags (relaxed R I)
      exact List.mem_append_left _ (by simpa [tags] using hq)
    exact (mem_tags_separated R I a b q ha hb).mp ht

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

theorem keyTag_time (component : S → Nat) : ComputableInPolyTime (keyTag component) (encTag A) (encTag A) := by
  have hs := fst (StandardCertificateTime.encSort (A := A)) encName
  have hn := snd (StandardCertificateTime.encSort (A := A)) encName
  have hc : ComputableInPolyTime component (StandardCertificateTime.encSort (A := A)) encNat := of_finite component
  exact hs.prod (hn.fst'.prod ((cons encNat).comp ((block_time.comp hn).prod
    ((cons encNat).comp ((hc.comp hs).prod (const []))))))

theorem keyTags_time (component : S → Nat) : ComputableInPolyTime (keyTags component) (encList (encTag A)) (encList (encTag A)) :=
  map (keyTag_time component)

theorem rank_time (component : S → Nat) : ComputableInPolyTime
    (fun p : List (Tag S) × Tag S => rank component p.1 p.2)
    (encProd (encList (encTag A)) (encTag A)) encNat := by
  have ht := fst (encList (encTag A)) (encTag A)
  have ha := snd (encList (encTag A)) (encTag A)
  have hp : ComputableInPolyTime (fun p : List (Tag S) × Tag S =>
      ((StandardRowQueries.baseRow,keyTags component p.1),(keyTag component p.2).2))
      (encProd (encList (encTag A)) (encTag A)) (encProd (StandardRowQueries.encParams A) encName) := by
    change ComputableInPolyTime _ _ (encProd (encProd StandardRowQueries.encRow (encList (encTag A))) encName)
    exact ((const StandardRowQueries.baseRow).prod ((keyTags_time component).comp ht)).prod
      (((keyTag_time component).comp ha).snd')
  exact StandardRowQueries.index_time.comp hp

theorem labelTag_time (component : S → Nat) : ComputableInPolyTime
    (fun p : List (Tag S) × Tag S => labelTag component p.1 p.2)
    (encProd (encList (encTag A)) (encTag A)) encNat := by
  have ha := snd (encList (encTag A)) (encTag A)
  have hc : ComputableInPolyTime component (StandardCertificateTime.encSort (A := A)) encNat := of_finite component
  unfold labelTag
  simpa only [decide_eq_true_eq,Function.comp_def] using (ComputableInPolyTime.ite
    (decide_eq' (hc.comp ha.fst') (const 0)) (const (encOut := encNat) 0)
    (binary_add' (rank_time component) (const 1)))

def encLabel : (Nat × Nat) ↪ List Bool := encProd encNat encNat

def encTable : Table ↪ List Bool := encList encLabel

theorem table_time (component : S → Nat) : ComputableInPolyTime (table component) (encList (encTag A)) encTable := by
  unfold table encTable
  apply mapWithInput id'
  exact (snd (encList (encTag A)) (encTag A)).snd'.fst'.prod (labelTag_time component)

theorem lookup_time : ComputableInPolyTime (fun p : Table × Nat => lookup p.1 p.2) (encProd encTable encNat) encNat := by
  have hf : ComputableInPolyTime (fun p : Table × Nat => p.1.filter fun x => decide (x.1 = p.2))
      (encProd encTable encNat) encTable := by
    apply filterWithInput (fst encTable encNat)
    exact decide_eq' (snd (encProd encTable encNat) encLabel).fst'
      (fst (encProd encTable encNat) encLabel).snd'
  unfold lookup
  exact listHeadDWithInput ((map (snd encNat encNat)).comp hf) (const 0)

theorem addHeader_time : ComputableInPolyTime (fun p : Table × Name => addHeader p.1 p.2) (encProd encTable encName) encName := by
  have ht := fst encTable encName
  have hn := snd encTable encName
  exact hn.fst'.prod ((cons encNat).comp ((lookup_time.comp (ht.prod hn.fst')).prod hn.snd'))

theorem addHeaderC_time : ComputableInPolyTime (fun p : Table × InConstraint A => p.2.relabel (addHeader p.1))
    (encProd encTable (encInC A)) (encInC A) := by
  have ht := fst encTable (encInC A)
  have hc := snd encTable (encInC A)
  exact encConstraint_mk_polyTime (encConstraint_rel_polyTime hc)
    (mapWith addHeader_time ht (encConstraint_scope_polyTime hc))

theorem splitPacket_time : ComputableInPolyTime (fun p : Packet A × Input A => splitPacket R p.1 p.2)
    (encProd (encPacket (A := A)) (encInput A)) (encPacket (A := A)) := by
  have hp := fst (encPacket (A := A)) (encInput A)
  have he := snd (encPacket (A := A)) (encInput A)
  exact ((map (relaxC_time R)).comp hp.fst').prod
    (listAppend' (listAppend' ((map stripC_time).comp hp.snd') ((equalities_time R).comp hp)) he)

theorem compile_time (component : S → Nat) : ComputableInPolyTime
    (fun p : Packet A × Input A => compile R component p.1 p.2)
    (encProd (encPacket (A := A)) (encInput A)) (encPacket (A := A)) := by
  have hp := fst (encPacket (A := A)) (encInput A)
  have ht := (table_time component).comp ((occurrences_time (A := A)).comp hp)
  have hs := splitPacket_time R
  exact (mapWith addHeaderC_time ht hs.fst').prod (mapWith addHeaderC_time ht hs.snd')

theorem base_time (component : S → Nat) : ComputableInPolyTime (base R component) (encPacket (A := A)) (encPacket (A := A)) := by
  have h : ComputableInPolyTime (fun I : Packet A => (I, ([] : Input A)))
      (encPacket (A := A)) (encProd (encPacket (A := A)) (encInput A)) :=
    id'.prod (const (encOut := encInput A) [])
  unfold base
  simpa only [Function.comp_def] using ((compile_time R component).comp h)

theorem separation_time (component : S → Nat) : ComputableInPolyTime
    (fun p : Packet A × (Tag S × Tag S) => separation R component p.1 p.2.1 p.2.2)
    (encProd (encPacket (A := A)) (encProd (encTag A) (encTag A))) (encPacket (A := A)) := by
  have hp := fst (encPacket (A := A)) (encProd (encTag A) (encTag A))
  have ht := snd (encPacket (A := A)) (encProd (encTag A) (encTag A))
  have he : ComputableInPolyTime (fun p : Packet A × (Tag S × Tag S) => [testC R false p.2.1 p.2.2])
      (encProd (encPacket (A := A)) (encProd (encTag A) (encTag A))) (encInput A) := by
    change ComputableInPolyTime _ _ (encList (encInC A))
    exact (cons (encInC A)).comp (((testC_time R false).comp ht).prod (const []))
  simpa only [Function.comp_def,separation] using ((compile_time R component).comp (hp.prod he))

end Time
end NspFormalization.StandardDisplayPacket
