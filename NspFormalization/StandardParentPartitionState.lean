import NspFormalization.StandardParentQueries
import NspFormalization.PartitionProgress

namespace NspFormalization.StandardParentPartitionState

open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime StandardIndexEncoding StandardParentQueries
open Cslib.Logic.PL hiding occurrences

universe v p
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- Relabel the two lists separately, retaining every original relation. -/
def relabel (f : Name → Name) (I : Packet A) : Packet A :=
  (I.1.map (Constraint.relabel f), I.2.map (Constraint.relabel f))

def initName (a : Name) : Name := (a.1,a.1 :: a.2)

def initial (I : Packet A) : Packet A := relabel initName I

variable {P : Type p} (R : ParentSearch.Scope A P)

def selected (I : Packet A) : List (Tag S) := (occurrences I).filter fun a => R.active a.1

def pairs (I : Packet A) : List (Tag S × Tag S) :=
  (selected R I).flatMap fun a => (selected R I).map fun b => (a,b)

/-- One table entry per failed separation test, with binary variable names. -/
noncomputable def failures (solve : Input A → Bool) (I : Packet A) : List (Name × Name) :=
  ((pairs R I).filter fun q => !(solve (separated R I q.1 q.2))).map fun q => (q.1.2,q.2.2)

def names (I : Packet A) : List Name := (selected R I).map Prod.snd

def row (C : List (Name × Name)) (ns : List Name) (a : Name) : List Name :=
  ns.filter fun b => C.any fun q => decide (q = (a,b))

def label (C : List (Name × Name)) (ns : List Name) (a : Name) : Nat :=
  ((row C ns a).headD a).1

def rename (C : List (Name × Name)) (ns : List Name) (a : Name) : Name :=
  (a.1,label C ns a :: a.2.tail)

noncomputable def next (solve : Input A → Bool) (I : Packet A) : Packet A :=
  let C := failures R solve I
  let ns := names R I
  relabel (rename C ns) I

noncomputable def stable (solve : Input A → Bool) (I : Packet A) : Bool :=
  let C := failures R solve I
  let ns := names R I
  (pairs R I).all fun q =>
    decide (decide (block q.1.2 = block q.2.2) = decide (label C ns q.1.2 = label C ns q.2.2))

@[simp] theorem strip_initName (a : Name) : strip (initName a) = a := rfl
@[simp] theorem strip_rename (C : List (Name × Name)) (ns : List Name) (a : Name) :
    strip (rename C ns a) = strip a := rfl
@[simp] theorem block_initName (a : Name) : block (initName a) = a.1 := rfl
@[simp] theorem block_rename (C : List (Name × Name)) (ns : List Name) (a : Name) :
    block (rename C ns a) = label C ns a := rfl

theorem original_initial (I : Packet A) : original (initial I) = I.1 ++ I.2 := by
  simp [original,initial,relabel,stripC,Constraint.relabel,List.map_map,Function.comp_def]

theorem original_next (solve : Input A → Bool) (I : Packet A) :
    original (next R solve I) = original I := by
  simp [original,next,relabel,stripC,Constraint.relabel,List.map_map,Function.comp_def]; rfl

theorem tagsC_relabel (f : Name → Name) (c : InConstraint A)
    (h : c.scope.length = StandardNetwork.arity A c.rel) :
    tagsC (c.relabel f) = (tagsC c).map (fun a => (a.1,f a.2)) := by
  rcases c with ⟨r,l⟩
  cases r with
  | inl s =>
    cases l with
    | nil => simp [StandardNetwork.arity] at h
    | cons a rest => cases rest <;> simp_all [StandardNetwork.arity,tagsC,Constraint.relabel,StandardCertificateTime.slots]
  | inr e =>
    rcases e with ⟨s,t,L⟩
    cases l with
    | nil => simp [StandardNetwork.arity] at h
    | cons a rest =>
      cases rest with
      | nil => simp [StandardNetwork.arity] at h
      | cons b rest => cases rest <;> simp_all [StandardNetwork.arity,tagsC,Constraint.relabel,StandardCertificateTime.slots]

theorem tags_relabel (f : Name → Name) (F : Input A)
    (h : F.WellFormed (StandardNetwork.arity A)) :
    tags (F.map (Constraint.relabel f)) = (tags F).map (fun a => (a.1,f a.2)) := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    have hc := tagsC_relabel f c (h c (List.mem_cons_self))
    have hf : (show Input A from F).WellFormed (StandardNetwork.arity A) := fun a ha => h a (List.mem_cons_of_mem _ ha)
    simp only [List.map_cons,tags,List.flatMap_cons,List.map_append]
    rw [hc, ← tags,ih hf]
    rfl

theorem occurrences_relabel (f : Name → Name) (I : Packet A)
    (h : (I.1 ++ I.2).WellFormed (StandardNetwork.arity A)) :
    occurrences (relabel f I) = (occurrences I).map (fun a => (a.1,f a.2)) := by
  unfold occurrences relabel
  rw [← List.map_append,tags_relabel f _ h]

theorem selected_relabel (f : Name → Name) (I : Packet A)
    (h : (I.1 ++ I.2).WellFormed (StandardNetwork.arity A)) :
    selected R (relabel f I) = (selected R I).map (fun a => (a.1,f a.2)) := by
  simp only [selected,occurrences_relabel f I h,List.filter_map]
  rfl

theorem relabel_valid [DecidableEq S] (f : Name → Name) (d e : Nat) (I : Packet A)
    (h : valid d (I.1 ++ I.2) = true) (hfst : ∀ a, (f a).1 = a.1)
    (hlen : ∀ a ∈ occurrences I, (f a.2).2.length = e) :
    valid e ((relabel f I).1 ++ (relabel f I).2) = true := by
  obtain ⟨hw,_,hc⟩ := (valid_iff _ _).mp h
  apply (valid_iff _ _).mpr
  refine ⟨?_,?_,?_⟩
  · intro c hm
    change c ∈ I.1.map (Constraint.relabel f) ++ I.2.map (Constraint.relabel f) at hm
    rw [← List.map_append] at hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    simpa [Constraint.relabel] using hw a ha
  · intro a ha
    change a ∈ occurrences (relabel f I) at ha
    rw [occurrences_relabel f I hw] at ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hlen b hb
  · intro a ha b hb he
    change a ∈ occurrences (relabel f I) at ha
    change b ∈ occurrences (relabel f I) at hb
    rw [occurrences_relabel f I hw] at ha hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    have hxy : x = y := hc x hx y hy (by simpa only [hfst] using he)
    rw [hxy]

theorem initial_valid [DecidableEq S] (d : Nat) (I : Packet A)
    (h : valid d (I.1 ++ I.2) = true) : valid (d+1) ((initial I).1 ++ (initial I).2) = true := by
  apply relabel_valid initName d (d+1) I h (fun _ => rfl)
  intro a ha
  simp [initName,((valid_iff _ _).mp h).2.1 a ha]

theorem next_valid [DecidableEq S] (d : Nat) (solve : Input A → Bool) (I : Packet A)
    (h : valid (d+1) (I.1 ++ I.2) = true) :
    valid (d+1) ((next R solve I).1 ++ (next R solve I).2) = true := by
  apply relabel_valid (rename (failures R solve I) (names R I)) (d+1) (d+1) I h (fun _ => rfl)
  intro a ha
  simp only [rename,List.length_cons,List.length_tail,((valid_iff _ _).mp h).2.1 a ha]
  omega

theorem selected_iff (I : Packet A) (a : Tag S) : a ∈ selected R I ↔
    a ∈ occurrences I ∧ R.active a.1 = true := List.mem_filter

theorem pairs_iff (I : Packet A) (q : Tag S × Tag S) : q ∈ pairs R I ↔
    q.1 ∈ selected R I ∧ q.2 ∈ selected R I := by
  rcases q with ⟨a,b⟩
  simp [pairs,List.mem_flatMap]

theorem names_iff (I : Packet A) (a : Name) : a ∈ names R I ↔ ∃ s, (s,a) ∈ selected R I := by
  simp [names,List.mem_map,Prod.exists]

theorem failures_iff [DecidableEq S] (d : Nat) (solve : Input A → Bool) (I : Packet A)
    (hI : valid (d+1) (I.1 ++ I.2) = true) (a b : Tag S)
    (ha : a ∈ selected R I) (hb : b ∈ selected R I) :
    (a.2,b.2) ∈ failures R solve I ↔ solve (separated R I a b) = false := by
  have hu := ((valid_iff _ _).mp hI).2.2
  simp only [failures,List.mem_map,List.mem_filter,pairs_iff,Bool.not_eq_true']
  constructor
  · rintro ⟨q,⟨⟨hq₁,hq₂⟩,hs⟩,he⟩
    have h₁ : q.1 = a := hu _ ((selected_iff R I _).mp hq₁).1 _ ((selected_iff R I _).mp ha).1
      (congrArg (fun q : Name × Name => q.1.1) he)
    have h₂ : q.2 = b := hu _ ((selected_iff R I _).mp hq₂).1 _ ((selected_iff R I _).mp hb).1
      (congrArg (fun q : Name × Name => q.2.1) he)
    simpa only [h₁,h₂] using hs
  · intro hs
    exact ⟨(a,b),⟨⟨ha,hb⟩,hs⟩,rfl⟩

theorem mem_row (C : List (Name × Name)) (ns : List Name) (a b : Name) :
    b ∈ row C ns a ↔ b ∈ ns ∧ (a,b) ∈ C := by
  simp [row,List.mem_filter,List.any_eq_true]

theorem label_source (C : List (Name × Name)) (ns : List Name) (a : Name) :
    label C ns a = a.1 ∨ ∃ b ∈ ns, label C ns a = b.1 := by
  cases h : row C ns a with
  | nil => simp [label,h]
  | cons b bs =>
    have hb : b ∈ row C ns a := by rw [h]; simp
    exact Or.inr ⟨b,(mem_row C ns a b).mp hb |>.1,by simp [label,h]⟩

/-- The identifiers used at every restart are drawn from variable names,
    never from an arithmetic expression growing with the restart count. -/
theorem next_label_source (solve : Input A → Bool) (I : Packet A)
    (h : (I.1 ++ I.2).WellFormed (StandardNetwork.arity A)) (a : Tag S)
    (ha : a ∈ occurrences (next R solve I)) :
    ∃ b ∈ occurrences I, block a.2 = b.2.1 := by
  change a ∈ occurrences (relabel (rename (failures R solve I) (names R I)) I) at ha
  rw [occurrences_relabel _ _ h] at ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  rcases label_source (failures R solve I) (names R I) x.2 with he | ⟨b,hb,he⟩
  · exact ⟨x,hx,he⟩
  · obtain ⟨t,ht⟩ := (names_iff R I b).mp hb
    exact ⟨(t,b),((selected_iff R I _).mp ht).1,he⟩

theorem next_selected_length (solve : Input A → Bool) (I : Packet A)
    (h : (I.1 ++ I.2).WellFormed (StandardNetwork.arity A)) :
    (selected R (next R solve I)).length = (selected R I).length := by
  change (selected R (relabel (rename (failures R solve I) (names R I)) I)).length = _
  rw [selected_relabel R _ _ h,List.length_map]

section Semantic
variable [DecidableEq S] [∀ s, Nonempty (X s)] {d : Nat} (M : StandardIndexedCertificate.Mask A d)

def Witness (I : Packet A) (g : Values X) : Prop := Annotated M g (original I) ∧ All g (relaxed R I)

def Forced (I : Packet A) : Prop := ∀ g : Values X, Annotated M g (original I) → All g (original I) → Respects R g I

def parent (g : Values X) (a : Tag S) (h : R.active a.1 = true) : P :=
  R.value a.1 h (g a.1 (strip a.2))

def Least (I : Packet A) (w : Values X) : Prop := Witness R M I w ∧
  ∀ a ∈ selected R I, ∀ b ∈ selected R I,
    ∀ (ha : R.active a.1 = true) (hb : R.active b.1 = true),
      parent R w a ha = parent R w b hb ↔
        ∀ g : Values X, Witness R M I g → parent R g a ha = parent R g b hb

omit [∀ s, Nonempty (X s)] in
theorem initial_forced (I : Packet A) (h : valid d (I.1 ++ I.2) = true) : Forced R M (initial I) := by
  have hw := ((valid_iff _ _).mp h).1
  intro g _ _ a ha b hb sa sb he
  change a ∈ occurrences (relabel initName I) at ha
  change b ∈ occurrences (relabel initName I) at hb
  rw [occurrences_relabel _ _ hw] at ha hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  have hxy : x = y := ((valid_iff _ _).mp h).2.2 x hx y hy (by simpa using he)
  subst y
  rfl

variable (solve : Input A → Bool)
variable (hs : ∀ F, solve F = true ↔ F ∈ StandardIndexedCertificate.problem M)
variable (I : Packet A) (hI : valid (d+1) (I.1 ++ I.2) = true)
variable (hp : Nonempty (Sigma X))

include hs hI hp in
theorem failed_iff (a b : Tag S) (ha : a ∈ selected R I) (hb : b ∈ selected R I)
    (sa : R.active a.1 = true) (sb : R.active b.1 = true) :
    (a.2,b.2) ∈ failures R solve I ↔
      ∀ g : Values X, Witness R M I g → parent R g a sa = parent R g b sb := by
  rw [failures_iff R d solve I hI a b ha hb]
  have he := separated_native_iff R M I a b ((selected_iff R I _).mp ha).1 ((selected_iff R I _).mp hb).1 sa sb hI
  constructor
  · intro hn g hg
    by_contra hne
    have htrue := (hs _).mpr (he.mpr ⟨hp,g,hg.1,hg.2,hne⟩)
    simp [hn] at htrue
  · intro h
    apply Bool.eq_false_of_not_eq_true
    intro ht
    obtain ⟨_,g,hm,hl,hn⟩ := he.mp ((hs _).mp ht)
    exact hn (h g ⟨hm,hl⟩)

variable (w : Values X) (hw : Least R M I w)

include hs hI hp hw in
theorem failed_exact (a b : Tag S) (ha : a ∈ selected R I) (hb : b ∈ selected R I)
    (sa : R.active a.1 = true) (sb : R.active b.1 = true) :
    (a.2,b.2) ∈ failures R solve I ↔ parent R w a sa = parent R w b sb :=
  (failed_iff R M solve hs I hI hp a b ha hb sa sb).trans (hw.2 a ha b hb sa sb).symm

include hs hI hp hw in
theorem row_self (a : Tag S) (ha : a ∈ selected R I) :
    a.2 ∈ row (failures R solve I) (names R I) a.2 := by
  have sa := ((selected_iff R I _).mp ha).2
  exact (mem_row _ _ _ _).mpr ⟨List.mem_map.mpr ⟨a,ha,rfl⟩,
    (failed_exact R M solve hs I hI hp w hw a a ha ha sa sa).mpr rfl⟩

include hs hI hp hw in
theorem rows_eq (a b : Tag S) (ha : a ∈ selected R I) (hb : b ∈ selected R I)
    (sa : R.active a.1 = true) (sb : R.active b.1 = true)
    (he : parent R w a sa = parent R w b sb) :
    row (failures R solve I) (names R I) a.2 = row (failures R solve I) (names R I) b.2 := by
  unfold row
  apply List.filter_congr
  intro x hx
  obtain ⟨t,ht⟩ := (names_iff R I x).mp hx
  have st := ((selected_iff R I _).mp ht).2
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,decide_eq_true_eq]
  have ex (n : Name) : (∃ q ∈ failures R solve I, q = (n,x)) ↔ (n,x) ∈ failures R solve I := by aesop
  rw [ex,ex,failed_exact R M solve hs I hI hp w hw a (t,x) ha ht sa st,
    failed_exact R M solve hs I hI hp w hw b (t,x) hb ht sb st,he]

theorem headD_mem_of_mem {T : Type} (l : List T) (a z : T) (h : z ∈ l) : l.headD a ∈ l := by
  cases l with
  | nil => simp at h
  | cons x xs => simp

include hs hI hp hw in
theorem label_exact (a b : Tag S) (ha : a ∈ selected R I) (hb : b ∈ selected R I)
    (sa : R.active a.1 = true) (sb : R.active b.1 = true) :
    label (failures R solve I) (names R I) a.2 = label (failures R solve I) (names R I) b.2 ↔
      parent R w a sa = parent R w b sb := by
  constructor
  · intro he
    let ra := (row (failures R solve I) (names R I) a.2).headD a.2
    let rb := (row (failures R solve I) (names R I) b.2).headD b.2
    have hra : ra ∈ row (failures R solve I) (names R I) a.2 :=
      headD_mem_of_mem _ _ _ (row_self R M solve hs I hI hp w hw a ha)
    have hrb : rb ∈ row (failures R solve I) (names R I) b.2 :=
      headD_mem_of_mem _ _ _ (row_self R M solve hs I hI hp w hw b hb)
    obtain ⟨hna,hfa⟩ := (mem_row _ _ _ _).mp hra
    obtain ⟨hnb,hfb⟩ := (mem_row _ _ _ _).mp hrb
    obtain ⟨s,hsa⟩ := (names_iff R I ra).mp hna
    obtain ⟨t,hsb⟩ := (names_iff R I rb).mp hnb
    have hst : (s,ra) = (t,rb) := ((valid_iff _ _).mp hI).2.2 _ ((selected_iff R I _).mp hsa).1 _ ((selected_iff R I _).mp hsb).1 he
    have hpa := (failed_exact R M solve hs I hI hp w hw a (s,ra) ha hsa sa ((selected_iff R I _).mp hsa).2).mp hfa
    have hpb := (failed_exact R M solve hs I hI hp w hw b (t,rb) hb hsb sb ((selected_iff R I _).mp hsb).2).mp hfb
    have hpr : parent R w (s,ra) ((selected_iff R I _).mp hsa).2 = parent R w (t,rb) ((selected_iff R I _).mp hsb).2 := by
      have hst' : s = t := congrArg Prod.fst hst
      have hr : ra = rb := congrArg Prod.snd hst
      subst t
      simp only [parent,hr]
    exact hpa.trans (hpr.trans hpb.symm)
  · intro he
    unfold label
    rw [rows_eq R M solve hs I hI hp w hw a b ha hb sa sb he]
    have h : a.2 ∈ row (failures R solve I) (names R I) b.2 := by
      rw [← rows_eq R M solve hs I hI hp w hw a b ha hb sa sb he]
      exact row_self R M solve hs I hI hp w hw a ha
    generalize row (failures R solve I) (names R I) b.2 = l at *
    cases l with
    | nil => simp at h
    | cons x xs => rfl

include hs hI hp hw in
theorem exact_next : Exact R w (next R solve I) := by
  have hform := ((valid_iff _ _).mp hI).1
  intro a ha b hb sa sb
  change a ∈ occurrences (relabel (rename (failures R solve I) (names R I)) I) at ha
  change b ∈ occurrences (relabel (rename (failures R solve I) (names R I)) I) at hb
  rw [occurrences_relabel _ _ hform] at ha hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  exact label_exact R M solve hs I hI hp w hw x y ((selected_iff R I x).mpr ⟨hx,sa⟩)
    ((selected_iff R I y).mpr ⟨hy,sb⟩) sa sb

include hs hI hp hw in
theorem coarsens (a b : Tag S) (ha : a ∈ selected R I) (hb : b ∈ selected R I)
    (he : block a.2 = block b.2) :
    label (failures R solve I) (names R I) a.2 = label (failures R solve I) (names R I) b.2 := by
  obtain ⟨ha',sa⟩ := (selected_iff R I _).mp ha
  obtain ⟨hb',sb⟩ := (selected_iff R I _).mp hb
  apply (label_exact R M solve hs I hI hp w hw a b ha hb sa sb).mpr
  exact ((all_relaxed_iff R w I).mp hw.1.2).2.2 a ha' b hb' sa sb he

omit [DecidableEq S] [∀ s, Nonempty (X s)] in
theorem stable_iff : stable R solve I = true ↔
    ∀ a ∈ selected R I, ∀ b ∈ selected R I,
      (block a.2 = block b.2 ↔ label (failures R solve I) (names R I) a.2 = label (failures R solve I) (names R I) b.2) := by
  unfold stable
  constructor
  · intro h a ha b hb
    have hb' := List.all_eq_true.mp h (a,b) ((pairs_iff R I (a,b)).mpr ⟨ha,hb⟩)
    have he := of_decide_eq_true hb'
    exact ⟨fun h => of_decide_eq_true (he.symm.trans (decide_eq_true h)),
      fun h => of_decide_eq_true (he.trans (decide_eq_true h))⟩
  · intro h
    apply List.all_eq_true.mpr
    intro q hq
    obtain ⟨ha,hb⟩ := (pairs_iff R I q).mp hq
    have he := h q.1 ha q.2 hb
    apply decide_eq_true
    by_cases hh : block q.1.2 = block q.2.2
    · simp [hh,he.mp hh]
    · have hn := fun h => hh (he.mpr h)
      simp [hh]
      exact hn

include hs hI hp hw in
theorem forced_next (hf : Forced R M I) : Forced R M (next R solve I) := by
  have hform := ((valid_iff _ _).mp hI).1
  intro g hm hg a ha b hb sa sb he
  rw [original_next R solve I] at hm hg
  have hgw : Witness R M I g := ⟨hm,original_to_relaxed R g I hg (hf g hm hg)⟩
  change a ∈ occurrences (relabel (rename (failures R solve I) (names R I)) I) at ha
  change b ∈ occurrences (relabel (rename (failures R solve I) (names R I)) I) at hb
  rw [occurrences_relabel _ _ hform] at ha hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  have hx' := (selected_iff R I x).mpr ⟨hx,sa⟩
  have hy' := (selected_iff R I y).mpr ⟨hy,sb⟩
  have he' := (label_exact R M solve hs I hI hp w hw x y hx' hy' sa sb).mp he
  exact (hw.2 x hx' y hy' sa sb).mp he' g hgw

include hs hI hp hw in
theorem stable_recovers (ht : stable R solve I = true) : original I ∈ StandardIndexedCertificate.problem M := by
  have hex : Exact R w I := by
    intro a ha b hb sa sb
    have ha' := (selected_iff R I a).mpr ⟨ha,sa⟩
    have hb' := (selected_iff R I b).mpr ⟨hb,sb⟩
    exact ((stable_iff R solve I).mp ht a ha' b hb').trans
      (label_exact R M solve hs I hI hp w hw a b ha' hb' sa sb)
  exact native_of_exact R M I hI hp w ((annotated_relaxed R M w I).mpr hw.1.1) hw.1.2 hex

/-- Count actual block names on the selected occurrence list; repeated
    occurrences do not contribute additional classes. -/
def count (I : Packet A) : Nat := ParentSearch.classCount (fun a b : Tag S => decide (block a.2 = block b.2)) (selected R I)

omit [DecidableEq S] [∀ s, Nonempty (X s)] in
theorem count_bound (J : Packet A) : count R J ≤ (selected R J).length := ParentSearch.classCount_bound _ _

omit [DecidableEq S] [∀ s, Nonempty (X s)] in
theorem classCount_map {D E : Type} (f : D → E) (q : E → E → Bool) (xs : List D) :
    ParentSearch.classCount q (xs.map f) = ParentSearch.classCount (fun a b => q (f a) (f b)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ParentSearch.classCount,List.any_map,Function.comp_def,ih]

include hs hI hp hw in
theorem count_decreases (ht : stable R solve I = false) : count R (next R solve I) < count R I := by
  let L := selected R I
  let f : Tag S → Tag S := fun a => (a.1,rename (failures R solve I) (names R I) a.2)
  let p : Tag S → Tag S → Bool := fun a b => decide (block a.2 = block b.2)
  let q : Tag S → Tag S → Bool := fun a b => p (f a) (f b)
  have hmap : selected R (next R solve I) = L.map f := selected_relabel R _ _ ((valid_iff _ _).mp hI).1
  change ParentSearch.classCount p (selected R (next R solve I)) < ParentSearch.classCount p L
  rw [hmap,classCount_map]
  change ParentSearch.classCount q L < ParentSearch.classCount p L
  have hstrict : ∃ a ∈ L, ∃ b ∈ L, p a b = false ∧ q a b = true := by
    by_contra hn
    have hstable : stable R solve I = true := by
      apply (stable_iff R solve I).mpr
      intro a ha b hb
      constructor
      · exact coarsens R M solve hs I hI hp w hw a b ha hb
      · intro he
        by_contra hne
        exact hn ⟨a,ha,b,hb,by simp [p,hne],by simp [q,p,f,he]⟩
    simp [hstable] at ht
  let ps : {a : Tag S // a ∈ L} → {a : Tag S // a ∈ L} → Bool := fun a b => p a.1 b.1
  let qs : {a : Tag S // a ∈ L} → {a : Tag S // a ∈ L} → Bool := fun a b => q a.1 b.1
  have hps : Equivalence (fun a b => ps a b = true) := by
    constructor <;> simp only [ps,p,decide_eq_true_eq] <;> intros <;> aesop
  have hqs : Equivalence (fun a b => qs a b = true) := by
    constructor <;> simp only [qs,q,p,decide_eq_true_eq] <;> intros <;> aesop
  have hmono (a b : {a : Tag S // a ∈ L}) : ps a b = true → qs a b = true := by
    simp only [ps,qs,p,q,f,block_rename,decide_eq_true_eq]
    exact fun h => decide_eq_true (coarsens R M solve hs I hI hp w hw a.1 b.1 a.2 b.2 h)
  obtain ⟨a,ha,b,hb,hpab,hqab⟩ := hstrict
  have hstrict' : ∃ a ∈ L.attach, ∃ b ∈ L.attach, ps a b = false ∧ qs a b = true :=
    ⟨⟨a,ha⟩,by simp,⟨b,hb⟩,by simp,hpab,hqab⟩
  have hh := ParentSearch.classCount_strict ps qs L.attach hps hqs hmono hstrict'
  have ha : L.attach.map Subtype.val = L := by
    simpa using (List.attach_map_val (l := L) (f := id))
  rw [← ha, classCount_map,classCount_map]
  exact hh

/-- The actual native parent loop, with a unary bound on the number of
    restarts. Every query is rebuilt from the stored original constraints. -/
noncomputable def run (solve : Input A → Bool) : Nat → Packet A → Bool
  | 0, _ => false
  | n+1, J => if solve (relaxed R J) then
      if stable R solve J then true else run solve n (next R solve J)
    else false

include hs hp in
theorem run_correct (hLeast : ∀ J : Packet A, valid (d+1) (J.1 ++ J.2) = true →
    relaxed R J ∈ StandardIndexedCertificate.problem M → ∃ g : Values X, Least R M J g)
    (fuel : Nat) (J : Packet A) (hv : valid (d+1) (J.1 ++ J.2) = true)
    (hf : Forced R M J) (hn : count R J < fuel) :
    run R solve fuel J = true ↔ original J ∈ StandardIndexedCertificate.problem M := by
  induction fuel generalizing J with
  | zero => omega
  | succ n ih =>
    by_cases hsol : solve (relaxed R J) = true
    · obtain ⟨g,hg⟩ := hLeast J hv ((hs _).mp hsol)
      by_cases ht : stable R solve J = true
      · have ho := stable_recovers R M solve hs J hv hp g hg ht
        simp [run,hsol,ht,ho]
      · have hd := count_decreases R M solve hs J hv hp g hg (Bool.eq_false_of_not_eq_true ht)
        have hnext : count R (next R solve J) < n := by omega
        have he := ih (next R solve J) (next_valid R d solve J hv)
          (forced_next R M solve hs J hv hp g hg hf) hnext
        simpa [run,hsol,ht,original_next] using he
    · have ho : original J ∉ StandardIndexedCertificate.problem M := fun h =>
        hsol ((hs _).mpr (native_relaxation_sound R M J hv hf h))
      simp [run,hsol,ho]

noncomputable def solveParent (d : Nat) (solve : Input A → Bool) (J : Packet A) : Bool :=
  if valid d (J.1 ++ J.2) then run R solve ((selected R (initial J)).length+1) (initial J) else false

include hs hp in
theorem solveParent_correct (hLeast : ∀ J : Packet A, valid (d+1) (J.1 ++ J.2) = true →
    relaxed R J ∈ StandardIndexedCertificate.problem M → ∃ g : Values X, Least R M J g)
    (J : Packet A) : solveParent R d solve J = true ↔ J.1 ++ J.2 ∈ StandardIndexedCertificate.problem M := by
  by_cases hv : valid d (J.1 ++ J.2) = true
  · have hn : count R (initial J) < (selected R (initial J)).length+1 := Nat.lt_succ_of_le (count_bound R _)
    have he := run_correct R M solve hs hp hLeast _ (initial J) (initial_valid d J hv) (initial_forced R M J hv) hn
    simpa [solveParent,hv,original_initial] using he
  · simp [solveParent,hv,StandardIndexedCertificate.problem]

end Semantic

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

def encNamePair : (Name × Name) ↪ List Bool := encProd encName encName
def encCache : List (Name × Name) ↪ List Bool := encList encNamePair
def encRows : (List (Name × Name) × List Name) ↪ List Bool := encProd encCache (encList encName)
variable (A) in
noncomputable def encTagPair : (Tag S × Tag S) ↪ List Bool := encProd (encTag A) (encTag A)

theorem initName_time : ComputableInPolyTime initName encName encName := by
  have hn := fst encNat (encList encNat)
  exact hn.prod ((cons encNat).comp (hn.prod (snd encNat (encList encNat))))

theorem initial_time : ComputableInPolyTime (initial (A := A)) (encPacket (A := A)) (encPacket (A := A)) := by
  have hc : ComputableInPolyTime (Constraint.relabel initName : InConstraint A → InConstraint A) (encInC A) (encInC A) := by
    exact encConstraint_mk_polyTime (encConstraint_rel_polyTime id') ((map initName_time).comp (encConstraint_scope_polyTime id'))
  exact ((map hc).comp (fst (encInput A) (encInput A))).prod ((map hc).comp (snd (encInput A) (encInput A)))

theorem selected_time : ComputableInPolyTime (selected R) (encPacket (A := A)) (encList (encTag A)) := by
  unfold selected
  apply filterWithInput (occurrences_time (A := A))
  exact (of_finite R.active).comp (snd (encPacket (A := A)) (encTag A)).fst'

theorem names_time : ComputableInPolyTime (names R) (encPacket (A := A)) (encList encName) :=
  (map (snd (StandardCertificateTime.encSort (A := A)) encName)).comp (selected_time R)

theorem pairs_poly : ComputableInPolyTime (pairs R) (encPacket (A := A)) (encList (encTagPair A)) := by
  exact (pairs_time (id' (encIn := encTagPair A))).comp (selected_time R)

theorem failures_time (solve : Input A → Bool) (hs : ComputableInPolyTime solve (encInput A) encBool) :
    ComputableInPolyTime (failures R solve) (encPacket (A := A)) encCache := by
  have hf : ComputableInPolyTime (fun I : Packet A => (pairs R I).filter fun q => !(solve (separated R I q.1 q.2)))
      (encPacket (A := A)) (encList (encTagPair A)) := by
    apply filterWithInput (pairs_poly R)
    exact bool_not.comp (hs.comp (separated_time R))
  have hm : ComputableInPolyTime (fun q : Tag S × Tag S => (q.1.2,q.2.2)) (encTagPair A) encNamePair :=
    (fst (encTag A) (encTag A)).snd'.prod (snd (encTag A) (encTag A)).snd'
  exact (map hm).comp hf

theorem row_time : ComputableInPolyTime (fun p : (List (Name × Name) × List Name) × Name => row p.1.1 p.1.2 p.2)
    (encProd encRows encName) (encList encName) := by
  unfold row
  let e := encProd encRows encName
  apply filterWithInput (fst encRows encName).snd'
  let e' := encProd e encName
  have h : ComputableInPolyTime (fun p : ((List (Name × Name) × List Name) × Name) × Name =>
      p.1.1.1.any fun q => decide (q = (p.1.2,p.2))) e' encBool := by
    apply anyWithInput (fst e encName).fst'.fst'
    have hp := fst e' encNamePair
    have hq := snd e' encNamePair
    exact decide_eq' hq (hp.fst'.snd'.prod hp.snd')
  exact h

theorem label_time : ComputableInPolyTime (fun p : (List (Name × Name) × List Name) × Name => label p.1.1 p.1.2 p.2)
    (encProd encRows encName) encNat :=
  (fst encNat (encList encNat)).comp (listHeadDWithInput row_time (snd encRows encName))

theorem rename_time : ComputableInPolyTime (fun p : (List (Name × Name) × List Name) × Name => rename p.1.1 p.1.2 p.2)
    (encProd encRows encName) encName := by
  have hn := snd encRows encName
  exact hn.fst'.prod ((cons encNat).comp (label_time.prod ((listTail encNat).comp hn.snd')))

theorem renameC_time : ComputableInPolyTime (fun p : (List (Name × Name) × List Name) × InConstraint A => p.2.relabel (rename p.1.1 p.1.2))
    (encProd encRows (encInC A)) (encInC A) := by
  have hp := fst encRows (encInC A)
  have hc := snd encRows (encInC A)
  exact encConstraint_mk_polyTime (encConstraint_rel_polyTime hc) (mapWith rename_time hp (encConstraint_scope_polyTime hc))

theorem next_time (solve : Input A → Bool) (hs : ComputableInPolyTime solve (encInput A) encBool) :
    ComputableInPolyTime (next R solve) (encPacket (A := A)) (encPacket (A := A)) := by
  have hp : ComputableInPolyTime (fun I : Packet A => (failures R solve I,names R I)) (encPacket (A := A)) encRows :=
    (failures_time R solve hs).prod (names_time R)
  have h₁ := mapWith renameC_time hp (fst (encInput A) (encInput A))
  have h₂ := mapWith renameC_time hp (snd (encInput A) (encInput A))
  exact h₁.prod h₂

theorem stable_time (solve : Input A → Bool) (hs : ComputableInPolyTime solve (encInput A) encBool) :
    ComputableInPolyTime (stable R solve) (encPacket (A := A)) encBool := by
  let e := encProd (encPacket (A := A)) (encTagPair A)
  have hp := fst (encPacket (A := A)) (encTagPair A)
  have hq := snd (encPacket (A := A)) (encTagPair A)
  have hr := ((failures_time R solve hs).prod (names_time R)).comp hp
  have hl := decide_eq' (label_time.comp (hr.prod hq.fst'.snd')) (label_time.comp (hr.prod hq.snd'.snd'))
  have hb := decide_eq' (block_time.comp hq.fst'.snd') (block_time.comp hq.snd'.snd')
  unfold stable
  apply allWithInput (pairs_poly R)
  exact decide_eq' hb hl

end Time

end NspFormalization.StandardParentPartitionState
