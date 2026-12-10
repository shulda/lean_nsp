import NspFormalization.StandardHierarchicalIndex
import NspFormalization.StandardParentPartitionState
import NspFormalization.HierarchicalRankCoverage
import NspFormalization.HierarchicalAncestorSchedule

namespace NspFormalization.StandardHierarchyPrefix

open BinaryExtraction TopSlice SafeBandCorrespondence HierarchicalProjectionReadout
open ActualCutForest CoordinateForest Cslib.Complexity
open StandardIndexEncoding

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Chart
variable {Y T : Type v} (C : Chart A Y)

/-- The selected sorts are exactly the sorts carrying a real parent value. -/
def Participates (s : S) : Prop := ∃ x : X s, ∃ q, C.value s x = some q

theorem parent_exists (hh : (full A).EdgeTransitive) {s : S} (h : Participates C s)
    (x : X s) : ∃ q, C.value s x = some q := by
  obtain ⟨y,q,hq⟩ := h
  obtain ⟨a,ha⟩ := sort_transitive hh s y x
  change a.forward s y = x at ha
  exact ⟨C.action.act a q,ha ▸ C.forward_value a hq⟩

/-- Use the actual optional readout as the parent space. Active values are
    always genuine `some` values; the absence symbol is never a parent. -/
noncomputable def scope (hh : (full A).EdgeTransitive) : ParentSearch.Scope A (Option Y) := by
  classical
  exact {
    active := fun s => decide (Participates C s)
    value := fun s _ x => C.value s x
    equalList := fun s t _ _ c => ∃ x : X s, ∃ y : X t,
      A.colour s t x y = c ∧ SameParent C x y
    reads := by
      intro s t hs ht x y
      have hx := parent_exists C hh (of_decide_eq_true hs) x
      constructor
      · intro he
        obtain ⟨q,hq⟩ := hx
        exact ⟨x,y,rfl,q,hq,he.symm.trans hq⟩
      · rintro ⟨a,b,he,hp⟩
        obtain ⟨q,hx,hy⟩ := (sameParent_fine C hh he).mp hp
        exact hx.trans hy.symm }

@[simp] theorem active_iff (hh : (full A).EdgeTransitive) (s : S) :
    (scope C hh).active s = true ↔ Participates C s := by
  classical
  simp [scope]

@[simp] theorem scope_value (hh : (full A).EdgeTransitive) {s : S}
    (hs : (scope C hh).active s = true) (x : X s) : (scope C hh).value s hs x = C.value s x := rfl

variable {C} (B : Atlas C T)
attribute [local instance] Atlas.order

/-- A component is a property of the actual sort, independent of the
    choice of a point and of its actual parent. -/
def InComponent (s : S) (t : T) : Prop := ∃ q, ∃ x : X s, (B.chart t q).Domain s x

theorem component_unique (hh : (full A).EdgeTransitive) {s : S} {t u : T}
    (ht : InComponent B s t) (hu : InComponent B s u) : t = u := by
  obtain ⟨q,x,hx⟩ := ht
  obtain ⟨r,y,hy⟩ := hu
  exact B.type_of_sort hh hx hy

theorem component_at (hh : (full A).EdgeTransitive) {s : S} {t : T}
    (ht : InComponent B s t) {q : Y} {x : X s} (hx : C.value s x = some q) :
    (B.chart t q).Domain s x := by
  obtain ⟨r,y,hy⟩ := ht
  exact B.domain_at_parent hh hy hx

theorem component_participates {s : S} {t : T} (h : InComponent B s t) : Participates C s := by
  obtain ⟨q,x,hx⟩ := h
  exact ⟨x,q,B.parent t q s x hx⟩

variable [Finite T]

noncomputable def code (t : T) : Nat := by
  letI : Fintype T := Fintype.ofFinite T
  exact (Fintype.equivFin T t).val + 1

@[simp] theorem code_pos (t : T) : code t ≠ 0 := by
  unfold code
  omega

theorem code_injective : Function.Injective (code (T := T)) := by
  let _ : Fintype T := Fintype.ofFinite T
  intro t u he
  unfold code at he
  apply (Fintype.equivFin T).injective
  apply Fin.ext
  omega

/-- Zero is reserved for sorts in no component at this parent. -/
noncomputable def component (s : S) : Nat := by
  classical
  exact if h : ∃ t, InComponent B s t then code (Classical.choose h) else 0

theorem component_of (hh : (full A).EdgeTransitive) {s : S} {t : T}
    (h : InComponent B s t) : component B s = code t := by
  classical
  unfold component
  rw [dite_eq_left (show ∃ u, InComponent B s u from ⟨t,h⟩)]
  exact congrArg code (component_unique B hh (Classical.choose_spec (show ∃ u, InComponent B s u from ⟨t,h⟩)) h)

theorem component_nonzero_iff (s : S) : component B s ≠ 0 ↔ ∃ t, InComponent B s t := by
  classical
  unfold component
  split <;> simp_all

theorem component_eq_iff (hh : (full A).EdgeTransitive) (s t : S) :
    component B s ≠ 0 ∧ component B s = component B t ↔
    ∃ k, InComponent B s k ∧ InComponent B t k := by
  constructor
  · rintro ⟨hn,he⟩
    obtain ⟨k,hk⟩ := (component_nonzero_iff B s).mp hn
    obtain ⟨l,hl⟩ := (component_nonzero_iff B t).mp (he ▸ hn)
    rw [component_of B hh hk,component_of B hh hl] at he
    exact ⟨k,hk,(code_injective he) ▸ hl⟩
  · rintro ⟨k,hs,ht⟩
    rw [component_of B hh hs,component_of B hh ht]
    exact ⟨code_pos k,rfl⟩

theorem component_active (hh : (full A).EdgeTransitive) {s : S} (h : component B s ≠ 0) :
    (scope C hh).active s = true := by
  obtain ⟨t,ht⟩ := (component_nonzero_iff B s).mp h
  exact (active_iff C hh s).mpr (component_participates B ht)

/-- The positive display type and actual parent equality are precisely the
    condition under which two real points share one of these charts. -/
theorem together_iff (hh : (full A).EdgeTransitive) {s t : S} (x : X s) (y : X t) :
    (∃ k, TogetherAt B k x y) ↔
      SameParent C x y ∧ component B s ≠ 0 ∧ component B s = component B t := by
  constructor
  · rintro ⟨k,q,hx,hy⟩
    exact ⟨⟨q,B.parent k q s x hx,B.parent k q t y hy⟩,
      (component_eq_iff B hh s t).mpr ⟨k,⟨q,x,hx⟩,⟨q,y,hy⟩⟩⟩
  · rintro ⟨⟨q,hx,hy⟩,hn,he⟩
    obtain ⟨k,hs,ht⟩ := (component_eq_iff B hh s t).mp ⟨hn,he⟩
    exact ⟨k,q,component_at B hh hs hx,component_at B hh ht hy⟩

end Chart

section Hierarchy
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)

/-- One step per parent kind, not one step per selected component. -/
abbrev Level := Option (CutIndex.Kind A)

def rankLevel : H.Rank → Level (A := A)
  | .inl _ => none
  | .inr p => some p.1

def Parent : Level (A := A) → Type v
  | none => ULift.{v} Unit
  | some k => (H.rep k).Point

def Component : Level (A := A) → Type v
  | none => H.RootType
  | some k => H.ProperType k

noncomputable def levelChart : (p : Level (A := A)) → Chart A (Parent H p)
  | none => SafeBandGeometry.rootChart A
  | some k => SafeParentChart.chart (H.rep k).invariant

noncomputable def levelAtlas : (p : Level (A := A)) → Atlas (levelChart H p) (Component H p)
  | none => H.rootAtlas
  | some k => H.properAtlas k

def atRank (p : Level (A := A)) : Component H p → H.Rank :=
  match p with
  | none => Sum.inl
  | some k => fun c => Sum.inr ⟨k,c⟩

@[simp] theorem rankLevel_atRank (p : Level (A := A)) (c : Component H p) :
    rankLevel H (atRank H p c) = p := by cases p <;> rfl

theorem rankLevel_exists (k : H.Rank) : ∃ c : Component H (rankLevel H k),
    atRank H (rankLevel H k) c = k := by cases k <;> exact ⟨_,rfl⟩

noncomputable def levelScope (p : Level (A := A)) : ParentSearch.Scope A (Option (Parent H p)) :=
  scope (levelChart H p) (full_edge_transitive hom)

variable [hroot : Finite H.RootType] [hproper : ∀ k, Finite (H.ProperType k)]

instance componentFinite (p : Level (A := A)) : Finite (Component H p) := by
  cases p with
  | none => exact hroot
  | some k => exact hproper k

noncomputable def levelComponent (p : Level (A := A)) : S → Nat := component (levelAtlas H p)

theorem levelComponent_active (p : Level (A := A)) {s : S} (h : levelComponent H p s ≠ 0) :
    (levelScope H p).active s = true := component_active (levelAtlas H p) (full_edge_transitive hom) h

/-- At each parent, the exact condition for a common ordered component
    is read from the actual atlas, rather than from an arbitrary label. -/
theorem levelTogether_iff (p : Level (A := A)) {s t : S} (x : X s) (y : X t) :
    (∃ k : H.Rank, rankLevel H k = p ∧ H.Together k x y) ↔
      SameParent (levelChart H p) x y ∧ levelComponent H p s ≠ 0 ∧
        levelComponent H p s = levelComponent H p t := by
  unfold levelComponent
  rw [← together_iff (levelAtlas H p) (full_edge_transitive hom) x y]
  constructor
  · rintro ⟨k,hk,h⟩
    subst p
    cases k with
    | inl k => exact ⟨k,h⟩
    | inr k => exact ⟨k.2,h⟩
  · rintro ⟨k,h⟩
    refine ⟨atRank H p k,rankLevel_atRank H p k,?_⟩
    cases p <;> exact h

end Hierarchy

section Masks
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)

/-- The order conditions at one actual component. At a chart not
    containing both points there is no restriction. -/
def FitsRank (k : H.Rank) (p : Ordering) {s t : S} (x : X s) (y : X t) : Prop :=
  (H.Together k x y → p = .lt → H.Oriented k x y) ∧
  (H.Together k y x → p = .gt → H.Oriented k y x) ∧
  (H.Strict k x y → p ≠ .eq)

theorem fitsRank_fine {k : H.Rank} {p : Ordering} {s t : S} {x a : X s} {y b : X t}
    (he : A.colour s t x y = A.colour s t a b) : FitsRank H k p x y ↔ FitsRank H k p a b := by
  have hr : A.colour t s y x = A.colour t s b a := by
    rw [A.colour_converse s t x y,A.colour_converse s t a b,he]
  unfold FitsRank
  rw [H.together_fine he,H.oriented_fine he,H.together_fine hr,H.oriented_fine hr,H.strict_fine he]

def FitsLevel (l : Level (A := A)) (p : Ordering) {s t : S} (x : X s) (y : X t) : Prop :=
  ∀ k : H.Rank, rankLevel H k = l → FitsRank H k p x y

theorem fitsLevel_fine {l : Level (A := A)} {p : Ordering} {s t : S} {x a : X s} {y b : X t}
    (he : A.colour s t x y = A.colour s t a b) : FitsLevel H l p x y ↔ FitsLevel H l p a b :=
  ⟨fun h k hk => (fitsRank_fine H he).mp (h k hk),fun h k hk => (fitsRank_fine H he).mpr (h k hk)⟩

variable {d : Nat} (ls : Fin d → Level (A := A))

/-- The partial mask restricts just the already processed parent levels.
    It places no requirement at as yet unprocessed ranks. -/
def FitsPrefix (p : Pattern d) {s t : S} (x : X s) (y : X t) : Prop :=
  ∀ i, FitsLevel H (ls i) (p i) x y

def mask : StandardIndexedCertificate.Mask A d := fun s t p c =>
  ∃ x : X s, ∃ y : X t, A.colour s t x y = c ∧ FitsPrefix H ls p x y

theorem mask_iff {s t : S} (p : Pattern d) (x : X s) (y : X t) :
    mask H ls s t p (A.colour s t x y) ↔ FitsPrefix H ls p x y := by
  constructor
  · rintro ⟨a,b,he,h⟩ i
    exact (fitsLevel_fine H he).mp (h i)
  · intro h
    exact ⟨x,y,rfl,h⟩

theorem mask_realized {s t : S} {p : Pattern d} {c : A.Colour s t} (h : mask H ls s t p c) :
    ∃ x : X s, ∃ y : X t, A.colour s t x y = c := by
  obtain ⟨x,y,he,_⟩ := h
  exact ⟨x,y,he⟩

/-- At the empty prefix the native mask is exactly the realized palette. -/
theorem empty_mask (ls : Fin 0 → Level (A := A)) (s t : S) (p : Pattern 0) (c : A.Colour s t) :
    mask H ls s t p c ↔ ∃ x : X s, ∃ y : X t, A.colour s t x y = c := by
  constructor
  · exact mask_realized H ls
  · rintro ⟨x,y,rfl⟩
    exact ⟨x,y,rfl,fun i => Fin.elim0 i⟩

/-- The native compilers prepend the new annotation, so the list of
    protected parent levels must be extended at its front. -/
def prepend (l : Level (A := A)) (ls : Fin d → Level (A := A)) : Fin (d+1) → Level (A := A) :=
  Fin.cases l ls

theorem fits_prepend (l : Level (A := A)) (p : Pattern (d+1)) {s t : S} (x : X s) (y : X t) :
    FitsPrefix H (prepend l ls) p x y ↔
    FitsLevel H l (p 0) x y ∧ FitsPrefix H ls (fun i => p i.succ) x y := by
  constructor
  · intro h
    exact ⟨h 0,fun i => h i.succ⟩
  · rintro ⟨h₀,h₁⟩ i
    exact Fin.cases h₀ h₁ i

theorem compare_cons_zero (a b : Nat) (as bs : List Nat) :
    compareIndices (d+1) (a::as) (b::bs) 0 = StandardIndexEncoding.cmp a b := rfl

theorem compare_cons_succ (a b : Nat) (as bs : List Nat) (i : Fin d) :
    compareIndices (d+1) (a::as) (b::bs) i.succ = compareIndices d as bs i := rfl

theorem mask_prepend (l : Level (A := A)) (a b : Nat) (as bs : List Nat) {s t : S}
    (x : X s) (y : X t) :
    mask H (prepend l ls) s t (compareIndices (d+1) (a::as) (b::bs)) (A.colour s t x y) ↔
      FitsLevel H l (StandardIndexEncoding.cmp a b) x y ∧ mask H ls s t (compareIndices d as bs) (A.colour s t x y) := by
  rw [mask_iff,fits_prepend,mask_iff]
  rfl

/-- A level map covering the hierarchy provides the actual slot of each
    component. Different components may use the same parent slot. -/
structure Covers where
  slot : H.Rank → Fin d
  correct : ∀ k, ls (slot k) = rankLevel H k
  unique : ∀ i k, ls i = rankLevel H k → i = slot k

theorem full_fits (D : Covers H ls) (p : Pattern d) {s t : S} (x : X s) (y : X t) :
    FitsPrefix H ls p x y ↔ HierarchicalIndexTable.Fits H (fun k => p (D.slot k)) x y := by
  constructor
  · intro h
    exact ⟨fun k => (h (D.slot k) k (D.correct k).symm).1,
      fun k => (h (D.slot k) k (D.correct k).symm).2.1,
      fun k => (h (D.slot k) k (D.correct k).symm).2.2⟩
  · intro h i k hk
    have he := D.unique i k hk.symm
    subst i
    exact ⟨h.1 k,h.2.1 k,h.2.2 k⟩

variable {m : Nat} (e : Fin m ≃ H.Rank)

def expandPattern (D : Covers H ls) (p : Pattern d) : Pattern m := fun k => p (D.slot (e k))

/-- The grouped leaf mask is the pullback of the existing full rank table,
    including realized-colour tests, not merely an implication. -/
theorem full_mask (D : Covers H ls) (s t : S) (p : Pattern d) (c : A.Colour s t) :
    mask H ls s t p c ↔ HierarchicalIndexReindex.mask H e s t (expandPattern H ls e D p) c := by
  have he : HierarchicalIndexReindex.liftPattern H e (expandPattern H ls e D p) = fun k => p (D.slot k) := by
    funext k
    simp [HierarchicalIndexReindex.liftPattern,expandPattern]
  unfold mask HierarchicalIndexReindex.mask HierarchicalIndexTable.Allowed
  rw [he]
  exact ⟨fun ⟨x,y,hc,h⟩ => ⟨x,y,hc,(full_fits H ls D p x y).mp h⟩,
    fun ⟨x,y,hc,h⟩ => ⟨x,y,hc,(full_fits H ls D p x y).mpr h⟩⟩

/-- A bijective enumeration of the parent kinds covers every actual rank,
    even when several ranks belong to a single kind. -/
def coversOfEquiv (E : Fin d ≃ Level (A := A)) : Covers H E where
  slot k := E.symm (rankLevel H k)
  correct _k := E.apply_symm_apply _
  unique _i _k h := E.injective (h.trans (E.apply_symm_apply _).symm)

/-- Copy the one parent label into every component position of the full
    leaf table. The original numeric variable ID is unchanged. -/
def expandLabels (D : Covers H ls) (a : List Nat) : List Nat :=
  List.ofFn fun i : Fin m => a.getD (D.slot (e i)).val 0

def expandName (D : Covers H ls) (a : Name) : Name := (a.1,expandLabels H ls e D a.2)

@[simp] theorem expandName_fst (D : Covers H ls) (a : Name) : (expandName H ls e D a).1 = a.1 := rfl

@[simp] theorem expandName_length (D : Covers H ls) (a : Name) : (expandName H ls e D a).2.length = m := by
  simp [expandName,expandLabels]

theorem compare_expand (D : Covers H ls) (a b : List Nat) :
    compareIndices m (expandLabels H ls e D a) (expandLabels H ls e D b) =
      expandPattern H ls e D (compareIndices d a b) := by
  funext k
  simp [compareIndices,expandLabels,expandPattern,List.getD_eq_getElem?_getD,k.isLt]

open Cslib.Logic.PL hiding occurrences
open StandardParentQueries (Values Holds All Annotated native_iff)
open StandardIndexedCertificate (problem)

/-- The transformation only relabels names, not the original fine lists. -/
def expandInput (D : Covers H ls) (F : Input A) : Input A :=
  F.map (Constraint.relabel (expandName H ls e D))

theorem expand_valid (D : Covers H ls) (F : Input A) (hv : valid d F = true) :
    valid m (expandInput H ls e D F) = true := by
  have h := StandardParentPartitionState.relabel_valid (A := A) (expandName H ls e D)
    d m (F,[]) (by simpa using hv) (fun _ => rfl) (fun a _ => expandName_length H ls e D a.2)
  simpa [expandInput,StandardParentPartitionState.relabel] using h

end Masks

section Relabel
open Cslib.Logic.PL hiding occurrences
open StandardParentQueries (Values Holds All)

/-- Exact preservation of the actual fine lists by a name change, provided
    the two assignments agree on the occurrences of the constraint. -/
theorem holds_relabel (f : Name → Name) (g h : Values X) (c : InConstraint A)
    (ha : ∀ a ∈ tagsC c, h a.1 (f a.2) = g a.1 a.2) :
    Holds h (c.relabel f) ↔ Holds g c := by
  rcases c with ⟨r,l⟩
  cases r with
  | inl s =>
    cases l with
    | nil => rfl
    | cons a rest => cases rest <;> rfl
  | inr r =>
    rcases r with ⟨s,t,L⟩
    cases l with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => rfl
      | cons b tail =>
        cases tail with
        | cons z zs => rfl
        | nil =>
          have hx := ha (s,a) (by simp [tagsC,StandardCertificateTime.slots])
          have hy := ha (t,b) (by simp [tagsC,StandardCertificateTime.slots])
          change L (A.colour s t (h s (f a)) (h t (f b))) = true ↔
            L (A.colour s t (g s a) (g t b)) = true
          rw [hx,hy]

theorem all_relabel (f : Name → Name) (g h : Values X) (F : Input A)
    (ha : ∀ a ∈ tags F, h a.1 (f a.2) = g a.1 a.2) :
    All h (F.map (Constraint.relabel f)) ↔ All g F := by
  have each (c : InConstraint A) (hc : c ∈ F) := holds_relabel f g h c
    (fun a hm => ha a (List.mem_flatMap.mpr ⟨c,hc,hm⟩))
  constructor
  · intro hs c hc
    exact (each c hc).mp (hs _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
  · intro hs c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    exact (each b hb).mpr (hs b hb)

/-- Only the original finite occurrence list is used in this semantic
    inverse. This is not an extra computation in the decision procedure. -/
noncomputable def recover (F : Input A) (a : Name) : Name := by
  classical
  exact if h : ∃ t ∈ tags F, t.2.1 = a.1 then (Classical.choose h).2 else a

theorem recover_relabel [DecidableEq S] (f : Name → Name) (hf : ∀ a, (f a).1 = a.1)
    (F : Input A) {d : Nat} (hv : valid d F = true) (a : Tag S) (ha : a ∈ tags F) :
    recover F (f a.2) = a.2 := by
  classical
  have he : ∃ t ∈ tags F, t.2.1 = (f a.2).1 := ⟨a,ha,(hf _).symm⟩
  unfold recover
  rw [dite_eq_left he]
  have hs := Classical.choose_spec he
  exact congrArg Prod.snd (((valid_iff d F).mp hv).2.2 _ hs.1 a ha (hs.2.trans (hf _)))

end Relabel

section Leaf
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable [∀ s, Nonempty (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) {d m : Nat} (ls : Fin d → Level (A := A))
variable (e : Fin m ≃ H.Rank) (D : Covers H ls)
open Cslib.Logic.PL hiding occurrences
open StandardParentQueries (Values Holds All Annotated native_iff)
open StandardIndexedCertificate (problem)

/-- Exact semantic equivalence with the existing full-component leaf
    instance. Neither direction assumes that each parent has one component. -/
theorem expand_correct (F : Input A) (hv : valid d F = true) :
    F ∈ problem (mask H ls) ↔ expandInput H ls e D F ∈ problem (HierarchicalIndexReindex.mask H e) := by
  have hw := ((valid_iff d F).mp hv).1
  have hv' := expand_valid H ls e D F hv
  let f := expandName H ls e D
  have htags : tags (expandInput H ls e D F) = (tags F).map (fun a => (a.1,f a.2)) :=
    StandardParentPartitionState.tags_relabel f F hw
  rw [native_iff _ _ hv,native_iff _ _ hv']
  constructor
  · rintro ⟨hp,g,hg,hl⟩
    let h : Values X := fun s a => g s (recover F a)
    have he (a : Tag S) (ha : a ∈ tags F) : h a.1 (f a.2) = g a.1 a.2 := by
      change g a.1 (recover F (f a.2)) = g a.1 a.2
      rw [recover_relabel f (fun _ => rfl) F hv a ha]
    refine ⟨hp,h,?_,(all_relabel f g h F he).mpr hl⟩
    intro a ha b hb
    rw [htags] at ha hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    change HierarchicalIndexReindex.mask H e p.1 q.1
      (compareIndices m (expandLabels H ls e D p.2.2) (expandLabels H ls e D q.2.2))
      (A.colour p.1 q.1 (h p.1 (f p.2)) (h q.1 (f q.2)))
    rw [compare_expand H ls e D,he p hp,he q hq]
    exact (full_mask H ls e D _ _ _ _).mp (hg p hp q hq)
  · rintro ⟨hp,h,hh,hl⟩
    let g : Values X := fun s a => h s (f a)
    refine ⟨hp,g,?_,(all_relabel f g h F (fun _ _ => rfl)).mp hl⟩
    intro p hp q hq
    have ha : (p.1,f p.2) ∈ tags (expandInput H ls e D F) := by
      rw [htags]; exact List.mem_map.mpr ⟨p,hp,rfl⟩
    have hb : (q.1,f q.2) ∈ tags (expandInput H ls e D F) := by
      rw [htags]; exact List.mem_map.mpr ⟨q,hq,rfl⟩
    have ht := hh (p.1,f p.2) ha (q.1,f q.2) hb
    change HierarchicalIndexReindex.mask H e p.1 q.1
      (compareIndices m (expandLabels H ls e D p.2.2) (expandLabels H ls e D q.2.2))
      (A.colour p.1 q.1 (g p.1 p.2) (g q.1 q.2)) at ht
    rw [compare_expand H ls e D] at ht
    exact (full_mask H ls e D _ _ _ _).mpr ht

open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime

omit [∀ s, Nonempty (X s)] in
theorem expandLabels_time : ComputableInPolyTime (expandLabels H ls e D) (encList encNat) (encList encNat) := by
  let el := encList encNat
  have hk : ComputableInPolyTime (fun k : Fin m => (D.slot (e k)).val) (encFin m) encUnary := of_finite _
  have h := mapWithInput (encA := encFin m) (encIn := el)
    (f := fun a k => a.getD (D.slot (e k)).val 0)
    (const (List.finRange m))
    (listGetDWithInput (fst el (encFin m)) (hk.comp (snd el (encFin m))) 0)
  change ComputableInPolyTime (fun a : List Nat => List.ofFn fun i : Fin m => a.getD (D.slot (e i)).val 0) _ _
  simpa only [List.ofFn_eq_map] using h

omit [∀ s, Nonempty (X s)] in
theorem expandName_time : ComputableInPolyTime (expandName H ls e D) encName encName :=
  (fst encNat (encList encNat)).prod ((expandLabels_time H ls e D).comp (snd encNat (encList encNat)))

omit [∀ s, Nonempty (X s)] in
theorem expandInput_time : ComputableInPolyTime (expandInput H ls e D) (encInput A) (encInput A) := by
  apply ComputableInPolyTime.map
  exact encConstraint_mk_polyTime (encConstraint_rel_polyTime id')
    ((ComputableInPolyTime.map (expandName_time H ls e D)).comp (encConstraint_scope_polyTime id'))

include D in
/-- Guard the original validity test before expanding: an invalid input
    with an incorrect annotation length must not become valid by relabelling. -/
theorem grouped_leaf_mem_P (hl : problem (HierarchicalIndexReindex.mask H e) ∈ P (encInput A)) :
    problem (mask H ls) ∈ P (encInput A) := by
  obtain ⟨f,hf,hs⟩ := hl
  refine ⟨fun F => if valid d F then f (expandInput H ls e D F) else false,
    ite (valid_time d) (hf.comp (expandInput_time H ls e D)) (const false),?_⟩
  intro F
  by_cases hv : valid d F = true
  · simp only [hv,ite_true]
    exact (expand_correct H ls e D F hv).trans (hs _)
  · have hn : F ∉ problem (mask H ls) := fun h => hv h.2.1
    simp [hn,hv]

open HierarchicalCopiedAge SafeBandProjectedAge AgeExtensionSchedule
open HierarchicalIndexTable (RawCopyOp CopyLaws)

include D e in
/-- The existing finite-component leaf theorem is sufficient for the
    grouped parent-level recursion. No extra WNU transfer is required. -/
theorem grouped_hierarchy_leaf_mem_P [Finite H.Rank]
    (hfinite : FineWNUCertificate.FiniteWNUTractability)
    (available : ∀ n : H.Rank → Nat, (∀ k, 3 ≤ n k) →
      ∃ N : Model.{0,v,0} (copyLanguage (nativeScheme H n) A),
        ExactAge H (nativeScheme H n) N ∧
          ∃ f : RawCopyOp (A := A) H (nativeScheme H n), CopyLaws H N f) :
    problem (mask H ls) ∈ P (encInput A) :=
  grouped_leaf_mem_P H ls e D (StandardHierarchicalIndex.native_mem_P H e hfinite available)

end Leaf

section Schedule

/-- The root precedes proper parents; among proper parents no earlier
    kind is a descendant of a later one (nor equal to it). -/
def Before : Level (A := A) → Level (A := A) → Prop
  | none,some _ => True
  | some a,some b => ¬ a ≤ b
  | _,_ => False

theorem before_ne {a b : Level (A := A)} (h : Before a b) : a ≠ b := by
  intro he
  subst b
  cases a <;> simp [Before] at h

theorem schedule_nodup (L : List (Level (A := A))) (h : L.Pairwise Before) : L.Nodup :=
  h.imp (fun h => before_ne h)

variable [Finite S] [∀ s, Finite (A.Colour s s)]

/-- There is a root-first schedule visiting each actual parent kind once.
    Kinds with no ordered component are allowed; they add no order test. -/
theorem exists_schedule : ∃ L : List (Level (A := A)),
    (∀ p, p ∈ L) ∧ L.Pairwise Before ∧ L.Nodup := by
  let _ : Finite (CutIndex.Kind A) := CutIndex.kind_finite
  obtain ⟨L,hL,horder⟩ := HierarchicalAncestorSchedule.finite_enumeration (P := CutIndex.Kind A)
  have helper (K : List (CutIndex.Kind A)) (h : K.Pairwise (fun a b => ¬ a ≤ b)) :
      (K.map some).Pairwise (Before (A := A)) := by
    induction K with
    | nil => simp
    | cons a K ih =>
      rw [List.map_cons]
      obtain ⟨ha,ht⟩ := List.pairwise_cons.mp h
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih ht⟩
      intro p hp
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
      exact ha b hb
  have hm := helper L horder
  have ho : (none :: L.map some).Pairwise (Before (A := A)) := by
    apply List.pairwise_cons.mpr
    refine ⟨?_,hm⟩
    intro p hp
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hp
    trivial
  refine ⟨none :: L.map some,?_,ho,schedule_nodup _ ho⟩
  intro p
  cases p with
  | none => exact List.mem_cons_self
  | some k => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,hL k,rfl⟩)

end Schedule
end NspFormalization.StandardHierarchyPrefix
