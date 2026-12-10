import NspFormalization.PrefixVisibleLeast
import NspFormalization.StandardOccurrenceLists
import NspFormalization.StandardHierarchyPrefix
import NspFormalization.StandardParentPartitionState

namespace NspFormalization.StandardParentLeast

open StandardIndexEncoding StandardIndexedCertificate StandardParentQueries
open StandardParentPartitionState StandardHierarchyPrefix
open ActualCutForest HierarchicalProjectionReadout SafeBandCorrespondence Cslib.Complexity TopSlice
open Cslib.Logic.PL hiding occurrences

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Occurrences
variable {d : Nat} (M : Mask A d) (F : Input A)

/-- The witness predicate underlying FineSat, retaining the actual assignment
    rather than existentially discarding its parent readouts. -/
def OccWitness (g : Assignment (Var F) X) : Prop :=
    (∀ s t (x : Var F s) (y : Var F t),
      M s t (compareIndices d x.down.val.2 y.down.val.2) (A.colour s t (g s x) (g t y))) ∧
    ∀ s t L a b (h : (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A) ∈ F),
      L (A.colour s t (g s (varOf F s a (left_mem h))) (g t (varOf F t b (right_mem h)))) = true

theorem fineSat_occ : FineSat M F ↔ ∃ g, OccWitness M F g := Iff.rfl

def restrictValues (g : Values X) : Assignment (Var F) X := fun s a => g s a.down.val

@[simp] theorem restrict_read (g : Values X) (s : S) (a : Name) (h : (s,a) ∈ tags F) :
    restrictValues F g s (varOf F s a h) = g s a := rfl

variable [∀ s, Nonempty (X s)]

noncomputable def extendValues (g : Assignment (Var F) X) : Values X := by
  classical
  exact fun s a => if h : (s,a) ∈ tags F then g s (varOf F s a h) else Classical.choice inferInstance

@[simp] theorem extend_read (g : Assignment (Var F) X) (s : S) (a : Name) (h : (s,a) ∈ tags F) :
    extendValues F g s a = g s (varOf F s a h) := by
  classical
  simp [extendValues,h]

@[simp] theorem restrict_extend (g : Assignment (Var F) X) : restrictValues F (extendValues F g) = g := by
  funext s a
  rcases a with ⟨⟨a,ha⟩⟩
  exact extend_read F g s a ha

omit [∀ s, Nonempty (X s)] in
theorem restrict_witness (g : Values X) (h : Annotated M g F ∧ All g F) : OccWitness M F (restrictValues F g) := by
  refine ⟨?_,?_⟩
  · intro s t x y
    exact h.1 (s,x.down.val) x.down.property (t,y.down.val) y.down.property
  · intro s t L a b hc
    exact h.2 _ hc

theorem extend_witness (hw : F.WellFormed (StandardNetwork.arity A)) (g : Assignment (Var F) X)
    (h : OccWitness M F g) : Annotated M (extendValues F g) F ∧ All (extendValues F g) F := by
  refine ⟨?_,?_⟩
  · rintro ⟨s,a⟩ ha ⟨t,b⟩ hb
    change M s t (compareIndices d a.2 b.2) (A.colour s t (extendValues F g s a) (extendValues F g t b))
    rw [extend_read F g s a ha,extend_read F g t b hb]
    exact h.1 s t (varOf F s a ha) (varOf F t b hb)
  · intro c hc
    have hh := hw c hc
    rcases c with ⟨r,l⟩
    cases r with
    | inl s =>
      cases l with
      | nil => simp [StandardNetwork.arity] at hh
      | cons a rest => cases rest <;> simp_all [StandardParentQueries.Holds,StandardNetwork.arity]
    | inr r =>
      rcases r with ⟨s,t,L⟩
      cases l with
      | nil => simp [StandardNetwork.arity] at hh
      | cons a rest =>
        cases rest with
        | nil => simp [StandardNetwork.arity] at hh
        | cons b rest =>
          cases rest with
          | cons c rest => simp [StandardNetwork.arity] at hh
          | nil =>
            change L (A.colour s t (extendValues F g s a) (extendValues F g t b)) = true
            rw [extend_read F g s a (left_mem hc),extend_read F g t b (right_mem hc)]
            exact h.2 s t L a b hc

end Occurrences

section Packet
variable [DecidableEq S] [∀ s, Nonempty (X s)] {d : Nat} (M : Mask A d)
variable {Y : Type v} (C : Chart A Y) (hh : (BinaryExtraction.full A).EdgeTransitive)

/-- Least equality on a finite occurrence family, expressed through actual
    optional parent readouts (absence is not a parent). -/
def OccLeast (F : Input A) (w : Assignment (Var F) X) : Prop :=
  OccWitness M F w ∧ ∀ s t (x : Var F s) (y : Var F t),
    SameParent C (w s x) (w t y) ↔
      ∀ g : Assignment (Var F) X, OccWitness M F g → SameParent C (g s x) (g t y)

omit [DecidableEq S] [∀ s, Nonempty (X s)] in
theorem scope_same {s t : S} (ha : (scope C hh).active s = true) (hb : (scope C hh).active t = true)
    (x : X s) (y : X t) : (scope C hh).value s ha x = (scope C hh).value t hb y ↔ SameParent C x y := by
  rw [scope_value,scope_value]
  constructor
  · intro h
    obtain ⟨q,hq⟩ := parent_exists C hh ((active_iff C hh s).mp ha) x
    exact ⟨q,hq,h.symm.trans hq⟩
  · rintro ⟨q,hx,hy⟩
    exact hx.trans hy.symm

variable (I : Packet A)
local notation "R" => scope C hh
local notation "F" => relaxed R I

omit [DecidableEq S] [∀ s, Nonempty (X s)] in
theorem selected_mem_relaxed (a : Tag S) (ha : a ∈ selected R I) : (a.1,strip a.2) ∈ tags F := by
  apply (mem_tags_relaxed R I _).mpr
  rw [tags_original]
  exact List.mem_map.mpr ⟨a,((selected_iff R I a).mp ha).1,rfl⟩

omit [DecidableEq S] in
/-- Turn the occurrence-level least witness into exactly the native
    parent-loop contract; the extension is used only in the proof. -/
theorem packet_least (hw : (relaxed (scope C hh) I).WellFormed (StandardNetwork.arity A))
    (w : Assignment (Var F) X) (h : OccLeast M C F w) :
    Least R M I (extendValues F w) := by
  obtain ⟨hm,hl⟩ := extend_witness M F hw w h.1
  refine ⟨⟨(annotated_relaxed R M _ I).mp hm,hl⟩,?_⟩
  intro a ha b hb sa sb
  let x := varOf F a.1 (strip a.2) (selected_mem_relaxed C hh I a ha)
  let y := varOf F b.1 (strip b.2) (selected_mem_relaxed C hh I b hb)
  have he (g : Values X) : parent R g a sa = parent R g b sb ↔
      SameParent C (restrictValues F g a.1 x) (restrictValues F g b.1 y) :=
    scope_same C hh sa sb _ _
  have hr : restrictValues F (extendValues F w) = w := restrict_extend F w
  rw [he,hr,h.2 a.1 b.1 x y]
  constructor
  · intro hall g hg
    apply (he g).mpr
    exact hall _ (restrict_witness M F g ⟨(annotated_relaxed R M g I).mpr hg.1,hg.2⟩)
  · intro hall g hg
    obtain ⟨hm',hl'⟩ := extend_witness M F hw g hg
    have hs := (he (extendValues F g)).mp (hall _ ⟨(annotated_relaxed R M _ I).mp hm',hl'⟩)
    rwa [restrict_extend] at hs

/-- The root chart is constant, so any feasible root witness is already least. -/
theorem root_least (I : Packet A)
    (hv : valid (d+1) (I.1 ++ I.2) = true)
    (h : relaxed (scope (SafeBandGeometry.rootChart A) hh) I ∈ problem M) :
    ∃ g : Values X, Least (scope (SafeBandGeometry.rootChart A) hh) M I g := by
  let r := scope (SafeBandGeometry.rootChart A) hh
  obtain ⟨_,g,hm,hl⟩ := (native_iff M _ (relaxed_valid r d I hv)).mp h
  refine ⟨g,⟨(annotated_relaxed r M g I).mp hm,hl⟩,?_⟩
  intro a ha b hb sa sb
  constructor
  · intro _ _ _
    rfl
  · intro _
    rfl

end Packet
section Actual
open HierarchicalRankCoverage StandardPrefixCopyScheme
open SafeBandProjectedAge (Lift Copy)

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {d : Nat} (ls : Fin d → Level (A := A))

local notation "H" => allHierarchy hom normal nonhard

/-- The actual selected copied age witnesses every separation at once,
    and exact occurrence reindexing carries the result back to the input. -/
theorem actual_occ_least (F : Input A) (k : CutIndex.Kind A)
    (hinj : Function.Injective ls)
    (hk : PrefixProjectedAge.KeepsAncestors H (keep ls) ((allHierarchy hom normal nonhard).rep k))
    (h : FineSat (mask H ls) F) :
    ∃ w : Assignment (Var F) X, OccLeast (mask H ls) (levelChart H (some k)) F w := by
  let P := scheme H ls F
  let V := Vars H ls F
  have hw (f : Lift (X := X) P V) :
      PrefixProjectedAge.FineWitness (Selected H ls) P (StandardOccurrenceLists.copiedLists F H ls) f ↔
        OccWitness (mask H ls) F (StandardOccurrenceLists.fromLift F H ls f) := by
    rw [StandardOccurrenceLists.witness_iff F H ls hinj f]
    exact and_congr Iff.rfl (StandardOccurrenceLists.lists_iff F _)
  obtain ⟨b,hb⟩ := (StandardOccurrenceLists.fineSat_iff F H ls hinj).mp h
  obtain ⟨E,hE⟩ := StandardOccurrenceLists.vars_finite F H ls
  obtain ⟨f,hf,hleast⟩ := PrefixVisibleLeast.actual_least_all_occurring hom normal nonhard
    (keep ls) P E hE (StandardOccurrenceLists.copiedLists F H ls) ((allHierarchy hom normal nonhard).rep k) hk b hb
  refine ⟨StandardOccurrenceLists.fromLift F H ls f,(hw f).mp hf,?_⟩
  intro s t x y
  let a := StandardOccurrenceLists.group F H ls x
  let b := StandardOccurrenceLists.group F H ls y
  have read (g : Lift (X := X) P V) {s : S} (x : Var F s) :
      StandardOccurrenceLists.fromLift F H ls g s x = g ⟨s,(StandardOccurrenceLists.group F H ls x).1⟩ (StandardOccurrenceLists.group F H ls x).2 := by
    rfl
  change SameParent (SafeParentChart.chart ((allHierarchy hom normal nonhard).rep k).invariant) _ _ ↔ _
  rw [read f x,read f y]
  constructor
  · intro h g hg
    let q := StandardOccurrenceLists.toLift F H ls g
    have hq : PrefixProjectedAge.FineWitness (Selected H ls) P (StandardOccurrenceLists.copiedLists F H ls) q := by
      apply (hw q).mpr
      rw [StandardOccurrenceLists.from_to]
      exact hg
    have he := (hleast ⟨⟨s,a.1⟩,a.2⟩ ⟨⟨t,b.1⟩,b.2⟩).mp h q hq
    have he' : SameParent (SafeParentChart.chart ((allHierarchy hom normal nonhard).rep k).invariant)
      (StandardOccurrenceLists.fromLift F H ls q s x) (StandardOccurrenceLists.fromLift F H ls q t y) := by
      rw [read q x,read q y]
      exact he
    rw [StandardOccurrenceLists.from_to] at he'
    exact he'
  · intro h
    apply (hleast ⟨⟨s,a.1⟩,a.2⟩ ⟨⟨t,b.1⟩,b.2⟩).mpr
    intro q hq
    have he := h (StandardOccurrenceLists.fromLift F H ls q) ((hw q).mp hq)
    rw [read q x,read q y] at he
    exact he

variable [∀ s, Nonempty (X s)]

/-- The proper-parent contract for the actual native relaxed network. -/
theorem proper_packet_least (k : CutIndex.Kind A) (hinj : Function.Injective ls)
    (hk : PrefixProjectedAge.KeepsAncestors H (keep ls) ((allHierarchy hom normal nonhard).rep k)) (I : Packet A)
    (hv : valid (d+1) (I.1 ++ I.2) = true)
    (h : relaxed (levelScope H (some k)) I ∈ problem (mask H ls)) :
    ∃ g : Values X, Least (levelScope H (some k)) (mask H ls) I g := by
  obtain ⟨w,hw⟩ := actual_occ_least hom normal nonhard ls _ k hinj hk h.2.2
  exact ⟨_,packet_least (mask H ls) (levelChart H (some k)) (BinaryExtraction.full_edge_transitive hom) I
    (relaxed_wf _ I ((valid_iff _ _).mp hv).1) w hw⟩

/-- At every step of the actual complete ancestor-first schedule, the
    least-partition field of the native rank contract is discharged. -/
theorem scheduled_packet_least (p : Level (A := A)) (done todo : List (Level (A := A)))
    (hinj : Function.Injective ls) (horder : (done ++ p :: todo).Pairwise Before)
    (hall : ∀ q : Level (A := A), q ∈ done ++ p :: todo)
    (hprefix : ∀ q : Level (A := A), keep ls q ↔ q ∈ done)
    (I : Packet A) (hv : valid (d+1) (I.1 ++ I.2) = true)
    (h : relaxed (levelScope H p) I ∈ problem (mask H ls)) :
    ∃ g : Values X, Least (levelScope H p) (mask H ls) I g := by
  cases p with
  | none => exact root_least (mask H ls) (BinaryExtraction.full_edge_transitive hom) I hv h
  | some k =>
    have hp := (allHierarchy hom normal nonhard).repKind k
    have hk : PrefixProjectedAge.KeepsAncestors H (keep ls) ((allHierarchy hom normal nonhard).rep k) :=
      keepsAncestors_of_schedule H ls done todo ((allHierarchy hom normal nonhard).rep k) (by rwa [hp]) (by rwa [hp]) hprefix
    exact proper_packet_least hom normal nonhard ls k hinj hk I hv h

end Actual

end NspFormalization.StandardParentLeast
