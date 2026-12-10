import NspFormalization.ProjectedSupportCutRepresentatives

set_option maxHeartbeats 3000000

namespace NspFormalization.ProjectedSupportFreshParent
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge
open ProjectedComparisonMasks ProjectedComparisonLimit ProjectedSupportPlacement ProjectedSupportPinning
open ProjectedSupportComparisonWitness ProjectedSupportDescent ProjectedOwnerReadout ProjectedMixedAlgebraicity
open OrbitAvoidance CoordinateForest SafeBandCorrespondence SiteCyclicDiagram NativeSiteRecurrence
open ProjectedSupportProduct
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n) {c e : Copy P} (p : ProjectedComparisonMasks.Site H P c e)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)
variable {u : SiteCyclicDiagram.Site M.Point (roles H P c e)}
variable {d : CutIndex.Kind A} {l : H.ProperType d}

/-- The participating parent map on either formal role. -/
theorem parentPart (hk : Relevant H P c e (.inr ⟨d,l⟩)) (i : Bool) :
    Nonempty (SafeParentChart.ParentMap (H.rep d).invariant (roles H P c e i).1) := by
  cases i
  · exact (relevant_maps H P hk).1
  · exact (relevant_maps H P hk).2

noncomputable def parentRead (hk : Relevant H P c e (.inr ⟨d,l⟩)) (i : Bool) :=
  copyOwner H P M ha (H.rep d) (roles H P c e i) (parentPart H P hk i)

theorem role_mem (i : Bool) : roles H P c e i = c ∨ roles H P c e i = e := by
  cases i <;> simp [roles]

/-- Both formal roles read the same actual parent in any site at a tied rank. -/
theorem parent_tie (hk : Tied H P p (.inr ⟨d,l⟩))
    (hp : Read M.palette u u false true = p.label) (x : FixedSite M.palette u) :
    parentRead H P M ha hk.1 false (x.val false) = parentRead H P M ha hk.1 true (x.val true) := by
  obtain ⟨a,b,_,_,he⟩ := actual_pair H P M ha (x.val false) (x.val true)
  have he' : pairProject H (copyLabels P c) (copyLabels P e) a b = p.label :=
    he.trans ((x.property false true).trans hp)
  have ht := (pairProject_status H (he'.trans (pairProject_visible H p.visible).symm) (.inr ⟨d,l⟩)).1.mpr hk.2
  exact (copyOwner_lift_iff H P M ha (parentPart H P hk.1 false).some (parentPart H P hk.1 true).some _ _ he).mpr
    ((same_parent_iff H P (H.rep d) (parentPart H P hk.1 false) (parentPart H P hk.1 true) a b).mp
      ((relevant_parent H P hk.1 (Or.inl rfl) (Or.inr rfl) a b).mp ht))

theorem parent_tie_all (hk : Tied H P p (.inr ⟨d,l⟩))
    (hp : Read M.palette u u false true = p.label) (x : FixedSite M.palette u) (i : Bool) :
    parentRead H P M ha hk.1 i (x.val i) = parentRead H P M ha hk.1 false (x.val false) := by
  cases i
  · rfl
  · exact (parent_tie H P p M ha hk hp x).symm

/-- A strict pair at a lower proper tied rank must agree at the chosen parent. -/
theorem strict_parent_up (hk : Relevant H P c e (.inr ⟨d,l⟩))
    {f : CutIndex.Kind A} {j : H.ProperType f} (hj : Relevant H P c e (.inr ⟨f,j⟩)) (hle : f ≤ d)
    (a b : Bool) (x : M.Point (roles H P c e a)) (y : M.Point (roles H P c e b))
    (hs : StrictRead H P M (.inr ⟨f,j⟩) x y) :
    parentRead H P M ha hk a x = parentRead H P M ha hk b y := by
  obtain ⟨s,t,he,ht⟩ := hs
  let F := (parentPart H P hj a).some
  let G := (parentPart H P hj b).some
  let F' := (parentPart H P hk a).some
  let G' := (parentPart H P hk b).some
  have eq : F s = G t := (same_parent_iff H P (H.rep f) (parentPart H P hj a) (parentPart H P hj b) s t).mp
    ((relevant_parent H P hj (role_mem H P a) (role_mem H P b) s t).mp (strict_together_rank H ht))
  exact (copyOwner_lift_iff H P M ha F' G' x y he).mpr (agrees_up_kind H hle F G F' G' eq)

/-- Only coordinates which do not map to the fresh parent may be protected. -/
def FreeSlot {i : Copy P} (b : CutIndex A) (r : Slot H P i) : Prop := match r with
  | .omitted => True
  | .real => False
  | .owner k _ => ¬ CutIndex.Ancestor k b

variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
include homM in
theorem freeSlot_entries {i : Copy P} (b : CutIndex A) (r : Slot H P i) (h : FreeSlot H P b r)
    (x : M.Point i) (a : Entry H P M ha) (ha' : a ∈ entries H P M ha r x) (z : Owner H P M ha b) :
    ¬ Determines H P M ha a (.inr ⟨b,z⟩) := by
  cases r with
  | omitted => simp [entries] at ha'
  | real => exact h.elim
  | owner k hi =>
    have he := List.mem_singleton.mp ha'
    subst a
    intro hd
    obtain ⟨m,_⟩ := determines_ancestor H P M ha homM hd
    exact h ⟨m⟩

variable (hroot : Finite H.RootType) (hproper : ∀ b, Finite (H.ProperType b))

/-- Only tied ranks strictly above the chosen parent are protected. -/
noncomputable def higherFrame (x : FixedSite M.palette u) (B : H.Rank) : List (Entry H P M ha) := by
  classical
  let : Finite H.Rank := rank_finite H hroot hproper
  let : Fintype {k : H.Rank // Tied H P p k ∧ ¬ ParentLE H k B} := Fintype.ofFinite _
  exact Finset.univ.toList.flatMap (fun k : {k : H.Rank // Tied H P p k ∧ ¬ ParentLE H k B} =>
    childEntries H P p M ha (x.val false) (x.val true) ⟨k.val,k.property.1⟩)

theorem higherFrame_mem (x : FixedSite M.palette u) (B : H.Rank) {k : H.Rank}
    (hk : Tied H P p k) (hh : ¬ ParentLE H k B) (a : Entry H P M ha)
    (he : a ∈ childEntries H P p M ha (x.val false) (x.val true) ⟨k,hk⟩) :
    a ∈ higherFrame H P p M ha hroot hproper x B := by
  classical
  unfold higherFrame
  exact List.mem_flatMap.mpr ⟨⟨k,hk,hh⟩,by simp,he⟩

include homM in
theorem higherFrame_free (x : FixedSite M.palette u) (B : H.Rank) (b : CutIndex A)
    (hchild : ∀ k (hk : Tied H P p k), ¬ ParentLE H k B →
      ¬ CutIndex.Ancestor (tiedChild H P p k hk).cut b)
    (a : Entry H P M ha) (he : a ∈ higherFrame H P p M ha hroot hproper x B)
    (z : Owner H P M ha b) : ¬ Determines H P M ha a (.inr ⟨b,z⟩) := by
  classical
  unfold higherFrame at he
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp he
  unfold childEntries at hk
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
  rcases hk with rfl | rfl <;> intro hd <;>
    obtain ⟨m,_⟩ := determines_ancestor H P M ha homM hd <;>
    exact hchild k.val k.property.1 k.property.2 ⟨m⟩

/-- A fixed higher child keeps the actual strict status against every other site. -/
theorem higherFrame_strict (x y : FixedSite M.palette u) (B : H.Rank) (L : List (Entry H P M ha))
    (g : Relabelling M.palette) (hg : (fixMixed H P M ha L).mem g)
    (hL : ∀ a ∈ higherFrame H P p M ha hroot hproper x B, a ∈ L)
    {k : H.Rank} (hk : Tied H P p k) (hh : ¬ ParentLE H k B) (i j : Bool) :
    StrictRead H P M k ((act g x).val i) (y.val j) ↔ StrictRead H P M k (x.val i) (y.val j) := by
  let C := tiedChild H P p k hk
  cases i
  · exact fixed_child_strict H P M ha C.left C.leftSelf g (x.val false) (y.val j)
      (fixed_owner_entry H P M ha L g hg C.cut _ (hL _ (higherFrame_mem H P p M ha hroot hproper x B hk hh _ (by simp [childEntries,C]))))
  · exact fixed_child_strict H P M ha C.right C.rightSelf g (x.val true) (y.val j)
      (fixed_owner_entry H P M ha L g hg C.cut _ (hL _ (higherFrame_mem H P p M ha hroot hproper x B hk hh _ (by simp [childEntries,C]))))

theorem conflict_iff (k : H.Rank) (x y : FixedSite M.palette u) :
    ProjectedSupportFirst.Conflict H P M k x y ↔ ∃ i j : Bool, StrictRead H P M k (x.val i) (y.val j) := by
  constructor
  · rintro ⟨i,j,a,b,he,hs⟩
    exact ⟨i,j,a,b,he,hs⟩
  · rintro ⟨i,j,a,b,he,hs⟩
    exact ⟨i,j,a,b,he,hs⟩

include ha in
theorem self_no_conflict (hp : Read M.palette u u false true = p.label)
    (x : FixedSite M.palette u) {k : H.Rank} (hk : Tied H P p k) :
    ¬ ProjectedSupportFirst.Conflict H P M k x x := by
  rw [conflict_iff H P M k x x]
  rintro ⟨i,j,hs⟩
  cases i <;> cases j
  · obtain ⟨a,b,he,ht⟩ := hs
    have heq : a = b := (pairProject_identity H _ _ a b).mp
      (he.trans ((M.identity_iff _ _ _).mpr rfl))
    exact HierarchicalProjectionMatch.no_strict_diagonal H k _ _ (heq ▸ ht)
  · obtain ⟨a,b,he,ht⟩ := hs
    have hs' := pairProject_status H ((he.trans ((x.property false true).trans hp)).trans
      (pairProject_visible H p.visible).symm) k
    exact tied_not_strict H P p hk (hs'.2.mp ht)
  · obtain ⟨a,b,he,ht⟩ := (strictRead_swap H P M ha _ _).mp hs
    have hs' := pairProject_status H ((he.trans ((x.property false true).trans hp)).trans
      (pairProject_visible H p.visible).symm) k
    exact tied_not_strict H P p hk (hs'.2.mp ht)
  · obtain ⟨a,b,he,ht⟩ := hs
    have heq : a = b := (pairProject_identity H _ _ a b).mp
      (he.trans ((M.identity_iff _ _ _).mpr rfl))
    exact HierarchicalProjectionMatch.no_strict_diagonal H k _ _ (heq ▸ ht)

theorem agrees_trans {i : Copy P} (r : Slot H P i) {x y z : M.Point i} :
    agrees H P M ha r x y → agrees H P M ha r y z → agrees H P M ha r x z := by
  cases r with
  | omitted => exact fun _ _ => trivial
  | real => exact Eq.trans
  | owner k hi => exact Eq.trans


include hroot hproper homM in
/-- An actual intermediate site with a fresh parent: every lower tied rank
    is separated and every higher tied child is preserved. The displayed
    readouts are held by a single actual mixed-frame automorphism. -/
theorem fresh_sites (hk : Tied H P p (.inr ⟨d,l⟩))
    (hp : Read M.palette u u false true = p.label) (r : Reads H P (roles H P c e))
    (x y : FixedSite M.palette u) (hs : same H P M ha r x.val y.val)
    (hfree : ∀ i, FreeSlot H P (H.rep d) (r i))
    (hchild : ∀ k (ht : Tied H P p k), ¬ ParentLE H k (.inr ⟨d,l⟩) →
      ¬ CutIndex.Ancestor (tiedChild H P p k ht).cut (H.rep d))
    (hhigh : ∀ k, Tied H P p k → ¬ ParentLE H k (.inr ⟨d,l⟩) →
      ¬ ProjectedSupportFirst.Conflict H P M k x y) :
    ∃ z : FixedSite M.palette u, same H P M ha r x.val z.val ∧ same H P M ha r y.val z.val ∧
      (∀ k, Tied H P p k → ¬ ProjectedSupportFirst.Conflict H P M k z x) ∧
      (∀ k, Tied H P p k → ¬ ProjectedSupportFirst.Conflict H P M k z y) := by
  let B : H.Rank := .inr ⟨d,l⟩
  let C := higherFrame H P p M ha hroot hproper x B
  let L := entries H P M ha (r false) (x.val false) ++ entries H P M ha (r true) (x.val true) ++ C
  let F := parentRead H P M ha hk.1 false
  let bad := [(F (x.val false),F (x.val false)),(F (x.val false),F (y.val false))]
  obtain ⟨g,hg,hav⟩ := avoid_free_owners H P M ha hroot hproper homM (H.rep d) L bad (by
    intro pair _ a ha'
    rcases List.mem_append.mp ha' with he | he
    · rcases List.mem_append.mp he with he | he
      · exact freeSlot_entries H P M ha homM (H.rep d) (r false) (hfree false) _ _ he pair.1
      · exact freeSlot_entries H P M ha homM (H.rep d) (r true) (hfree true) _ _ he pair.1
    · exact higherFrame_free H P p M ha homM hroot hproper x B (H.rep d) hchild a he pair.1)
  let z := act g x
  have hfix (i : Bool) : agrees H P M ha (r i) (z.val i) (x.val i) := by
    apply agrees_fixed H P M ha (r i) (x.val i) L g hg
    intro a he
    cases i
    · exact List.mem_append_left C (List.mem_append_left _ he)
    · exact List.mem_append_left C (List.mem_append_right _ he)
  have heq : F (z.val false) = (ownerAction H P M ha (H.rep d)).act g (F (x.val false)) :=
    F.equivariant g (x.val false)
  have hzx : F (z.val false) ≠ F (x.val false) := by
    rw [heq]
    exact hav (F (x.val false),F (x.val false)) (by simp [bad])
  have hzy : F (z.val false) ≠ F (y.val false) := by
    rw [heq]
    exact hav (F (x.val false),F (y.val false)) (by simp [bad])
  have safe (w : FixedSite M.palette u) (hsep : F (z.val false) ≠ F (w.val false))
      (hhi : ∀ k, Tied H P p k → ¬ ParentLE H k B → ¬ ProjectedSupportFirst.Conflict H P M k x w) :
      ∀ k, Tied H P p k → ¬ ProjectedSupportFirst.Conflict H P M k z w := by
    intro k ht hc
    obtain ⟨i,j,hstrict⟩ := (conflict_iff H P M k z w).mp hc
    by_cases hle : ParentLE H k B
    · cases k with
      | inl k => exact hle.elim
      | inr k =>
        obtain ⟨f,j'⟩ := k
        have eq := strict_parent_up H P M ha hk.1 ht.1 hle i j _ _ hstrict
        exact hsep ((parent_tie_all H P p M ha hk hp z i).symm.trans
          (eq.trans (parent_tie_all H P p M ha hk hp w j)))
    · have hstrict' := (higherFrame_strict H P p M ha hroot hproper x w B L g hg
        (fun a h => List.mem_append_right _ h) ht hle i j).mp hstrict
      exact hhi k ht hle ((conflict_iff H P M k x w).mpr ⟨i,j,hstrict'⟩)
  refine ⟨z,fun i => agrees_symm H P M ha (r i) _ _ (hfix i),?_,
    safe x hzx (fun k ht _ => self_no_conflict H P p M ha hp x ht),safe y hzy hhigh⟩
  intro i
  exact agrees_trans H P M ha (r i) (agrees_symm H P M ha (r i) _ _ (hs i))
    (agrees_symm H P M ha (r i) _ _ (hfix i))

section Transfer
variable (N : Model.{0,v,0} (copyLanguage P A)) (haN : ExactComparisonAge H P p N)
variable {w : SiteCyclicDiagram.Site N.Point (roles H P c e)}
variable (E : Setoid (FixedSite M.palette u))
variable (hE : ∀ g : Relabelling M.palette, ∀ x y, E.r x y → E.r (act g x) (act g y))
variable (hp : Read M.palette u u false true = p.label) (hne : c ≠ e)
variable (hw : ∀ a b, Read N.palette w w a b = Read M.palette u u a b)
include hroot hproper homM hp hne in
/-- Transfer a descent across a conflicting pair, once the fresh parent
    and the strict upper bounds on the retained slots have been identified.
    The two comparisons may use independently repaired representatives. -/
theorem transfer_fresh_descent (hk : Tied H P p (.inr ⟨d,l⟩))
    (r s : Reads H P (roles H P c e))
    (hsat : ∀ x y : FixedSite M.palette u, same H P M ha r x.val y.val → E.r x y)
    (hc : ∀ a b : FixedSite N.palette w, compSame H P p N haN s a.val b.val →
      (comparisonSetoid H P p M N ha haN E homM hE hw).r a b)
    (x y : FixedSite M.palette u) (hs : same H P M ha s x.val y.val)
    (hunchanged : ∃ i, r i = s i)
    (hfree : ∀ i, FreeSlot H P (H.rep d) (s i))
    (hchild : ∀ k (ht : Tied H P p k), ¬ ParentLE H k (.inr ⟨d,l⟩) →
      ¬ CutIndex.Ancestor (tiedChild H P p k ht).cut (H.rep d))
    (hhigh : ∀ k, Tied H P p k → ¬ ParentLE H k (.inr ⟨d,l⟩) →
      ¬ ProjectedSupportFirst.Conflict H P M k x y) : E.r x y := by
  obtain ⟨z,hxz,hyz,hzx,hzy⟩ := fresh_sites H P p M ha homM hroot hproper hk hp s x y hs hfree hchild hhigh
  obtain ⟨i,hi⟩ := hunchanged
  have ex := transfer_descent H P p M N ha haN E hroot hproper homM hE hp hne hw r s hsat hc x z hxz
    ⟨i,hi.symm ▸ hxz i⟩ hzx
  have ey := transfer_descent H P p M N ha haN E hroot hproper homM hE hp hne hw r s hsat hc y z hyz
    ⟨i,hi.symm ▸ hyz i⟩ hzy
  exact E.trans ex (E.symm ey)
end Transfer


section Kernel
open ProjectedSupportCutRepresentatives CutGeometry TopCuts
variable {i : Copy P}

/-- The actual original cut read by a retained slot, including the two
    endpoints of the cut chain. -/
noncomputable def slotCut (r : Slot H P i) : Cut (A := A) i.1 := match r with
  | .omitted => top A i.1
  | .real => bottom A i.1
  | .owner _k hi => ⟨Hom.kernel hi.some,real_kernel_invariant _ hi.some (full_edge_transitive hom)⟩

theorem slotCut_ambient (r : Slot H P i) {a b : X i.1} {x y : M.Point i}
    (he : pairProject H (copyLabels P i) (copyLabels P i) a b = M.colour i i x y) :
    agrees H P M ha r x y ↔ (slotCut H P r).val.r a b := by
  cases r with
  | omitted => rfl
  | real =>
    change x = y ↔ a = b
    exact (M.identity_iff _ _ _).symm.trans (by rw [← he]; exact pairProject_identity H _ _ _ _)
  | owner k hi => exact copyOwner_lift_iff H P M ha hi.some hi.some x y he

variable (N : Model.{0,v,0} (copyLanguage P A)) (haN : ExactComparisonAge H P p N)

/-- The representation theorem also gives literal equality of the original
    cut, by normalizing arbitrary one-copy displays, not just allowed pairs. -/
theorem represented_slotCut (D : Cut (A := A) i.1)
    (R : Represented H P p M N ha haN i D) : slotCut H P R.slot = D := by
  apply Subtype.ext
  apply Setoid.ext
  intro a b
  let I := ULift.{v} Bool
  let f (j : I) := if j.down then b else a
  obtain ⟨g,hg⟩ := ProjectedSelfCutExhaustion.realize_display H P M i ha f
  obtain ⟨a',b',hs,_,he⟩ := hg (⟨false⟩ : I) ⟨true⟩
  change ProjectedSelfCutExhaustion.Same H a b a' b' at hs
  exact (ProjectedSelfCutExhaustion.same_cut H (slotCut H P R.slot).property hs).trans
    ((slotCut_ambient H P M ha R.slot he).symm.trans
      ((R.ambient he).trans (ProjectedSelfCutExhaustion.same_cut H D.property hs).symm))

/-- An original cut strictly above a proper common parent cannot pin that
    parent's value. This discharges the slot part of the free-frame contract. -/
theorem free_of_not_refines (b : CutIndex A) (F : SafeParentChart.ParentMap b.invariant i.1)
    (r : Slot H P i) (hn : ¬ Refines (slotCut H P r).val (Hom.kernel F)) : FreeSlot H P b r := by
  cases r with
  | omitted => trivial
  | real =>
    exact (hn (fun x y h => by change x = y at h; exact congrArg F h)).elim
  | owner k hi =>
    intro h
    apply hn
    intro x y he
    exact HierarchicalCoordinateStatus.agrees_up (full_edge_transitive hom)
      (StandardNonhard.obstructionFree nonhard hom) k b h.some hi.some hi.some F F he

theorem represented_free (D : Cut (A := A) i.1)
    (R : Represented H P p M N ha haN i D) (b : CutIndex A)
    (F : SafeParentChart.ParentMap b.invariant i.1) (hn : ¬ Refines D.val (Hom.kernel F)) :
    FreeSlot H P b R.slot := by
  apply free_of_not_refines H P b F R.slot
  rwa [represented_slotCut H P p M ha N haN D R]
end Kernel


section RankCuts
open ProjectedSupportCutRepresentatives ProjectedComparisonCuts CutGeometry TopCuts
open SafeBandCharts SafeBandGeometry HierarchicalRankReadout RankTransversal
attribute [local instance] Atlas.order

/-- The participating lower-cut relation is exactly the child readout,
    globally on the participating real sort. -/
theorem native_tie_cut {Y T : Type v} {C : Chart A Y} {q₀ : Y}
    (R : T → SelectedRank C q₀) (trans : Hom.Transitive C.action)
    (distinct : DistinctTypes R hom trans normal nonhard) (k : T) (q : Y) (s : S) (x : X s)
    (hx : ((nativeAtlas R hom trans normal nonhard distinct).chart k q).Domain s x)
    {Z : Type v} (F : X s → Z)
    (hF : ∀ a b, TogetherAt (nativeAtlas R hom trans normal nonhard distinct) k a b ∧
      ¬ StrictAt (nativeAtlas R hom trans normal nonhard distinct) k a b ↔ F a = F b) :
    Adjacent (A := A) (Hom.kernel F) (C.kernel s) := by
  let B := nativeAtlas R hom trans normal nonhard distinct
  obtain ⟨E,hE,_,hr⟩ := participating_rank (R k) hom normal nonhard trans q s x hx
  have heq : Hom.kernel F = E := by
    apply Setoid.ext
    intro a b
    constructor
    · intro he
      obtain ⟨r,ha,hb,ht⟩ := (tied_at B).mp ((hF a b).mpr he)
      exact (hr r a b ha hb).mp ht
    · intro he
      obtain ⟨r,ha,ha'⟩ := B.domain_of_sort (full_edge_transitive hom) hx a
      have hb : C.value s b = some r := (hE.refines a b he).symm.trans ha
      have hb' := B.domain_at_parent (full_edge_transitive hom) hx hb
      exact (hF a b).mp ((tied_at B).mpr ⟨r,ha',hb',(hr r a b ha' hb').mpr he⟩)
  rwa [heq]

/-- The parent cut in the original left role, or the universal cut at root. -/
noncomputable def tiedUpper (k : H.Rank) (hk : Tied H P p k) : Cut (A := A) c.1 :=
  match k with
  | .inl _ => top A c.1
  | .inr ⟨_b,_⟩ => ⟨Hom.kernel (relevant_maps H P hk.1).1.some,
      real_kernel_invariant _ (relevant_maps H P hk.1).1.some (full_edge_transitive hom)⟩

noncomputable def tiedLower (k : H.Rank) (hk : Tied H P p k) : Cut (A := A) c.1 :=
  let C := tiedChild H P p k hk
  ⟨Hom.kernel C.left,real_kernel_invariant _ C.left (full_edge_transitive hom)⟩

/-- The actual tied rank is an adjacent interval on the original role. -/
theorem tied_adjacent (k : H.Rank) (hk : Tied H P p k) :
    Adjacent (A := A) (tiedLower H P p k hk).val (tiedUpper H P p k hk).val := by
  let D := tiedChild H P p k hk
  cases k with
  | inl t =>
    obtain ⟨q,hx,_,_⟩ := tied_root H P p hk
    have hadj := native_tie_cut (hom := hom) (normal := normal) (nonhard := nonhard)
      H.rootRanks (root_trans A) H.rootDistinct t q c.1 p.left hx D.left D.leftSelf
    have he : (rootChart A).kernel c.1 = (top A c.1).val := by
      apply Setoid.ext
      intro a b
      exact ⟨fun _ => trivial,fun _ => rfl⟩
    change Adjacent (A := A) (Hom.kernel D.left) (top A c.1).val
    exact he ▸ hadj
  | inr t =>
    obtain ⟨f,t⟩ := t
    obtain ⟨q,hx,_,_⟩ := tied_proper H P p hk
    let F := (relevant_maps H P hk.1).1.some
    have hadj := native_tie_cut (hom := hom) (normal := normal) (nonhard := nonhard)
      (H.properRanks f) (parentTrans (H.rep f) hom) (H.properDistinct f) t q c.1 p.left hx D.left D.leftSelf
    have he : (SafeParentChart.chart (H.rep f).invariant).kernel c.1 = Hom.kernel F := by
      apply Setoid.ext
      intro a b
      change (SafeParentChart.chart (H.rep f).invariant).value c.1 a =
        (SafeParentChart.chart (H.rep f).invariant).value c.1 b ↔ F a = F b
      rw [SafeParentChart.chart_value (H.rep f).invariant (full_edge_transitive hom)
        (StandardNonhard.obstructionFree nonhard hom) (H.rep f).floor F a,
        SafeParentChart.chart_value (H.rep f).invariant (full_edge_transitive hom)
        (StandardNonhard.obstructionFree nonhard hom) (H.rep f).floor F b]
      exact ⟨Option.some.inj,congrArg some⟩
    change Adjacent (A := A) (Hom.kernel D.left) (Hom.kernel F)
    exact he ▸ hadj

/-- The original strict pair test is exactly the interval erased by the
    comparison. In particular its endpoints read as one comparison cut. -/
theorem tied_strict_iff (k : H.Rank) (hk : Tied H P p k) (a b : X c.1) :
    H.Strict k a b ↔ (tiedUpper H P p k hk).val.r a b ∧ ¬ (tiedLower H P p k hk).val.r a b := by
  let D := tiedChild H P p k hk
  have hU : H.Together k a b ↔ (tiedUpper H P p k hk).val.r a b := by
    cases k with
    | inl t =>
      obtain ⟨q,hx,_,_⟩ := tied_root H P p hk
      constructor
      · intro _; change True; trivial
      · intro _
        obtain ⟨r,ha,ha'⟩ := H.rootAtlas.domain_of_sort (full_edge_transitive hom) hx a
        obtain ⟨z,hb,hb'⟩ := H.rootAtlas.domain_of_sort (full_edge_transitive hom) hx b
        have eq : z = r := Subsingleton.elim _ _
        exact ⟨r,ha',eq ▸ hb'⟩
    | inr t =>
      obtain ⟨f,t⟩ := t
      exact (relevant_parent H P hk.1 (Or.inl rfl) (Or.inl rfl) a b).trans
        (same_parent_iff H P (H.rep f) (relevant_maps H P hk.1).1 (relevant_maps H P hk.1).1 a b)
  have hL : FineTie H k a b ↔ (tiedLower H P p k hk).val.r a b := D.leftSelf a b
  constructor
  · intro hs
    exact ⟨hU.mp (strict_together_rank H hs),fun he => ((hL.mpr he).2 hs)⟩
  · rintro ⟨hu,hn⟩
    by_contra hs
    exact hn (hL.mp ⟨hU.mpr hu,hs⟩)

variable (N : Model.{0,v,0} (copyLanguage P A)) (haN : ExactComparisonAge H P p N)
theorem tied_read_eq (k : H.Rank) (hk : Tied H P p k) :
    read H P p M N ha haN c (tiedLower H P p k hk) =
      read H P p M N ha haN c (tiedUpper H P p k hk) :=
  (adjacent_collapse_iff H P p M N c ha haN (Or.inl rfl) (tied_adjacent H P p k hk)).mpr
    ⟨k,hk,tied_strict_iff H P p k hk⟩
end RankCuts


section Maximal
open ProjectedSupportCutRepresentatives CutGeometry TopCuts

include hom in
omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem proper_parent_kernel {b : CutIndex A} {s : S}
    (F : SafeParentChart.ParentMap b.invariant s) (x : X s) : Proper (Hom.kernel F) := by
  obtain ⟨a,z,hne⟩ := b.proper
  have sur := F.surjective (b.transitive (full_edge_transitive hom)) x
  obtain ⟨u,hu⟩ := sur (Quotient.mk b.cut a)
  obtain ⟨w,hw⟩ := sur (Quotient.mk b.cut z)
  refine ⟨u,w,fun he => ?_⟩
  change F u = F w at he
  exact hne (Quotient.exact (hu.symm.trans (he.trans hw)))

/-- Every tied parent strictly above the chosen proper parent has a
    strictly coarser original cut on the participating role. -/
theorem higher_parent_not_refines (hk : Tied H P p (.inr ⟨d,l⟩)) (k : H.Rank)
    (ht : Tied H P p k) (hhi : ¬ ParentLE H k (.inr ⟨d,l⟩)) :
    ¬ Refines (tiedUpper H P p k ht).val (tiedUpper H P p (.inr ⟨d,l⟩) hk).val := by
  let F := (relevant_maps H P hk.1).1.some
  cases k with
  | inl t =>
    obtain ⟨x,y,hne⟩ := proper_parent_kernel (hom := hom) F p.left
    exact fun h => hne (h x y trivial)
  | inr t =>
    obtain ⟨f,t⟩ := t
    let G := (relevant_maps H P ht.1).1.some
    intro h
    have hm : CutIndex.Ancestor (H.rep f) (H.rep d) :=
      ⟨Hom.factor G F (G.surjective ((H.rep f).transitive (full_edge_transitive hom)) p.left) h⟩
    change (H.rep f).kind ≤ (H.rep d).kind at hm
    rw [H.repKind,H.repKind] at hm
    exact hhi hm

variable (N : Model.{0,v,0} (copyLanguage P A)) (haN : ExactComparisonAge H P p N)

/-- At the upper end of a merged interval, every tied child of a strictly
    higher parent lies strictly above the chosen parent. If it did not,
    adjacency would identify the child with this endpoint and the higher
    parent would belong to the same merged interval. -/
theorem higher_child_of_maximal (hk : Tied H P p (.inr ⟨d,l⟩))
    (hmax : ∀ D : Cut (A := A) c.1,
      read H P p M N ha haN c D = read H P p M N ha haN c (tiedUpper H P p (.inr ⟨d,l⟩) hk) →
      Refines D.val (tiedUpper H P p (.inr ⟨d,l⟩) hk).val)
    (k : H.Rank) (ht : Tied H P p k) (hhi : ¬ ParentLE H k (.inr ⟨d,l⟩)) :
    ¬ CutIndex.Ancestor (tiedChild H P p k ht).cut (H.rep d) := by
  let B := tiedUpper H P p (.inr ⟨d,l⟩) hk
  let U := tiedUpper H P p k ht
  let L := tiedLower H P p k ht
  let C := tiedChild H P p k ht
  let F := (relevant_maps H P hk.1).1.some
  have hn : ¬ Refines U.val B.val := higher_parent_not_refines H P p hk k ht hhi
  have hBU : Refines B.val U.val := (comparable (hom := hom) (nonhard := nonhard) B U).resolve_right hn
  have hBL : Refines B.val L.val := (tied_adjacent H P p k ht).maximal B.val B.property hBU hn
  intro h
  have hLB : Refines L.val B.val := fun a b he =>
    HierarchicalCoordinateStatus.agrees_up (full_edge_transitive hom)
      (StandardNonhard.obstructionFree nonhard hom) C.cut (H.rep d) h.some C.left C.left F F he
  have eq : B = L := Subtype.ext (ProjectedSupportCutRepresentatives.antisymm hBL hLB)
  have he := tied_read_eq H P p M ha N haN k ht
  change read H P p M N ha haN c L = read H P p M N ha haN c U at he
  rw [← eq] at he
  exact hn (hmax U he.symm)

end Maximal


section Final
open ProjectedSupportCutRepresentatives CutGeometry TopCuts
variable (N : Model.{0,v,0} (copyLanguage P A)) (haN : ExactComparisonAge H P p N)

/-- The upper endpoint of a representative interval is actually maximal
    among *all* representatives, not just those above its retained floor. -/
theorem coarse_maximal {F : Cut (A := A) c.1} {Q : Setoid (N.Point c)}
    (I : Interval H P p M N ha haN c F Q) (D : Cut (A := A) c.1)
    (hD : read H P p M N ha haN c D = read H P p M N ha haN c I.coarse) :
    Refines D.val I.coarse.val := by
  rcases comparable (hom := hom) (nonhard := nonhard) F D with h | h
  · exact (I.bounds D h (hD.trans I.coarse_read)).2
  · exact fun a b he => Interval.coarse_above H P p M N ha haN c I a b (h a b he)

variable {w : SiteCyclicDiagram.Site N.Point (roles H P c e)}
variable (E : Setoid (FixedSite M.palette u))
variable (hE : ∀ g : Relabelling M.palette, ∀ x y, E.r x y → E.r (act g x) (act g y))
variable (hp : Read M.palette u u false true = p.label) (hne : c ≠ e)
variable (hw : ∀ a b, Read N.palette w w a b = Read M.palette u u a b)
include hroot hproper homM hp hne in
/-- Actual conflict transfer at the coarsest representative of the merged
    interval, assuming only strict upper bounds on the proposed cut slots
    and absence of conflicts strictly above that interval. -/
theorem transfer_interval_descent (hk : Tied H P p (.inr ⟨d,l⟩))
    {F : Cut (A := A) c.1} {Q : Setoid (N.Point c)}
    (I : Interval H P p M N ha haN c F Q)
    (hB : I.coarse = tiedUpper H P p (.inr ⟨d,l⟩) hk)
    (r s : Reads H P (roles H P c e))
    (hsat : ∀ x y : FixedSite M.palette u, same H P M ha r x.val y.val → E.r x y)
    (hc : ∀ a b : FixedSite N.palette w, compSame H P p N haN s a.val b.val →
      (comparisonSetoid H P p M N ha haN E homM hE hw).r a b)
    (x y : FixedSite M.palette u) (hs : same H P M ha s x.val y.val)
    (hunchanged : ∃ i, r i = s i)
    (hbound : ∀ i, ¬ Refines (slotCut H P (s i)).val (Hom.kernel (parentPart H P hk.1 i).some))
    (hhigh : ∀ k, Tied H P p k → ¬ ParentLE H k (.inr ⟨d,l⟩) →
      ¬ ProjectedSupportFirst.Conflict H P M k x y) : E.r x y := by
  apply transfer_fresh_descent H P p M ha homM hroot hproper N haN E hE hp hne hw hk r s hsat hc x y hs hunchanged
  · exact fun i => free_of_not_refines H P (H.rep d) (parentPart H P hk.1 i).some (s i) (hbound i)
  · apply higher_child_of_maximal H P p M ha N haN hk
    intro D he
    rw [← hB] at he ⊢
    exact coarse_maximal H P p M ha N haN I D he
  · exact hhigh
end Final

end NspFormalization.ProjectedSupportFreshParent
