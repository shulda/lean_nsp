import NspFormalization.ProjectedSupportRoleCuts

set_option maxHeartbeats 3000000

namespace NspFormalization.ProjectedSupportInitialReads
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge
open ProjectedComparisonMasks ProjectedComparisonLimit ProjectedComparisonCuts
open ProjectedSupportPlacement ProjectedSupportComparisonWitness ProjectedSupportDescent
open ProjectedSupportCutRepresentatives ProjectedSupportFreshParent ProjectedSupportProduct
open ProjectedSupportRoleCuts
open SafeBandCorrespondence SiteCyclicDiagram NativeSiteRecurrence ProjectedOwnerReadout
open CutGeometry TopCuts RankTransversal CoordinateForest SafeBandCharts SafeBandGeometry
open OrbitalRecurrenceTransfer
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels)

universe v z
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)

section Slots
variable {c e : Copy P} (p : ProjectedComparisonMasks.Site H P c e)
variable (N : Model.{0,v,0} (copyLanguage P A)) (haN : ExactComparisonAge H P p N)
variable {d : Copy P}

/-- The literal original slot has its kernel in the comparison as well. -/
theorem slotCut_comparison (r : Slot H P d) {x y : X d.1} {a b : N.Point d}
    (he : pairProject H (copyLabels P d) (copyLabels P d) x y = N.colour d d a b) :
    compAgrees H P p N haN r a b ↔ (slotCut H P r).val.r x y := by
  cases r with
  | omitted => rfl
  | real =>
    change a = b ↔ x = y
    exact (N.identity_iff _ _ _).symm.trans (by rw [← he]; exact pairProject_identity H _ _ _ _)
  | owner k hi =>
    let F := hi.some
    change comparisonCopyOwner H P p N haN k d hi a = comparisonCopyOwner H P p N haN k d hi b ↔ F x = F y
    refine (comparisonOwner_eq H P p N haN k ⟨⟨d,a⟩,hi⟩ ⟨⟨d,b⟩,hi⟩).trans
      ((ProjectedOwnerReadout.read_iff H P N k (p := ⟨d,a⟩) (q := ⟨d,b⟩) he).trans ?_)
    unfold SameParent
    rw [SafeParentChart.chart_value k.invariant (full_edge_transitive hom)
      (StandardNonhard.obstructionFree nonhard hom) k.floor F x,
      SafeParentChart.chart_value k.invariant (full_edge_transitive hom)
      (StandardNonhard.obstructionFree nonhard hom) k.floor F y]
    exact ⟨fun ⟨q,hx,hy⟩ => (Option.some.inj hx).trans (Option.some.inj hy).symm,
      fun h => ⟨F x,rfl,congrArg some h.symm⟩⟩

/-- Use a given slot literally, rather than replacing it by another slot
    with an equivalent kernel. -/
def literalRepresentation (r : Slot H P d) : Represented H P p M N ha haN d (slotCut H P r) where
  slot := r
  ambient he := slotCut_ambient H P M ha r he
  comparison he := slotCut_comparison H P p N haN r he

@[simp] theorem literalRepresentation_slot (r : Slot H P d) :
    (literalRepresentation H P M ha p N haN r).slot = r := rfl

/-- The comparison cut inherited from any given literal slot. -/
theorem literal_read (r : Slot H P d) (a b : N.Point d) :
    compAgrees H P p N haN r a b ↔
      (read H P p M N ha haN d (slotCut H P r)).r a b :=
  represented_comparison H P p M N ha haN d (literalRepresentation H P M ha p N haN r) a b

/-- Inclusion of original slot kernels transfers to ambient readouts. -/
theorem slot_refines (r t : Slot H P d) (h : Refines (slotCut H P r).val (slotCut H P t).val)
    (a b : M.Point d) (hr : agrees H P M ha r a b) : agrees H P M ha t a b := by
  obtain ⟨x,y,_,_,he⟩ := actual_pair H P M ha a b
  exact (slotCut_ambient H P M ha t he).mpr (h x y ((slotCut_ambient H P M ha r he).mp hr))

end Slots

section Product
variable {I : Type z} [DecidableEq I] {c e : I → Copy P}
variable (ref : (i : I) → SiteCyclicDiagram.Site M.Point (roles H P (c i) (e i)))
variable (E : Setoid ((i : I) → Sites H P M ref i))
variable (i : I) (p : ProjectedComparisonMasks.Site H P (c i) (e i))
variable (N : Model.{0,v,0} (copyLanguage P A)) (haN : ExactComparisonAge H P p N)
variable (D : FirstChoice H P M ref E i p)

/-- Initial floor cuts are the kernels of the actual first readouts. -/
noncomputable def initialFloor (j : Bool) : Cut (A := A) (roles H P (c i) (e i) j).1 :=
  slotCut H P (firstReads H P M ref E i p D j)

/-- The initial representation keeps exactly the first choice's slot names. -/
def initialRep (j : Bool) : Represented H P p M N ha haN (roles H P (c i) (e i) j)
    (initialFloor H P M ref E i p D j) :=
  literalRepresentation H P M ha p N haN (firstReads H P M ref E i p D j)

omit [DecidableEq I] in
@[simp] theorem initialRep_slot (j : Bool) :
    (initialRep H P M ha ref E i p N haN D j).slot = firstReads H P M ref E i p D j := rfl

variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
variable (hE : ∀ g x y, E.r x y → E.r (piAct (siteAct H P M ref) g x) (piAct (siteAct H P M ref) g y))
variable (hp : Read M.palette (ref i) (ref i) false true = p.label)

include homM hE hp in
/-- Saturation of the literal initial representatives in each actual slice. -/
theorem initial_saturated (b : (j : I) → Sites H P M ref j) (x y : Sites H P M ref i)
    (h : ∀ j, agrees H P M ha (initialRep H P M ha ref E i p N haN D j).slot (x.val j) (y.val j)) :
    (slice E i b).r x y :=
  firstReads_saturated H P M ha ref E i p homM hE hp D b x y h

include hE in
/-- The slice used by the comparison has the actual single-site action. -/
theorem initial_slice_invariant (b : (j : I) → Sites H P M ref j)
    (g : Relabelling M.palette) (x y : Sites H P M ref i) (h : (slice E i b).r x y) :
    (slice E i b).r (act g x) (act g y) :=
  slice_invariant (siteAct H P M ref) E (fun _ => Relabelling.id M.palette)
    (siteAct_id H P M ref) hE i b g x y h


omit [DecidableEq I] in
/-- The first-descent theorem supplies exactly the initial floor shape. -/
theorem initial_shape : InitialFloors H P p (initialFloor H P M ref E i p D) := by
  cases D with
  | keep h => exact Or.inl (fun j => by cases j <;> rfl)
  | parent k hw hmax =>
    cases k with
    | inl l => exact Or.inr (Or.inl (fun j => by cases j <;> rfl))
    | inr l =>
      obtain ⟨d,l⟩ := l
      exact Or.inr (Or.inr ⟨.inr ⟨d,l⟩,hw.1,rfl,rfl⟩)

variable {w : SiteCyclicDiagram.Site N.Point (roles H P (c i) (e i))}
variable (hroot : Finite H.RootType) (hproper : ∀ b, Finite (H.ProperType b))
variable (hne : c i ≠ e i) (hw : ∀ a b, Read N.palette w w a b = Read M.palette (ref i) (ref i) a b)

/-- Pull back the actual product slice into the comparison. -/
def sliceComparison (b : (j : I) → Sites H P M ref j) : Setoid (FixedSite N.palette w) :=
  comparisonSetoid H P p M N ha haN (slice E i b) homM
    (initial_slice_invariant H P M ref E i hE b) hw

variable (Q : ∀ j : Bool, Setoid (N.Point (roles H P (c i) (e i) j)))
variable (T : ∀ j : Bool, Interval H P p M N ha haN (roles H P (c i) (e i) j)
  (initialFloor H P M ref E i p D j) (Q j))
variable (R : ∀ j : Bool, Represented H P p M N ha haN (roles H P (c i) (e i) j) (T j).fine)

omit [DecidableEq I] in
/-- The exact comparison equality of a chosen finest representative. -/
theorem selected_read (j : Bool) (a b : N.Point (roles H P (c i) (e i) j)) :
    compAgrees H P p N haN (R j).slot a b ↔ (Q j).r a b := by
  rw [represented_comparison H P p M N ha haN _ (R j), (T j).fine_read]

include homM hE hp hroot hproper hne in
/-- All initial-shape and initial-saturation conditions of the conflict
    transfer follow from the actual first descent on the product. -/
theorem transfer_choice_descent (b : (j : I) → Sites H P M ref j)
    (r : Reads H P (roles H P (c i) (e i)))
    (hsat : ∀ a z : Sites H P M ref i, same H P M ha r a.val z.val → (slice E i b).r a z)
    (hcomp : ∀ a z : FixedSite N.palette w, (∀ j, (Q j).r (a.val j) (z.val j)) →
      (sliceComparison H P M ha ref E i p N haN homM hE hw b).r a z)
    (x y : Sites H P M ref i)
    (hs : ∀ j, agrees H P M ha (R j).slot (x.val j) (y.val j))
    (hunchanged : ∃ j, r j = (R j).slot) : (slice E i b).r x y := by
  apply transfer_initial_descent H P p M ha N haN (initialFloor H P M ref E i p D)
    Q T R (initialRep H P M ha ref E i p N haN D) (slice E i b) hp
    (initial_saturated H P M ha ref E i p N haN D homM hE hp b)
    hroot hproper homM (initial_slice_invariant H P M ref E i hE b) hne hw
    (initial_shape H P M ref E i p D) r hsat x y hs hunchanged
  intro a z h
  exact hcomp a z (fun j => (selected_read H P M ha ref E i p N haN D Q T R j _ _).mp (h j))

include hp in
/-- A conflict of two related sites was already witnessed in the product.
    Maximality of the first parent forces agreement of the initial slots. -/
theorem related_conflict_initial (b : (j : I) → Sites H P M ref j)
    (x y : Sites H P M ref i) (hxy : (slice E i b).r x y)
    {k : H.Rank} (hk : Tied H P p k) (hc : ProjectedSupportFirst.Conflict H P M k x y) :
    same H P M ha (firstReads H P M ref E i p D) x.val y.val := by
  have hwit : Witnessed H P M ref E i p k := by
    refine ⟨hk,Function.update b i x,Function.update b i y,hxy,?_⟩
    simpa only [Function.update_self] using hc
  cases D with
  | keep hh => exact False.elim (hh k hwit)
  | parent l hl hm =>
    cases l with
    | inl l => intro j; cases j <;> trivial
    | inr l =>
      obtain ⟨d,l⟩ := l
      intro j
      cases j
      · obtain ⟨a,z,_,_,he⟩ := actual_pair H P M ha (x.val false) (y.val false)
        apply (slotCut_ambient H P M ha _ he).mpr
        change (roleUpper H P p (.inr ⟨d,l⟩) hl.1 false).val.r a z
        have hs := (role_strict_iff H P p k hk false a z).mp
          ((strictRead_iff H P M he).mp (conflict_all_roles H P p M ha hp x y hk hc false false))
        exact (role_upper_order H P p k (.inr ⟨d,l⟩) hk hl.1 false).mpr (hm k hwit) a z hs.1
      · trivial

omit [DecidableEq I] in
/-- Every selected finest representative still coarsens the literal first
    choice, even when the comparison has identified several original cuts. -/
theorem selected_coarsens_initial (x y : Sites H P M ref i)
    (hs : same H P M ha (firstReads H P M ref E i p D) x.val y.val) :
    same H P M ha (fun j => (R j).slot) x.val y.val := by
  intro j
  apply slot_refines H P M ha (firstReads H P M ref E i p D j) (R j).slot _ _ _ (hs j)
  rw [represented_slotCut H P p M ha N haN _ (R j)]
  exact (T j).above

include homM hE hp hroot hproper hne in
/-- At the comparison terminal test, any two related ambient sites sharing
    one retained slot must agree on both. Initial saturation and the original
    maximal witnessed parent exclude every conflict between distinct outputs. -/
theorem transfer_choice_terminal (b : (j : I) → Sites H P M ref j)
    (hsat : ∀ a z : Sites H P M ref i,
      same H P M ha (fun j => (R j).slot) a.val z.val → (slice E i b).r a z)
    (hc : ∀ a z : FixedSite N.palette w,
      (sliceComparison H P M ha ref E i p N haN homM hE hw b).r a z →
      (∃ j, (Q j).r (a.val j) (z.val j)) → ∀ j, (Q j).r (a.val j) (z.val j))
    (x y : Sites H P M ref i) (hxy : (slice E i b).r x y)
    (hshare : ∃ j, agrees H P M ha (R j).slot (x.val j) (y.val j)) :
    same H P M ha (fun j => (R j).slot) x.val y.val := by
  classical
  by_contra hn
  have hsafe (k : H.Rank) (hk : Tied H P p k) : ¬ ProjectedSupportFirst.Conflict H P M k y x := by
    intro hconf
    apply hn
    have hi := related_conflict_initial H P M ha ref E i p D hp b y x ((slice E i b).symm hxy) hk hconf
    exact selected_coarsens_initial H P M ha ref E i p N haN D Q T R x y
      (fun j => agrees_symm H P M ha _ _ _ (hi j))
  apply hn
  apply transfer_terminal H P p M N ha haN (slice E i b) hroot hproper homM
    (initial_slice_invariant H P M ref E i hE b) hp hne hw (fun j => (R j).slot) hsat _ x y hxy hshare hsafe
  intro a z hr hs
  have he := hc a z hr (by obtain ⟨j,hj⟩ := hs; exact ⟨j,(selected_read H P M ha ref E i p N haN D Q T R j _ _).mp hj⟩)
  exact fun j => (selected_read H P M ha ref E i p N haN D Q T R j _ _).mpr (he j)


include homM hE in
/-- An already saturated pair of literal slots has a saturated comparison
    kernel, by a simultaneous lift of two actual comparison sites. -/
theorem saturated_comparison (b : (j : I) → Sites H P M ref j)
    (r : Reads H P (roles H P (c i) (e i)))
    (hs : ∀ a z : Sites H P M ref i, same H P M ha r a.val z.val → (slice E i b).r a z)
    (a z : FixedSite N.palette w) (hz : compSame H P p N haN r a.val z.val) :
    (sliceComparison H P M ha ref E i p N haN homM hE hw b).r a z :=
  comparison_saturated H P p M N ha haN (slice E i b) homM
    (initial_slice_invariant H P M ref E i hE b) hw r hs a z hz

/-- One actual interval representative, with its literal slot retained. -/
structure Selection (j : Bool) (C : Setoid (N.Point (roles H P (c i) (e i) j))) where
  interval : Interval H P p M N ha haN (roles H P (c i) (e i) j)
    (initialFloor H P M ref E i p D j) C
  rep : Represented H P p M N ha haN (roles H P (c i) (e i) j) interval.fine

/-- Every invariant comparison cut coarser than the initial floor has an
    actual finest representative, including the universal and real cases. -/
noncomputable def selectOne (j : Bool) (C : Setoid (N.Point (roles H P (c i) (e i) j)))
    (hC : ColourInvariant (N.colour _ _) C)
    (hF : Refines (read H P p M N ha haN _ (initialFloor H P M ref E i p D j)) C) :
    Selection H P M ha ref E i p N haN D j C := by
  let T := Classical.choice (exists_interval H P p M N ha haN _ (role_mem H P j) hC hF)
  exact ⟨T,Classical.choice (represented_exists H P p M N ha haN _ T.fine)⟩

/-- The initial comparison cut reads the original first-choice kernel. -/
noncomputable def initialComparison (j : Bool) : Setoid (N.Point (roles H P (c i) (e i) j)) :=
  read H P p M N ha haN _ (initialFloor H P M ref E i p D j)

/-- The original floor is already the finest representative of its own
    comparison cut above that floor. In particular use the original slot,
    not an arbitrary new name with the same kernel. -/
noncomputable def initialSelection (j : Bool) : Selection H P M ha ref E i p N haN D j
    (initialComparison H P M ha ref E i p N haN D j) := by
  let F := initialFloor H P M ref E i p D j
  let U := (selectOne H P M ha ref E i p N haN D j _
    (read_invariant H P p M N ha haN _ F) (fun _ _ h => h)).interval
  let T : Interval H P p M N ha haN (roles H P (c i) (e i) j) F
      (initialComparison H P M ha ref E i p N haN D j) :=
    ⟨F,U.coarse,fun _ _ h => h,rfl,U.coarse_read,fun C hC h => ⟨hC,(U.bounds C hC h).2⟩⟩
  exact ⟨T,initialRep H P M ha ref E i p N haN D j⟩

omit [DecidableEq I] in
@[simp] theorem initialSelection_slot (j : Bool) :
    (initialSelection H P M ha ref E i p N haN D j).rep.slot = firstReads H P M ref E i p D j := rfl

include homM hE hp in
/-- The actual initial selection is saturated in every independent slice. -/
theorem initialSelection_saturated (b : (j : I) → Sites H P M ref j) (x y : Sites H P M ref i)
    (hs : same H P M ha (fun j => (initialSelection H P M ha ref E i p N haN D j).rep.slot) x.val y.val) :
    (slice E i b).r x y := firstReads_saturated H P M ha ref E i p homM hE hp D b x y hs

omit [DecidableEq I] in
/-- Transporting a selection along equality of comparison cuts preserves
    the very same slot (not merely its equality relation). -/
@[simp] theorem selection_cast_slot {j : Bool}
    {C C' : Setoid (N.Point (roles H P (c i) (e i) j))}
    (h : C = C') (s : Selection H P M ha ref E i p N haN D j C) :
    (h ▸ s : Selection H P M ha ref E i p N haN D j C').rep.slot = s.rep.slot := by
  subst C'
  rfl

variable (Q' : ∀ j : Bool, Setoid (N.Point (roles H P (c i) (e i) j)))
variable (hQ' : ∀ j, ColourInvariant (N.colour _ _) (Q' j))
variable (hQF' : ∀ j, Refines (initialComparison H P M ha ref E i p N haN D j) (Q' j))
variable (C : ∀ j, Selection H P M ha ref E i p N haN D j (Q j))

/-- Reselect after a one-slot change, keeping the unchanged comparison
    role's existing interval and literal representative. -/
noncomputable def reselect (k : Bool) (hk : Q k = Q' k) (j : Bool) :
    Selection H P M ha ref E i p N haN D j (Q' j) :=
  if h : j = k then by subst j; exact hk ▸ C k
  else selectOne H P M ha ref E i p N haN D j (Q' j) (hQ' j) (hQF' j)

omit [DecidableEq I] in
@[simp] theorem reselect_keep (k : Bool) (hk : Q k = Q' k) :
    (reselect H P M ha ref E i p N haN D Q Q' hQ' hQF' C k hk k).rep.slot = (C k).rep.slot := by
  unfold reselect
  rw [dite_eq_left rfl]
  exact selection_cast_slot H P M ha ref E i p N haN D hk (C k)

include homM hE hp hroot hproper hne in
/-- One comparison descent yields a new actual saturated pair, without
    separate premises on literal slot choice, initial shape, or conflict. -/
theorem reselect_saturated (b : (j : I) → Sites H P M ref j)
    (k : Bool) (hk : Q k = Q' k)
    (hsat : ∀ x y : Sites H P M ref i, same H P M ha (fun j => (C j).rep.slot) x.val y.val → (slice E i b).r x y)
    (hcomp : ∀ a z : FixedSite N.palette w, (∀ j, (Q' j).r (a.val j) (z.val j)) →
      (sliceComparison H P M ha ref E i p N haN homM hE hw b).r a z)
    (x y : Sites H P M ref i)
    (hs : same H P M ha (fun j => (reselect H P M ha ref E i p N haN D Q Q' hQ' hQF' C k hk j).rep.slot)
      x.val y.val) : (slice E i b).r x y := by
  let C' := reselect H P M ha ref E i p N haN D Q Q' hQ' hQF' C k hk
  exact transfer_choice_descent H P M ha ref E i p N haN D homM hE hp hroot hproper hne hw
    Q' (fun j => (C' j).interval) (fun j => (C' j).rep) b (fun j => (C j).rep.slot) hsat hcomp x y hs
    ⟨k,(reselect_keep H P M ha ref E i p N haN D Q Q' hQ' hQF' C k hk).symm⟩

end Product
end NspFormalization.ProjectedSupportInitialReads
