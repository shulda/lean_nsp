import NspFormalization.ProjectedSupportOwnerTerminal

set_option maxHeartbeats 3500000

namespace NspFormalization.ProjectedSupportSingleRead
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge
open ProjectedComparisonMasks ProjectedComparisonLimit ProjectedComparisonCuts
open ProjectedSupportPlacement ProjectedSupportComparisonWitness ProjectedSupportDescent
open ProjectedSupportCutRepresentatives ProjectedSupportFreshParent ProjectedSupportProduct
open ProjectedSupportRoleCuts ProjectedSupportInitialReads ProjectedSupportOwnerTerminal
open ProjectedComparisonPhaseSafeDescent ProjectedComparisonRootedSlices PacketSwaps SiteCoarseningWitness
open SafeBandCorrespondence SiteCyclicDiagram NativeSiteRecurrence ProjectedOwnerReadout
open CutGeometry TopCuts RankTransversal CoordinateForest SafeBandCharts SafeBandGeometry
open OrbitalRecurrenceTransfer
open SafeBandProjectedAge (Scheme Copy copyLanguage copy_finite projected_finite)

universe v z
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)
variable {c e : Copy P} (p : ProjectedComparisonMasks.Site H P c e)
variable (N : Model.{0,v,0} (copyLanguage P A)) (haN : ExactComparisonAge H P p N)

private theorem either_role {j k : Bool} (h : j ≠ k) (l : Bool) : l = j ∨ l = k := by
  cases j <;> cases k <;> cases l <;> simp_all

variable {d : Copy P}

/-- The lower bound itself is the finest representative of its inherited cut. -/
noncomputable def literalInterval (hd : d = c ∨ d = e) (r : Slot H P d) :
    Interval H P p M N ha haN d (slotCut H P r)
      (read H P p M N ha haN d (slotCut H P r)) := by
  let F := slotCut H P r
  let U := Classical.choice (exists_interval H P p M N ha haN d hd
    (read_invariant H P p M N ha haN d F) (fun _ _ h => h))
  exact ⟨F,U.coarse,fun _ _ h => h,rfl,U.coarse_read,fun C hC he => ⟨hC,(U.bounds C hC he).2⟩⟩

/-- Transport along equality of inherited cuts does not alter the lower endpoint. -/
theorem interval_cast_fine {L : Cut (A := A) d.1} {Q Q' : Setoid (N.Point d)}
    (he : Q = Q') (T : Interval H P p M N ha haN d L Q) :
    (he ▸ T : Interval H P p M N ha haN d L Q').fine = T.fine := by
  subst Q'
  rfl

/-- Transport a representative along equality of original cuts, keeping its slot name. -/
theorem rep_cast_slot {L L' : Cut (A := A) d.1} (he : L = L')
    (R : Represented H P p M N ha haN d L) :
    (he ▸ R : Represented H P p M N ha haN d L').slot = R.slot := by
  subst L'
  rfl

section Slice
variable {u : SiteCyclicDiagram.Site M.Point (roles H P c e)}
variable {w : SiteCyclicDiagram.Site N.Point (roles H P c e)}
variable (E : Setoid (FixedSite M.palette u))
variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
variable (hE : ∀ g x y, E.r x y → E.r (act g x) (act g y))
variable (hp : Read M.palette u u false true = p.label) (hne : c ≠ e)
variable (hw : ∀ a b, Read N.palette w w a b = Read M.palette u u a b)
variable (hroot : Finite H.RootType) (hproper : ∀ b, Finite (H.ProperType b))

include hp hne hroot hproper in
/-- A strict comparison coarsening of a single retained slot lifts to an
    actual saturated coarsening, keeping the other slot literally omitted.
    No initial-floor shape is required for this step. -/
theorem single_strict_descent (r : Reads H P (roles H P c e))
    (j k : Bool) (hjk : j ≠ k) (hk : r k = .omitted)
    (hsat : ∀ x y : FixedSite M.palette u, same H P M ha r x.val y.val → E.r x y)
    (F : Setoid (N.Point (roles H P c e j))) (hF : ColourInvariant (N.colour _ _) F)
    (hup : Refines (read H P p M N ha haN _ (slotCut H P (r j))) F)
    (hstrict : ¬ Refines F (read H P p M N ha haN _ (slotCut H P (r j))))
    (hcomp : ∀ a b : FixedSite N.palette w, F.r (a.val j) (b.val j) →
      (comparisonSetoid H P p M N ha haN E homM hE hw).r a b) :
    ∃ s : Reads H P (roles H P c e), s k = .omitted ∧
      (∀ l, Refines (slotCut H P (r l)).val (slotCut H P (s l)).val) ∧
      (∀ a b, compAgrees H P p N haN (s j) a b ↔ F.r a b) ∧
      (∀ x y : FixedSite M.palette u, same H P M ha s x.val y.val → E.r x y) := by
  classical
  let L (l : Bool) := slotCut H P (r l)
  let C (l : Bool) := read H P p M N ha haN (roles H P c e l) (L l)
  let Q : ∀ l : Bool, Setoid (N.Point (roles H P c e l)) := Function.update C j F
  have hQj : Q j = F := Function.update_self j _ C
  have hQk : Q k = C k := Function.update_of_ne hjk.symm _ _
  let T (l : Bool) : Interval H P p M N ha haN (roles H P c e l) (L l) (Q l) :=
    if h : l = j then by
      subst l
      rw [hQj]
      exact Classical.choice (exists_interval H P p M N ha haN _ (role_mem H P j) hF hup)
    else by
      have he : l = k := (either_role hjk l).resolve_left h
      subst l
      exact hQk.symm ▸ literalInterval H P M ha p N haN (role_mem H P k) (r k)
  have hTk : (T k).fine = L k := by
    unfold T
    rw [dite_eq_right hjk.symm]
    exact interval_cast_fine H P M ha p N haN hQk.symm _
  let R (l : Bool) : Represented H P p M N ha haN (roles H P c e l) (T l).fine :=
    if h : l = k then by
      subst l
      exact hTk.symm ▸ literalRepresentation H P M ha p N haN (r k)
    else Classical.choice (represented_exists H P p M N ha haN _ (T l).fine)
  have hRk : (R k).slot = r k := by
    unfold R
    rw [dite_eq_left rfl]
    exact rep_cast_slot H P M ha p N haN hTk.symm _
  let s : Reads H P (roles H P c e) := fun l => (R l).slot
  have hsk : s k = .omitted := hRk.trans hk
  have hread (l : Bool) (a b : N.Point (roles H P c e l)) :
      compAgrees H P p N haN (s l) a b ↔ (Q l).r a b := by
    rw [represented_comparison H P p M N ha haN _ (R l), (T l).fine_read]
  have hscomp (a b : FixedSite N.palette w) (h : compSame H P p N haN s a.val b.val) :
      (comparisonSetoid H P p M N ha haN E homM hE hw).r a b := by
    apply hcomp
    rw [← hQj]
    exact (hread j _ _).mp (h j)
  refine ⟨s,hsk,?_,?_,?_⟩
  · intro l
    change Refines (L l).val (slotCut H P (R l).slot).val
    rw [represented_slotCut H P p M ha N haN _ (R l)]
    exact (T l).above
  · intro a b
    rw [← hQj]
    exact hread j a b
  · intro x y he
    by_cases hsafe : ∀ l, Tied H P p l → ¬ ProjectedSupportFirst.Conflict H P M l y x
    · exact transfer_descent H P p M N ha haN E hroot hproper homM hE hp hne hw r s hsat hscomp x y he
        ⟨k,by rw [hk]; trivial⟩ hsafe
    · obtain ⟨l,hl,hconf⟩ : ∃ l, ∃ (_ : Tied H P p l), ProjectedSupportFirst.Conflict H P M l y x := by
        simpa only [not_forall,not_imp,not_not] using hsafe
      have hactive : ActiveBound H P p M ha N haN hl L Q j := by
        right
        rw [hQj]
        exact hstrict
      have hb (m : Bool) : (T m).fine = top A (roles H P c e m).1 ∨
          ActiveBound H P p M ha N haN hl L Q m := by
        rcases either_role hjk m with hm | hm
        · subst m
          exact Or.inr hactive
        · subst m
          left
          rw [hTk]
          change slotCut H P (r k) = _
          rw [hk]
          rfl
      exact E.symm (transfer_conflicting H P p M ha N haN hl hroot hproper homM hp y x L Q T R E hE hne hw
        hconf r hsat (fun l => agrees_symm H P M ha _ _ _ (he l)) ⟨k,hRk.symm⟩ hscomp hb ⟨j,hactive⟩)

end Slice
end NspFormalization.ProjectedSupportSingleRead
