import NspFormalization.ProjectedSupportInitialReads
import NspFormalization.ProjectedComparisonBottomRead
import NspFormalization.ProjectedComparisonPhaseSafeDescent

set_option maxHeartbeats 3500000

namespace NspFormalization.ProjectedSupportOwnerTerminal
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge
open ProjectedComparisonMasks ProjectedComparisonLimit ProjectedComparisonCuts
open ProjectedSupportPlacement ProjectedSupportComparisonWitness ProjectedSupportDescent
open ProjectedSupportCutRepresentatives ProjectedSupportFreshParent ProjectedSupportProduct
open ProjectedSupportRoleCuts ProjectedSupportInitialReads ProjectedComparisonBottomRead
open ProjectedComparisonPhaseSafeDescent ProjectedComparisonRootedSlices PacketSwaps SiteCoarseningWitness
open SafeBandCorrespondence SiteCyclicDiagram NativeSiteRecurrence ProjectedOwnerReadout
open CutGeometry TopCuts RankTransversal CoordinateForest SafeBandCharts SafeBandGeometry
open OrbitalRecurrenceTransfer
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels copy_finite projected_finite)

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

/-- Read the bottom owner of an original role without changing its retained slot. -/
noncomputable def bottomRep (j : Bool) :
    Represented H P p M N ha haN (roles H P c e j) (originalBottom H P (roles H P c e j)) :=
  Classical.choice (represented_exists H P p M N ha haN _ _)

variable (homN : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette J)

/-- The extra owner readout in the comparison is its genuine bottom cut. -/
theorem bottom_read (j : Bool) (x y : N.Point (roles H P c e j)) :
    compAgrees H P p N haN (bottomRep H P M ha p N haN j).slot x y ↔
    (comparisonData H P p M N (roles H P c e j) ha haN homN).cut.r x y := by
  rw [represented_comparison H P p M N ha haN _ (bottomRep H P M ha p N haN j),
    comparison_bottom_eq H P p M N _ ha haN homN (role_mem H P j)]

/-- In a two-role repair, keep the old literal value of the shared role and
    record the bottom value of the varying role as an additional readout. -/
noncomputable def ownerTest (r : Reads H P (roles H P c e)) (j : Bool) : Reads H P (roles H P c e) :=
  Function.update r j (bottomRep H P M ha p N haN j).slot

@[simp] theorem ownerTest_varying (r : Reads H P (roles H P c e)) (j : Bool) :
    ownerTest H P M ha p N haN r j j = (bottomRep H P M ha p N haN j).slot :=
  Function.update_self j _ r

theorem ownerTest_shared (r : Reads H P (roles H P c e)) (j k : Bool) (h : j ≠ k) :
    ownerTest H P M ha p N haN r j k = r k :=
  Function.update_of_ne h.symm _ _

section Product
variable {I : Type z} [DecidableEq I] {c e : I → Copy P}
variable (ref : (i : I) → SiteCyclicDiagram.Site M.Point (roles H P (c i) (e i)))
variable (E : Setoid ((i : I) → Sites H P M ref i))
variable (i : I) (p : ProjectedComparisonMasks.Site H P (c i) (e i))
variable (N : Model.{0,v,0} (copyLanguage P A)) (cmpAge : ExactComparisonAge H P p N)
variable (D : FirstChoice H P M ref E i p)
variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
variable (hE : ∀ g x y, E.r x y → E.r (piAct (siteAct H P M ref) g x) (piAct (siteAct H P M ref) g y))
variable (hp : Read M.palette (ref i) (ref i) false true = p.label)
variable {w : SiteCyclicDiagram.Site N.Point (roles H P (c i) (e i))}
variable (hroot : Finite H.RootType) (hproper : ∀ b, Finite (H.ProperType b))
variable (hne : c i ≠ e i) (hw : ∀ a b, Read N.palette w w a b = Read M.palette (ref i) (ref i) a b)
variable (cmpHom : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette J)
variable (Q : ∀ j : Bool, Setoid (N.Point (roles H P (c i) (e i) j)))
variable (C : ∀ j, Selection H P M ha ref E i p N cmpAge D j (Q j))

include homM hE in
/-- The slice equivalence does not depend on the displayed values in the
    other independent factors. The changed role is fixed literally. -/
theorem slice_frame_iff (b b' : (j : I) → Sites H P M ref j) (x y : Sites H P M ref i) :
    (slice E i b).r x y ↔ (slice E i b').r x y := by
  classical
  have move (a d : (j : I) → Sites H P M ref j) (z t : Sites H P M ref i)
      (he : (slice E i a).r z t) : (slice E i d).r z t := by
    let g (j : I) : Relabelling M.palette := Classical.choose ((pair_data homM (ref j)).transitive (a j) (d j))
    have hg (j : I) : siteAct H P M ref j (g j) (a j) = d j :=
      Classical.choose_spec ((pair_data homM (ref j)).transitive (a j) (d j))
    have eq (z : Sites H P M ref i) :
        piAct (siteAct H P M ref) (Function.update g i (Relabelling.id M.palette)) (Function.update a i z) =
          Function.update d i z := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [piAct,siteAct_id]
      · simp [piAct,Function.update_of_ne hj,hg]
    have h := hE (Function.update g i (Relabelling.id M.palette)) _ _ he
    rw [eq z,eq t] at h
    exact h
  exact ⟨move b b' x y,move b' b x y⟩

/-- The terminal assertion does not identify real phases of a retained packet. -/
def AmbientTerminal (b : (j : I) → Sites H P M ref j)
    (r : Reads H P (roles H P (c i) (e i))) : Prop :=
  ∀ j k, j ≠ k → ∀ x y : Sites H P M ref i, (slice E i b).r x y →
    agrees H P M ha (r k) (x.val k) (y.val k) →
    agrees H P M ha (r j) (x.val j) (y.val j) ∨
    agrees H P M ha (bottomRep H P M ha p N cmpAge j).slot (x.val j) (y.val j)

include homM hE hp hroot hproper hne in
/-- Transfer the exact owner-terminal condition, testing the additional
    bottom readout in a repaired comparison pair while preserving both
    old literal slots. A conflict is already accounted for by the initial
    maximal witnessed parent. -/
theorem transfer_owner_terminal (b : (j : I) → Sites H P M ref j)
    (hsat : ∀ x y : Sites H P M ref i,
      same H P M ha (fun j => (C j).rep.slot) x.val y.val → (slice E i b).r x y)
    (hc : ∀ j k : Bool, j ≠ k → ∀ a z : FixedSite N.palette w,
      (sliceComparison H P M ha ref E i p N cmpAge homM hE hw b).r a z →
      (Q k).r (a.val k) (z.val k) →
      (Q j).r (a.val j) (z.val j) ∨
      (comparisonData H P p M N (roles H P (c i) (e i) j) ha cmpAge cmpHom).cut.r (a.val j) (z.val j)) :
    AmbientTerminal H P M ha ref E i p N cmpAge b (fun j => (C j).rep.slot) := by
  classical
  intro j k hjk x y hxy hk
  let r : Reads H P (roles H P (c i) (e i)) := fun l => (C l).rep.slot
  by_cases hj : agrees H P M ha (r j) (x.val j) (y.val j)
  · exact Or.inl hj
  right
  have hsafe (l : H.Rank) (hl : Tied H P p l) : ¬ ProjectedSupportFirst.Conflict H P M l y x := by
    intro hconf
    apply hj
    have hi := related_conflict_initial H P M ha ref E i p D hp b y x ((slice E i b).symm hxy) hl hconf
    exact selected_coarsens_initial H P M ha ref E i p N cmpAge D Q
      (fun l => (C l).interval) (fun l => (C l).rep) x y
      (fun l => agrees_symm H P M ha _ _ _ (hi l)) j
  let s := ownerTest H P M ha p N cmpAge r j
  have hs : agrees H P M ha (s k) (x.val k) (y.val k) := by
    rw [show s k = r k from ownerTest_shared H P M ha p N cmpAge r j k hjk]
    exact hk
  obtain ⟨a,z,he,hr,ht⟩ := comparison_pair H P p M N ha cmpAge (slice E i b) hroot hproper homM
    (initial_slice_invariant H P M ref E i hE b) hp hne hw r s hsat x y ⟨k,hk,hs⟩ hsafe
  have hread (l : Bool) (a z : N.Point (roles H P (c i) (e i) l)) :
      compAgrees H P p N cmpAge (r l) a z ↔ (Q l).r a z :=
    selected_read H P M ha ref E i p N cmpAge D Q (fun l => (C l).interval) (fun l => (C l).rep) l a z
  have hc' := hc j k hjk a z (he.mpr hxy) ((hread k _ _).mp ((hr k).mpr hk))
  rcases hc' with h | h
  · exact (hj ((hr j).mp ((hread j _ _).mpr h))).elim
  · have hb := (bottom_read H P M ha p N cmpAge cmpHom j _ _).mpr h
    have hsj : s j = (bottomRep H P M ha p N cmpAge j).slot := ownerTest_varying H P M ha p N cmpAge r j
    rw [← hsj] at hb ⊢
    exact (ht j).mp hb

/-- The guarded descent begins at the actual first-choice readouts. -/
noncomputable def initialCutPair : CutPair N.palette (roles H P (c i) (e i)) :=
  fun j => ⟨initialComparison H P M ha ref E i p N cmpAge D j,
    read_invariant H P p M N ha cmpAge _ (initialFloor H P M ref E i p D j)⟩

omit [DecidableEq I] in
/-- The literal first choice never retains a hidden two-point anchor.
    Either both slots are real, or at least one is omitted. -/
theorem initial_safe (w : SiteCyclicDiagram.Site N.Point (roles H P (c i) (e i))) :
    Safe (initialCutPair H P M ha ref E i p N cmpAge D) := by
  cases D with
  | keep h =>
    left
    intro j ht
    obtain ⟨m,hrel,hm,_⟩ := ht (w j)
    have he : w j = m := (literal_read H P M ha p N cmpAge
      (.real : Slot H P (roles H P (c i) (e i) j)) _ _).mpr hrel
    exact hm he.symm
  | parent l h hm =>
    right
    refine ⟨true,fun a z => ?_⟩
    cases l with
    | inl l => exact (literal_read H P M ha p N cmpAge (.omitted : Slot H P _) a z).mp trivial
    | inr l => obtain ⟨d,l⟩ := l; exact (literal_read H P M ha p N cmpAge (.omitted : Slot H P _) a z).mp trivial

include homM hE hp in
theorem initial_comp_saturated (b : (j : I) → Sites H P M ref j) :
    Saturated (sliceComparison H P M ha ref E i p N cmpAge homM hE hw b)
      (initialCutPair H P M ha ref E i p N cmpAge D) := by
  intro a z h
  apply saturated_comparison H P M ha ref E i p N cmpAge homM hE hw b
    (fun j => (initialSelection H P M ha ref E i p N cmpAge D j).rep.slot)
    (initialSelection_saturated H P M ha ref E i p N cmpAge D homM hE hp b) a z
  intro j
  exact (selected_read H P M ha ref E i p N cmpAge D
    (fun j => initialComparison H P M ha ref E i p N cmpAge D j)
    (fun j => (initialSelection H P M ha ref E i p N cmpAge D j).interval)
    (fun j => (initialSelection H P M ha ref E i p N cmpAge D j).rep) j _ _).mpr (h j)

include homM hE in
theorem comparison_invariant (b : (j : I) → Sites H P M ref j) :
    Invariant (siteAction (A := N.palette) w) (sliceComparison H P M ha ref E i p N cmpAge homM hE hw b) :=
  comparisonSetoid_invariant H P p M N ha cmpAge (slice E i b) homM
    (initial_slice_invariant H P M ref E i hE b) hw

include homM hE hp hroot hproper hne in
/-- Transport the entire actual finite descent. Reselect at each step,
    retaining the unchanged literal slot, rather than merely choosing
    representatives of the final comparison kernels. -/
theorem lift_reachable (b : (j : I) → Sites H P M ref j)
    (U : CutPair N.palette (roles H P (c i) (e i)))
    (hpath : Reachable (sliceComparison H P M ha ref E i p N cmpAge homM hE hw b)
      (initialCutPair H P M ha ref E i p N cmpAge D) U) :
    ∃ C : ∀ j, Selection H P M ha ref E i p N cmpAge D j (U j).val,
      ∀ x y : Sites H P M ref i, same H P M ha (fun j => (C j).rep.slot) x.val y.val → (slice E i b).r x y := by
  induction hpath with
  | base => exact ⟨fun j => initialSelection H P M ha ref E i p N cmpAge D j,
      initialSelection_saturated H P M ha ref E i p N cmpAge D homM hE hp b⟩
  | @next V W hv hs ih =>
    obtain ⟨C,hC⟩ := ih
    have above (j : Bool) : Refines (initialComparison H P M ha ref E i p N cmpAge D j) (W j).val :=
      reachable_refines (Reachable.next hv hs) j
    obtain ⟨j,k,_,hk,_,_,_,hsat⟩ := hs
    have he : (V k).val = (W k).val := congrArg Subtype.val hk
    let C' := reselect H P M ha ref E i p N cmpAge D (fun j => (V j).val) (fun j => (W j).val)
      (fun j => (W j).property) above C k he
    exact ⟨C',reselect_saturated H P M ha ref E i p N cmpAge D homM hE hp hroot hproper hne hw
      (fun j => (V j).val) (fun j => (W j).val) (fun j => (W j).property) above C b k he hC hsat⟩

include homM hE hp hroot hproper hne hw cmpHom in
/-- One saturated terminal selection works in every independent slice.
    The remaining terminal test is on owners, not real phases. -/
theorem exists_terminal_readouts (hcount : Countable (Sigma N.Point))
    (hre : RecurrentRanks N.palette) (b : (j : I) → Sites H P M ref j) :
    ∃ r : Reads H P (roles H P (c i) (e i)),
      (∀ j, Refines (initialFloor H P M ref E i p D j).val (slotCut H P (r j)).val) ∧
      (∀ b' x y, same H P M ha r x.val y.val → (slice E i b').r x y) ∧
      (∀ b', AmbientTerminal H P M ha ref E i p N cmpAge b' r) := by
  classical
  let : Finite (Copy P) := copy_finite P
  let : ∀ d e, Finite (N.palette.Colour d e) := fun d e => projected_finite d.1 e.1
  let : Countable (Sigma N.Point) := hcount
  let : ∀ d : Copy P, Countable (N.Point d) := fun d =>
    Function.Injective.countable (f := fun x => (⟨d,x⟩ : Sigma N.Point)) (by
      intro x y he; exact eq_of_heq (Sigma.mk.inj he).2)
  let K := sliceComparison H P M ha ref E i p N cmpAge homM hE hw b
  let U := initialCutPair H P M ha ref E i p N cmpAge D
  let B (j : Bool) := comparisonData H P p M N (roles H P (c i) (e i) j) ha cmpAge cmpHom
  obtain ⟨V,hV,_,_,hterm⟩ := terminate (A := N.palette)
    (fun J => limit_normal H P p M N ha cmpAge J) cmpHom (comparison_nonhard H P p M N ha cmpAge) hre
    B K (comparison_invariant H P M ha ref E i p N cmpAge homM hE hw b) U
    (initial_safe H P M ha ref E i p N cmpAge D w)
    (initial_comp_saturated H P M ha ref E i p N cmpAge D homM hE hp hw b)
  obtain ⟨C,hC⟩ := lift_reachable H P M ha ref E i p N cmpAge D homM hE hp hroot hproper hne hw b V hV
  let r : Reads H P (roles H P (c i) (e i)) := fun j => (C j).rep.slot
  have ht := transfer_owner_terminal H P M ha ref E i p N cmpAge D homM hE hp hroot hproper hne hw cmpHom
    (fun j => (V j).val) C b hC hterm
  refine ⟨r,?_,?_,?_⟩
  · intro j
    change Refines (initialFloor H P M ref E i p D j).val (slotCut H P (C j).rep.slot).val
    rw [represented_slotCut H P p M ha N cmpAge _ (C j).rep]
    exact (C j).interval.above
  · intro b' x y he
    exact (slice_frame_iff H P M ref E i homM hE b b' x y).mp (hC x y he)
  · intro b' j k hjk x y hxy hk
    exact ht j k hjk x y ((slice_frame_iff H P M ref E i homM hE b' b x y).mp hxy) hk

include ha cmpAge hp in
omit [DecidableEq I] in
/-- The selected visible site has its actual reference in the comparison;
    use two copies of the very same site in the existing realization. -/
theorem comparison_reference : ∃ w : SiteCyclicDiagram.Site N.Point (roles H P (c i) (e i)),
    ∀ a b, Read N.palette w w a b = Read M.palette (ref i) (ref i) a b := by
  let x := ref i false
  let y := ref i true
  have hxy : M.colour (c i) (e i) x y = p.label := hp
  have hm : Mask H P p (c i) (e i) (M.colour (c i) (e i) x y) := hxy.symm ▸ mask_site H P p
  obtain ⟨z,hz⟩ := realize_twoSites H P p M N ha cmpAge x y x y hxy hxy
    (self_mask H P p M ha _ x) hm hm (self_mask H P p M ha _ y)
  exact ⟨z 0,fun a b => by cases a <;> cases b <;> exact hz 0 0 _ _⟩

end Product
end NspFormalization.ProjectedSupportOwnerTerminal

namespace NspFormalization.ProjectedSupportOwnerTerminal
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge HierarchicalRankCoverage
open ProjectedComparisonMasks ProjectedComparisonLimit ProjectedSupportComparisonWitness
open ProjectedSupportDescent ProjectedSupportProduct ProjectedSupportInitialReads ProjectedSupportFreshParent
open SiteCyclicDiagram NativeSiteRecurrence OrbitalRecurrenceTransfer CoordinateForest CutGeometry
open SafeBandProjectedAge (Scheme Copy copyLanguage copy_finite)
universe v z
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable {n : (allHierarchy hom normal nonhard).Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable (ha : ExactAge (allHierarchy hom normal nonhard) P M)
variable {I : Type z} [DecidableEq I] {c e : I → Copy P}
variable (ref : (i : I) → SiteCyclicDiagram.Site M.Point (roles (allHierarchy hom normal nonhard) P (c i) (e i)))
variable (E : Setoid ((i : I) → Sites (allHierarchy hom normal nonhard) P M ref i))

/-- For the full hierarchy, construct the actual comparison, its real
    reference site, the maximal initial descent, and a uniform terminal
    choice. No separate comparison recurrence or slice classifier is assumed. -/
theorem full_terminal_readouts
    (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (hE : ∀ g x y, E.r x y → E.r (piAct (siteAct (allHierarchy hom normal nonhard) P M ref) g x)
      (piAct (siteAct (allHierarchy hom normal nonhard) P M ref) g y))
    (i : I) (p : ProjectedComparisonMasks.Site (allHierarchy hom normal nonhard) P (c i) (e i))
    (hp : Read M.palette (ref i) (ref i) false true = p.label) (hne : c i ≠ e i) :
    ∃ (N : Model.{0,v,0} (copyLanguage P A)) (haN : ExactComparisonAge (allHierarchy hom normal nonhard) P p N)
      (D : FirstChoice (allHierarchy hom normal nonhard) P M ref E i p)
      (r : Reads (allHierarchy hom normal nonhard) P (roles (allHierarchy hom normal nonhard) P (c i) (e i))),
      (∀ j, Refines (initialFloor (allHierarchy hom normal nonhard) P M ref E i p D j).val
        (slotCut (allHierarchy hom normal nonhard) P (r j)).val) ∧
      (∀ b x y, same (allHierarchy hom normal nonhard) P M ha r x.val y.val → (slice E i b).r x y) ∧
      (∀ b, AmbientTerminal (allHierarchy hom normal nonhard) P M ha ref E i p N haN b r) := by
  classical
  let : Finite (Copy P) := copy_finite P
  obtain ⟨N,hcount,_,cmpHom,haN,_,_,_,hre⟩ := native_comparison_limit P p M ha
  obtain ⟨w,hw⟩ := comparison_reference (allHierarchy hom normal nonhard) P M ha ref i p N haN hp
  let D := Classical.choice (choice_exists (allHierarchy hom normal nonhard) P M ref E i p)
  let b (j : I) : Sites (allHierarchy hom normal nonhard) P M ref j := ⟨ref j,fun _ _ => rfl⟩
  obtain ⟨r,hr,hs,ht⟩ := exists_terminal_readouts (allHierarchy hom normal nonhard) P M ha ref E i p N haN D
    homM hE hp (all_root_finite hom normal nonhard) (all_proper_finite hom normal nonhard) hne hw cmpHom
    hcount (recurrentRanks_of_self hre) b
  exact ⟨N,haN,D,r,hr,hs,ht⟩

end NspFormalization.ProjectedSupportOwnerTerminal
