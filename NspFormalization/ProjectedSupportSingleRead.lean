import NspFormalization.ProjectedSupportOwnerAncestry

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
private theorem either_role {j k : Bool} (h : j ≠ k) (l : Bool) : l = j ∨ l = k := by
  cases j <;> cases k <;> cases l <;> simp_all

section Single
variable {c e : Copy P} (p : ProjectedComparisonMasks.Site H P c e)
variable (N : Model.{0,v,0} (copyLanguage P A)) (haN : ExactComparisonAge H P p N)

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

variable (cmpHom : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette J)

include cmpHom in
/-- The actual comparison equivalence of a saturated one-slot readout
    is exactly an invariant cut, not only owner-terminal. -/
theorem single_comparison (hcount : Countable (Sigma N.Point)) (hre : RecurrentRanks N.palette)
    (r : Reads H P (roles H P c e)) (j k : Bool) (hjk : j ≠ k) (hk : r k = .omitted)
    (hsat : ∀ x y : FixedSite M.palette u, same H P M ha r x.val y.val → E.r x y) :
    ∃ (F : Setoid (N.Point (roles H P c e j))), ColourInvariant (N.colour _ _) F ∧
      Refines (read H P p M N ha haN _ (slotCut H P (r j))) F ∧
      ∀ a b : FixedSite N.palette w,
        (comparisonSetoid H P p M N ha haN E homM hE hw).r a b ↔ F.r (a.val j) (b.val j) := by
  classical
  let : Finite (Copy P) := copy_finite P
  let : ∀ d e, Finite (N.palette.Colour d e) := fun d e => projected_finite d.1 e.1
  let : Countable (Sigma N.Point) := hcount
  let : ∀ d : Copy P, Countable (N.Point d) := fun d =>
    Function.Injective.countable (f := fun x => (⟨d,x⟩ : Sigma N.Point)) (by
      intro x y he; exact eq_of_heq (Sigma.mk.inj he).2)
  let U := read H P p M N ha haN (roles H P c e j) (slotCut H P (r j))
  let B := NativeBottomFamily.allCut (X := N.Point) (roles H P c e k)
  let K := comparisonSetoid H P p M N ha haN E homM hE hw
  have hK : Invariant (siteAction w) K := comparisonSetoid_invariant H P p M N ha haN E homM hE hw
  have ker (a b : FixedSite N.palette w) (_ : B.r (a.val k) (b.val k))
      (hu : U.r (a.val j) (b.val j)) : K.r a b := by
    apply comparison_saturated H P p M N ha haN E homM hE hw r hsat a b
    intro l
    rcases either_role hjk l with he | he
    · subst l
      exact (literal_read H P M ha p N haN (r j) _ _).mpr hu
    · subst l
      rw [hk]
      trivial
  have ready (ht : TwoPointClasses B) (hi : Infinite (N.Point (roles H P c e k))) : False := by
    let : Infinite (N.Point (roles H P c e k)) := hi
    let f := Infinite.natEmbedding (N.Point (roles H P c e k))
    obtain ⟨m,_,_,cover⟩ := ht (f 0)
    have h1 := (cover (f 1) trivial).resolve_left (fun he => (by decide : (1 : Nat) ≠ 0) (f.injective he))
    have h2 := (cover (f 2) trivial).resolve_left (fun he => (by decide : (2 : Nat) ≠ 0) (f.injective he))
    exact (by decide : (1 : Nat) ≠ 2) (f.injective (h1.trans h2.symm))
  obtain ⟨F,hF,hUF,hcut⟩ := normal_slice (A := N.palette)
    (fun J => limit_normal H P p M N ha haN J) cmpHom (comparison_nonhard H P p M N ha haN) w hre j k
    U (read_invariant H P p M N ha haN _ _) B (fun _ _ _ _ _ => Iff.rfl) K hK ker
    (fun ht hi _ _ _ _ => (ready ht hi).elim)
  exact ⟨F,hF,hUF,fun a b => hcut a b trivial⟩

include hp hne hroot hproper haN homM hE hw cmpHom in
/-- After dropping an owner alias, recover a single exact literal kernel.
    Related conflicting pairs already agree in the old reads; every other
    pair has an actual repaired comparison witness. -/
theorem single_exact (hcount : Countable (Sigma N.Point)) (hre : RecurrentRanks N.palette)
    (r : Reads H P (roles H P c e)) (j k : Bool) (hjk : j ≠ k) (hk : r k = .omitted)
    (hsat : ∀ x y : FixedSite M.palette u, same H P M ha r x.val y.val → E.r x y)
    (hconf : ∀ x y : FixedSite M.palette u, E.r x y → ∀ l, Tied H P p l →
      ProjectedSupportFirst.Conflict H P M l y x → same H P M ha r x.val y.val) :
    ∃ s : Reads H P (roles H P c e), s k = .omitted ∧
      (∀ l, Refines (slotCut H P (r l)).val (slotCut H P (s l)).val) ∧
      (∀ x y : FixedSite M.palette u, E.r x y ↔ same H P M ha s x.val y.val) := by
  classical
  obtain ⟨F,hF,hup,hcut⟩ := single_comparison H P M ha p N haN E homM hE hw cmpHom hcount hre r j k hjk hk hsat
  have ex : ∃ s : Reads H P (roles H P c e), s k = .omitted ∧
      (∀ l, Refines (slotCut H P (r l)).val (slotCut H P (s l)).val) ∧
      (∀ a b, compAgrees H P p N haN (s j) a b ↔ F.r a b) ∧
      (∀ x y : FixedSite M.palette u, same H P M ha s x.val y.val → E.r x y) := by
    by_cases hback : Refines F (read H P p M N ha haN _ (slotCut H P (r j)))
    · refine ⟨r,hk,fun _ _ _ h => h,?_,hsat⟩
      intro a b
      exact (literal_read H P M ha p N haN (r j) a b).trans ⟨hup a b,hback a b⟩
    · exact single_strict_descent H P M ha p N haN E homM hE hp hne hw hroot hproper r j k hjk hk hsat
        F hF hup hback (fun a b => (hcut a b).mpr)
  obtain ⟨s,hsk,hsup,hread,hs⟩ := ex
  refine ⟨s,hsk,hsup,fun x y => ⟨?_,hs x y⟩⟩
  intro hxy
  by_cases hsafe : ∀ l, Tied H P p l → ¬ ProjectedSupportFirst.Conflict H P M l y x
  · apply transfer_terminal H P p M N ha haN E hroot hproper homM hE hp hne hw s hs _ x y hxy
      ⟨k,by rw [hsk]; trivial⟩ hsafe
    intro a b hab _ l
    rcases either_role hjk l with hl | hl
    · subst l
      exact (hread _ _).mpr ((hcut a b).mp hab)
    · subst l
      rw [hsk]
      trivial
  · obtain ⟨l,hl,hc⟩ : ∃ l, ∃ (_ : Tied H P p l), ProjectedSupportFirst.Conflict H P M l y x := by
      simpa only [not_forall,not_imp,not_not] using hsafe
    exact fun m => slot_refines H P M ha (r m) (s m) (hsup m) _ _ (hconf x y hxy l hl hc m)

end Slice
end Single
section Product
open ProjectedSupportOwnerAncestry ProjectedSupportEffectiveOwners ProjectedMixedAlgebraicity
variable {I : Type z} [DecidableEq I] {c e : I → Copy P}
variable (ref : (i : I) → SiteCyclicDiagram.Site M.Point (roles H P (c i) (e i)))
variable (E : Setoid ((i : I) → Sites H P M ref i))
variable (i : I) (p : ProjectedComparisonMasks.Site H P (c i) (e i))
variable (N : Model.{0,v,0} (copyLanguage P A)) (haN : ExactComparisonAge H P p N)
variable (D : FirstChoice H P M ref E i p)
variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
variable (hE : ∀ g x y, E.r x y → E.r (piAct (siteAct H P M ref) g x) (piAct (siteAct H P M ref) g y))
variable (hp : Read M.palette (ref i) (ref i) false true = p.label) (hne : c i ≠ e i)
variable {w : SiteCyclicDiagram.Site N.Point (roles H P (c i) (e i))}
variable (hw : ∀ a b, Read N.palette w w a b = Read M.palette (ref i) (ref i) a b)
variable (hroot : Finite H.RootType) (hproper : ∀ b, Finite (H.ProperType b))
variable (cmpHom : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette J)

include homM hE hp hne haN hw hroot hproper cmpHom in
/-- The maximal initial choice deals with every related conflict. Thus
    single-read reclassification works in every independent product slice. -/
theorem single_product_exact (hcount : Countable (Sigma N.Point)) (hre : RecurrentRanks N.palette)
    (r : Reads H P (roles H P (c i) (e i))) (j k : Bool) (hjk : j ≠ k) (hk : r k = .omitted)
    (hfloor : ∀ l, Refines (initialFloor H P M ref E i p D l).val (slotCut H P (r l)).val)
    (hsat : ∀ b x y, same H P M ha r x.val y.val → (slice E i b).r x y)
    (b : (l : I) → Sites H P M ref l) :
    ∃ s : Reads H P (roles H P (c i) (e i)), s k = .omitted ∧
      (∀ l, Refines (slotCut H P (r l)).val (slotCut H P (s l)).val) ∧
      (∀ b' (x y : Sites H P M ref i), (slice E i b').r x y ↔ same H P M ha s x.val y.val) := by
  have hconf (x y : Sites H P M ref i) (hxy : (slice E i b).r x y) (l : H.Rank)
      (hl : Tied H P p l) (hc : ProjectedSupportFirst.Conflict H P M l y x) :
      same H P M ha r x.val y.val := by
    have hi := related_conflict_initial H P M ha ref E i p D hp b y x ((slice E i b).symm hxy) hl hc
    intro m
    exact slot_refines H P M ha _ _ (hfloor m) _ _ (agrees_symm H P M ha _ _ _ (hi m))
  obtain ⟨s,hsk,hr,hs⟩ := single_exact H P M ha p N haN (slice E i b) homM
    (initial_slice_invariant H P M ref E i hE b) hp hne hw hroot hproper cmpHom hcount hre r j k hjk hk (hsat b) hconf
  exact ⟨s,hsk,hr,fun b' x y => (slice_frame_iff H P M ref E i homM hE b' b x y).trans (hs x y)⟩

include homM hE hp hne haN hw hroot hproper cmpHom in
/-- Drop a literally determined owner and reclassify the remaining slot.
    The new exact single readout is obtained by a checked descent, not by
    assuming that the old terminal property survives alias deletion. -/
theorem owner_alias_exact (hcount : Countable (Sigma N.Point)) (hre : RecurrentRanks N.palette)
    (r : Reads H P (roles H P (c i) (e i))) (x : Sites H P M ref i) (j k : Bool) (hjk : j ≠ k)
    (d : CutIndex A) (hc : Nonempty (SafeParentChart.ParentMap d.invariant (roles H P (c i) (e i) j).1))
    (hj : r j = .owner d hc) (a : Entry H P M ha)
    (hm : a ∈ generatorEntries H P M ha ref i r x k)
    (hd : Determines H P M ha a (.inr ⟨d,copyOwner H P M ha d _ hc (x.val j)⟩))
    (hfloor : ∀ l, Refines (initialFloor H P M ref E i p D l).val (slotCut H P (r l)).val)
    (hsat : ∀ b x y, same H P M ha r x.val y.val → (slice E i b).r x y)
    (b : (l : I) → Sites H P M ref l) :
    ∃ s : Reads H P (roles H P (c i) (e i)), s j = .omitted ∧
      (∀ b' (x y : Sites H P M ref i), (slice E i b').r x y ↔ same H P M ha s x.val y.val) := by
  let r' := Function.update r j .omitted
  have hfloor' (l : Bool) : Refines (initialFloor H P M ref E i p D l).val (slotCut H P (r' l)).val := by
    by_cases hl : l = j
    · subst l
      rw [show r' j = .omitted from Function.update_self j _ r]
      exact fun _ _ _ => trivial
    · rw [show r' l = r l from Function.update_of_ne hl _ r]
      exact hfloor l
  have hsat' (b' : (l : I) → Sites H P M ref l) (u v : Sites H P M ref i)
      (he : same H P M ha r' u.val v.val) : (slice E i b').r u v :=
    hsat b' u v ((owner_alias_omit H P M ha ref i r homM x j k hjk d hc hj a hm hd u v).mp he)
  obtain ⟨s,hs,_,he⟩ := single_product_exact H P M ha ref E i p N haN D homM hE hp hne hw hroot hproper cmpHom
    hcount hre r' k j hjk.symm (Function.update_self j _ r) hfloor' hsat' b
  exact ⟨s,hs,he⟩

end Product

section Alias
open ProjectedSupportOwnerAncestry ProjectedSupportEffectiveOwners ProjectedMixedAlgebraicity
variable {I : Type z} {c e : I → Copy P}
variable (ref : (i : I) → SiteCyclicDiagram.Site M.Point (roles H P (c i) (e i)))
variable (i : I) (r : Reads H P (roles H P (c i) (e i)))

/-- An actual owner read is already determined by the opposite generator. -/
def HasOwnerAlias : Prop :=
  ∃ (x : Sites H P M ref i) (j k : Bool), j ≠ k ∧
    ∃ (d : CutIndex A) (hc : Nonempty (SafeParentChart.ParentMap d.invariant (roles H P (c i) (e i) j).1)),
      r j = .owner d hc ∧ ∃ a ∈ generatorEntries H P M ha ref i r x k,
      Determines H P M ha a (.inr ⟨d,copyOwner H P M ha d _ hc (x.val j)⟩)

/-- A nonempty generator determined by the opposite one either comes from
    a real slot or witnesses an actual removable owner alias. -/
theorem alias_or_real (x : Sites H P M ref i) (j k : Bool) (hjk : j ≠ k)
    (a b : Entry H P M ha) (ha' : a ∈ generatorEntries H P M ha ref i r x j)
    (hb : b ∈ generatorEntries H P M ha ref i r x k) (hd : Determines H P M ha b a) :
    HasOwnerAlias H P M ha ref i r ∨ r j = .real := by
  cases hr : r j with
  | omitted => simp [generatorEntries,hr,generatorSlot,entries] at ha'
  | real => exact Or.inr rfl
  | owner d hc =>
    have he : a = .inr ⟨d,copyOwner H P M ha d _ hc (x.val j)⟩ := by
      simpa only [generatorEntries,hr,generatorSlot,entries,List.mem_singleton] using ha'
    exact Or.inl ⟨x,j,k,hjk,d,hc,hr,b,hb,he ▸ hd⟩

end Alias

section Full
open ProjectedSupportOwnerAncestry ProjectedSupportEffectiveOwners ProjectedMixedAlgebraicity
open HierarchicalRankCoverage
variable {n' : (allHierarchy hom normal nonhard).Rank → Nat} (P' : Scheme S n')
variable (M' : Model.{0,v,0} (copyLanguage P' A))
variable (ha' : ExactAge (allHierarchy hom normal nonhard) P' M')
variable {I : Type z} [DecidableEq I] {c e : I → Copy P'}
variable (ref' : (i : I) → SiteCyclicDiagram.Site M'.Point (roles (allHierarchy hom normal nonhard) P' (c i) (e i)))
variable (E' : Setoid ((i : I) → Sites (allHierarchy hom normal nonhard) P' M' ref' i))
local notation "H'" => allHierarchy hom normal nonhard

/-- Actual terminal support generators have ancestor-closure inclusion
    except possibly for two *real* slots over mutually determining owners.
    Any removable owner alias is eliminated once and the remaining slot
    is reclassified to its exact single-slot kernel. -/
theorem full_reduced_generator_readouts
    (homM : ∀ J : Copy P' → Type v, ExtendsFiniteIsomorphisms M'.palette J)
    (hE : ∀ g x y, E'.r x y → E'.r (piAct (siteAct H' P' M' ref') g x) (piAct (siteAct H' P' M' ref') g y))
    (i : I) (p : ProjectedComparisonMasks.Site H' P' (c i) (e i))
    (hp : SiteCyclicDiagram.Read M'.palette (ref' i) (ref' i) false true = p.label) (hne : c i ≠ e i) :
    ∃ r : Reads H' P' (roles H' P' (c i) (e i)),
      (∀ b x y, same H' P' M' ha' r x.val y.val → (slice E' i b).r x y) ∧
      (∀ x y, E'.r x y →
        (∀ t, Covered H' P' M' ha' (generatorFrame H' P' M' ha' ref' i r (y i)) t →
          Covered H' P' M' ha' (generatorFrame H' P' M' ha' ref' i r (x i)) t) ∨
        (r false = .real ∧ r true = .real ∧
          ∃ a ∈ generatorEntries H' P' M' ha' ref' i r (y i) false,
          ∃ b ∈ generatorEntries H' P' M' ha' ref' i r (y i) true,
          Determines H' P' M' ha' a b ∧ Determines H' P' M' ha' b a ∧
          ¬ Covered H' P' M' ha' (generatorFrame H' P' M' ha' ref' i r (x i)) a ∧
          ¬ Covered H' P' M' ha' (generatorFrame H' P' M' ha' ref' i r (x i)) b)) := by
  classical
  let : Finite (Copy P') := copy_finite P'
  obtain ⟨N,hcount,_,cmpHom,haN,_,_,_,hre⟩ := native_comparison_limit P' p M' ha'
  obtain ⟨w,hw⟩ := comparison_reference H' P' M' ha' ref' i p N haN hp
  let D := Classical.choice (choice_exists H' P' M' ref' E' i p)
  let b₀ (l : I) : Sites H' P' M' ref' l := ⟨ref' l,fun _ _ => rfl⟩
  let hr := all_root_finite hom normal nonhard
  let hpr := all_proper_finite hom normal nonhard
  have hre' := recurrentRanks_of_self hre
  obtain ⟨r,hfloor,hs,ht⟩ := exists_terminal_readouts H' P' M' ha' ref' E' i p N haN D homM hE hp hr hpr hne hw cmpHom hcount hre' b₀
  by_cases halias : HasOwnerAlias H' P' M' ha' ref' i r
  · obtain ⟨x,j,k,hjk,d,hc,hj,a,hm,hd⟩ := halias
    obtain ⟨s,hso,he⟩ := owner_alias_exact H' P' M' ha' ref' E' i p N haN D homM hE hp hne hw hr hpr cmpHom
      hcount hre' r x j k hjk d hc hj a hm hd hfloor hs b₀
    have sat : ∀ b x y, same H' P' M' ha' s x.val y.val → (slice E' i b).r x y := fun b x y => (he b x y).mpr
    have term : EffectiveTerminal H' P' M' ha' ref' E' i s := by
      intro b l m _ x y hxy _
      exact literal_effective H' P' M' ha' (s l) _ _ ((he b x y).mp hxy l)
    refine ⟨s,sat,fun u v huv => Or.inl ?_⟩
    apply closure_of_no_mutual H' P' M' ha' ref' E' i s hr hpr homM hE sat term u v huv
    intro a ha b hb _
    cases j
    · simp [generatorEntries,hso,generatorSlot,entries] at ha
    · simp [generatorEntries,hso,generatorSlot,entries] at hb
  · refine ⟨r,hs,?_⟩
    intro u v huv
    let L := generatorFrame H' P' M' ha' ref' i r (u i)
    by_cases h : ∃ a ∈ generatorEntries H' P' M' ha' ref' i r (v i) false,
        ∃ b ∈ generatorEntries H' P' M' ha' ref' i r (v i) true,
        Determines H' P' M' ha' a b ∧ Determines H' P' M' ha' b a ∧
        ¬ Covered H' P' M' ha' L a ∧ ¬ Covered H' P' M' ha' L b
    · obtain ⟨a,ha,b,hb,hab,hba,hna,hnb⟩ := h
      have hf := (alias_or_real H' P' M' ha' ref' i r (v i) false true (by decide) a b ha hb hba).resolve_left halias
      have ht' := (alias_or_real H' P' M' ha' ref' i r (v i) true false (by decide) b a hb ha hab).resolve_left halias
      exact Or.inr ⟨hf,ht',a,ha,b,hb,hab,hba,hna,hnb⟩
    · left
      apply closure_of_no_mutual H' P' M' ha' ref' E' i r hr hpr homM hE hs
        (terminal_effective H' P' M' ha' ref' E' i r p N haN ht) u v huv
      intro a ha b hb hab
      exact h ⟨a,ha,b,hb,hab⟩

end Full

end NspFormalization.ProjectedSupportSingleRead
