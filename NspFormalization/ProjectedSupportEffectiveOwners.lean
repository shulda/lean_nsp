import NspFormalization.ProjectedSupportOwnerTerminal

set_option maxHeartbeats 3500000

namespace NspFormalization.ProjectedSupportEffectiveOwners
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge
open ProjectedSupportPlacement ProjectedSupportDescent ProjectedSupportCutRepresentatives
open ProjectedSupportFreshParent ProjectedSupportInitialReads ProjectedComparisonBottomRead
open ProjectedSupportOwnerTerminal ProjectedSupportProduct ProjectedMixedAlgebraicity
open SafeBandCorrespondence SiteCyclicDiagram NativeSiteRecurrence ProjectedOwnerReadout
open CutGeometry TopCuts RankTransversal CoordinateForest OrbitAvoidance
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

noncomputable def bottomSlot (d : Copy P) : Slot H P d := by
  classical
  by_cases hi : Infinite (X d.1)
  · exact .owner ((NativeBottomFamily.chooseData d.1 hom nonhard).index hi)
      (bottomPart H P d _ hi)
  · exact .omitted

theorem bottomSlot_cut (d : Copy P) : slotCut H P (bottomSlot H P d) = originalBottom H P d := by
  classical
  unfold bottomSlot
  split
  next hi =>
    apply Subtype.ext
    apply Setoid.ext
    intro x y
    let B := NativeBottomFamily.chooseData d.1 hom nonhard
    change (bottomPart H P d B hi).some x = (bottomPart H P d B hi).some y ↔ B.cut.r x y
    change ownerValue H P (B.index hi) (bottomPart H P d B hi) x =
      ownerValue H P (B.index hi) (bottomPart H P d B hi) y ↔ B.cut.r x y
    rw [bottom_value H P d B hi x,bottom_value H P d B hi y]
    exact ⟨Quotient.exact,Quotient.sound⟩
  next hn =>
    apply Subtype.ext
    apply Setoid.ext
    intro x y
    let B := NativeBottomFamily.chooseData d.1 hom nonhard
    change True ↔ B.cut.r x y
    let : Subsingleton B.carrier := B.small (not_infinite_iff_finite.mp hn)
    exact ⟨fun _ => (B.kernel x y).mpr (Subsingleton.elim _ _),fun _ => trivial⟩

noncomputable def effective {d : Copy P} (r : Slot H P d) : Slot H P d := by
  classical
  exact if Refines (slotCut H P r).val (originalBottom H P d).val then bottomSlot H P d else r

theorem effective_agrees {d : Copy P} (r : Slot H P d) (x y : M.Point d) :
    agrees H P M ha (effective H P r) x y ↔
      agrees H P M ha r x y ∨ agrees H P M ha (bottomSlot H P d) x y := by
  classical
  unfold effective
  split
  next h =>
    rw [← bottomSlot_cut H P d] at h
    exact ⟨Or.inr,fun he => he.elim (slot_refines H P M ha r _ h x y) id⟩
  next h =>
    have hb : Refines (slotCut H P (bottomSlot H P d)).val (slotCut H P r).val := by
      rw [bottomSlot_cut H P d]
      exact (comparable (hom := hom) (nonhard := nonhard) (slotCut H P r) (originalBottom H P d)).resolve_left h
    exact ⟨Or.inl,fun he => he.elim id (slot_refines H P M ha _ r hb x y)⟩

theorem bottomSlot_not_real (d : Copy P) : bottomSlot H P d ≠ .real := by
  classical
  unfold bottomSlot
  split <;> simp

theorem effective_not_real {d : Copy P} (r : Slot H P d) : effective H P r ≠ .real := by
  classical
  unfold effective
  split
  · exact bottomSlot_not_real H P d
  next hn =>
    intro he
    subst r
    exact hn (bottom_refines H P d (originalBottom H P d))

theorem literal_effective {d : Copy P} (r : Slot H P d) (x y : M.Point d)
    (h : agrees H P M ha r x y) : agrees H P M ha (effective H P r) x y :=
  (effective_agrees H P M ha r x y).mpr (Or.inl h)



theorem real_effective {d : Copy P} : effective H P (.real : Slot H P d) = bottomSlot H P d := by
  classical
  unfold effective
  split
  · rfl
  next hn => exact (hn (bottom_refines H P d (originalBottom H P d))).elim

theorem real_effective_finite (d : Copy P) (x : M.Point d) :
    Finite {y : M.Point d // agrees H P M ha (effective H P (.real : Slot H P d)) y x} := by
  classical
  rw [real_effective H P]
  unfold bottomSlot
  split
  next hi =>
    exact bottom_finite H P M ha d (NativeBottomFamily.chooseData d.1 hom nonhard) hi _
  next hn =>
    let : Finite (M.Point d) := finite_copy H P M ha d (not_infinite_iff_finite.mp hn)
    exact Finite.of_injective Subtype.val Subtype.val_injective

section Product
open ProjectedComparisonMasks ProjectedComparisonLimit OrbitalRecurrenceTransfer ProjectedSupportComparisonWitness
variable {I : Type z} [DecidableEq I] {c e : I → Copy P}
variable (ref : (i : I) → SiteCyclicDiagram.Site M.Point (roles H P (c i) (e i)))
variable (E : Setoid ((i : I) → Sites H P M ref i))
variable (i : I)
variable (r : Reads H P (roles H P (c i) (e i)))

def EffectiveTerminal : Prop :=
  ∀ b j k, j ≠ k → ∀ x y : Sites H P M ref i, (slice E i b).r x y →
    agrees H P M ha (r k) (x.val k) (y.val k) →
    agrees H P M ha (effective H P (r j)) (x.val j) (y.val j)

theorem terminal_effective (p : ProjectedComparisonMasks.Site H P (c i) (e i))
    (N : Model.{0,v,0} (copyLanguage P A)) (haN : ExactComparisonAge H P p N)
    (ht : ∀ b, AmbientTerminal H P M ha ref E i p N haN b r) :
    EffectiveTerminal H P M ha ref E i r := by
  intro b j k hjk x y hxy hk
  apply (effective_agrees H P M ha (r j) _ _).mpr
  rcases ht b j k hjk x y hxy hk with h | h
  · exact Or.inl h
  · right
    refine slot_refines H P M ha _ _ ?_ _ _ h
    rw [represented_slotCut H P p M ha N haN _ (bottomRep H P M ha p N haN j),bottomSlot_cut H P]
    exact fun _ _ he => he

noncomputable def siteFrame (x : Sites H P M ref i) : List (Entry H P M ha) :=
  entries H P M ha (r false) (x.val false) ++ entries H P M ha (r true) (x.val true)

omit [DecidableEq I] in
theorem mem_siteFrame (x : Sites H P M ref i) (j : Bool) (a : Entry H P M ha)
    (he : a ∈ entries H P M ha (r j) (x.val j)) : a ∈ siteFrame H P M ha ref i r x := by
  cases j
  · exact List.mem_append_left _ he
  · exact List.mem_append_right _ he

variable (hroot : Finite H.RootType) (hproper : ∀ p, Finite (H.ProperType p))
variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
variable (hE : ∀ g x y, E.r x y → E.r (piAct (siteAct H P M ref) g x) (piAct (siteAct H P M ref) g y))
variable (hsat : ∀ b x y, same H P M ha r x.val y.val → (slice E i b).r x y)
variable (ht : EffectiveTerminal H P M ha ref E i r)

include hE hsat ht in
theorem effective_fixed (x y : (l : I) → Sites H P M ref l) (hxy : E.r x y)
    (j k : Bool) (hjk : j ≠ k) (g : Relabelling M.palette)
    (hg : (fixMixed H P M ha (siteFrame H P M ha ref i r (x i) ++
      entries H P M ha (r k) ((y i).val k))).mem g) :
    agrees H P M ha (effective H P (r j)) (g.forward _ ((y i).val j)) ((y i).val j) := by
  let L := siteFrame H P M ha ref i r (x i) ++ entries H P M ha (r k) ((y i).val k)
  let gs := Function.update (fun _ : I => Relabelling.id M.palette) i g
  have move (z : (l : I) → Sites H P M ref l) :
      piAct (siteAct H P M ref) gs z = Function.update z i (siteAct H P M ref i g (z i)) := by
    funext l
    by_cases hl : l = i
    · subst l
      simp [gs,piAct]
    · simp [gs,piAct,Function.update_of_ne hl,siteAct_id]
  have hx : (slice E i x).r (siteAct H P M ref i g (x i)) (x i) := by
    apply hsat
    intro l
    exact agrees_fixed H P M ha (r l) ((x i).val l) L g hg
      (fun a h => List.mem_append_left _ (mem_siteFrame H P M ha ref i r (x i) l a h))
  change E.r (Function.update x i (siteAct H P M ref i g (x i))) (Function.update x i (x i)) at hx
  rw [Function.update_eq_self,← move] at hx
  have h := hE gs x y hxy
  have hy : E.r (piAct (siteAct H P M ref) gs y) y := E.trans (E.symm h) (E.trans hx hxy)
  rw [move] at hy
  have hy' : (slice E i y).r (siteAct H P M ref i g (y i)) (y i) := by
    change E.r _ (Function.update y i (y i))
    rwa [Function.update_eq_self]
  exact ht y j k hjk _ _ hy' (agrees_fixed H P M ha (r k) ((y i).val k) L g hg
    (fun a h => List.mem_append_right _ h))

include hroot hproper homM hE hsat ht in
theorem effective_determined (x y : (l : I) → Sites H P M ref l) (hxy : E.r x y)
    (j k : Bool) (hjk : j ≠ k) (d : CutIndex A)
    (hi : Nonempty (SafeParentChart.ParentMap d.invariant (roles H P (c i) (e i) j).1))
    (heff : effective H P (r j) = .owner d hi) :
    ∃ a ∈ siteFrame H P M ha ref i r (x i) ++ entries H P M ha (r k) ((y i).val k),
      Determines H P M ha a (.inr ⟨d,copyOwner H P M ha d _ hi ((y i).val j)⟩) := by
  classical
  let L := siteFrame H P M ha ref i r (x i) ++ entries H P M ha (r k) ((y i).val k)
  let w := copyOwner H P M ha d _ hi ((y i).val j)
  apply (mixed_frame_iff H P M ha hroot hproper homM d
    (ProjectedComparisonAmalgamation.cut_infinite (hom := hom) (nonhard := nonhard) d) L w).mp
  have fixed (g : Relabelling M.palette) (hg : (fixMixed H P M ha L).mem g) :
      (ownerAction H P M ha d).act g w = w := by
    have h := effective_fixed H P M ha ref E i r hE hsat ht x y hxy j k hjk g hg
    rw [heff] at h
    exact h
  let : Subsingleton ((ownerAction H P M ha d).Orbit (fixMixed H P M ha L) w) := ⟨fun a b => by
    apply Subtype.ext
    obtain ⟨ga,hga,ha'⟩ := a.property
    obtain ⟨gb,hgb,hb'⟩ := b.property
    exact (ha'.symm.trans (fixed ga hga)).trans ((fixed gb hgb).symm.trans hb')⟩
  exact Finite.of_subsingleton

end Product

section Full
open ProjectedComparisonMasks ProjectedSupportComparisonWitness OrbitalRecurrenceTransfer HierarchicalRankCoverage
variable {n' : (allHierarchy hom normal nonhard).Rank → Nat} (P' : Scheme S n')
variable (M' : Model.{0,v,0} (copyLanguage P' A))
variable (ha' : ExactAge (allHierarchy hom normal nonhard) P' M')
variable {I : Type z} [DecidableEq I] {c e : I → Copy P'}
variable (ref' : (i : I) → SiteCyclicDiagram.Site M'.Point (roles (allHierarchy hom normal nonhard) P' (c i) (e i)))
variable (E' : Setoid ((i : I) → Sites (allHierarchy hom normal nonhard) P' M' ref' i))

theorem full_effective_readouts
    (homM : ∀ J : Copy P' → Type v, ExtendsFiniteIsomorphisms M'.palette J)
    (hE : ∀ g x y, E'.r x y → E'.r (piAct (siteAct (allHierarchy hom normal nonhard) P' M' ref') g x)
      (piAct (siteAct (allHierarchy hom normal nonhard) P' M' ref') g y))
    (i : I) (p : ProjectedComparisonMasks.Site (allHierarchy hom normal nonhard) P' (c i) (e i))
    (hp : SiteCyclicDiagram.Read M'.palette (ref' i) (ref' i) false true = p.label) (hne : c i ≠ e i) :
    ∃ r : Reads (allHierarchy hom normal nonhard) P' (roles (allHierarchy hom normal nonhard) P' (c i) (e i)),
      (∀ b x y, same (allHierarchy hom normal nonhard) P' M' ha' r x.val y.val → (slice E' i b).r x y) ∧
      (∀ x y, E'.r x y → ∀ j k, j ≠ k → ∀ (d : CutIndex A)
        (hi : Nonempty (SafeParentChart.ParentMap d.invariant (roles (allHierarchy hom normal nonhard) P' (c i) (e i) j).1)),
        effective (allHierarchy hom normal nonhard) P' (r j) = .owner d hi →
        ∃ a ∈ siteFrame (allHierarchy hom normal nonhard) P' M' ha' ref' i r (x i) ++ entries (allHierarchy hom normal nonhard) P' M' ha' (r k) ((y i).val k),
          Determines (allHierarchy hom normal nonhard) P' M' ha' a (.inr ⟨d,copyOwner (allHierarchy hom normal nonhard) P' M' ha' d _ hi ((y i).val j)⟩)) := by
  obtain ⟨N,haN,_,r,_,hs,ht⟩ := full_terminal_readouts P' M' ha' ref' E' homM hE i p hp hne
  refine ⟨r,hs,?_⟩
  intro x y he j k hjk d hi hr
  exact effective_determined (allHierarchy hom normal nonhard) P' M' ha' ref' E' i r (all_root_finite hom normal nonhard)
    (all_proper_finite hom normal nonhard) homM hE hs
    (terminal_effective (allHierarchy hom normal nonhard) P' M' ha' ref' E' i r p N haN ht) x y he j k hjk d hi hr

end Full
end NspFormalization.ProjectedSupportEffectiveOwners
