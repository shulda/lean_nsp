import NspFormalization.ProjectedSupportPlacement

set_option maxHeartbeats 3000000

namespace NspFormalization.ProjectedSupportPinning
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge HierarchicalProjectionMatch
open ProjectedComparisonMasks SafeBandCorrespondence CutGeometry CoordinateForest OrbitAvoidance TopCuts
open HierarchicalCoordinateStatus SafeBandGeometry ProjectedOwnerReadout ProjectedMixedAlgebraicity
open ProjectedSupportPlacement
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Grouped Lift groupAssign grouped_finite converseLabel)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n) {c e : Copy P}
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)

/-- The representative fibre of an owner has the prescribed actual readout. -/
theorem represents_owner_iff (d : CutIndex A) (i : Copy P)
    (hi : Nonempty (SafeParentChart.ParentMap d.invariant i.1)) (x : M.Point i)
    (z : Owner H P M ha d) :
    Represents H P M ha (.inr ⟨d,z⟩) ⟨i,x⟩ ↔ copyOwner H P M ha d i hi x = z := by
  constructor
  · rintro ⟨q,hq,he⟩
    have eq : q = (⟨⟨i,x⟩,hi⟩ : Part H P M d) := Subtype.ext hq
    subst q
    exact he
  · intro he
    exact ⟨⟨⟨i,x⟩,hi⟩,rfl,he⟩

/-- Every retained entry is a coordinate of the same role in both sites.
    The list can contain real slots, owner slots, or no slots at all. -/
def CommonFrame (x₀ : M.Point c) (x₁ : M.Point e) (y₀ : M.Point c) (y₁ : M.Point e)
    (L : List (Entry H P M ha)) : Prop :=
  ∀ a ∈ L, (Represents H P M ha a ⟨c,x₀⟩ ∧ Represents H P M ha a ⟨c,y₀⟩) ∨
    (Represents H P M ha a ⟨e,x₁⟩ ∧ Represents H P M ha a ⟨e,y₁⟩)

theorem commonFrame_nil (x₀ : M.Point c) (x₁ : M.Point e) (y₀ : M.Point c) (y₁ : M.Point e) :
    CommonFrame H P M ha x₀ x₁ y₀ y₁ [] := by
  intro a h
  simp at h

theorem commonFrame_append {x₀ : M.Point c} {x₁ : M.Point e} {y₀ : M.Point c} {y₁ : M.Point e}
    {L K : List (Entry H P M ha)} (hL : CommonFrame H P M ha x₀ x₁ y₀ y₁ L)
    (hK : CommonFrame H P M ha x₀ x₁ y₀ y₁ K) :
    CommonFrame H P M ha x₀ x₁ y₀ y₁ (L ++ K) := by
  intro a h
  rcases List.mem_append.mp h with h | h
  · exact hL a h
  · exact hK a h

theorem commonFrame_left_real {x₀ y₀ : M.Point c} (he : x₀ = y₀) (x₁ y₁ : M.Point e) :
    CommonFrame H P M ha x₀ x₁ y₀ y₁ [.inl ⟨c,x₀⟩] := by
  intro a h
  have eq := List.mem_singleton.mp h
  subst a
  exact Or.inl ⟨rfl,congrArg (Sigma.mk c) he.symm⟩

theorem commonFrame_right_real {x₁ y₁ : M.Point e} (he : x₁ = y₁) (x₀ y₀ : M.Point c) :
    CommonFrame H P M ha x₀ x₁ y₀ y₁ [.inl ⟨e,x₁⟩] := by
  intro a h
  have eq := List.mem_singleton.mp h
  subst a
  exact Or.inr ⟨rfl,congrArg (Sigma.mk e) he.symm⟩

theorem commonFrame_left_owner (d : CutIndex A) (hd : Nonempty (SafeParentChart.ParentMap d.invariant c.1))
    {x₀ y₀ : M.Point c} (he : copyOwner H P M ha d c hd x₀ = copyOwner H P M ha d c hd y₀)
    (x₁ y₁ : M.Point e) :
    CommonFrame H P M ha x₀ x₁ y₀ y₁ [.inr ⟨d,copyOwner H P M ha d c hd x₀⟩] := by
  intro a h
  have eq := List.mem_singleton.mp h
  subst a
  exact Or.inl ⟨(represents_owner_iff H P M ha d c hd x₀ _).mpr rfl,
    (represents_owner_iff H P M ha d c hd y₀ _).mpr he.symm⟩

theorem commonFrame_right_owner (d : CutIndex A) (hd : Nonempty (SafeParentChart.ParentMap d.invariant e.1))
    {x₁ y₁ : M.Point e} (he : copyOwner H P M ha d e hd x₁ = copyOwner H P M ha d e hd y₁)
    (x₀ y₀ : M.Point c) :
    CommonFrame H P M ha x₀ x₁ y₀ y₁ [.inr ⟨d,copyOwner H P M ha d e hd x₁⟩] := by
  intro a h
  have eq := List.mem_singleton.mp h
  subst a
  exact Or.inr ⟨(represents_owner_iff H P M ha d e hd x₁ _).mpr rfl,
    (represents_owner_iff H P M ha d e hd y₁ _).mpr he.symm⟩

section Separated
variable (p : Site H P c e)
variable {d : CutIndex.Kind A} {l : H.ProperType d} (hl : Separated H P p (.inr ⟨d,l⟩))

noncomputable abbrev leftParent : M.Point c → Owner H P M ha (H.rep d) :=
  copyOwner H P M ha (H.rep d) c (relevant_maps H P hl.1).1

noncomputable abbrev rightParent : M.Point e → Owner H P M ha (H.rep d) :=
  copyOwner H P M ha (H.rep d) e (relevant_maps H P hl.1).2

/-- Separation within a site is automatic from its actual visible label. -/
theorem site_separated {x₀ : M.Point c} {x₁ : M.Point e}
    (hlabel : M.colour c e x₀ x₁ = p.label) :
    leftParent H P M ha p hl x₀ ≠ rightParent H P M ha p hl x₁ := by
  obtain ⟨a,b,_,_,he⟩ := actual_pair H P M ha x₀ x₁
  have hp := pairProject_visible H p.visible
  have ht := (pairProject_status H ((he.trans hlabel).trans hp.symm) (.inr ⟨d,l⟩)).1
  intro eq
  apply hl.2
  apply ht.mp
  apply (relevant_parent H P hl.1 (i := c) (j := e) (Or.inl rfl) (Or.inr rfl) a b).mpr
  apply (same_parent_iff H P (H.rep d) (relevant_maps H P hl.1).1 (relevant_maps H P hl.1).2 a b).mpr
  exact (copyOwner_lift_iff H P M ha (relevant_maps H P hl.1).1.some (relevant_maps H P hl.1).2.some x₀ x₁ he).mp eq

/-- A common frame cannot pin a moving endpoint to the opposite old role.
    If a pin is read from the same role, the old endpoint has that same
    parent. If read from the other role, the moving site's internal
    separation would already be violated. -/
theorem shared_frame_pinning (x₀ : M.Point c) (x₁ : M.Point e) (y₀ : M.Point c) (y₁ : M.Point e)
    (hx : M.colour c e x₀ x₁ = p.label) (hy : M.colour c e y₀ y₁ = p.label)
    (L : List (Entry H P M ha)) (hL : CommonFrame H P M ha x₀ x₁ y₀ y₁ L) :
    ∀ pair ∈ crossRequests H P p M ha hl x₀ x₁ y₀ y₁,
      (∃ a ∈ L, Determines H P M ha a (.inr ⟨H.rep d,pair.1⟩)) → pair.1 ≠ pair.2 := by
  let F := leftParent H P M ha p hl
  let G := rightParent H P M ha p hl
  have hx' : F x₀ ≠ G x₁ := site_separated H P M ha p hl hx
  have hy' : F y₀ ≠ G y₁ := site_separated H P M ha p hl hy
  have repL (a : Entry H P M ha) (z : Owner H P M ha (H.rep d)) (x : M.Point c)
      (hr : Represents H P M ha a ⟨c,x⟩) (hd : Determines H P M ha a (.inr ⟨H.rep d,z⟩)) : F x = z :=
    (represents_owner_iff H P M ha (H.rep d) c (relevant_maps H P hl.1).1 x z).mp (hd _ hr)
  have repR (a : Entry H P M ha) (z : Owner H P M ha (H.rep d)) (x : M.Point e)
      (hr : Represents H P M ha a ⟨e,x⟩) (hd : Determines H P M ha a (.inr ⟨H.rep d,z⟩)) : G x = z :=
    (represents_owner_iff H P M ha (H.rep d) e (relevant_maps H P hl.1).2 x z).mp (hd _ hr)
  intro pair hpair ⟨a,ha',hd⟩
  change pair ∈ [(F y₀,G x₁),(G y₁,F x₀)] at hpair
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hpair
  rcases hpair with rfl | rfl
  · rcases hL a ha' with ⟨hax,_⟩ | ⟨_,hay⟩
    · exact fun he => hx' ((repL a _ x₀ hax hd).trans he)
    · exact fun _ => hy' (repR a _ y₁ hay hd).symm
  · rcases hL a ha' with ⟨_,hay⟩ | ⟨hax,_⟩
    · exact fun _ => hy' (repL a _ y₀ hay hd)
    · exact fun he => hx' (he.symm.trans (repR a _ x₁ hax hd).symm)

variable (hroot : Finite H.RootType) (hproper : ∀ b, Finite (H.ProperType b))
variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)

include hl hroot hproper homM in
/-- The no-conflict comparison witness over actual common coordinates;
    pinning is derived, not a hypothesis of the placement step. -/
theorem repair_shared_comparison_pair (hne : c ≠ e)
    (hmax : ∀ f (r : H.ProperType f), Separated H P p (.inr ⟨f,r⟩) → f ≤ d)
    (x₀ : M.Point c) (x₁ : M.Point e) (y₀ : M.Point c) (y₁ : M.Point e)
    (hx : M.colour c e x₀ x₁ = p.label) (hy : M.colour c e y₀ y₁ = p.label)
    (L : List (Entry H P M ha)) (hL : CommonFrame H P M ha x₀ x₁ y₀ y₁ L)
    (hsafe : ∀ k, Tied H P p k →
      ¬ StrictRead H P M k y₀ x₀ ∧ ¬ StrictRead H P M k y₀ x₁ ∧
      ¬ StrictRead H P M k y₁ x₀ ∧ ¬ StrictRead H P M k y₁ x₁) :
    ∃ g : Relabelling M.palette, (fixMixed H P M ha L).mem g ∧
      Mask H P p c c (M.colour c c (g.forward c y₀) x₀) ∧
      Mask H P p c e (M.colour c e (g.forward c y₀) x₁) ∧
      Mask H P p c e (M.colour c e x₀ (g.forward e y₁)) ∧
      Mask H P p e e (M.colour e e (g.forward e y₁) x₁) :=
  repair_comparison_pair H P p M ha hroot hproper homM hne hl hmax x₀ x₁ y₀ y₁ L hsafe
    (shared_frame_pinning H P M ha p hl x₀ x₁ y₀ y₁ hx hy L hL)

/-- A retained frame can also include coordinates which are not common to
    the two sites. Each entry must still be a genuine readout of one role. -/
structure RoleFrame (x₀ : M.Point c) (x₁ : M.Point e) where
  left : List (Entry H P M ha)
  right : List (Entry H P M ha)
  left_rep : ∀ a ∈ left, Represents H P M ha a ⟨c,x₀⟩
  right_rep : ∀ a ∈ right, Represents H P M ha a ⟨e,x₁⟩

def RoleFrame.entries {x₀ : M.Point c} {x₁ : M.Point e}
    (L : RoleFrame H P M ha x₀ x₁) : List (Entry H P M ha) := L.left ++ L.right

/-- The two sites agree on a retained left slot (or have omitted that slot).
    Both lists of left readouts are represented by both left endpoints. -/
def LeftShared {x₀ y₀ : M.Point c} {x₁ y₁ : M.Point e}
    (L : RoleFrame H P M ha x₀ x₁) (K : RoleFrame H P M ha y₀ y₁) : Prop :=
  (∀ a ∈ L.left, Represents H P M ha a ⟨c,y₀⟩) ∧
  (∀ a ∈ K.left, Represents H P M ha a ⟨c,x₀⟩)

def RightShared {x₀ y₀ : M.Point c} {x₁ y₁ : M.Point e}
    (L : RoleFrame H P M ha x₀ x₁) (K : RoleFrame H P M ha y₀ y₁) : Prop :=
  (∀ a ∈ L.right, Represents H P M ha a ⟨e,y₁⟩) ∧
  (∀ a ∈ K.right, Represents H P M ha a ⟨e,x₁⟩)

/-- The parent is pinned by a retained mixed entry, as in mixed algebraicity. -/
def Pinned (L : List (Entry H P M ha)) (z : Owner H P M ha (H.rep d)) : Prop :=
  ∃ a ∈ L, Determines H P M ha a (.inr ⟨H.rep d,z⟩)

/-- A pinned left parent of a separated site must be pinned by its left
    list; any entry represented by the right endpoint determines no such
    left parent. -/
theorem pinned_left_role {x₀ : M.Point c} {x₁ : M.Point e}
    (hx : M.colour c e x₀ x₁ = p.label) (L : RoleFrame H P M ha x₀ x₁)
    (hp : Pinned H P M ha L.entries (leftParent H P M ha p hl x₀)) :
    ∃ a ∈ L.left, Determines H P M ha a (.inr ⟨H.rep d,leftParent H P M ha p hl x₀⟩) := by
  obtain ⟨a,ha',hd⟩ := hp
  rcases List.mem_append.mp ha' with h | h
  · exact ⟨a,h,hd⟩
  · exfalso
    exact site_separated H P M ha p hl hx
      ((represents_owner_iff H P M ha (H.rep d) e (relevant_maps H P hl.1).2 x₁ _).mp
        (hd _ (L.right_rep a h))).symm

theorem pinned_right_role {x₀ : M.Point c} {x₁ : M.Point e}
    (hx : M.colour c e x₀ x₁ = p.label) (L : RoleFrame H P M ha x₀ x₁)
    (hp : Pinned H P M ha L.entries (rightParent H P M ha p hl x₁)) :
    ∃ a ∈ L.right, Determines H P M ha a (.inr ⟨H.rep d,rightParent H P M ha p hl x₁⟩) := by
  obtain ⟨a,ha',hd⟩ := hp
  rcases List.mem_append.mp ha' with h | h
  · exfalso
    exact site_separated H P M ha p hl hx
      ((represents_owner_iff H P M ha (H.rep d) c (relevant_maps H P hl.1).1 x₀ _).mp
        (hd _ (L.left_rep a h)))
  · exact ⟨a,h,hd⟩

/-- Across a proposed single-slot descent, opposite pinned parents cannot
    coincide. It is enough that one role's retained readouts agree; the
    other role is allowed to change, and either role may be omitted. -/
theorem opposite_pins_separated {x₀ y₀ : M.Point c} {x₁ y₁ : M.Point e}
    (hx : M.colour c e x₀ x₁ = p.label) (hy : M.colour c e y₀ y₁ = p.label)
    (L : RoleFrame H P M ha x₀ x₁) (K : RoleFrame H P M ha y₀ y₁)
    (hshare : LeftShared H P M ha L K ∨ RightShared H P M ha L K) :
    (Pinned H P M ha L.entries (leftParent H P M ha p hl x₀) →
      Pinned H P M ha K.entries (rightParent H P M ha p hl y₁) →
      leftParent H P M ha p hl x₀ ≠ rightParent H P M ha p hl y₁) ∧
    (Pinned H P M ha L.entries (rightParent H P M ha p hl x₁) →
      Pinned H P M ha K.entries (leftParent H P M ha p hl y₀) →
      rightParent H P M ha p hl x₁ ≠ leftParent H P M ha p hl y₀) := by
  constructor
  · intro hL hK he
    rcases hshare with h | h
    · obtain ⟨a,ha',hd⟩ := pinned_left_role H P M ha p hl hx L hL
      have hy' := (represents_owner_iff H P M ha (H.rep d) c (relevant_maps H P hl.1).1 y₀ _).mp
        (hd _ (h.1 a ha'))
      exact site_separated H P M ha p hl hy (hy'.trans he)
    · obtain ⟨a,ha',hd⟩ := pinned_right_role H P M ha p hl hy K hK
      have hx' := (represents_owner_iff H P M ha (H.rep d) e (relevant_maps H P hl.1).2 x₁ _).mp
        (hd _ (h.2 a ha'))
      exact site_separated H P M ha p hl hx (he.trans hx'.symm)
  · intro hL hK he
    rcases hshare with h | h
    · obtain ⟨a,ha',hd⟩ := pinned_left_role H P M ha p hl hy K hK
      have hx' := (represents_owner_iff H P M ha (H.rep d) c (relevant_maps H P hl.1).1 x₀ _).mp
        (hd _ (h.2 a ha'))
      exact site_separated H P M ha p hl hx (hx'.trans he.symm)
    · obtain ⟨a,ha',hd⟩ := pinned_right_role H P M ha p hl hx L hL
      have hy' := (represents_owner_iff H P M ha (H.rep d) e (relevant_maps H P hl.1).2 y₁ _).mp
        (hd _ (h.1 a ha'))
      exact site_separated H P M ha p hl hy (he.symm.trans hy'.symm)

include hl hroot hproper homM in
/-- Move both sites independently while preserving *all* currently retained
    real and owner values. First avoid the other site's pinned parents,
    then move the other site away from both new parents. The non-conflict
    hypothesis is preserved by the two actual moves on tied child values. -/
theorem repair_two_frames (hne : c ≠ e)
    (hmax : ∀ f (r : H.ProperType f), Separated H P p (.inr ⟨f,r⟩) → f ≤ d)
    (x₀ : M.Point c) (x₁ : M.Point e) (y₀ : M.Point c) (y₁ : M.Point e)
    (hx : M.colour c e x₀ x₁ = p.label) (hy : M.colour c e y₀ y₁ = p.label)
    (L : RoleFrame H P M ha x₀ x₁) (K : RoleFrame H P M ha y₀ y₁)
    (hshare : LeftShared H P M ha L K ∨ RightShared H P M ha L K)
    (hsafe : ∀ k, Tied H P p k →
      ¬ StrictRead H P M k y₀ x₀ ∧ ¬ StrictRead H P M k y₀ x₁ ∧
      ¬ StrictRead H P M k y₁ x₀ ∧ ¬ StrictRead H P M k y₁ x₁) :
    ∃ g h : Relabelling M.palette, (fixMixed H P M ha L.entries).mem g ∧
      (fixMixed H P M ha K.entries).mem h ∧
      Mask H P p c c (M.colour c c (h.forward c y₀) (g.forward c x₀)) ∧
      Mask H P p c e (M.colour c e (h.forward c y₀) (g.forward e x₁)) ∧
      Mask H P p c e (M.colour c e (g.forward c x₀) (h.forward e y₁)) ∧
      Mask H P p e e (M.colour e e (h.forward e y₁) (g.forward e x₁)) := by
  classical
  let F := leftParent H P M ha p hl
  let G := rightParent H P M ha p hl
  let requests := ([(F x₀,G y₁),(G x₁,F y₀)] : List (_ × _)).filter
    (fun pair => decide (Pinned H P M ha K.entries pair.2))
  have hp := opposite_pins_separated H P M ha p hl hx hy L K hshare
  obtain ⟨g,hg,hav,hs⟩ := avoid_separated_pinned H P p M ha hroot hproper homM x₀ x₁ hl L.entries requests (by
    intro pair hpair hpin
    have hk := of_decide_eq_true (List.mem_filter.mp hpair).2
    have he := (List.mem_filter.mp hpair).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact hp.1 hpin hk
    · exact hp.2 hpin hk)
  have hfixed : ∀ pair ∈ crossRequests H P p M ha hl (g.forward c x₀) (g.forward e x₁) y₀ y₁,
      Pinned H P M ha K.entries pair.1 → pair.1 ≠ pair.2 := by
    intro pair hpair hpin
    change pair ∈ [(F y₀,G (g.forward e x₁)),(G y₁,F (g.forward c x₀))] at hpair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hpair
    rcases hpair with rfl | rfl
    · have hmem : (G x₁,F y₀) ∈ requests := List.mem_filter.mpr ⟨by simp,decide_eq_true hpin⟩
      have hn := hav _ hmem
      exact fun he => hn (((copyOwner H P M ha (H.rep d) e (relevant_maps H P hl.1).2).equivariant g x₁).symm.trans he.symm)
    · have hmem : (F x₀,G y₁) ∈ requests := List.mem_filter.mpr ⟨by simp,decide_eq_true hpin⟩
      have hn := hav _ hmem
      exact fun he => hn (((copyOwner H P M ha (H.rep d) c (relevant_maps H P hl.1).1).equivariant g x₀).symm.trans he.symm)
  have hs' : ∀ k, Tied H P p k →
      ¬ StrictRead H P M k y₀ (g.forward c x₀) ∧ ¬ StrictRead H P M k y₀ (g.forward e x₁) ∧
      ¬ StrictRead H P M k y₁ (g.forward c x₀) ∧ ¬ StrictRead H P M k y₁ (g.forward e x₁) := by
    intro k hk
    have h₀ := hs k hk c y₀
    have h₁ := hs k hk e y₁
    have sw {i j : Copy P} (a : M.Point i) (b : M.Point j) := strictRead_swap H P M ha (k := k) a b
    exact ⟨fun h => (hsafe k hk).1 ((sw _ _).mp (h₀.1.mp ((sw _ _).mp h))),
      fun h => (hsafe k hk).2.1 ((sw _ _).mp (h₀.2.mp ((sw _ _).mp h))),
      fun h => (hsafe k hk).2.2.1 ((sw _ _).mp (h₁.1.mp ((sw _ _).mp h))),
      fun h => (hsafe k hk).2.2.2 ((sw _ _).mp (h₁.2.mp ((sw _ _).mp h)))⟩
  obtain ⟨h,hh,hm⟩ := repair_comparison_pair H P p M ha hroot hproper homM hne hl hmax
    (g.forward c x₀) (g.forward e x₁) y₀ y₁ K.entries hs' hfixed
  exact ⟨g,h,hg,hh,hm⟩

end Separated
end NspFormalization.ProjectedSupportPinning
