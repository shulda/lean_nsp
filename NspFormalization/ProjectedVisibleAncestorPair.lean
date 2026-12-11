import NspFormalization.ProjectedOrderedOwnerSupport
import NspFormalization.HierarchicalListReduction
import NspFormalization.RelativeNativeTransport

set_option maxHeartbeats 1500000

namespace NspFormalization.ProjectedVisibleAncestorPair
noncomputable section
open BinaryExtraction FinitarySiteTransport RelativeOperations RelativeNativeTransport
open AgeExtensionSchedule ActualCutForest HierarchicalCopiedAge HierarchicalRankCoverage
open ProjectedOwnerReadout ProjectedOrderedOwnerSupport Cslib.Complexity
open SafeBandProjectedAge (Scheme Copy copyLanguage copy_finite projected_finite)
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable {n : (allHierarchy hom normal nonhard).Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable (ha : ExactAge (allHierarchy hom normal nonhard) P M)
variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)

/-- The actual common-owner equality on an edge, invariant under its colour. -/
def EqualRead (d : CutIndex A) {c e : Copy P} (x : Edge M.Point c e) : Prop :=
  Read (allHierarchy hom normal nonhard) P M d ⟨c,x.1⟩ ⟨e,x.2⟩

theorem equalRead_congr (d : CutIndex A) {c e : Copy P} {x y : Edge M.Point c e}
    (h : colour M.palette x = colour M.palette y) :
    EqualRead P M d x ↔ EqualRead P M d y := by
  unfold EqualRead Read
  change (∃ a b, _ = colour M.palette x ∧ _) ↔ (∃ a b, _ = colour M.palette y ∧ _)
  rw [h]

include ha homM in
/-- The common injection preserves and reflects simultaneous equality on
    two edges, even across different copied sorts. -/
theorem equalRead_apply (d : CutIndex A) {c e : Copy P}
    (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1))
    (he : Nonempty (SafeParentChart.ParentMap d.invariant e.1))
    (f : Operation M.Point 2) (hf : ListPreserving M.palette f)
    (hi : OwnerInjective (allHierarchy hom normal nonhard) P M ha f)
    (x y : Edge M.Point c e) :
    EqualRead P M d (applyEdge f x y) ↔ EqualRead P M d x ∧ EqualRead P M d y := by
  let H := allHierarchy hom normal nonhard
  let l := copyOwner H P M ha d c hc
  let r := copyOwner H P M ha d e he
  have hr (z : Edge M.Point c e) : EqualRead P M d z ↔ l z.1 = r z.2 :=
    (owner_eq H P M ha d ⟨⟨c,z.1⟩,hc⟩ ⟨⟨e,z.2⟩,he⟩).symm
  rw [hr,hr,hr]
  change l (f c (two x.1 y.1)) = r (f e (two x.2 y.2)) ↔ _
  constructor
  · intro h
    have hl : Combines H P M ha f d (l x.1) (l y.1) (l (f c (two x.1 y.1))) :=
      ⟨c,hc,x.1,y.1,rfl,rfl,rfl⟩
    have hr' : Combines H P M ha f d (r x.2) (r y.2) (l (f c (two x.1 y.1))) :=
      ⟨e,he,x.2,y.2,rfl,rfl,h.symm⟩
    exact combines_cancel H P M ha homM f hf hi hl hr'
  · rintro ⟨hx,hy⟩
    exact copyOwner_preserved H P M ha f hf d c e hc he x.1 y.1 x.2 y.2 hx hy

local instance copiedSortFinite : Finite (Copy P) := copy_finite P
local instance copiedColourFinite (c e : Copy P) : Finite (M.palette.Colour c e) := projected_finite c.1 e.1
variable [∀ c, Countable (M.Point c)]

include ha homM in
/-- No additional nonhardness hypothesis is needed to obtain the actual
    common owner injection. -/
theorem common_injection : ∃ f : Operation M.Point 2, ListPreserving M.palette f ∧
    Canonical M.palette f ∧ OwnerInjective (allHierarchy hom normal nonhard) P M ha f :=
  full_common_owner_injection P M ha homM
    (HierarchicalListReduction.projected_nonhard (allHierarchy hom normal nonhard) P M ha)

include ha homM in
/-- Different ancestor equalities force a semilattice on the two states.
    The witness is an ambient operation, not an operation on a comparison age. -/
theorem cyclic_of_read_difference (p : Word M.palette) (t : Test p) (d : CutIndex A)
    (hc : Nonempty (SafeParentChart.ParentMap d.invariant p.s.1))
    (he : Nonempty (SafeParentChart.ParentMap d.invariant p.t.1))
    (hd : ¬ (EqualRead P M d t.first ↔ EqualRead P M d t.second)) :
    CyclicTable (unrestrictedClone M.palette) p := by
  classical
  obtain ⟨f,hf,_,hi⟩ := common_injection P M ha homM
  let K := unrestrictedClone M.palette
  have hallow : K.allowed 2 f := hf
  have hop (x y : Domain p) : EqualRead P M d (combine K p f hallow x y).val ↔
      EqualRead P M d x.val ∧ EqualRead P M d y.val :=
    (equalRead_congr P M d (combine_colour K p f hallow x y)).trans
      (equalRead_apply P M ha homM d hc he f hf hi x.val y.val)
  have hfirst (x : Domain p) (hx : state x = false) :
      EqualRead P M d x.val ↔ EqualRead P M d t.first :=
    equalRead_congr P M d ((state_false x).mp hx |>.trans t.first_colour.symm)
  have hsecond (x : Domain p) (hx : state x = true) :
      EqualRead P M d x.val ↔ EqualRead P M d t.second :=
    equalRead_congr P M d ((state_true x).mp hx |>.trans t.second_colour.symm)
  have hnot (x y : Domain p) (hne : state x ≠ state y) :
      ¬ EqualRead P M d (combine K p f hallow x y).val := by
    intro h
    obtain ⟨hx,hy⟩ := (hop x y).mp h
    apply hd
    cases hx' : state x <;> cases hy' : state y
    · exact (hne (hx'.trans hy'.symm)).elim
    · exact ⟨fun _ => (hsecond y hy').mp hy,fun _ => (hfirst x hx').mp hx⟩
    · exact ⟨fun _ => (hsecond x hx').mp hx,fun _ => (hfirst y hy').mp hy⟩
    · exact (hne (hx'.trans hy'.symm)).elim
  apply cyclic_of_mixed K p
  by_cases h : EqualRead P M d t.first
  · refine ⟨f,hallow,true,?_⟩
    intro x y hne
    cases hz : state (combine K p f hallow x y)
    · exact (hnot x y hne ((hfirst _ hz).mpr h)).elim
    · rfl
  · have h' : EqualRead P M d t.second := by
      by_contra hn
      exact hd ⟨fun h₀ => (h h₀).elim,fun h₀ => (hn h₀).elim⟩
    refine ⟨f,hallow,false,?_⟩
    intro x y hne
    cases hz : state (combine K p f hallow x y)
    · rfl
    · exact (hnot x y hne ((hsecond _ hz).mpr h')).elim

open HierarchicalProjectionReadout ProjectedComparisonMasks
open SafeBandProjectedAge (copyLabels)

include ha homM in
/-- In the absence of an ambient cyclic seed, both visible states select
    exactly the same comparison restrictions, independently of their fine lifts. -/
theorem same_classification (p : Word M.palette) (t : Test p)
    (u w : Site (allHierarchy hom normal nonhard) P p.s p.t)
    (hu : u.label = p.first) (hw : w.label = p.second)
    (hn : ¬ CyclicTable (unrestrictedClone M.palette) p)
    (k : (allHierarchy hom normal nonhard).Rank) :
    (Tied (allHierarchy hom normal nonhard) P u k ↔ Tied (allHierarchy hom normal nonhard) P w k) ∧
    (Separated (allHierarchy hom normal nonhard) P u k ↔ Separated (allHierarchy hom normal nonhard) P w k) := by
  let H := allHierarchy hom normal nonhard
  classical
  by_cases hk : Relevant H P p.s p.t k
  · have eq : H.Together k u.left u.right ↔ H.Together k w.left w.right := by
      cases k with
      | inl r =>
        exact ⟨fun _ => relevant_root_together H P hk w.left w.right,
          fun _ => relevant_root_together H P hk u.left u.right⟩
      | inr r =>
        obtain ⟨d,r⟩ := r
        have maps := relevant_maps H P hk
        have hr := relevant_parent H P hk (i := p.s) (j := p.t) (Or.inl rfl) (Or.inr rfl)
        have readu : EqualRead P M (H.rep d) t.first ↔
            H.Together (.inr ⟨d,r⟩) u.left u.right := by
          have hcol : pairProject H (copyLabels P p.s) (copyLabels P p.t) u.left u.right =
              M.colour p.s p.t t.first.1 t.first.2 :=
            (pairProject_visible H u.visible).trans (hu.trans t.first_colour.symm)
          exact (read_iff H P M (H.rep d) (p := ⟨p.s,t.first.1⟩) (q := ⟨p.t,t.first.2⟩) hcol).trans
            (hr u.left u.right).symm
        have readw : EqualRead P M (H.rep d) t.second ↔
            H.Together (.inr ⟨d,r⟩) w.left w.right := by
          have hcol : pairProject H (copyLabels P p.s) (copyLabels P p.t) w.left w.right =
              M.colour p.s p.t t.second.1 t.second.2 :=
            (pairProject_visible H w.visible).trans (hw.trans t.second_colour.symm)
          exact (read_iff H P M (H.rep d) (p := ⟨p.s,t.second.1⟩) (q := ⟨p.t,t.second.2⟩) hcol).trans
            (hr w.left w.right).symm
        have hread : EqualRead P M (H.rep d) t.first ↔ EqualRead P M (H.rep d) t.second := by
          by_contra hd
          exact hn (cyclic_of_read_difference P M ha homM p t (H.rep d) maps.1 maps.2 hd)
        exact readu.symm.trans (hread.trans readw)
    exact ⟨and_congr_right (fun _ => eq),and_congr_right (fun _ => not_congr eq)⟩
  · exact ⟨⟨fun h => (hk h.1).elim,fun h => (hk h.1).elim⟩,
      ⟨fun h => (hk h.1).elim,fun h => (hk h.1).elim⟩⟩

include ha homM in
/-- The actual comparison masks coincide, not just the parent tests on
    the two chosen witnesses. -/
theorem same_masks (p : Word M.palette) (t : Test p)
    (u w : Site (allHierarchy hom normal nonhard) P p.s p.t)
    (hu : u.label = p.first) (hw : w.label = p.second)
    (hn : ¬ CyclicTable (unrestrictedClone M.palette) p)
    (i j : Copy P) (a : M.palette.Colour i j) :
    Mask (allHierarchy hom normal nonhard) P u i j a ↔
    Mask (allHierarchy hom normal nonhard) P w i j a := by
  have h (k : (allHierarchy hom normal nonhard).Rank) := same_classification P M ha homM p t u w hu hw hn k
  constructor <;> rintro ⟨x,y,hcol,hallowed⟩
  · exact ⟨x,y,hcol,⟨fun k hk => hallowed.1 k ((h k).1.mpr hk),
      fun hne k hk => hallowed.2 hne k ((h k).2.mpr hk)⟩⟩
  · exact ⟨x,y,hcol,⟨fun k hk => hallowed.1 k ((h k).1.mp hk),
      fun hne k hk => hallowed.2 hne k ((h k).2.mp hk)⟩⟩

end
end NspFormalization.ProjectedVisibleAncestorPair
