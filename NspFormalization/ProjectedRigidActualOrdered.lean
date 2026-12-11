import NspFormalization.ProjectedFinePhaseTransfer
import NspFormalization.ProjectedBottomSites
import NspFormalization.ProjectedOrderedOwnerSupport

set_option maxHeartbeats 2000000

namespace NspFormalization.ProjectedRigidActualOrdered
noncomputable section
open AgeExtensionSchedule BinaryExtraction FinitaryImplications FinitarySiteTransport
open RelativeOperations RelativeNativeTransport
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels copy_finite projected_finite)
universe v z
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
section Kernel
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry Cslib.Complexity
open HierarchicalCopiedAge HierarchicalRankCoverage HierarchicalProjectionReadout
open ProjectedSupportComparisonWitness ProjectedSupportDescent ProjectedProductFixer
open ProjectedSupportProduct ProjectedOwnerOnlySupport ProjectedOrderedOwnerSupport
open ProjectedBottomSites ProjectedCanonicalSupport ProjectedSupportEffectiveOwners
open ProjectedOwnerReadout ProjectedMixedAlgebraicity
open NativeInactiveSites NativeBottomFamily FinitaryOwnerTransport
open SiteCyclicDiagram
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable {n : (allHierarchy hom normal nonhard).Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable (ha : ExactAge (allHierarchy hom normal nonhard) P M)
variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)
local instance sortFinite : Finite (Copy P) := copy_finite P
local instance colourFinite (c e : Copy P) : Finite (M.palette.Colour c e) := projected_finite c.1 e.1
variable [∀ c, Countable (M.Point c)]
local notation "H" => allHierarchy hom normal nonhard

include ha homM in
theorem copied_inactive (p : Word M.palette) (hp : Nonempty (Test p))
    (hs : Infinite (X p.s.1)) (ht : Infinite (X p.t.1))
    (hn : ¬ CyclicTable (unrestrictedClone M.palette) p) :
    Inactive (fun c => chooseData c homM (HierarchicalListReduction.projected_nonhard H P M ha)) p.first ∧
      Inactive (fun c => chooseData c homM (HierarchicalListReduction.projected_nonhard H P M ha)) p.second := by
  have hsi : Infinite (M.Point p.s) := not_finite_iff_infinite.mp
    (fun hf => hs.not_finite ((ProjectedVisibleBottomActivity.finite_iff H P M ha p.s).mpr hf))
  have hti : Infinite (M.Point p.t) := not_finite_iff_infinite.mp
    (fun hf => ht.not_finite ((ProjectedVisibleBottomActivity.finite_iff H P M ha p.t).mpr hf))
  by_contra hb
  apply hn
  apply ProjectedPacketUniformMinority.cyclic_of_active P M ha homM p hp hsi hti
  exact not_and_or.mp hb

/-- The selected bottom projection for the actual rigid word, before passing
    to its largest state-preserving equivalence. -/
def rigidProjection (p : Word M.palette) (hp : Nonempty (Test p))
    (hs : Infinite (X p.s.1)) (ht : Infinite (X p.t.1))
    (hn : ¬ CyclicTable (unrestrictedClone M.palette) p) : Projection p :=
  NativeInactiveSites.projection (fun c => chooseData c homM
    (HierarchicalListReduction.projected_nonhard H P M ha)) p
    (copied_inactive P M ha homM p hp hs ht hn).1 (copied_inactive P M ha homM p hp hs ht hn).2

include ha homM in
omit [∀ c, Countable (M.Point c)] in
/-- The literal bottom slot of the owner geometry is exactly the bottom
    quotient used by the ambient transport kernel. -/
theorem bottom_agrees_selected (c : Copy P) (hi : Infinite (X c.1)) (x y : M.Point c) :
    agrees H P M ha (bottomSlot H P c) x y ↔
    (chooseData c homM (HierarchicalListReduction.projected_nonhard H P M ha)).cut.r x y := by
  obtain ⟨a,b,_,_,he⟩ := ProjectedComparisonMasks.actual_pair H P M ha x y
  have hb := ProjectedCommonBottomLift.bottom_read H P M ha (chooseData c.1 hom nonhard) hi he
  have hs := ProjectedVisibleBottomActivity.selected_read H P M ha c homM
    (HierarchicalListReduction.projected_nonhard H P M ha) he
  simpa [bottomSlot,hi,agrees,bottomOwner] using hb.trans hs.symm


variable (p : Word M.palette) (hp : Nonempty (Test p))
variable (hs : Infinite (X p.s.1)) (ht : Infinite (X p.t.1))
variable (hn : ¬ CyclicTable (unrestrictedClone M.palette) p)

include ha homM hp hs ht hn in
/-- The actual two-endpoint projection is contained in the largest
    state-preserving equivalence of the full ambient clone. -/
theorem bottom_le_kernel (x y : Domain p)
    (hx : agrees H P M ha (bottomSlot H P p.s) x.val.1 y.val.1)
    (hy : agrees H P M ha (bottomSlot H P p.t) x.val.2 y.val.2) :
    (kernel (unrestrictedClone M.palette) p).r x y := by
  let Q := rigidProjection P M ha homM p hp hs ht hn
  apply TransportQuotient.le_largest (Q.site_eligible (unrestrictedClone M.palette))
  exact ⟨(bottom_agrees_selected P M ha homM p.s hs _ _).mp hx,
    (bottom_agrees_selected P M ha homM p.t ht _ _).mp hy⟩

variable {I : Type z} [Finite I] [DecidableEq I]
variable (hv : (∃ a : A.Colour p.s.1 p.t.1, p.first = Sum.inl a) ∧
    (∃ b : A.Colour p.s.1 p.t.1, p.second = Sum.inl b))
variable (ref : I → Site M.Point (roles (allHierarchy hom normal nonhard) P p.s p.t))
variable (href : ∀ i, SiteCyclicDiagram.Read M.palette (ref i) (ref i) false true = p.first ∨
    SiteCyclicDiagram.Read M.palette (ref i) (ref i) false true = p.second)

include ha homM hp hs ht hn hv href in
/-- The ordered owner theorem applies to each literal factor of a product
    of the two rigid visible states, without assumed fine inactivity. -/
theorem rigid_ordered_kernel (hne : p.s ≠ p.t)
    (E : Setoid (ProductSites H P M ref))
    (hE : FineTableAffineFibres.Invariant (productSiteAction H P M ref).act E)
    (hbottom : ∀ (i : I) (b : ProductSites H P M ref) (u w : ProjectedSupportProduct.Sites H P M ref i),
      same H P M ha (bottomReads H P (roles H P p.s p.t)) u.val w.val → (slice E i b).r u w)
    (hpres : ∀ (f : Operation M.Point 2) (hf : ListPreserving M.palette f), ∀ a b x y, E.r a b → E.r x y →
      E.r (productCombine H P M ref f hf a x) (productCombine H P M ref f hf b y)) :
    ∃ r : I → Reads H P (roles H P p.s p.t),
      (∀ i j, r i j ≠ .real) ∧
      (∀ i x, Irredundant H P M ha ref i (r i) x) ∧
      (∀ x y : ProductSites H P M ref, E.r x y ↔ ∀ i, same H P M ha (r i) (x i).val (y i).val) := by
  classical
  obtain ⟨t⟩ := hp
  obtain ⟨a,ha'⟩ := hv.1
  obtain ⟨b,hb'⟩ := hv.2
  obtain ⟨u,hu⟩ := ProjectedComparisonMasks.site_of_label H P M ha t.first.1 t.first.2 (t.first_colour.trans ha')
  obtain ⟨w,hw⟩ := ProjectedComparisonMasks.site_of_label H P M ha t.second.1 t.second.2 (t.second_colour.trans hb')
  have hu' := hu.trans ha'.symm
  have hw' := hw.trans hb'.symm
  have hi := ProjectedFinePhaseTransfer.rigid_fine_inactive P M ha homM p ⟨t⟩ u w hu' hw' hs ht hn
  let q (i : I) := if SiteCyclicDiagram.Read M.palette (ref i) (ref i) false true = p.first then u else w
  have hq (i : I) : SiteCyclicDiagram.Read M.palette (ref i) (ref i) false true = (q i).label := by
    dsimp only [q]
    split
    · rename_i h
      exact h.trans hu'.symm
    · rename_i h
      exact ((href i).resolve_left h).trans hw'.symm
  have hin (i : I) : Inactive (fun s => chooseData s hom nonhard)
      (A.colour p.s.1 p.t.1 (q i).left (q i).right) := by
    have he : q i = u ∨ q i = w := by
      dsimp only [q]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases he with h | h
    · rw [h]; exact hi.1
    · rw [h]; exact hi.2
  obtain ⟨f,hf,_,hi'⟩ := ProjectedVisibleAncestorPair.common_injection P M ha homM
  exact full_ordered_owner_kernel P M ha ref E homM hE q hq (fun _ => hne) hin hbottom f hf hi' (hpres f hf)

section Single
variable (u : Site M.Point (roles (allHierarchy hom normal nonhard) P p.s p.t))
variable (hu : SiteCyclicDiagram.Read M.palette u u false true = p.first ∨
    SiteCyclicDiagram.Read M.palette u u false true = p.second)

/-- The two real occurrences of a fixed state determine an actual point of
    the two-state transport domain. -/
def toDomain (x : NativeSiteRecurrence.FixedSite M.palette u) : Domain p :=
  ⟨(x.val false,x.val true), by
    change M.colour p.s p.t (x.val false) (x.val true) = p.first ∨ _
    rcases hu with h | h
    · exact Or.inl ((x.property false true).trans h)
    · exact Or.inr ((x.property false true).trans h)⟩

omit [∀ c, Countable (M.Point c)] in
/-- Fixed-site action is the restriction of the unrestricted transport action. -/
theorem toDomain_act (g : Relabelling M.palette) (x : NativeSiteRecurrence.FixedSite M.palette u) :
    toDomain P M p u hu (NativeSiteRecurrence.act g x) =
      FinitarySiteTransport.act (unrestrictedClone M.palette) p ⟨g,trivial⟩ (toDomain P M p u hu x) := rfl

-- Use one literal factor, not a separately postulated equivalence.
local notation "R" => (fun _ : Unit => u)
local notation "D" => (ProductSites H P M R)
local notation "K" => (unrestrictedClone M.palette)

def actualKernel : Setoid D := Setoid.comap (fun x => toDomain P M p u hu (x ())) (kernel K p)

include ha homM hp hs ht hn in
/-- The largest state-preserving equivalence of the ambient clone has an
    ordered, owner-only kernel on each actual rigid visible orbit. -/
theorem actual_ordered_kernel (hne : p.s ≠ p.t)
    (hv' : (∃ a : A.Colour p.s.1 p.t.1, p.first = Sum.inl a) ∧
      (∃ b : A.Colour p.s.1 p.t.1, p.second = Sum.inl b)) :
    ∃ r : Reads H P (roles H P p.s p.t),
      (∀ j, r j ≠ .real) ∧
      (∀ x : NativeSiteRecurrence.FixedSite M.palette u, Irredundant H P M ha R () r x) ∧
      (∀ x y : NativeSiteRecurrence.FixedSite M.palette u,
        (kernel K p).r (toDomain P M p u hu x) (toDomain P M p u hu y) ↔
        same H P M ha r x.val y.val) := by
  let E := actualKernel P M p u hu
  have hE : FineTableAffineFibres.Invariant (productSiteAction H P M R).act E := by
    intro g x y h
    change (kernel K p).r (toDomain P M p u hu (x ())) (toDomain P M p u hu (y ())) at h
    change (kernel K p).r (toDomain P M p u hu (NativeSiteRecurrence.act (g ()) (x ())))
      (toDomain P M p u hu (NativeSiteRecurrence.act (g ()) (y ())))
    rw [toDomain_act,toDomain_act]
    exact (TransportQuotient.largest_eligible (act := FinitarySiteTransport.act K p)
      (ops := FinitarySiteTransport.ops K p) (s := state)).invariant _ _ _ h
  have hb (i : Unit) (b : D) (x y : ProjectedSupportProduct.Sites H P M R i)
      (h : same H P M ha (bottomReads H P (roles H P p.s p.t)) x.val y.val) : (slice E i b).r x y := by
    cases i
    change (kernel K p).r (toDomain P M p u hu ((Function.update b () x) ()))
      (toDomain P M p u hu ((Function.update b () y) ()))
    simp only [Function.update_self]
    exact bottom_le_kernel P M ha homM p hp hs ht hn _ _ (h false) (h true)
  have hc (f : Operation M.Point 2) (hf : ListPreserving M.palette f) (a b x y : D)
      (hab : E.r a b) (hxy : E.r x y) :
      E.r (productCombine H P M R f hf a x) (productCombine H P M R f hf b y) := by
    change (kernel K p).r (toDomain P M p u hu (a ())) (toDomain P M p u hu (b ())) at hab
    change (kernel K p).r (toDomain P M p u hu (x ())) (toDomain P M p u hu (y ())) at hxy
    have he (z w : D) : toDomain P M p u hu ((productCombine H P M R f hf z w) ()) =
        FinitarySiteTransport.op K p f hf (two (toDomain P M p u hu (z ())) (toDomain P M p u hu (w ()))) := by
      apply Subtype.ext
      apply Prod.ext <;> apply congrArg (f _) <;> funext i <;> rcases fin2_cases i with rfl | rfl <;> rfl
    change (kernel K p).r (toDomain P M p u hu ((productCombine H P M R f hf a x) ()))
      (toDomain P M p u hu ((productCombine H P M R f hf b y) ()))
    rw [he a x,he b y]
    apply (TransportQuotient.largest_eligible (act := FinitarySiteTransport.act K p)
      (ops := FinitarySiteTransport.ops K p) (s := state)).preserved 2 (FinitarySiteTransport.op K p f hf) ⟨f,hf,rfl⟩
    intro i
    rcases fin2_cases i with rfl | rfl
    · simp only [two_zero]
      exact hab
    · simp only [two_one]
      exact hxy
  obtain ⟨r,hr,hir,hker⟩ := rigid_ordered_kernel P M ha homM p hp hs ht hn hv' R (fun _ => hu) hne E hE hb hc
  refine ⟨r (),hr (),hir (),?_⟩
  intro x y
  have h := hker (fun _ => x) (fun _ => y)
  exact ⟨fun he => (h.mp he) (),fun he => h.mpr (fun _ => he)⟩

end Single

end Kernel
end
end NspFormalization.ProjectedRigidActualOrdered
