import NspFormalization.ProjectedRigidActualOrdered
import NspFormalization.ProjectedSiteReturnTied
import NspFormalization.InactiveNativeTransport

set_option maxHeartbeats 2000000

namespace NspFormalization.ProjectedRigidActualTransport
noncomputable section
open AgeExtensionSchedule BinaryExtraction FinitaryImplications FinitarySiteTransport
open RelativeOperations RelativeNativeTransport FinitaryOwnerTransport
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry Cslib.Complexity
open HierarchicalCopiedAge HierarchicalRankCoverage
open ProjectedSupportComparisonWitness ProjectedSupportDescent ProjectedSupportOwnerAncestry
open ProjectedOwnerOnlySupport ProjectedMixedAlgebraicity ProjectedOwnerReadout
open ProjectedRigidActualOrdered NativeSiteRecurrence SiteCyclicDiagram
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
local notation "H" => allHierarchy hom normal nonhard
local notation "K" => unrestrictedClone M.palette
local instance sortFinite : Finite (Copy P) := copy_finite P
local instance colourFinite (c e : Copy P) : Finite (M.palette.Colour c e) := projected_finite c.1 e.1
variable (p : Word M.palette)
variable (hv : (∃ a : A.Colour p.s.1 p.t.1, p.first = Sum.inl a) ∧
    (∃ b : A.Colour p.s.1 p.t.1, p.second = Sum.inl b))

/-- Read the two actual edge endpoints in their literal roles. -/
def asSite (e : Edge M.Point p.s p.t) : Site M.Point (roles H P p.s p.t) := fun j => by
  cases j
  · exact e.1
  · exact e.2

/-- A state orbit is precisely the fixed internal two-role diagram. -/
theorem same_record (x y : Edge M.Point p.s p.t) (h : colour M.palette x = colour M.palette y) :
    ∀ a b, SiteCyclicDiagram.Read M.palette (asSite P M p x) (asSite P M p x) a b =
      SiteCyclicDiagram.Read M.palette (asSite P M p y) (asSite P M p y) a b := by
  intro a b
  cases a <;> cases b
  · exact ((M.palette.identity_iff _ _ _).mpr rfl).trans ((M.palette.identity_iff _ _ _).mpr rfl).symm
  · exact h
  · exact (M.palette.colour_converse _ _ _ _).trans
      ((congrArg (M.palette.converse _ _) h).trans (M.palette.colour_converse _ _ _ _).symm)
  · exact ((M.palette.identity_iff _ _ _).mpr rfl).trans ((M.palette.identity_iff _ _ _).mpr rfl).symm

include ha homM hv in
/-- The statewise return is in the actual full ambient action. No recurrence
    of hidden mixed states, or of a separately assumed comparison clone, is used. -/
theorem visible_recurrent : FinitarySiteTransport.Recurrent K p := by
  intro x y he
  let u := asSite P M p x.val
  let a : FixedSite M.palette u := ⟨u,fun _ _ => rfl⟩
  let b : FixedSite M.palette u := ⟨asSite P M p y.val,same_record P M p y.val x.val ((state_eq x y).mp he).symm⟩
  have hvis : ∃ c : A.Colour p.s.1 p.t.1, SiteCyclicDiagram.Read M.palette u u false true = Sum.inl c := by
    change ∃ c : A.Colour p.s.1 p.t.1, colour M.palette x.val = Sum.inl c
    rcases x.property with h | h
    · obtain ⟨c,hc⟩ := hv.1
      exact ⟨c,h.trans hc⟩
    · obtain ⟨c,hc⟩ := hv.2
      exact ⟨c,h.trans hc⟩
  obtain ⟨m,hw⟩ := ProjectedSiteReturnTied.native_visible_point_recurrence hom normal nonhard P M ha homM u hvis a b
  let out (z : FixedSite M.palette u) : Edge M.Point p.s p.t := (z.val false,z.val true)
  exact ⟨m,hw.map out (by
    rintro z w ⟨g,hz,hw'⟩
    exact ⟨⟨g,trivial⟩,congrArg out hz,congrArg out hw'⟩)⟩

variable [∀ c, Countable (M.Point c)]
variable (hp : Nonempty (Test p))
variable (hs : Infinite (X p.s.1)) (ht : Infinite (X p.t.1))
variable (hn : ¬ CyclicTable (unrestrictedClone M.palette) p)

include ha homM hv hp hs ht hn in
/-- Actual opposite implication witnesses and transport on the selected
    bottom quotient of the full ambient clone. -/
theorem actual_transport :
    let Q := rigidProjection P M ha homM p hp hs ht hn
    ∃ W : FinitaryImplications.Witness K p (opposite p),
      ∃ V : FinitaryImplications.Witness K (opposite p) p,
        FinitaryOwnerTransport.Projection.OwnerConclusion (P := Q) Q.oppositeProjection W V := by
  let Q := rigidProjection P M ha homM p hp hs ht hn
  have hr : ¬ MixedConstant K p := fun h => hn (cyclic_of_mixed K p h)
  exact Q.rigid_owner_transport K (InactiveNativeTransport.ambient_compact homM)
    (InactiveNativeTransport.ambient_trans homM) hp (visible_recurrent P M ha homM p hv)
    (fun f hf _ => rigid_choices K p hr f hf)

include ha homM hv hp hs ht hn in
/-- Matching opposite-state points of the real two-state domain have the
    same largest-kernel stabilizers (not just isomorphic orbit quotients). -/
theorem actual_matched (b : Bool) :
    ∃ x y : Domain p, state x = b ∧ state y = !b ∧
      ∀ g : Relabelling M.palette, (kernel K p).r (FinitarySiteTransport.act K p ⟨g,trivial⟩ x) x ↔
        (kernel K p).r (FinitarySiteTransport.act K p ⟨g,trivial⟩ y) y := by
  let Q := rigidProjection P M ha homM p hp hs ht hn
  obtain ⟨W,V,h⟩ := actual_transport P M ha homM p hv hp hs ht hn
  obtain ⟨a,c,ha',hc',hstab⟩ := InactiveNativeTransport.matched_stabilizers Q h b
  obtain ⟨x,hx⟩ := Quotient.mk_surjective a
  obtain ⟨y,hy⟩ := Quotient.mk_surjective c
  change Q.project x = a at hx
  change Q.project y = c at hy
  refine ⟨x,y,?_,?_,?_⟩
  · change Q.siteState K (Q.project x) = b
    rw [hx]; exact ha'
  · change Q.siteState K (Q.project y) = !b
    rw [hy]; exact hc'
  · intro g
    have he := hstab g
    rw [← hx,← hy,OwnerSiteOrbit.move_project,OwnerSiteOrbit.move_project,Q.kernel_pullback,Q.kernel_pullback] at he
    exact he

end
end NspFormalization.ProjectedRigidActualTransport
