import NspFormalization.SafeBandTiedCycle

namespace NspFormalization.SafeBandRetainedOrbitals
open SiteCyclicDiagram NativeSiteRecurrence SiteReturnRamsey AlternatingWalks
open AgeExtensionSchedule TopSlice BinaryExtraction SafeBandCorrespondence SafeBandProjectedAP
open SafeBandProjectedAge SafeBandListReduction SafeBandComparisonAges SafeBandComparisonReturns
open SafeBandDisjointAge SafeBandSelfDiagram SafeBandRetainedTransfer Cslib.Complexity
open SafeBandAPAssembly SafeBandGeometry SafeBandCharts ActualCutForest CoordinateForest

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y T : Type v} {C : Chart A Y} {n : T → Nat}
variable (P : Scheme S n) (H : Atlas C T)
attribute [local instance] Atlas.order

/-- The selected sorts contain precisely the two displayed roles. -/
def roleKeep (σ : Bool → Copy P) (c : Copy P) : Prop := c = σ false ∨ c = σ true

theorem role_mem (σ : Bool → Copy P) (a : Bool) : roleKeep P σ (σ a) := by
  cases a <;> simp [roleKeep]

/-- Failure of the one-per-band condition for two roles supplies an actual
    common component and band, with distinct copied types. -/
theorem role_cases (σ : Bool → Copy P) :
    OnePerBand P H (roleKeep P σ) ∨
      ∃ B : OneBand P H, (∀ a, B.active (σ a)) ∧ σ false ≠ σ true := by
  classical
  by_cases h : ∃ t, Participates H (σ false).1 t ∧ Participates H (σ true).1 t ∧
      copyLabels P (σ false) t = copyLabels P (σ true) t ∧ σ false ≠ σ true
  · obtain ⟨t,hf,ht,he,hn⟩ := h
    let B : OneBand P H := {
      typ := t
      band := copyLabels P (σ false) t
      active := roleKeep P σ
      participates := by
        intro c hc
        rcases hc with rfl | rfl
        · exact hf
        · exact ht
      label_eq := by
        intro c hc
        rcases hc with rfl | rfl
        · rfl
        · exact he.symm }
    exact Or.inr ⟨B,role_mem P σ,hn⟩
  · apply Or.inl
    intro c e t hc he hp hq hl
    rcases hc with rfl | rfl <;> rcases he with rfl | rfl
    · rfl
    · by_contra hn
      exact h ⟨t,hp,hq,hl,hn⟩
    · by_contra hn
      exact h ⟨t,hq,hp,hl.symm,Ne.symm hn⟩
    · rfl

variable (M : Model.{0,v,0} (copyLanguage P A))
variable {σ : Bool → Copy P} (u : Site M.Point σ)

/-- A retained colour in the displayed direction makes the entire within-site
    record visible, including the converse and the two diagonals. -/
theorem within_visible
    (hvis : ∃ p : A.Colour (σ false).1 (σ true).1, Read M.palette u u false true = Sum.inl p) :
    ∀ a b, ∃ p : A.Colour (σ a).1 (σ b).1, Read M.palette u u a b = Sum.inl p := by
  obtain ⟨p,hp⟩ := hvis
  intro a b
  cases a <;> cases b
  · exact ⟨A.identity _,(M.palette.identity_iff _ _ _).mpr rfl⟩
  · exact ⟨p,hp⟩
  · refine ⟨A.converse _ _ p,?_⟩
    exact (M.palette.colour_converse (σ false) (σ true) (u false) (u true)).trans
      (congrArg (M.palette.converse (σ false) (σ true)) hp)
  · exact ⟨A.identity _,(M.palette.identity_iff _ _ _).mpr rfl⟩

variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (ha : ExactAge P H M)

include hom ha in
/-- The exact within-site record decides whether both roles share a parent.
    This uses a genuine finite lift, not a parent tag. -/
theorem parent_cases :
    (∀ a b, ParentRead P H (σ a) (σ b) (Read M.palette u u a b)) ∨
    (∀ a b, a ≠ b → ¬ ParentRead P H (σ a) (σ b) (Read M.palette u u a b)) := by
  classical
  obtain ⟨w,hw⟩ := fine_site_lift P H M ha (fun _ : Fin 1 => u)
  have he (a b : Bool) := hw 0 0 a b
  by_cases ht : SameParent C (w 0 false) (w 0 true)
  · apply Or.inl
    obtain ⟨q,hf,ht⟩ := ht
    have hv (a : Bool) : C.value (σ a).1 (w 0 a) = some q := by
      cases a <;> assumption
    exact fun a b => (parent_read P H hom (he a b)).mpr ⟨q,hv a,hv b⟩
  · apply Or.inr
    intro a b hn hp
    have h := (parent_read P H hom (he a b)).mp hp
    cases a <;> cases b
    · exact hn rfl
    · exact ht h
    · obtain ⟨q,hx,hy⟩ := h
      exact ht ⟨q,hy,hx⟩
    · exact hn rfl

section Native
variable [Finite T] [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (G : AtlasGeometry H)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
local instance sortFinite : Finite (Copy P) := copy_finite P
local instance paletteFinite (Q : Model.{0,v,0} (copyLanguage P A)) (c d : Copy P) : Finite (Q.palette.Colour c d) := projected_finite c.1 d.1

include G normal hom nonhard ha in
/-- Every visible site in a single-parent-type projection has recurrent
    orbitals. The comparison ages are constructed from their actual masks. -/
theorem retained_recurrence (trans : Hom.Transitive C.action)
    (avoid : ParentAvoidance C) (hc : OrderCoherent H)
    (hD : ∃ d : ∀ s, A.Colour s s, UniformInputs H d)
    (hret : RetainedRecurrent P H) (count : Countable (Sigma M.Point))
    (hhM : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette F)
    (hvis : ∃ p : A.Colour (σ false).1 (σ true).1, Read M.palette u u false true = Sum.inl p) :
    PointRecurrence (NativeSiteRecurrence.act (A := M.palette) (u := u)) := by
  have hM : ¬ NPHard (StandardNetwork.encoding M.palette) (StandardNetwork.problem M.palette) :=
    fun h => nonhard (h.trans (SafeBandListReduction.polyTimeReducible P H M hc hom ha))
  rcases role_cases P H σ with hs | ⟨B,hB,_⟩
  · exact selected_site_recurrence P H M normal hom nonhard ha hM hret hc G hD
      (roleKeep P σ) hs count hhM (role_mem P σ)
  · rcases parent_cases P H M u hom ha with htie | hoff
    · obtain ⟨N,hn,_,hh,haN⟩ := oneChildLimit P H B hom avoid
      exact SafeBandTiedCycle.tied_site_recurrence P H M N G normal hom nonhard ha hM hret hc B
        haN hn hh hhM hB htie (within_visible P M u hvis)
    · obtain ⟨N,hn,_,hh,haN⟩ := disjointLimit P H B G normal hom nonhard trans hc avoid
      exact disjoint_site_recurrence P H M N normal hom nonhard ha hM hret hc G hD B
        haN hn hh hhM hB hoff

end Native

section Canonical
variable [Finite T] [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom' : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (positive : ∀ t, 0 < n t)
include hom' normal nonhard in
/-- The actual canonical projected model at any infinite proper parent. -/
theorem canonical_retained_recurrence (c : CutIndex A) [Infinite c.Point] (q₀ : c.Point)
    (R : T → SelectedRank (SafeParentChart.chart c.invariant) q₀)
    (hd : DistinctTypes R hom' (parentTrans c hom') normal nonhard) :
    let H' := canonicalAtlas hom' normal nonhard c q₀ R hd
    let P' := nativeScheme H' positive
    ∀ M' : Model.{0,v,0} (copyLanguage P' A), ExactAge P' H' M' →
      RetainedRecurrent P' H' → Countable (Sigma M'.Point) →
      (∀ F : Copy P' → Type v, ExtendsFiniteIsomorphisms M'.palette F) →
      ∀ (σ' : Bool → Copy P') (u' : Site M'.Point σ'),
        (∃ p : A.Colour (σ' false).1 (σ' true).1, Read M'.palette u' u' false true = Sum.inl p) →
        PointRecurrence (NativeSiteRecurrence.act (A := M'.palette) (u := u')) := by
  intro H' P' M' ha' hret count hh σ' u' hvis
  let K := nativeAtlas R hom' (parentTrans c hom') normal nonhard hd
  let G' := coherentInputs K q₀ (parentTrans c hom') (canonicalInputs hom' normal nonhard c R hd)
  exact retained_recurrence P' H' M' u' hom' ha' G' normal nonhard (parentTrans c hom')
    (native_avoidance normal hom' nonhard c) (coherent_order K q₀ (parentTrans c hom'))
    (canonical_uniform hom' normal nonhard c q₀ R hd) hret count hh hvis

end Canonical

end NspFormalization.SafeBandRetainedOrbitals
