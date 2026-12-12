import NspFormalization.ProjectedRigidCommonKernel
import NspFormalization.ProjectedRigidSupportAlign

namespace NspFormalization.ProjectedRigidMatchedSupport
noncomputable section

open AgeExtensionSchedule BinaryExtraction FinitaryImplications FinitarySiteTransport
open RelativeOperations RelativeNativeTransport Cslib.Complexity
open HierarchicalCopiedAge HierarchicalRankCoverage
open ProjectedSupportComparisonWitness ProjectedSupportDescent ProjectedSupportOwnerAncestry
open ProjectedOwnerOnlySupport ProjectedOwnerReadout
open ProjectedMixedAlgebraicity ProjectedRigidActualTransport ProjectedRigidCommonKernel
open ProjectedRigidSupportAlign
open SafeBandProjectedAge (Scheme Copy copyLanguage)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable {n : (allHierarchy hom normal nonhard).Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable (ha : ExactAge (allHierarchy hom normal nonhard) P M)
variable (p : Word M.palette)
local notation "H" => allHierarchy hom normal nonhard
local notation "K" => unrestrictedClone M.palette
local notation "σ" => roles H P p.s p.t
local notation "site" => asSite P M p
local notation "E" => Entry H P M ha
local notation "ref" => (fun x : Domain p => (fun _ : Unit => site x.val))
local notation "self" => (fun x : Domain p => (Subtype.mk (site x.val) (fun _ _ => rfl) :
  NativeSiteRecurrence.FixedSite M.palette (site x.val)))

/-- The literal generator frame at an actual point of the two-state word. -/
def frameAt (r : Reads H P σ) (x : Domain p) : List E :=
  generatorFrame H P M ha (ref x) () r (self x)

/-- Fixing the kernel class is equivalent to fixing its owner generators. -/
theorem frame_stabilizer (r : Reads H P σ) (hr : ∀ j, r j ≠ .real)
    (common : CommonKernel P M ha p r) (x : Domain p) (g : Relabelling M.palette) :
    (kernel K p).r (FinitarySiteTransport.act K p ⟨g,trivial⟩ x) x ↔
      (fixMixed H P M ha (frameAt P M ha p r x)).mem g := by
  have hact : site (FinitarySiteTransport.act K p ⟨g,trivial⟩ x).val = (NativeSiteRecurrence.act g (self x)).val := by
    funext j
    cases j <;> rfl
  rw [common,hact]
  have he := frame_fix H P M ha (ref x) () r hr (self x) g
  exact ⟨fun h => he.mp h.2,fun h => ⟨act_state K p _ x,he.mpr h⟩⟩

variable [∀ c, Countable (M.Point c)]
variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)

include ha homM in
/-- A redundant read at any state could be erased globally. Its generator
    at an irredundant reference site would then be determined by the other read. -/
theorem common_irredundant (hp : Nonempty (Test p)) (hn : ¬ CyclicTable K p)
    (r : Reads H P σ) (hr : ∀ j, r j ≠ .real) (common : CommonKernel P M ha p r)
    (x : Domain p) (hred : IrredundantAt P M ha p r x) (y : Domain p) :
    IrredundantAt P M ha p r y := by
  classical
  by_contra h
  unfold IrredundantAt Irredundant at h
  push Not at h
  obtain ⟨j,k,hjk,a,ha',b,hb,hab⟩ := h
  obtain ⟨d,hc,hgen,hval⟩ := generator_entry_owner H P M ha (r j) (site y.val j) b hb
  have hslot : r j = .owner d hc := (generator_eq_of_no_real H P (r j) (hr j)).symm.trans hgen
  let s := Function.update r j .omitted
  have hs (l : Bool) : s l ≠ .real := by
    by_cases hlj : l = j
    · subst l
      simp [s]
    · simpa only [s,Function.update_of_ne hlj] using hr l
  have erased (u v : Domain p) (hu : state u = state y) (hv : state v = state y) :
      same H P M ha s (site u.val) (site v.val) ↔ same H P M ha r (site u.val) (site v.val) :=
    owner_alias_omit H P M ha (ref y) () r homM (self y) j k hjk d hc hslot a ha' (hval ▸ hab)
      ⟨site u.val,same_record P M p u.val y.val ((state_eq _ _).mp hu)⟩
      ⟨site v.val,same_record P M p v.val y.val ((state_eq _ _).mp hv)⟩
  let reads (b : Bool) : Reads H P σ := if b = state y then s else r
  have readOwner (b l : Bool) : reads b l ≠ .real := by
    by_cases hby : b = state y
    · simpa only [reads,ite_eq_left hby] using hs l
    · simpa only [reads,ite_eq_right hby] using hr l
  have readKernel (b : Bool) (u v : Domain p) (hu : state u = b) (hv : state v = b) :
      (kernel K p).r u v ↔ same H P M ha (reads b) (site u.val) (site v.val) := by
    have hk := common u v
    simp only [hu,hv,true_and] at hk
    by_cases hby : b = state y
    · simpa only [reads,ite_eq_left hby] using hk.trans (erased u v (hu.trans hby) (hv.trans hby)).symm
    · simpa only [reads,ite_eq_right hby] using hk
  have commonS : CommonKernel P M ha p s := by
    simpa only [reads,ite_eq_left rfl] using
      common_of_state_reads P M ha homM p hp hn reads readOwner readKernel (state y)
  have hfix (g : Relabelling M.palette) (h : (fixMixed H P M ha (frameAt P M ha p s x)).mem g) :
      (fixMixed H P M ha (frameAt P M ha p r x)).mem g :=
    (frame_stabilizer P M ha p r hr common x g).mp ((frame_stabilizer P M ha p s hs commonS x g).mpr h)
  let value := copyOwner H P M ha d (σ j) hc (site x.val j)
  have hb' : (.inr ⟨d,value⟩ : E) ∈ generatorEntries H P M ha (ref x) () r (self x) j := by
    simp [generatorEntries,hslot,generatorSlot,entries,value]
  have hframe : (.inr ⟨d,value⟩ : E) ∈ frameAt P M ha p r x :=
    generator_mem_frame H P M ha (ref x) () r (self x) j _ hb'
  obtain ⟨a',ha'',hd⟩ := covered_of_fix H P M ha (all_root_finite hom normal nonhard)
    (all_proper_finite hom normal nonhard) homM _ _ hfix d value hframe
  have haAt : a' ∈ generatorEntries H P M ha (ref x) () r (self x) k :=
    (mem_omitted_frame H P M ha (ref x) () r (self x) j k hjk a').mp ha''
  exact hred j k hjk a' haAt _ hb' hd

include ha homM in
/-- One owner read is common and irredundant on the entire actual domain.
    At matched representatives of opposite states its literal generators
    match uniquely up to mutual determination in the full ambient action. -/
theorem actual_reduced_common (hp : Nonempty (Test p))
    (hs : Infinite (X p.s.1)) (ht : Infinite (X p.t.1)) (hn : ¬ CyclicTable K p)
    (hne : p.s ≠ p.t)
    (hv : (∃ a : A.Colour p.s.1 p.t.1, p.first = Sum.inl a) ∧
      (∃ b : A.Colour p.s.1 p.t.1, p.second = Sum.inl b)) :
    ∃ r : Reads H P σ, (∀ j, r j ≠ .real) ∧
      CommonKernel P M ha p r ∧ (∀ x : Domain p, IrredundantAt P M ha p r x) ∧
      ∃ x y : Domain p, state x = false ∧ state y = true ∧
        (∀ g : Relabelling M.palette, (kernel K p).r (FinitarySiteTransport.act K p ⟨g,trivial⟩ x) x ↔
          (kernel K p).r (FinitarySiteTransport.act K p ⟨g,trivial⟩ y) y) ∧
        ∀ b ∈ frameAt P M ha p r y,
          ∃! a, a ∈ frameAt P M ha p r x ∧ Determines H P M ha a b ∧ Determines H P M ha b a := by
  obtain ⟨rs,hr,hcommon,hred⟩ := actual_common P M ha homM p hp hs ht hn hne hv
  obtain ⟨x,y,hx,hy,hmatch⟩ := actual_matched P M ha homM p hv hp hs ht hn false
  change state y = true at hy
  let r := rs false
  have hredx : IrredundantAt P M ha p r x := by simpa only [hx] using hred x
  have hredAll := common_irredundant P M ha p homM hp hn r (hr false) (hcommon false) x hredx
  have hfix (g : Relabelling M.palette) :
      (fixMixed H P M ha (frameAt P M ha p r x)).mem g ↔
        (fixMixed H P M ha (frameAt P M ha p r y)).mem g :=
    (frame_stabilizer P M ha p r (hr false) (hcommon false) x g).symm.trans
      ((hmatch g).trans (frame_stabilizer P M ha p r (hr false) (hcommon false) y g))
  refine ⟨r,hr false,hcommon false,hredAll,x,y,hx,hy,hmatch,?_⟩
  exact frame_match H P M ha (ref x) () (all_root_finite hom normal nonhard)
    (all_proper_finite hom normal nonhard) homM (ref y) r r (self x) (self y) hredx (hredAll y) hfix

end
end NspFormalization.ProjectedRigidMatchedSupport
