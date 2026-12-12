import NspFormalization.ProjectedRigidMatchedSupport

namespace NspFormalization.ProjectedRigidLiteralAlignment

noncomputable section

open AgeExtensionSchedule BinaryExtraction FinitarySiteTransport
open RelativeOperations Cslib.Complexity
open HierarchicalCopiedAge HierarchicalRankCoverage
open ProjectedSupportComparisonWitness ProjectedSupportDescent ProjectedSupportOwnerAncestry
open ProjectedCanonicalSupport ProjectedMixedAlgebraicity ProjectedOwnerOnlySupport ProjectedOwnerReadout
open ProjectedRigidActualTransport ProjectedRigidCommonKernel ProjectedRigidMatchedSupport ProjectedRigidSupportAlign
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

variable (r : Reads (allHierarchy hom normal nonhard) P (roles (allHierarchy hom normal nonhard) P p.s p.t))
variable (hr : ∀ j, r j ≠ .real)

/-- The literal entry of one retained role, or the empty list for an omitted role. -/
def slotAt (x : Domain p) (j : Bool) : List E :=
  entries H P M ha (r j) (site x.val j)

include hr in
private theorem at_generator (x : Domain p) (j : Bool) :
    slotAt P M ha p r x j = generatorEntries H P M ha (ref x) () r (self x) j := by
  unfold slotAt generatorEntries
  rw [generator_eq_of_no_real H P (r j) (hr j)]

private theorem slot_nonempty (x y : Domain p) (j : Bool) (a : E)
    (ha' : a ∈ slotAt P M ha p r y j) : ∃ b, b ∈ slotAt P M ha p r x j := by
  unfold slotAt at *
  cases hj : r j with
  | omitted => simp [hj,entries] at ha'
  | real => exact ⟨_,List.mem_singleton_self _⟩
  | owner d hd => exact ⟨_,List.mem_singleton_self _⟩

private theorem slot_of_disagree (x y : Domain p) (j : Bool)
    (h : ¬ agrees H P M ha (r j) (site x.val j) (site y.val j)) :
    ∃ a : E, a ∈ slotAt P M ha p r x j := by
  unfold slotAt
  cases hj : r j with
  | omitted => exact (h (by simp [hj,agrees])).elim
  | real => exact ⟨_,List.mem_singleton_self _⟩
  | owner d hd => exact ⟨_,List.mem_singleton_self _⟩

include hr in
private theorem agree_of_determines (x y : Domain p) (j : Bool) (a b : E)
    (ha' : a ∈ slotAt P M ha p r x j) (hb : b ∈ slotAt P M ha p r y j)
    (hd : Determines H P M ha a b) :
    agrees H P M ha (r j) (site x.val j) (site y.val j) := by
  unfold slotAt at ha' hb
  cases hj : r j with
  | omitted => simp [hj,entries] at ha'
  | real => exact (hr j hj).elim
  | owner d hc =>
    rw [hj,entries,List.mem_singleton] at ha' hb
    rw [ha',hb] at hd
    exact determined_unique H P M ha _ d _ _ (fun _ h => h) hd

variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)

include hr homM in
private theorem match_slot (common : CommonKernel P M ha p r) (x y : Domain p)
    (redx : IrredundantAt P M ha p r x) (redy : IrredundantAt P M ha p r y)
    (hm : ∀ g : Relabelling M.palette,
      (kernel K p).r (FinitarySiteTransport.act K p ⟨g,trivial⟩ x) x ↔
      (kernel K p).r (FinitarySiteTransport.act K p ⟨g,trivial⟩ y) y)
    (j : Bool) (a : E) (ha' : a ∈ slotAt P M ha p r x j) :
    ∃ k, ∃ b ∈ slotAt P M ha p r y k,
      Determines H P M ha a b ∧ Determines H P M ha b a := by
  have hfix (g : Relabelling M.palette) :
      (fixMixed H P M ha (frameAt P M ha p r y)).mem g ↔
        (fixMixed H P M ha (frameAt P M ha p r x)).mem g :=
    (frame_stabilizer P M ha p r hr common y g).symm.trans
      ((hm g).symm.trans (frame_stabilizer P M ha p r hr common x g))
  rw [at_generator P M ha p r hr] at ha'
  have haf : a ∈ frameAt P M ha p r x :=
    generator_mem_frame H P M ha (ref x) () r (self x) j a ha'
  obtain ⟨b,⟨hb,hba,hab⟩,_⟩ := frame_match H P M ha (ref y) ()
    (all_root_finite hom normal nonhard) (all_proper_finite hom normal nonhard)
    homM (ref x) r r (self y) (self x) redy redx hfix a haf
  obtain ⟨k,hk⟩ := (mem_generatorFrame H P M ha (ref y) () r (self y) b).mp hb
  exact ⟨k,b,(at_generator P M ha p r hr y k).symm ▸ hk,hab,hba⟩

/-- Both literal owner roles match the opposite role by mutual determination.
    In particular neither role is omitted. -/
def Reversed (x y : Domain p) : Prop :=
  ∀ j, ∃ a ∈ slotAt P M ha p r x j, ∃ b ∈ slotAt P M ha p r y (!j),
    Determines H P M ha a b ∧ Determines H P M ha b a

include hr homM in
/-- Equal kernel stabilizers match the literal owner values in place, or
    simultaneously exchange both roles. -/
theorem matched_ordered (common : CommonKernel P M ha p r) (x y : Domain p)
    (redx : IrredundantAt P M ha p r x) (redy : IrredundantAt P M ha p r y)
    (hm : ∀ g : Relabelling M.palette,
      (kernel K p).r (FinitarySiteTransport.act K p ⟨g,trivial⟩ x) x ↔
      (kernel K p).r (FinitarySiteTransport.act K p ⟨g,trivial⟩ y) y) :
    same H P M ha r (site x.val) (site y.val) ∨ Reversed P M ha p r x y := by
  classical
  by_cases h : same H P M ha r (site x.val) (site y.val)
  · exact Or.inl h
  · right
    obtain ⟨j,hj⟩ := not_forall.mp h
    obtain ⟨a,ha'⟩ := slot_of_disagree P M ha p r x y j hj
    obtain ⟨k,b,hb,hab,hba⟩ := match_slot P M ha p r hr homM common x y redx redy hm j a ha'
    have hkj : k ≠ j := by
      intro hk
      subst k
      exact hj (agree_of_determines P M ha p r hr x y j a b ha' hb hab)
    have hk : k = !j := by cases j <;> cases k <;> simp_all
    subst k
    obtain ⟨c,hc⟩ := slot_nonempty P M ha p r x y (!j) b hb
    obtain ⟨k,d,hd,hcd,hdc⟩ := match_slot P M ha p r hr homM common x y redx redy hm (!j) c hc
    have hk : k = j := by
      by_contra hn
      have hk : k = !j := by cases j <;> cases k <;> simp_all
      subst k
      have hdb : d = b := generator_unique H P M ha (ref y) () r (self y) (!j) d b
        ((at_generator P M ha p r hr y (!j)) ▸ hd)
        ((at_generator P M ha p r hr y (!j)) ▸ hb)
      have hd' := determines_trans H P M ha hab (hdb ▸ hdc)
      exact redx (!j) j (by cases j <;> decide) a
        ((at_generator P M ha p r hr x j) ▸ ha') c ((at_generator P M ha p r hr x (!j)) ▸ hc) hd'
    subst k
    intro l
    by_cases hl : l = j
    · subst l
      exact ⟨a,ha',b,hb,hab,hba⟩
    · have he : l = !j := by cases j <;> cases l <;> simp_all
      subst l
      simpa only [Bool.not_not] using
        (show ∃ a ∈ slotAt P M ha p r x (!j), ∃ b ∈ slotAt P M ha p r y j,
          Determines H P M ha a b ∧ Determines H P M ha b a from ⟨c,hc,d,hd,hcd,hdc⟩)

end
end NspFormalization.ProjectedRigidLiteralAlignment
