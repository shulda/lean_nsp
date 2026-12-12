import NspFormalization.ProjectedRigidLiteralAlignment
import NspFormalization.InactiveAlignment

namespace NspFormalization.ProjectedRigidFamilyAlignment

noncomputable section

open AgeExtensionSchedule BinaryExtraction FinitarySiteTransport
open RelativeOperations RelativeNativeTransport Cslib.Complexity
open HierarchicalCopiedAge HierarchicalRankCoverage ActualCutForest
open ProjectedSupportComparisonWitness ProjectedSupportDescent
open ProjectedCanonicalSupport ProjectedMixedAlgebraicity ProjectedOwnerReadout ProjectedOrderedOwnerSupport
open ProjectedRigidActualTransport ProjectedRigidCommonKernel ProjectedRigidMatchedSupport
open ProjectedRigidLiteralAlignment TernaryObstructionTransport
open CanonicalCutOperations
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
local notation "E" => Entry H P M ha

section Cancellation

variable (f : Operation M.Point 2) (hf : ListPreserving M.palette f)
variable (hi : OwnerInjective (allHierarchy hom normal nonhard) P M ha f)
variable (d e : CutIndex A) (c c' : Copy P)
variable (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1))
variable (hc' : Nonempty (SafeParentChart.ParentMap e.invariant c'.1))

local notation "leftRead" => copyOwner H P M ha d c hc
local notation "rightRead" => copyOwner H P M ha e c' hc'

include homM hf hi in
private theorem binary_determines (x y : M.Point c) (u w : M.Point c')
    (h : Determines H P M ha
      (.inr ⟨d,leftRead (f c (two x y))⟩) (.inr ⟨e,rightRead (f c' (two u w))⟩)) :
    Determines H P M ha (.inr ⟨d,leftRead x⟩) (.inr ⟨e,rightRead u⟩) ∧
      Determines H P M ha (.inr ⟨d,leftRead y⟩) (.inr ⟨e,rightRead w⟩) :=
  combines_determines H P M ha homM f hf hi ⟨c,hc,x,y,rfl,rfl,rfl⟩ ⟨c',hc',u,w,rfl,rfl,rfl⟩ h

include homM hf hi in
private theorem iterated_determines (m : Nat)
    (xs : Fin (m+1) → M.Point c) (ys : Fin (m+1) → M.Point c')
    (h : Determines H P M ha
      (.inr ⟨d,leftRead (iteratedOp f m c xs)⟩) (.inr ⟨e,rightRead (iteratedOp f m c' ys)⟩)) :
    ∀ i, Determines H P M ha (.inr ⟨d,leftRead (xs i)⟩) (.inr ⟨e,rightRead (ys i)⟩) := by
  induction m with
  | zero =>
    intro i
    exact Fin.cases h (fun k => Fin.elim0 k) i
  | succ m ih =>
    have hh := binary_determines P M ha homM f hf hi d e c c' hc hc' (xs 0)
      (iteratedOp f m c (fun i => xs i.succ)) (ys 0)
      (iteratedOp f m c' (fun i => ys i.succ)) h
    intro i
    exact Fin.cases hh.1 (ih _ _ hh.2) i

include homM hf hi in
private theorem enhanced_determines {m : Nat} (g : Operation M.Point (m+1))
    (xs : Fin (m+1) → M.Point c) (ys : Fin (m+1) → M.Point c')
    (h : Determines H P M ha
      (.inr ⟨d,leftRead (enhance f m g c xs)⟩) (.inr ⟨e,rightRead (enhance f m g c' ys)⟩)) :
    ∀ i, Determines H P M ha (.inr ⟨d,leftRead (xs i)⟩) (.inr ⟨e,rightRead (ys i)⟩) := by
  have apply_enhanced (t : Copy P) (zs : Fin (m+1) → M.Point t) :
      enhance f m g t zs = f t (two (g t zs) (iteratedOp f m t zs)) := by
    change f t (fun i => two g (iteratedOp f m) i t zs) = _
    congr 1
    funext i
    rcases fin2_cases i with rfl | rfl <;> simp only [two_zero,two_one]
  rw [apply_enhanced,apply_enhanced] at h
  have hh := binary_determines P M ha homM f hf hi d e c c' hc hc' (g c xs)
    (iteratedOp f m c xs) (g c' ys) (iteratedOp f m c' ys) h
  exact iterated_determines P M ha homM f hf hi d e c c' hc hc' m xs ys hh.2

end Cancellation

variable (p : Word M.palette)
variable (r : Reads (allHierarchy hom normal nonhard) P (roles (allHierarchy hom normal nonhard) P p.s p.t))
variable (hr : ∀ j, r j ≠ .real)

local notation "σ" => roles H P p.s p.t
local notation "site" => asSite P M p

/-- All inputs match the same literal roles, or all simultaneously exchange both roles. -/
def Aligned (t u : Triple p) : Prop :=
  (∀ i, same H P M ha r (site (t i).val) (site (u i).val)) ∨
    (∀ i, Reversed P M ha p r (t i) (u i))

private theorem site_op (g : Operation M.Point 3) (hg : ListPreserving M.palette g)
    (t : Triple p) (j : Bool) :
    site (op K p g hg t).val j = g (σ j) (fun i => site (t i).val j) := by
  cases j <;> rfl

include hr in
private theorem owner_of_slot (x : Domain p) (j : Bool) (a : E)
    (ha' : a ∈ slotAt P M ha p r x j) :
    ∃ (d : CutIndex A) (hc : Nonempty (SafeParentChart.ParentMap d.invariant (σ j).1)),
      r j = .owner d hc ∧ a = .inr ⟨d,copyOwner H P M ha d (σ j) hc (site x.val j)⟩ := by
  cases h : r j with
  | omitted => simp [slotAt,h,entries] at ha'
  | real => exact (hr j h).elim
  | owner d hc =>
    exact ⟨d,hc,rfl,by simpa only [slotAt,h,entries,List.mem_singleton] using ha'⟩

section Enhance

variable (f : Operation M.Point 2) (hf : ListPreserving M.palette f)
variable (hi : OwnerInjective (allHierarchy hom normal nonhard) P M ha f)
variable (g : Operation M.Point 3)
variable (hg : ListPreserving M.palette (enhance f 2 g))

local notation "out" => op K p (enhance f 2 g) hg

include hr homM hf hi in
private theorem cancel_slots (t u : Triple p) (j k : Bool) (a b : E)
    (ha' : a ∈ slotAt P M ha p r (out t) j) (hb : b ∈ slotAt P M ha p r (out u) k)
    (hab : Determines H P M ha a b) (hba : Determines H P M ha b a) :
    ∀ i, ∃ a' ∈ slotAt P M ha p r (t i) j, ∃ b' ∈ slotAt P M ha p r (u i) k,
      Determines H P M ha a' b' ∧ Determines H P M ha b' a' := by
  obtain ⟨d,hc,hj,rfl⟩ := owner_of_slot P M ha p r hr (out t) j a ha'
  obtain ⟨e,hc',hk,rfl⟩ := owner_of_slot P M ha p r hr (out u) k b hb
  rw [site_op P M p,site_op P M p] at hab hba
  intro i
  refine ⟨.inr ⟨d,copyOwner H P M ha d (σ j) hc (site (t i).val j)⟩,?_,
    .inr ⟨e,copyOwner H P M ha e (σ k) hc' (site (u i).val k)⟩,?_,?_,?_⟩
  · simp [slotAt,hj,entries]
  · simp [slotAt,hk,entries]
  · exact enhanced_determines P M ha homM f hf hi d e (σ j) (σ k) hc hc' g _ _ hab i
  · exact enhanced_determines P M ha homM f hf hi e d (σ k) (σ j) hc' hc g _ _ hba i

include hr homM hf hi in
private theorem cancel_matched (t u : Triple p)
    (h : same H P M ha r (site (out t).val) (site (out u).val) ∨
      Reversed P M ha p r (out t) (out u)) :
    Aligned P M ha p r t u := by
  rcases h with hid | hrev
  · left
    intro i j
    cases hj : r j with
    | omitted => simp [agrees]
    | real => exact (hr j hj).elim
    | owner d hc =>
      let a : E := .inr ⟨d,copyOwner H P M ha d (σ j) hc (site (out t).val j)⟩
      have ha' : a ∈ slotAt P M ha p r (out t) j := by simp [a,slotAt,hj,entries]
      have hb : a ∈ slotAt P M ha p r (out u) j := by
        unfold slotAt
        rw [← entries_eq H P M ha (r j) _ _ (hid j)]
        exact ha'
      obtain ⟨a',ha'',b',hb',hd,_⟩ := cancel_slots P M ha homM p r hr f hf hi g hg t u j j a a
        ha' hb (fun _ he => he) (fun _ he => he) i
      simp only [slotAt,hj,entries,List.mem_singleton] at ha'' hb'
      rw [ha'',hb'] at hd
      exact determined_unique H P M ha _ d _ _ (fun _ he => he) hd
  · right
    intro i j
    obtain ⟨a,ha',b,hb,hab,hba⟩ := hrev j
    exact cancel_slots P M ha homM p r hr f hf hi g hg t u j (!j) a b ha' hb hab hba i

end Enhance

variable [∀ c, Countable (M.Point c)]
variable [DecidableEq (Triple p)]

local instance sortFinite : Finite (Copy P) := copy_finite P
local instance colourFinite (c e : Copy P) : Finite (M.palette.Colour c e) := projected_finite c.1 e.1

include homM in
/-- The actual owner read for a rigid visible pair aligns every test in a
    minimal bad family to any one reference test. The reversal is chosen
    once per test, across all three inputs. -/
theorem actual_family_alignment (hp : Nonempty (Test p))
    (hs : Infinite (X p.s.1)) (ht : Infinite (X p.t.1)) (hn : ¬ CyclicTable K p)
    (hne : p.s ≠ p.t)
    (hv : (∃ a : A.Colour p.s.1 p.t.1, p.first = Sum.inl a) ∧
      (∃ b : A.Colour p.s.1 p.t.1, p.second = Sum.inl b)) :
    ∃ r : Reads H P σ, (∀ j, r j ≠ .real) ∧
      CommonKernel P M ha p r ∧ (∀ x : Domain p, IrredundantAt P M ha p r x) ∧
      ∀ (b : BooleanTerms.Op (Fin 3)) (B : Finset (Triple p)), MinimalBad p K b B →
        ∀ t ∈ B, ∀ u ∈ B, Aligned P M ha p r t u := by
  obtain ⟨r,hr,hcommon,hred,_⟩ := actual_reduced_common P M ha p homM hp hs ht hn hne hv
  obtain ⟨f,hf,hfirst,hi⟩ := first_owner_injection P M ha homM p hp hn
  obtain ⟨U,V,_⟩ := actual_transport P M ha homM p hv hp hs ht hn
  refine ⟨r,hr,hcommon,hred,?_⟩
  intro b B hB t htB u huB
  by_cases h : t = u
  · subst u
    exact Or.inl (fun _ j => by cases r j <;> simp [agrees])
  · obtain ⟨g,hg,hrest⟩ := hB.erased u huB
    have hg' := PacketPinAlignment.enhance_allowed K hf 2 hg
    have hrest' (z : Triple p) (hz : z ∈ B.erase u) : Hits p b (enhance f 2 g) z :=
      (PacketPinAlignment.enhance_hits K p hf hfirst hg b z).mpr (hrest z hz)
    have hm := matched_deletion p K b B hB t u htB huB h
      (InactiveNativeTransport.ambient_trans homM) hp (visible_recurrent P M ha homM p hv)
      U V (enhance f 2 g) hg' hrest'
    have horder := matched_ordered P M ha p r hr homM hcommon
      (op K p (enhance f 2 g) hg' t) (op K p (enhance f 2 g) hg' u)
      (hred _) (hred _) (fun a => hm ⟨a,trivial⟩)
    exact cancel_matched P M ha homM p r hr f hf hi g hg' t u horder

end
end NspFormalization.ProjectedRigidFamilyAlignment
