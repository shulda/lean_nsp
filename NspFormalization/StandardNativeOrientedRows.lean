import NspFormalization.StandardNativeOrientedAssembly
import NspFormalization.StandardNativeRowSignWindow
import NspFormalization.StandardNativeChildMerge

namespace NspFormalization.StandardNativeOrientedRows

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowFamily hiding assembly family
open StandardNativeOrientedAssembly (assembly family sign)
open StandardNativeRowReadout (DisplayRead orderedAtlas)
open StandardNativeStarRowCompleteness (SpokeLists)
open StandardNativeDisplayUniformOrientation (displayDirection)
open StandardProtectedLevelMotion (config)
open StandardWindowAudit (Protected ProtectedRel)
open StandardRowStateSize (ChildState)
open HierarchicalProjectionReadout BinaryExtraction Cslib.Complexity
open StandardParentQueries (Values)
open StandardNativeRowSectionDichotomy (Multicolour)
open Cslib.Logic.PL (Constraint)
attribute [local instance] SafeBandCorrespondence.Atlas.order

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)

theorem signAt_swap (g : Values X) (d x y : Nat) :
    signAt H p I g d y x = (signAt H p I g d x y).swap := by
  classical
  unfold signAt
  cases chosenRead H p I g d with
  | none => rfl
  | some R =>
    rcases lt_trichotomy (R.read x) (R.read y) with h | h | h
    · simp [DisplayRead.sign,h,not_lt_of_ge h.le,Ordering.swap]
    · simp [DisplayRead.sign,h,Ordering.swap]
    · simp [DisplayRead.sign,h,not_lt_of_ge h.le,Ordering.swap]

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (P : Packet A) (hv : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)
variable (done : List (Level (A := A))) (hb : ∀ r ∈ done, Before r p) (hprefix : ∀ i, ls i ∈ done)
variable (hP : Protected (done.map (config H)) P)
variable (hE : ∀ b ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) b)

include hv hc he hs hb hprefix hP hE in
/-- The native combination preserves the required selected lists in either display direction. -/
theorem combination (d c : Nat) (ha : c ∈ active I d) : ((family H p ls I d).row c).Combination := by
  intro g h hg hh
  change Base H p ls I g at hg
  change Base H p ls I h at hh
  obtain ⟨R,hR⟩ := base_read H p ls I P hv extra hc he hs g hg d c ha
  obtain ⟨T,hT⟩ := base_read H p ls I P hv extra hc he hs h hh d c ha
  obtain ⟨_,b,hb',hbd,hbc⟩ := (active_iff I d c).mp ha
  obtain ⟨z,hz,hcombine⟩ : ∃ z, Base H p ls I z ∧ ∀ y ∈ active I d,
      signAt H p I z d c y =
        (if signAt H p I g d c y = .eq then signAt H p I h d c y else signAt H p I g d c y) ∧
      ((SpokeLists I d c y g ∧ SpokeLists I d c y h) ∨
        (((signAt H p I g d c y = .lt ∧ signAt H p I h d c y = .gt) ∨
          (signAt H p I g d c y = .gt ∧ signAt H p I h d c y = .lt)) ∧ SpokeLists I d c y g) →
        SpokeLists I d c y z) := by
    by_cases hm : Multicolour ((orderedAtlas H p).chart R.k R.q) b.1
    · exact StandardNativeRowDisplayAlign.combine_row_pair H p ls P hv extra hc he hs R T hR hT
        b hb' hbd c hbc ha hg hh hm
    · obtain ⟨z,hz,h⟩ := StandardNativeRowSignWindow.combine_single_sign H p ls I P hv done hb hprefix
        extra hc he hs hP hE R T hR hT b hb' hbd c hbc ha hg hh hm
      refine ⟨z,hz,fun y hy => ⟨(h y hy).1,?_⟩⟩
      rintro (hc | ⟨hsg,hl⟩)
      · exact (h y hy).2 (Or.inl hc)
      · rcases hsg with ⟨hsg,_⟩ | ⟨hsg,_⟩ <;> exact (h y hy).2 (Or.inr ⟨by simp [hsg],hl⟩)
  refine ⟨z,hz,?_⟩
  intro y hy
  have hcomb := hcombine y ((RowSearch.mem_drop c y _).mp hy).1
  change sign H p I z d c y =
      (if sign H p I g d c y = .eq then sign H p I h d c y else sign H p I g d c y) ∧
    ((SpokeLists I d c y g ∧ SpokeLists I d c y h) ∨
      (sign H p I g d c y = .lt ∧ sign H p I h d c y = .gt ∧ SpokeLists I d c y g) → SpokeLists I d c y z)
  cases hd : displayDirection H p I d with
  | false =>
    simp only [sign,hd,Bool.false_eq_true,ite_false,signAt_swap H p I _ d c y]
    refine ⟨?_,?_⟩
    · rw [hcomb.1]
      cases signAt H p I g d c y <;> rfl
    · rintro (hc | ⟨hg',hh',hl⟩)
      · exact hcomb.2 (Or.inl hc)
      · have hg'' : signAt H p I g d c y = .gt := by
          cases hsg : signAt H p I g d c y <;> simp_all [Ordering.swap]
        have hh'' : signAt H p I h d c y = .lt := by
          cases hsh : signAt H p I h d c y <;> simp_all [Ordering.swap]
        exact hcomb.2 (Or.inr ⟨Or.inr ⟨hg'',hh''⟩,hl⟩)
  | true =>
    simp only [sign,hd,ite_true]
    exact ⟨hcomb.1,fun hl => hcomb.2 (hl.imp id (fun ⟨hg',hh',hl⟩ => ⟨Or.inl ⟨hg',hh'⟩,hl⟩))⟩

omit [Finite H.RootType] [∀ k, Finite (H.ProperType k)] in
theorem merge_certificate (d : Nat) (C : List Nat) (hc : (assembly H p ls I).MergeCertificate d C) :
    (StandardNativeRowFamily.assembly H p ls I).MergeCertificate d C := by
  refine ⟨hc.1,hc.2.1,?_⟩
  intro g hg x hx y hy
  have h := hc.2.2 g ((StandardNativeOrientedAssembly.full_iff H p ls I g).mpr hg) x hx y hy
  change sign H p I g d x y = .eq at h
  change signAt H p I g d x y = .eq
  cases hd : displayDirection H p I d with
  | false =>
    rw [sign, hd, ite_eq_right Bool.false_ne_true, signAt_swap H p I g d x y] at h
    cases e : signAt H p I g d x y <;> simp_all [Ordering.swap]
  | true => simpa [sign,hd] using h

end NspFormalization.StandardNativeOrientedRows
