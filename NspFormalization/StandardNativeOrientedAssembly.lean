import NspFormalization.StandardNativeDisplayUniformOrientation

namespace NspFormalization.StandardNativeOrientedAssembly

open BinaryExtraction Cslib.Complexity HierarchicalProjectionReadout
open StandardHierarchyPrefix StandardRowQueries StandardNativeRowFamily
open StandardParentQueries (Values)
open StandardNativeDisplayUniformOrientation (displayDirection)
open StandardNativeStarRowCompleteness (SpokeLists)
open RowSearch

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)

/-- Read row signs in the uniform direction of the actual component. -/
noncomputable def sign (g : Values X) (d x y : Nat) : Ordering :=
  if displayDirection H p I d then signAt H p I g d x y else signAt H p I g d y x

noncomputable def le (g : Values X) (d x y : Nat) : Prop :=
  if displayDirection H p I d then leAt H p I g d x y else leAt H p I g d y x

noncomputable def family (d : Nat) : Family Nat (Values X) where
  active := active I d
  row x := ⟨drop x (active I d),Base H p ls I,fun y g => SpokeLists I d x y g,
    fun g y => sign H p I g d x y⟩
  full := Full H p ls I
  le g x y := le H p I g d x y
  le_refl g x := by
    unfold le
    split <;> exact le_refl H p I g d x
  le_trans g x y z := by
    unfold le
    split
    · exact le_trans H p I g d x y z
    · exact fun h k => le_trans H p I g d z y x k h
  le_total g x y := by
    unfold le
    split
    · exact le_total H p I g d x y
    · exact le_total H p I g d y x
  targets_iff x _ y := mem_drop x y _
  sign_weak x g y := by
    unfold sign le
    split
    · exact sign_weak H p I g d x y
    · exact sign_weak H p I g d y x
  sign_tie x g y := by
    unfold sign le
    split
    · exact sign_tie H p I g d x y
    · exact sign_tie H p I g d y x
  full_base _ hg _ _ := hg.1
  full_list _ hg _ _ _ _ := fun b hb _ => hg.2 b hb

/-- The selected direction changes comparisons inside a display. The
    native witnesses and every source list are unchanged. -/
noncomputable def assembly : Assembly Nat Nat (Values X) where
  displays := displays I
  family := family H p ls I
  base := Base H p ls I
  base_eq _ _ _ _ := rfl
  lists_symm d _ x _ y _ g := spoke_symm I d x y g

noncomputable def rawOrders (o : Nat → List Nat) (d : Nat) : List Nat :=
  if displayDirection H p I d then o d else (o d).reverse

theorem full_iff (g : Values X) :
    (assembly H p ls I).Full g ↔ (StandardNativeRowFamily.assembly H p ls I).Full g := Iff.rfl

theorem valid_iff (o : Nat → List Nat) :
    (assembly H p ls I).Valid o ↔ (StandardNativeRowFamily.assembly H p ls I).Valid (rawOrders H p I o) := by
  constructor <;> intro h d hd <;> specialize h d hd <;>
    cases he : displayDirection H p I d <;> simpa [rawOrders,he,assembly,family,StandardNativeRowFamily.assembly,
      StandardNativeRowFamily.family] using h

/-- Reverse the trial order within the backward components to retain the
    exact same intermediate instance, including conditional source lists. -/
theorem intermediate_iff (o : Nat → List Nat) (g : Values X) :
    (assembly H p ls I).J o g ↔ (StandardNativeRowFamily.assembly H p ls I).J (rawOrders H p I o) g := by
  change (Base H p ls I g ∧
      (∀ d ∈ displays I, ∀ x ∈ active I d, ∀ y ∈ active I d, x ≠ y → sign H p I g d x y ≠ .eq) ∧
      ∀ d ∈ displays I, ∀ x y, Before (o d) x y → sign H p I g d x y = .lt → SpokeLists I d x y g) ↔
    (Base H p ls I g ∧
      (∀ d ∈ displays I, ∀ x ∈ active I d, ∀ y ∈ active I d, x ≠ y → signAt H p I g d x y ≠ .eq) ∧
      ∀ d ∈ displays I, ∀ x y, Before (rawOrders H p I o d) x y →
        signAt H p I g d x y = .lt → SpokeLists I d x y g)
  constructor
  · rintro ⟨hb,ht,hc⟩
    refine ⟨hb,?_,?_⟩
    · intro d hd x hx y hy hn
      cases he : displayDirection H p I d
      · simpa [sign,he] using ht d hd y hy x hx hn.symm
      · simpa [sign,he] using ht d hd x hx y hy hn
    · intro d hd x y ho hs
      cases he : displayDirection H p I d
      · have ho' : Before (o d) y x := by simpa [rawOrders,he,Before.reverse_iff] using ho
        exact (spoke_symm I d y x g).mp (hc d hd y x ho' (by simpa [sign,he] using hs))
      · exact hc d hd x y (by simpa [rawOrders,he] using ho) (by simpa [sign,he] using hs)
  · rintro ⟨hb,ht,hc⟩
    refine ⟨hb,?_,?_⟩
    · intro d hd x hx y hy hn
      cases he : displayDirection H p I d
      · simpa [sign,he] using ht d hd y hy x hx hn.symm
      · simpa [sign,he] using ht d hd x hx y hy hn
    · intro d hd x y ho hs
      cases he : displayDirection H p I d
      · have ho' : Before (rawOrders H p I o d) y x := by simpa [rawOrders,he,Before.reverse_iff] using ho
        exact (spoke_symm I d y x g).mp (hc d hd y x ho' (by simpa [sign,he] using hs))
      · exact hc d hd x y (by simpa [rawOrders,he] using ho) (by simpa [sign,he] using hs)

theorem realizes_iff (o : Nat → List Nat) (g : Values X) :
    (assembly H p ls I).Realizes g o ↔
      (StandardNativeRowFamily.assembly H p ls I).Realizes g (rawOrders H p I o) := by
  change (∀ d ∈ displays I, ∀ x y, Before (o d) x y → sign H p I g d x y = .lt) ↔
    (∀ d ∈ displays I, ∀ x y, Before (rawOrders H p I o d) x y → signAt H p I g d x y = .lt)
  constructor <;> intro h d hd x y ho
  · cases e : displayDirection H p I d
    · have h' := h d hd y x (by simpa [rawOrders,e,Before.reverse_iff] using ho)
      simpa [sign,e] using h'
    · have h' := h d hd x y (by simpa [rawOrders,e] using ho)
      simpa [sign,e] using h'
  · cases e : displayDirection H p I d
    · have h' := h d hd y x (by simpa [rawOrders,e,Before.reverse_iff] using ho)
      simpa [sign,e] using h'
    · have h' := h d hd x y (by simpa [rawOrders,e] using ho)
      simpa [sign,e] using h'

/-- Whole-display order witnesses use the same assignments in either
    representation of the trial orders. -/
theorem attains_raw_iff (o : Nat → List Nat) (d : Nat) :
    (assembly H p ls I).Attains o d (o d) ↔
      (StandardNativeRowFamily.assembly H p ls I).Attains (rawOrders H p I o) d (rawOrders H p I o d) := by
  constructor
  · rintro ⟨g,hg,h⟩
    refine ⟨g,(intermediate_iff H p ls I o g).mp hg,?_⟩
    intro x y ho
    change signAt H p I g d x y = .lt
    cases e : displayDirection H p I d
    · have h' : sign H p I g d y x = .lt := h y x (by simpa [rawOrders,e,Before.reverse_iff] using ho)
      simpa [sign,e] using h'
    · have h' : sign H p I g d x y = .lt := h x y (by simpa [rawOrders,e] using ho)
      simpa [sign,e] using h'
  · rintro ⟨g,hg,h⟩
    refine ⟨g,(intermediate_iff H p ls I o g).mpr hg,?_⟩
    intro x y ho
    change sign H p I g d x y = .lt
    cases e : displayDirection H p I d
    · have h' : signAt H p I g d y x = .lt := h y x (by simpa [rawOrders,e,Before.reverse_iff] using ho)
      simpa [sign,e] using h'
    · have h' : signAt H p I g d x y = .lt := h x y (by simpa [rawOrders,e] using ho)
      simpa [sign,e] using h'

theorem product_rule_iff (o : Nat → List Nat) :
    (assembly H p ls I).ProductRule o ↔
      (StandardNativeRowFamily.assembly H p ls I).ProductRule (rawOrders H p I o) := by
  constructor
  · intro h hlocal
    obtain ⟨g,hg,hr⟩ := h (fun d hd => (attains_raw_iff H p ls I o d).mpr (hlocal d hd))
    exact ⟨g,(intermediate_iff H p ls I o g).mp hg,(realizes_iff H p ls I o g).mp hr⟩
  · intro h hlocal
    obtain ⟨g,hg,hr⟩ := h (fun d hd => (attains_raw_iff H p ls I o d).mp (hlocal d hd))
    exact ⟨g,(intermediate_iff H p ls I o g).mpr hg,(realizes_iff H p ls I o g).mpr hr⟩

end NspFormalization.StandardNativeOrientedAssembly
