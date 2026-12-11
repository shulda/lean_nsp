import NspFormalization.StandardNativeRowReadout
import NspFormalization.StandardNativeStarRowCompleteness
import NspFormalization.StandardChildController

namespace NspFormalization.StandardNativeRowFamily

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowReadout StandardNativeRowSemantics
open StandardNativeStarRowCompleteness (SpokeLists StarWitness starLists_iff star_query_exact)
open StandardParentQueries (Values Holds All)
open StandardRowStateSize (ChildState)
open StandardIndexedCertificate (left_mem right_mem)
open StandardWindowAudit (Protected ProtectedRel)
open StandardProtectedLevelMotion (config)
open HierarchicalProjectionReadout SafeBandCorrespondence BinaryExtraction Cslib.Complexity
open Cslib.Logic.PL hiding occurrences
attribute [local instance] Atlas.order

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)

/-- The common witness type is independent of the child packet. -/
def Base (g : Values X) : Prop := ChildTies H p I g ∧ OldMask I (mask H ls) g ∧ RowLists I baseRow g

def Full (g : Values X) : Prop := Base H p ls I g ∧ All g I.1

/-- Outside a represented common chart the auxiliary comparison is constant.
    Exact geometric uses below always supply a realized display. -/
noncomputable def chosenRead (g : Values X) (d : Nat) : Option (DisplayRead H p I g d) := by
  classical
  exact if h : Nonempty (DisplayRead H p I g d) then some (Classical.choice h) else none

noncomputable def leAt (g : Values X) (d x y : Nat) : Prop :=
  match chosenRead H p I g d with
  | some R => R.read x ≤ R.read y
  | none => True

noncomputable def signAt (g : Values X) (d x y : Nat) : Ordering :=
  match chosenRead H p I g d with
  | some R => R.sign H p x y
  | none => .eq

theorem le_refl (g : Values X) (d x : Nat) : leAt H p I g d x x := by
  unfold leAt
  cases chosenRead H p I g d <;> simp

theorem le_trans (g : Values X) (d x y z : Nat) : leAt H p I g d x y → leAt H p I g d y z → leAt H p I g d x z := by
  unfold leAt
  cases chosenRead H p I g d with
  | none => simp
  | some R => exact fun hx hy => Preorder.le_trans _ _ _ hx hy

theorem le_total (g : Values X) (d x y : Nat) : leAt H p I g d x y ∨ leAt H p I g d y x := by
  unfold leAt
  cases chosenRead H p I g d with
  | none => simp
  | some R => exact LinearOrder.le_total _ _

theorem sign_weak (g : Values X) (d x y : Nat) : signAt H p I g d x y ≠ .gt ↔ leAt H p I g d x y := by
  unfold signAt leAt
  cases chosenRead H p I g d with
  | none => simp
  | some R => exact R.sign_weak H p x y

theorem sign_tie (g : Values X) (d x y : Nat) : signAt H p I g d x y = .eq ↔ leAt H p I g d x y ∧ leAt H p I g d y x := by
  unfold signAt leAt
  cases chosenRead H p I g d with
  | none => simp
  | some R =>
    change R.sign H p x y = .eq ↔ R.read x ≤ R.read y ∧ R.read y ≤ R.read x
    rw [R.sign_eq H p x y]
    exact ⟨fun h => ⟨h.le,h.ge⟩,fun h => le_antisymm h.1 h.2⟩

def displays : List Nat := (StandardRowOrder.active I).map Prod.fst

def active (d : Nat) : List Nat := StandardRowTable.centres (d,[],I)

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem active_iff (d x : Nat) : x ∈ active I d ↔ d ≠ 0 ∧ ∃ a ∈ occurrences I, display a.2 = d ∧ child a.2 = x := by
  rw [active,StandardChildRound.centres_initial,StandardRowOrder.mem_active,StandardRowOrder.mem_keys]
  simp only [StandardRowOrder.blockKey,Prod.mk.injEq]
  tauto

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem display_of_active (d x : Nat) (hx : x ∈ active I d) : d ∈ displays I :=
  List.mem_map.mpr ⟨(d,x),(StandardChildRound.centres_initial I d x).mp hx,rfl⟩

noncomputable def family (d : Nat) : RowSearch.Family Nat (Values X) where
  active := active I d
  row x := ⟨RowSearch.drop x (active I d),Base H p ls I,fun y g => SpokeLists I d x y g,fun g y => signAt H p I g d x y⟩
  full := Full H p ls I
  le g x y := leAt H p I g d x y
  le_refl g x := le_refl H p I g d x
  le_trans g x y z := le_trans H p I g d x y z
  le_total g x y := le_total H p I g d x y
  targets_iff x _ y := RowSearch.mem_drop x y _
  sign_weak x g y := sign_weak H p I g d x y
  sign_tie x g y := sign_tie H p I g d x y
  full_base _ hg _ _ := hg.1
  full_list _ hg _ _ _ _ := fun b hb _ => hg.2 b hb

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem spoke_symm (d x y : Nat) (g : Values X) : SpokeLists I d x y g ↔ SpokeLists I d y x g := by
  have he (a b : Name) : selected (d,x,true,[y]) a b = true ↔ selected (d,y,true,[x]) a b = true := by
    simp only [selected_iff,List.mem_singleton]
    tauto
  constructor <;> intro h b hb hs
  · exact h b hb ((he _ _).mpr hs)
  · exact h b hb ((he _ _).mp hs)

noncomputable def assembly : RowSearch.Assembly Nat Nat (Values X) where
  displays := displays I
  family := family H p ls I
  base := Base H p ls I
  base_eq _ _ _ _ := rfl
  lists_symm d _ x _ y _ g := spoke_symm I d x y g

theorem assembly_matches : StandardChildRound.Matches (assembly H p ls I) I := by
  refine ⟨fun k hk => List.mem_map.mpr ⟨k,hk,rfl⟩,fun _ _ => rfl⟩

end NspFormalization.StandardNativeRowFamily
