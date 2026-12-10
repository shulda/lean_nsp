import NspFormalization.ProjectedSupportClosure
import NspFormalization.FineEdgeAlgebraicSupport

set_option maxHeartbeats 3500000

namespace NspFormalization.ProjectedCanonicalSupport
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge ProjectedOwnerReadout ProjectedMixedAlgebraicity
open ProjectedSupportComparisonWitness ProjectedSupportDescent ProjectedSupportProduct ProjectedSupportOwnerAncestry ProjectedSupportEffectiveOwners
open SafeBandCorrespondence SiteCyclicDiagram NativeSiteRecurrence
open CutGeometry TopCuts CoordinateForest OrbitAvoidance OrbitalRecurrenceTransfer
open FineOrbitIndex
open SafeBandProjectedAge (Scheme Copy copyLanguage copy_finite projected_finite)

universe v z
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)

/-- The actual readout of an index is unique in the representative fibre of
    any determining entry. -/
theorem determined_unique (a : Entry H P M ha) (d : CutIndex A)
    (y z : Owner H P M ha d)
    (hy : Determines H P M ha a (.inr ⟨d,y⟩))
    (hz : Determines H P M ha a (.inr ⟨d,z⟩)) : y = z := by
  obtain ⟨p,hp⟩ := represents_exists H P M ha a
  obtain ⟨q,hq,hqy⟩ := hy p hp
  obtain ⟨r,hr,hrz⟩ := hz p hp
  have he : q = r := Subtype.ext (hq.trans hr.symm)
  exact hqy.symm.trans (he ▸ hrz)

/-- Determination is transported by the actual automorphism on entries. -/
theorem determines_move (g : Relabelling M.palette) (a b : Entry H P M ha)
    (h : Determines H P M ha a b) :
    Determines H P M ha ((entryAction H P M ha).act g a) ((entryAction H P M ha).act g b) := by
  intro p hp
  have h' := represents_move H P M ha g⁻¹ hp
  rw [(entryAction H P M ha).inv_act] at h'
  have he := represents_move H P M ha g (h _ h')
  rwa [(realAction M.palette).act_inv] at he

/-- Moving a literal read moves its entire entry list. -/
theorem entries_move {c : Copy P} (r : Slot H P c) (x : M.Point c) (g : Relabelling M.palette) :
    entries H P M ha r (g.forward c x) = (entries H P M ha r x).map ((entryAction H P M ha).act g) := by
  cases r with
  | omitted => rfl
  | real => rfl
  | owner d hd =>
    simp only [entries,List.map_cons,List.map_nil]
    change [(Sum.inr ⟨d,copyOwner H P M ha d c hd (g.forward c x)⟩ : Entry H P M ha)] =
      [(Sum.inr ⟨d,(ownerAction H P M ha d).act g (copyOwner H P M ha d c hd x)⟩ : Entry H P M ha)]
    rw [← (copyOwner H P M ha d c hd).equivariant]
    rfl

section Product
variable {I : Type z} [DecidableEq I] {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles H P (c i) (e i)))
variable (i : I) (r : Reads H P (roles H P (c i) (e i)))
local notation "D" => Sites H P M ref i
local notation "L" => generatorFrame H P M ha ref i r

omit [DecidableEq I] in
theorem generatorFrame_move (g : Relabelling M.palette) (x : D) :
    L (siteAct H P M ref i g x) = (L x).map ((entryAction H P M ha).act g) := by
  unfold generatorFrame generatorEntries
  rw [List.map_append]
  change entries H P M ha (generatorSlot H P (r false)) (g.forward _ (x.val false)) ++
    entries H P M ha (generatorSlot H P (r true)) (g.forward _ (x.val true)) = _
  rw [entries_move,entries_move]

omit [DecidableEq I] in
/-- The covered values at each actual owner index have cardinality at most two.
    We do not count different representations of the same value separately. -/
abbrev CoveredOwner (x : D) (d : CutIndex A) :=
  {y : Owner H P M ha d // Covered H P M ha (L x) (.inr ⟨d,y⟩)}

omit [DecidableEq I] in
theorem covered_bound (x : D) (d : CutIndex A) :
    Finite (CoveredOwner H P M ha ref i r x d) ∧ Nat.card (CoveredOwner H P M ha ref i r x d) ≤ 2 := by
  classical
  let Y := CoveredOwner H P M ha ref i r x d
  have witness (y : Y) : ∃ j : Bool, ∃ a ∈ generatorEntries H P M ha ref i r x j,
      Determines H P M ha a (.inr ⟨d,y.val⟩) := by
    obtain ⟨a,ha',h⟩ := y.property
    rcases List.mem_append.mp ha' with hf | ht
    · exact ⟨false,a,hf,h⟩
    · exact ⟨true,a,ht,h⟩
  let code (y : Y) : Bool := Classical.choose (witness y)
  have inj : Function.Injective code := by
    intro y z he
    obtain ⟨a,ha',hya⟩ := Classical.choose_spec (witness y)
    obtain ⟨b,hb',hzb⟩ := Classical.choose_spec (witness z)
    change a ∈ generatorEntries H P M ha ref i r x (code y) at ha'
    change b ∈ generatorEntries H P M ha ref i r x (code z) at hb'
    rw [← he] at hb'
    have hab := generator_unique H P M ha ref i r x (code y) a b ha' hb'
    subst b
    exact Subtype.ext (determined_unique H P M ha a d y.val z.val hya hzb)
  exact ⟨Finite.of_injective code inj,by simpa using Nat.card_le_card_of_injective code inj⟩

omit [DecidableEq I] in
theorem covered_move (g : Relabelling M.palette) (x : D) (a : Entry H P M ha)
    (he : Covered H P M ha (L x) a) :
    Covered H P M ha (L (siteAct H P M ref i g x)) ((entryAction H P M ha).act g a) := by
  obtain ⟨b,hb,h⟩ := he
  refine ⟨(entryAction H P M ha).act g b,?_,determines_move H P M ha g b a h⟩
  rw [generatorFrame_move H P M ha ref i r g x]
  exact List.mem_map.mpr ⟨b,hb,rfl⟩

end Product

end NspFormalization.ProjectedCanonicalSupport
