import NspFormalization.ProjectedOwnerOnlySupport

set_option maxHeartbeats 1500000

namespace NspFormalization.ProjectedBottomSites
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction
open AgeExtensionSchedule HierarchicalProjectionReadout HierarchicalCopiedAge
open ProjectedOwnerReadout ProjectedMixedAlgebraicity ProjectedSupportDescent
open ProjectedSupportOwnerAncestry ProjectedCanonicalSupport ProjectedOwnerOnlySupport
open ProjectedProductFixer ProjectedSupportProduct ProjectedSupportEffectiveOwners
open ProjectedSupportComparisonWitness SiteCyclicDiagram Cslib.Complexity
open SafeBandProjectedAge (Scheme Copy copyLanguage)
universe v z
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)

section Values
variable {c : Copy P}

/-- The literal carrier of a read, not an abstract copy of an owner orbit. -/
def Value (r : Slot H P c) : Type v := match r with
  | .omitted => PUnit
  | .real => M.Point c
  | .owner d _ => Owner H P M ha d

noncomputable def value (r : Slot H P c) (x : M.Point c) : Value H P M ha r := match r with
  | .omitted => PUnit.unit
  | .real => x
  | .owner d hd => copyOwner H P M ha d c hd x

theorem value_eq (r : Slot H P c) (x y : M.Point c) :
    value H P M ha r x = value H P M ha r y ↔ agrees H P M ha r x y := by
  cases r with
  | omitted => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | real => rfl
  | owner d hd => rfl

/-- All owner reads of a real point factor through its actual bottom,
    including the case of a finite original sort. -/
theorem owner_agrees_bottom (r : Slot H P c) (hr : r ≠ .real)
    (x y : M.Point c) (hb : agrees H P M ha (bottomSlot H P c) x y) :
    agrees H P M ha r x y := by
  classical
  cases r with
  | omitted => trivial
  | real => exact (hr rfl).elim
  | owner d hd =>
    let hi := projected_participating_infinite H P M ha d c hd x
    obtain ⟨k,_⟩ := projected_bottom_ancestor H P M ha d c hd x hi
    have h : ProjectedMixedAlgebraicity.bottomOwner H P M ha c
        (NativeBottomFamily.chooseData c.1 hom nonhard) hi x =
        ProjectedMixedAlgebraicity.bottomOwner H P M ha c
        (NativeBottomFamily.chooseData c.1 hom nonhard) hi y := by
      simpa [bottomSlot,hi,agrees,ProjectedMixedAlgebraicity.bottomOwner] using hb
    change copyOwner H P M ha d c hd x = copyOwner H P M ha d c hd y
    exact congrArg (ownerAncestor H P M ha k) h

noncomputable def valueAct (r : Slot H P c) (g : Relabelling M.palette) :
    Value H P M ha r → Value H P M ha r := match r with
  | .omitted => id
  | .real => g.forward c
  | .owner d _ => (ownerAction H P M ha d).act g

theorem value_move (r : Slot H P c) (g : Relabelling M.palette) (x : M.Point c) :
    value H P M ha r (g.forward c x) =
      valueAct H P M ha r g (value H P M ha r x) := by
  cases r with
  | omitted => rfl
  | real => rfl
  | owner d hd => exact (copyOwner H P M ha d c hd).equivariant g x

end Values

section Sites
variable {I : Type z} {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles H P (c i) (e i)))
variable (i : I)
local notation "σ" => roles H P (c i) (e i)
local notation "D" => Sites H P M ref i

/-- Bottom records consist of literal owner values, with a singleton for a
    finite original sort. No identification between different copies is made. -/
abbrev Record := (j : Bool) → Value H P M ha (bottomSlot H P (σ j))

noncomputable def record (x : D) : Record H P M ha (c := c) (e := e) i :=
  fun j => value H P M ha (bottomSlot H P (σ j)) (x.val j)

/-- Exactly the realized pairs of bottom values on this actual site orbit. -/
noncomputable def BottomSite := Set.range (record H P M ha ref i)

noncomputable def toBottom (x : D) : BottomSite H P M ha ref i :=
  ⟨record H P M ha ref i x,⟨x,rfl⟩⟩

theorem toBottom_surjective : Function.Surjective (toBottom H P M ha ref i) := by
  rintro ⟨a,x,hx⟩
  exact ⟨x,Subtype.ext hx⟩

theorem toBottom_eq (x y : D) :
    toBottom H P M ha ref i x = toBottom H P M ha ref i y ↔
      same H P M ha (bottomReads H P σ) x.val y.val := by
  constructor
  · intro h j
    exact (value_eq H P M ha _ _ _).mp (congrFun (congrArg Subtype.val h) j)
  · intro h
    apply Subtype.ext
    funext j
    exact (value_eq H P M ha _ _ _).mpr (h j)

noncomputable def representative (q : BottomSite H P M ha ref i) : D :=
  Classical.choose (toBottom_surjective H P M ha ref i q)

theorem representative_spec (q : BottomSite H P M ha ref i) :
    toBottom H P M ha ref i (representative H P M ha ref i q) = q :=
  Classical.choose_spec (toBottom_surjective H P M ha ref i q)

theorem ancestor_value_eq (r : Reads H P σ) (hr : ∀ j, r j ≠ .real)
    (x y : D) (h : toBottom H P M ha ref i x = toBottom H P M ha ref i y) (j : Bool) :
    value H P M ha (r j) (x.val j) = value H P M ha (r j) (y.val j) :=
  (value_eq H P M ha _ _ _).mpr (owner_agrees_bottom H P M ha (r j) (hr j) _ _
    ((toBottom_eq H P M ha ref i x y).mp h j))

/-- The descended ancestor read, taking its values in the literal owner
    carrier (or the omitted singleton). -/
noncomputable def ancestorRead (r : Reads H P σ) (q : BottomSite H P M ha ref i) :
    (j : Bool) → Value H P M ha (r j) :=
  fun j => value H P M ha (r j) ((representative H P M ha ref i q).val j)

theorem ancestorRead_apply (r : Reads H P σ) (hr : ∀ j, r j ≠ .real)
    (x : D) (j : Bool) :
    ancestorRead H P M ha ref i r (toBottom H P M ha ref i x) j =
      value H P M ha (r j) (x.val j) :=
  ancestor_value_eq H P M ha ref i r hr _ _ (representative_spec H P M ha ref i _) j

theorem ancestorRead_eq (r : Reads H P σ) (hr : ∀ j, r j ≠ .real) (x y : D) :
    ancestorRead H P M ha ref i r (toBottom H P M ha ref i x) =
      ancestorRead H P M ha ref i r (toBottom H P M ha ref i y) ↔
      same H P M ha r x.val y.val := by
  constructor
  · intro h j
    apply (value_eq H P M ha _ _ _).mp
    have he := congrFun h j
    rwa [ancestorRead_apply H P M ha ref i r hr x j,ancestorRead_apply H P M ha ref i r hr y j] at he
  · intro h
    funext j
    rw [ancestorRead_apply H P M ha ref i r hr x j,ancestorRead_apply H P M ha ref i r hr y j]
    exact (value_eq H P M ha _ _ _).mpr (h j)

end Sites
end NspFormalization.ProjectedBottomSites
