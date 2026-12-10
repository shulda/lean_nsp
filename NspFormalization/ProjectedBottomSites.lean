import NspFormalization.ProjectedOrderedOwnerSupport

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

section Actions
variable {I : Type z} {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles H P (c i) (e i)))
variable (i : I)
local notation "D" => Sites H P M ref i

/-- Move a genuine owner site by an actual ambient automorphism. -/
noncomputable def bottomMove (g : Relabelling M.palette) (q : BottomSite H P M ha ref i) :
    BottomSite H P M ha ref i :=
  toBottom H P M ha ref i (siteAct H P M ref i g (representative H P M ha ref i q))

theorem bottomMove_toBottom (g : Relabelling M.palette) (x : D) :
    bottomMove H P M ha ref i g (toBottom H P M ha ref i x) =
      toBottom H P M ha ref i (siteAct H P M ref i g x) := by
  apply Subtype.ext
  funext j
  change value H P M ha _ (g.forward _ ((representative H P M ha ref i
    (toBottom H P M ha ref i x)).val j)) = value H P M ha _ (g.forward _ (x.val j))
  rw [value_move,value_move]
  exact congrArg (valueAct H P M ha _ g)
    (congrFun (congrArg Subtype.val (representative_spec H P M ha ref i (toBottom H P M ha ref i x))) j)

noncomputable def bottomAction : Action (Relabelling M.palette) (BottomSite H P M ha ref i) where
  act := bottomMove H P M ha ref i
  one_act q := by
    obtain ⟨x,rfl⟩ := toBottom_surjective H P M ha ref i q
    rw [bottomMove_toBottom]
    exact congrArg (toBottom H P M ha ref i) (siteAct_id H P M ref i x)
  mul_act g h q := by
    obtain ⟨x,rfl⟩ := toBottom_surjective H P M ha ref i q
    rw [bottomMove_toBottom,bottomMove_toBottom,bottomMove_toBottom]
    rfl

theorem ancestorRead_move (r : Reads H P (roles H P (c i) (e i))) (hr : ∀ j, r j ≠ .real)
    (g : Relabelling M.palette) (q : BottomSite H P M ha ref i) (j : Bool) :
    ancestorRead H P M ha ref i r (bottomMove H P M ha ref i g q) j =
      valueAct H P M ha (r j) g (ancestorRead H P M ha ref i r q j) := by
  obtain ⟨x,rfl⟩ := toBottom_surjective H P M ha ref i q
  rw [bottomMove_toBottom,ancestorRead_apply H P M ha ref i r hr,ancestorRead_apply H P M ha ref i r hr]
  exact value_move H P M ha (r j) g (x.val j)

abbrev BottomProduct := (i : I) → BottomSite H P M ha ref i

noncomputable def toProduct (x : ProductSites H P M ref) : BottomProduct H P M ha ref :=
  fun i => toBottom H P M ha ref i (x i)

theorem toProduct_surjective : Function.Surjective (toProduct H P M ha ref) := by
  intro q
  exact ⟨fun i => representative H P M ha ref i (q i),
    funext fun i => representative_spec H P M ha ref i (q i)⟩

noncomputable def bottomProductAction :
    Action (I → Relabelling M.palette) (BottomProduct H P M ha ref) where
  act g q i := bottomMove H P M ha ref i (g i) (q i)
  one_act q := funext fun i => (bottomAction H P M ha ref i).one_act (q i)
  mul_act g h q := funext fun i => (bottomAction H P M ha ref i).mul_act (g i) (h i) (q i)

theorem toProduct_move (g : I → Relabelling M.palette) (x : ProductSites H P M ref) :
    toProduct H P M ha ref ((productSiteAction H P M ref).act g x) =
      (bottomProductAction H P M ha ref).act g (toProduct H P M ha ref x) :=
  funext fun i => (bottomMove_toBottom H P M ha ref i (g i) (x i)).symm

variable [DecidableEq I]

theorem toProduct_update (x : ProductSites H P M ref) (i : I) (y : Sites H P M ref i) :
    toProduct H P M ha ref (Function.update x i y) =
      Function.update (toProduct H P M ha ref x) i (toBottom H P M ha ref i y) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [toProduct]
  · simp [toProduct,Function.update_of_ne hj]

variable (E : Setoid (BottomProduct H P M ha ref))

/-- The pullback from the actual owner product automatically contains the
    bottom-site kernel in every factor slice. -/
theorem pullback_bottom (i : I) (b : ProductSites H P M ref) (x y : Sites H P M ref i)
    (hb : same H P M ha (bottomReads H P (roles H P (c i) (e i))) x.val y.val) :
    (slice (Setoid.comap (toProduct H P M ha ref) E) i b).r x y := by
  change E.r (toProduct H P M ha ref (Function.update b i x)) (toProduct H P M ha ref (Function.update b i y))
  rw [toProduct_update,toProduct_update,(toBottom_eq H P M ha ref i x y).mpr hb]

omit [DecidableEq I] in
theorem pullback_invariant
    (hE : FineTableAffineFibres.Invariant (bottomProductAction H P M ha ref).act E) :
    FineTableAffineFibres.Invariant (productSiteAction H P M ref).act
      (Setoid.comap (toProduct H P M ha ref) E) := by
  intro g x y h
  change E.r (toProduct H P M ha ref ((productSiteAction H P M ref).act g x))
    (toProduct H P M ha ref ((productSiteAction H P M ref).act g y))
  rw [toProduct_move,toProduct_move]
  exact hE g _ _ h

end Actions


section Operations
open ProjectedOrderedOwnerSupport
variable (f : Operation M.Point 2) (hf : ListPreserving M.palette f)

include hf in
/-- Literal read equality is preserved by the same binary list polymorphism. -/
theorem value_combine_eq {d : Copy P} (r : Slot H P d) (x y u w : M.Point d)
    (hx : value H P M ha r x = value H P M ha r u)
    (hy : value H P M ha r y = value H P M ha r w) :
    value H P M ha r (f d (two x y)) = value H P M ha r (f d (two u w)) := by
  cases r with
  | omitted => rfl
  | real =>
    change x = u at hx
    change y = w at hy
    rw [hx,hy]
  | owner a ha' =>
    exact copyOwner_preserved H P M ha f hf a d d ha' ha' x y u w hx hy

variable {I : Type z} {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles H P (c i) (e i)))
variable (i : I)
local notation "D" => Sites H P M ref i

/-- Coordinatewise list polymorphism descends to the genuine bottom image. -/
noncomputable def bottomCombine (a b : BottomSite H P M ha ref i) : BottomSite H P M ha ref i :=
  toBottom H P M ha ref i (siteCombine H P M ref f hf i
    (representative H P M ha ref i a) (representative H P M ha ref i b))

theorem bottomCombine_toBottom (x y : D) :
    bottomCombine H P M ha f hf ref i (toBottom H P M ha ref i x) (toBottom H P M ha ref i y) =
      toBottom H P M ha ref i (siteCombine H P M ref f hf i x y) := by
  apply Subtype.ext
  funext j
  apply value_combine_eq H P M ha f hf
  · exact congrFun (congrArg Subtype.val (representative_spec H P M ha ref i (toBottom H P M ha ref i x))) j
  · exact congrFun (congrArg Subtype.val (representative_spec H P M ha ref i (toBottom H P M ha ref i y))) j

/-- The descended binary operation on independent products of actual owner sites. -/
noncomputable def bottomProductCombine (a b : BottomProduct H P M ha ref) : BottomProduct H P M ha ref :=
  fun i => bottomCombine H P M ha f hf ref i (a i) (b i)

theorem toProduct_combine (x y : ProductSites H P M ref) :
    toProduct H P M ha ref (productCombine H P M ref f hf x y) =
      bottomProductCombine H P M ha f hf ref (toProduct H P M ha ref x) (toProduct H P M ha ref y) :=
  funext fun i => (bottomCombine_toBottom H P M ha f hf ref i (x i) (y i)).symm

variable (E : Setoid (BottomProduct H P M ha ref))

theorem pullback_preserves
    (hE : ∀ a b x y, E.r a b → E.r x y →
      E.r (bottomProductCombine H P M ha f hf ref a x) (bottomProductCombine H P M ha f hf ref b y))
    (a b x y : ProductSites H P M ref)
    (hab : (Setoid.comap (toProduct H P M ha ref) E).r a b)
    (hxy : (Setoid.comap (toProduct H P M ha ref) E).r x y) :
    (Setoid.comap (toProduct H P M ha ref) E).r
      (productCombine H P M ref f hf a x) (productCombine H P M ref f hf b y) := by
  change E.r (toProduct H P M ha ref (productCombine H P M ref f hf a x))
    (toProduct H P M ha ref (productCombine H P M ref f hf b y))
  rw [toProduct_combine,toProduct_combine]
  exact hE _ _ _ _ hab hxy

end Operations

section Full
open HierarchicalRankCoverage NativeInactiveSites NativeBottomFamily ProjectedOrderedOwnerSupport
variable {n' : (allHierarchy hom normal nonhard).Rank → Nat} (P' : Scheme S n')
variable (M' : Model.{0,v,0} (copyLanguage P' A))
variable (ha' : ExactAge (allHierarchy hom normal nonhard) P' M')
local notation "H'" => allHierarchy hom normal nonhard
variable {I : Type z} [Finite I] [DecidableEq I] {c' e' : I → Copy P'}
variable (ref' : (i : I) → Site M'.Point (roles (allHierarchy hom normal nonhard) P' (c' i) (e' i)))

/-- Ordered ancestor kernel of an equivalence on the genuine product of
    bottom-owner sites. Bottom saturation is automatic under pullback. -/
theorem full_ordered_bottom_kernel
    (E' : Setoid (BottomProduct H' P' M' ha' ref'))
    (homM' : ∀ J : Copy P' → Type v, ExtendsFiniteIsomorphisms M'.palette J)
    (hE' : FineTableAffineFibres.Invariant (bottomProductAction H' P' M' ha' ref').act E')
    (p : ∀ i, ProjectedComparisonMasks.Site H' P' (c' i) (e' i))
    (hp : ∀ i, SiteCyclicDiagram.Read M'.palette (ref' i) (ref' i) false true = (p i).label)
    (hne : ∀ i, c' i ≠ e' i)
    (hinactive : ∀ i, Inactive (fun s => chooseData s hom nonhard) (A.colour (c' i).1 (e' i).1 (p i).left (p i).right))
    (f : Operation M'.Point 2) (hf : ListPreserving M'.palette f) (hi : OwnerInjective H' P' M' ha' f)
    (hpres : ∀ a b x y, E'.r a b → E'.r x y →
      E'.r (bottomProductCombine H' P' M' ha' f hf ref' a x) (bottomProductCombine H' P' M' ha' f hf ref' b y)) :
    ∃ r : ∀ i, Reads H' P' (roles H' P' (c' i) (e' i)),
      (∀ i j, r i j ≠ .real) ∧
      (∀ i x, Irredundant H' P' M' ha' ref' i (r i) x) ∧
      (∀ x y : BottomProduct H' P' M' ha' ref', E'.r x y ↔
        ∀ i, ancestorRead H' P' M' ha' ref' i (r i) (x i) =
          ancestorRead H' P' M' ha' ref' i (r i) (y i)) := by
  let E := Setoid.comap (toProduct H' P' M' ha' ref') E'
  obtain ⟨r,hr,hir,hker⟩ := full_ordered_owner_kernel P' M' ha' ref' E homM'
    (pullback_invariant H' P' M' ha' ref' E' hE') p hp hne hinactive
    (pullback_bottom H' P' M' ha' ref' E') f hf hi
    (pullback_preserves H' P' M' ha' f hf ref' E' hpres)
  refine ⟨r,hr,hir,?_⟩
  intro x y
  obtain ⟨u,rfl⟩ := toProduct_surjective H' P' M' ha' ref' x
  obtain ⟨w,rfl⟩ := toProduct_surjective H' P' M' ha' ref' y
  change E.r u w ↔ _
  rw [hker u w]
  constructor
  · intro h i
    exact (ancestorRead_eq H' P' M' ha' ref' i (r i) (hr i) (u i) (w i)).mpr (h i)
  · intro h i
    exact (ancestorRead_eq H' P' M' ha' ref' i (r i) (hr i) (u i) (w i)).mp (h i)

end Full

end NspFormalization.ProjectedBottomSites
