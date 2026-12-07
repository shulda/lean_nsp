import NspFormalization.CanonicalCutOperations
import NspFormalization.NativeHiddenRootedClassification
import NspFormalization.StandardSortFactors
import NspFormalization.CoordinateEssentiality

namespace NspFormalization.NativeBottomFamily
noncomputable section
open ActualCutForest CoordinateCharts CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction
open OwnerSupportStabilizers PacketSwaps Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- Actual selected bottom coordinate on one real sort. Finite sorts are
    collapsed, without introducing a fictitious point on an empty sort. -/
structure Data (A : Palette.{0,v,0} S X) (s : S) where
  carrier : Type v
  palette : Palette.{0,v,0} Unit (fun _ => carrier)
  coord : Coordinate A s palette
  cut : Setoid (X s)
  invariant : ColourInvariant (A.colour s s) cut
  kernel : ∀ x y, cut.r x y ↔ coord.value x = coord.value y
  floor : TopCuts.AboveFloor A s cut
  bottom : Infinite (X s) → TwoPointClasses cut ∨
    ((∀ x y : X s, cut.r x y ↔ x = y) ∧
      ∀ D : Setoid (X s), ColourInvariant (A.colour s s) D → ¬ TwoPointClasses D)
  small : Finite (X s) → Subsingleton carrier
  large : Infinite (X s) → Infinite carrier
  finiteColours : ∀ t u, Finite (palette.Colour t u)
  readExternal : ∀ x y z w, ¬ cut.r x y → ¬ cut.r z w →
    coord.read (A.colour s s x y) = coord.read (A.colour s s z w) →
    A.colour s s x y = A.colour s s z w

variable (s : S)

def allCut : Setoid (X s) := ⟨fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩⟩

instance : Subsingleton (Quotient (allCut (X := X) s)) :=
  ⟨fun a b => Quotient.inductionOn₂ a b (fun _ _ => Quotient.sound trivial)⟩

def collapsedPalette : Palette.{0,v,0} Unit (fun _ => Quotient (allCut (X := X) s)) where
  Colour _ _ := Unit
  colour _ _ _ _ := ()
  identity _ := ()
  identity_iff _ _ _ := ⟨fun _ => Subsingleton.elim _ _,fun _ => rfl⟩
  converse _ _ _ := ()
  colour_converse _ _ _ _ := rfl

def collapsedCoordinate : Coordinate A s (collapsedPalette (X := X) s) where
  value := Quotient.mk (allCut s)
  onto := Quotient.mk_surjective
  read _ := ()
  reads _ _ := rfl
  lift_edges a b c d _ := by
    obtain ⟨x,hx⟩ := Quotient.mk_surjective a
    refine ⟨x,x,x,x,hx,?_,?_,?_,rfl⟩ <;> exact Subsingleton.elim _ _

def finiteData (h : Finite (X s)) : Data A s where
  carrier := Quotient (allCut s)
  palette := collapsedPalette s
  coord := collapsedCoordinate s
  cut := allCut s
  invariant := fun _ _ _ _ _ => Iff.rfl
  kernel _ _ := ⟨fun _ => Subsingleton.elim _ _,fun _ => trivial⟩
  floor _ _ _ _ _ _ := trivial
  bottom hi := (hi.not_finite h).elim
  small _ := inferInstance
  large hi := (hi.not_finite h).elim
  finiteColours _ _ := inferInstanceAs (Finite Unit)
  readExternal _ _ _ _ h _ _ := (h trivial).elim

variable [∀ t r, Finite (A.Colour t r)]

def identityCoordinate : Coordinate A s (StandardSortFactors.selfPalette A s) where
  value := id
  onto := Function.surjective_id
  read := id
  reads _ _ := rfl
  lift_edges a b c d h := ⟨a,b,c,d,rfl,rfl,rfl,rfl,h⟩

include s in
noncomputable def identityData [Infinite (X s)]
    (hm : ∀ E : Setoid (X s), ColourInvariant (A.colour s s) E → ¬ TwoPointClasses E) : Data A s where
  carrier := X s
  palette := StandardSortFactors.selfPalette A s
  coord := identityCoordinate s
  cut := Setoid.ker id
  invariant := fun a b c d h => by
    change a = b ↔ c = d
    rw [← A.identity_iff s a b,← A.identity_iff s c d,h]
  kernel _ _ := Iff.rfl
  floor D hD hTwo := (hm D hD hTwo).elim
  bottom _ := Or.inr ⟨fun _ _ => Iff.rfl,hm⟩
  small h := (Infinite.not_finite h).elim
  large h := h
  finiteColours _ _ := inferInstanceAs (Finite (A.Colour s s))
  readExternal _ _ _ _ _ _ h := h

variable [Finite S] [DecidableEq S]
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hh hno in
noncomputable def packetData [Infinite (X s)] (E : Setoid (X s))
    (hE : ColourInvariant (A.colour s s) E) (hTwo : TwoPointClasses E) : Data A s := by
  let ht := full_edge_transitive hh
  let P := Packet.ofCut hTwo hE ht (Infinite.natEmbedding (X s) 0)
  let hn := StandardNonhard.no_nae hno (fun _ => relocates_of_homogeneous hh)
  have he (x y : X s) : P.Domain x y ↔ E.r x y := Packet.ofCut_domain_iff hTwo hE ht _ x y
  have hfloor := (NativeHiddenRootedClassification.bottom_inputs hh hno hE (Or.inl hTwo)).1
  refine {
    carrier := P.Owner
    palette := P.ownerPalette ht hn
    coord := P.coordinate ht hn
    cut := E
    invariant := hE
    kernel := fun x y => (he x y).symm.trans (P.owner_eq_iff x y).symm
    floor := hfloor
    bottom := fun _ => Or.inl hTwo
    small := fun h => (Infinite.not_finite h).elim
    large := fun _ => StandardSortFactors.owner_infinite P
    finiteColours := fun _ _ => P.finite_colours
    readExternal := ?_ }
  intro x y z w hxy hzw hr
  have hx : A.colour s s x y ≠ P.m := fun h => hxy ((he x y).mp (Or.inr ((P.reads x y).mp h)))
  have hz : A.colour s s z w ≠ P.m := fun h => hzw ((he z w).mp (Or.inr ((P.reads z w).mp h)))
  exact (P.fine_read _ hx).symm.trans ((congrArg P.fine hr).trans (P.fine_read _ hz))

/-- The selected simultaneous family is defined for every sort, including
    empty sorts, and requires no quotient homogeneity. -/
noncomputable def chooseData : Data A s := by
  classical
  by_cases h : Finite (X s)
  · exact finiteData s h
  · let : Infinite (X s) := not_finite_iff_infinite.mp h
    by_cases hm : ∃ E : Setoid (X s), ColourInvariant (A.colour s s) E ∧ TwoPointClasses E
    · exact packetData s hh hno hm.choose hm.choose_spec.1 hm.choose_spec.2
    · exact identityData s (fun E hE he => hm ⟨E,hE,he⟩)

end
end NspFormalization.NativeBottomFamily

namespace NspFormalization.NativeBottomFamily
noncomputable section
open ActualCutForest CoordinateCharts CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction
open OwnerSupportStabilizers PacketSwaps Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
namespace Data
variable {s : S} (D : Data A s)

/-- The selected coordinate is exactly the quotient of the selected real cut. -/
def quotientMap : Quotient D.cut → D.carrier :=
  Quotient.lift D.coord.value (fun x y h => (D.kernel x y).mp h)

theorem quotientMap_bijective : Function.Bijective D.quotientMap := by
  constructor
  · intro a b h
    revert h
    refine Quotient.inductionOn₂ a b ?_
    intro x y he
    exact Quotient.sound ((D.kernel x y).mpr he)
  · intro y
    obtain ⟨x,hx⟩ := D.coord.onto y
    exact ⟨Quotient.mk D.cut x,hx⟩

theorem proper (hi : Infinite (X s)) : TopCuts.Proper D.cut := by
  let : Infinite D.carrier := D.large hi
  let e := Infinite.natEmbedding D.carrier
  obtain ⟨a,ha⟩ := D.coord.onto (e 0)
  obtain ⟨b,hb⟩ := D.coord.onto (e 1)
  refine ⟨a,b,fun h => ?_⟩
  have he := (D.kernel a b).mp h
  rw [ha,hb] at he
  exact Nat.zero_ne_one (e.injective he)

abbrev index (hi : Infinite (X s)) : CutIndex A :=
  ⟨⟨s,⟨D.cut,D.invariant⟩⟩,D.floor,D.proper hi⟩

theorem index_infinite (hi : Infinite (X s)) : Infinite (D.index hi).Point := by
  let : Infinite D.carrier := D.large hi
  exact Infinite.of_surjective D.quotientMap D.quotientMap_bijective.2

/-- Exact compatibility with the actual operation on the bottom cut. -/
theorem quotient_induced (hi : Infinite (X s)) {n : Nat}
    {f : Operation X n} (hf : ListPreserving A f) (xs : Fin n → (D.index hi).Point) :
    D.quotientMap (CanonicalCutOperations.induced (D.index hi) f xs) =
      D.coord.induced f () (fun i => D.quotientMap (xs i)) := by
  let r (i : Fin n) := CanonicalCutOperations.rep (D.index hi) (xs i)
  have he (i : Fin n) : D.quotientMap (xs i) = D.coord.value (r i) := by
    change D.quotientMap (xs i) = D.quotientMap (Quotient.mk D.cut (r i))
    exact congrArg D.quotientMap (CanonicalCutOperations.rep_eq (D.index hi) (xs i)).symm
  change D.coord.value (f s r) = _
  rw [funext he]
  exact (D.coord.induced_eq hf r).symm

theorem induced_injective_of_index (hi : Infinite (X s)) {n : Nat}
    {f : Operation X n} (hf : ListPreserving A f)
    (hinj : Function.Injective (CanonicalCutOperations.induced (D.index hi) f)) :
    Function.Injective (D.coord.induced f ()) := by
  intro x y h
  let r (i : Fin n) : (D.index hi).Point := Quotient.mk D.cut (D.coord.rep (x i))
  let t (i : Fin n) : (D.index hi).Point := Quotient.mk D.cut (D.coord.rep (y i))
  have hr : (fun i => D.quotientMap (r i)) = x := funext (fun i => D.coord.value_rep _)
  have ht : (fun i => D.quotientMap (t i)) = y := funext (fun i => D.coord.value_rep _)
  have he : CanonicalCutOperations.induced (D.index hi) f r =
      CanonicalCutOperations.induced (D.index hi) f t := by
    apply D.quotientMap_bijective.1
    rw [D.quotient_induced hi hf,D.quotient_induced hi hf,hr,ht,h]
  rw [← hr,← ht,hinj he]

variable [∀ t r, Finite (A.Colour t r)]

/-- Transfer a single common injection on canonical infinite kinds to the
    chosen bottom coordinate by its actual cut alias. Finite coordinates
    are subsingleton and need no injective witness of their own. -/
theorem induced_injective (ht : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
    {f : Operation X 2} (hf : ListPreserving A f)
    (hi : ∀ k : InfiniteKind A, Function.Injective (CanonicalCutOperations.induced (pick k.val) f)) :
    Function.Injective (D.coord.induced f ()) := by
  classical
  by_cases hfin : Finite (X s)
  · let : Subsingleton D.carrier := D.small hfin
    exact fun _ _ _ => Subsingleton.elim _ _
  · let hx : Infinite (X s) := not_finite_iff_infinite.mp hfin
    let c := D.index hx
    let : Infinite c.Point := D.index_infinite hx
    have hk := (CutIndex.kind_eq_iff c (pick c.kind)).mp (pick_kind c.kind).symm
    let e := CutIndex.cutEquiv_of_maps ht hfree hk.1.some hk.2.some
    let k : InfiniteKind A := ⟨c.kind,Infinite.of_injective e.equiv e.equiv.injective⟩
    have he : Function.Injective (CanonicalCutOperations.induced (pick c.kind) f) := hi k
    have hc : Function.Injective (CanonicalCutOperations.induced c f) :=
      (CanonicalCutOperations.injective_of_alias ht e.hom e.equiv.bijective hf).mpr he
    exact D.induced_injective_of_index hx hf hc

omit [∀ t r, Finite (A.Colour t r)] in
/-- The external part of any real higher cut has an injective fine readout. -/
theorem read_internal {E : Setoid (X s)} {a b : A.Colour s s}
    (ha : OneSidedSpokes.Internal (A := A) E D.cut a)
    (hb : OneSidedSpokes.Internal (A := A) E D.cut b)
    (h : D.coord.read a = D.coord.read b) : a = b := by
  obtain ⟨x,y,_,hx,rfl⟩ := ha
  obtain ⟨z,w,_,hz,rfl⟩ := hb
  exact D.readExternal _ _ _ _ hx hz h

end Data

variable [∀ t r, Finite (A.Colour t r)] [Finite S] [DecidableEq S] [∀ t, Countable (X t)]
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

/-- One actual ambient operation supplies all selected bottom injections
    simultaneously with all canonical infinite-cut injections. -/
theorem common_of_recurrentRanks (hr : NativeSiteRecurrence.RecurrentRanks A) :
    ∃ f : Operation X 2, ListPreserving A f ∧ Canonical A f ∧
      (∀ k : InfiniteKind A, Function.Injective (CanonicalCutOperations.induced (pick k.val) f)) ∧
      ∀ t, Function.Injective ((chooseData t hh hno).coord.induced f ()) := by
  obtain ⟨f,hf,hc,hi⟩ := CanonicalCutOperations.common_of_recurrentRanks hh hno hr
  exact ⟨f,hf,hc,hi,fun t => (chooseData t hh hno).induced_injective
    (full_edge_transitive hh) (StandardNonhard.obstructionFree hno hh) hf hi⟩

end
end NspFormalization.NativeBottomFamily

namespace NspFormalization.NativeBottomFamily
noncomputable section
open ActualCutForest CoordinateCharts CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction
open OwnerSupportStabilizers PacketSwaps Cslib.Complexity RelativeOperations
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

namespace Data
variable {s : S} (D : Data A s)
variable (E : Setoid (X s))

/-- Read a higher cut from its actual bottom owner. -/
def higherMap (q : D.carrier) : Quotient E := Quotient.mk E (D.coord.rep q)

theorem higherMap_value (href : Refines D.cut E) (x : X s) :
    D.higherMap E (D.coord.value x) = Quotient.mk E x :=
  Quotient.sound (href _ _ ((D.kernel _ _).mpr (D.coord.value_rep _)))

def higherCut : Setoid D.carrier := Setoid.ker (D.higherMap E)

theorem higherCut_iff (href : Refines D.cut E) (x y : X s) :
    E.r x y ↔ (D.higherCut E).r (D.coord.value x) (D.coord.value y) := by
  change E.r x y ↔ D.higherMap E (D.coord.value x) = D.higherMap E (D.coord.value y)
  rw [D.higherMap_value E href,D.higherMap_value E href]
  exact ⟨Quotient.sound,Quotient.exact⟩

theorem higherCut_invariant (href : Refines D.cut E) (hE : ColourInvariant (A.colour s s) E) :
    ColourInvariant (D.palette.colour () ()) (D.higherCut E) := by
  intro a b c d h
  obtain ⟨x,y,z,w,hx,hy,hz,hw,hcol⟩ := D.coord.lift_edges a b c d h
  rw [← hx,← hy,← hz,← hw]
  exact (D.higherCut_iff E href x y).symm.trans ((hE _ _ _ _ hcol).trans (D.higherCut_iff E href z w))

theorem internal_nonempty (hne : ¬ Refines E D.cut) :
    ∃ r, OneSidedSpokes.Internal (A := A) E D.cut r := by
  classical
  by_contra h
  apply hne
  intro x y he
  by_contra hn
  exact h ⟨A.colour s s x y,x,y,he,hn,rfl⟩

end Data

variable [∀ t r, Finite (A.Colour t r)] [Finite S] [DecidableEq S]
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
local notation "C" => (fun t => Data.coord (chooseData t hh hno))

/-- RESET on the actual selected family needs only the relative rotation
    table on this class and the existing common ambient injection. -/
theorem reset_of_rotations (hn : ∀ I : S → Type v, TriangleNormal A I)
    {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)
    (hi : ∀ k : InfiniteKind A, Function.Injective (CanonicalCutOperations.induced (pick k.val) f))
    {s : S} (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (href : Refines (chooseData s hh hno).cut E) (hstrict : ¬ Refines E (chooseData s hh hno).cut)
    (o : X s) (cl : AmbientClone A)
    (rot : NativeResetAlignment.RotationTables C (chooseData s hh hno).cut E
      ((chooseData s hh hno).higherCut E) o cl) : HiddenSpokeRepresentatives.Aligns A E := by
  let D := chooseData s hh hno
  exact NativeResetAlignment.reset hE hn hh hf hc C
    (fun t => (chooseData t hh hno).induced_injective (full_edge_transitive hh)
      (StandardNonhard.obstructionFree hno hh) hf hi)
    D.kernel (D.higherCut E) (D.higherCut_iff E href) o
    (D.internal_nonempty E hstrict) (fun _ _ => D.read_internal) cl rot

end
end NspFormalization.NativeBottomFamily

namespace NspFormalization.NativeBottomFamily
noncomputable section
open ActualCutForest CoordinateCharts CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction
open OwnerSupportStabilizers PacketSwaps Cslib.Complexity RelativeOperations
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- Postcomposition by one real relabelling keeps all the induced cut
    injections, since the descended action is bijective. -/
theorem postcompose_cut_injective (c : CutIndex A) (a : Relabelling A) {n : Nat}
    {f : Operation X n} (hi : Function.Injective (CanonicalCutOperations.induced c f)) :
    Function.Injective (CanonicalCutOperations.induced c (postcompose a f)) := by
  intro x y he
  apply hi
  apply c.action.act_injective a
  exact he

theorem postcompose_canonical (a : Relabelling A) {f : Operation X 2} (hc : Canonical A f) :
    Canonical A (postcompose a f) := by
  intro s t e d e' d' he hd
  have preserves (u w : Edge X s t) : colour A (applyEdge (postcompose a f) u w) =
      colour A (applyEdge f u w) := a.preserves _ _ _ _
  rw [preserves,preserves]
  exact hc s t e d e' d' he hd

variable [∀ t r, Finite (A.Colour t r)] [Finite S] [DecidableEq S]
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {s : S}

/-- The same ambient injection can be normalized over one actual class
    representative, retaining injection on every canonical owner cut. -/
theorem normalized_common (o : X s) {f : Operation X 2}
    (hf : ListPreserving A f) (hc : Canonical A f)
    (hi : ∀ k : InfiniteKind A, Function.Injective (CanonicalCutOperations.induced (pick k.val) f)) :
    ∃ g : Operation X 2, ListPreserving A g ∧ Canonical A g ∧
      Pins (pairAssignment.{0,v,v} (o,o)) g ∧
      (∀ k : InfiniteKind A, Function.Injective (CanonicalCutOperations.induced (pick k.val) g)) ∧
      ∀ t, Function.Injective ((chooseData t hh hno).coord.induced g ()) := by
  obtain ⟨a,ha⟩ := ResetFrameFold.normalize (pairAssignment.{0,v,v} (o,o)) hf
    (pairSlots_finite s s) (relocates_of_homogeneous hh)
  let g := postcompose a f
  have hg := postcompose_preserves a hf
  have hgi (k : InfiniteKind A) : Function.Injective (CanonicalCutOperations.induced (pick k.val) g) :=
    postcompose_cut_injective (pick k.val) a (hi k)
  exact ⟨g,hg,postcompose_canonical a hc,ha,hgi,fun t => (chooseData t hh hno).induced_injective
    (full_edge_transitive hh) (StandardNonhard.obstructionFree hno hh) hg hgi⟩

/-- Restrict the normalized operation to the actual owner class. The
    operation is a member of its relative clone, with exact finite
    witnesses given by the single ambient operation. -/
theorem relative_common (o : X s) (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (href : Refines (chooseData s hh hno).cut E)
    {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)
    (hi : ∀ k : InfiniteKind A, Function.Injective (CanonicalCutOperations.induced (pick k.val) f)) :
    let D := chooseData s hh hno
    let K := D.higherCut E
    ∃ g : Operation X 2, ListPreserving A g ∧ Canonical A g ∧
      Pins (pairAssignment.{0,v,v} (o,o)) g ∧
      (∀ k : InfiniteKind A, Function.Injective (CanonicalCutOperations.induced (pick k.val) g)) ∧
      ∃ h : Operation (fun _ : Unit => CutClass K (D.coord.value o)) 2,
        (D.coord.classChart K (D.coord.value o)).Local (unrestrictedClone A) h ∧
        Function.Injective (h ()) ∧
        ∀ x, (h () x).val = D.coord.induced g () (fun i => (x i).val) := by
  dsimp only
  let D := chooseData s hh hno
  let K := D.higherCut E
  obtain ⟨g,hg,hgc,hpin,hgi,hb⟩ := normalized_common hh hno o hf hc hi
  let inv := D.higherCut_invariant E href hE
  let h := D.coord.classInduced K (D.coord.value o) hg inv o rfl hpin
  refine ⟨g,hg,hgc,hpin,hgi,h,D.coord.class_local K (D.coord.value o) hg inv o rfl hpin,?_,fun _ => rfl⟩
  intro x y he
  have he' : D.coord.induced g () (fun i => (x i).val) = D.coord.induced g () (fun i => (y i).val) :=
    congrArg Subtype.val he
  exact funext (fun i => Subtype.ext (congrFun (hb s he') i))

end
end NspFormalization.NativeBottomFamily
