import NspFormalization.RelativeSupportPattern

namespace NspFormalization.RelativeReducedReadouts
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit SiteCoarseningWitness
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern NativeBottomFamily RelativeBottomSites RelativeLowerSlices OwnerBoundedCoarsening CanonicalCutOperations Cslib.Complexity
universe v u w g

/-- The three alternatives for a reduced family, retaining the actual
    equivariant maps rather than coercing dependent native site types. -/
inductive ReducedSpec {G : Type g} [Group G] {Y : Type u} {V : Type v} {I : Type w}
    [LE V] [LT V] {T : Action G Y} {W : Action G V}
    (read : I → Hom T W) (K : Setoid Y) (par : Hom T W) (z : Y) : Prop where
  | empty (kernel : ∀ x y, K.r x y ↔ par x = par y)
  | single (i : I) (below : read i z < par z) (kernel : ∀ x y, K.r x y ↔ read i x = read i y)
  | pair (i j : I) (below_i : read i z < par z) (below_j : read j z < par z)
      (inc_ij : ¬ read i z ≤ read j z) (inc_ji : ¬ read j z ≤ read i z)
      (kernel : ∀ x y, K.r x y ↔ read i x = read i y ∧ read j x = read j y)

section Reduce
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
local notation "P" => Point A ht hf
local instance : PartialOrder P := OwnerSiteCoarsening.instPartialOrderPointOfFiniteColour ht hf
local notation "W" => OwnerSiteCoarsening.action ht hf
variable {Z : Type u} (T : Action (Relabelling A) Z)
variable (htrans : Hom.Transitive T) (D : Geometry T (OwnerSiteCoarsening.action ht hf))
variable {I : Type w} (read : I → Hom T (OwnerSiteCoarsening.action ht hf))
variable (K : Setoid Z) (par : Hom T (OwnerSiteCoarsening.action ht hf)) (z : Z)

include ht hf in
/-- Any retained nonroot ancestor has an actual readout of its type. -/
def Extends : Prop := ∀ (i : Fin 2) (U : Hom T W), D.slot i z ≤ U z → U z < par z → ∃ R : I, read R = U

include htrans in
/-- Use only the original ancestor readout extension, and retain two
    values precisely when neither determines the other. -/
theorem reduce_ordered (ext : Extends ht hf T D read par z)
    (h : ParentOrdered ht hf T D K z par) : ReducedSpec read K par z := by
  have single (i : Fin 2) (U : Hom T W) (ha : D.slot i z ≤ U z)
      (hb : U z < par z) (hk : ∀ x y, K.r x y ↔ U x = U y) : ReducedSpec read K par z := by
    obtain ⟨R,hR⟩ := ext i U ha hb
    apply ReducedSpec.single R
    · rw [hR]; exact hb
    · intro x y; rw [hR]; exact hk x y
  rcases h with h | ⟨i,U,ha,hb,hk⟩ | ⟨B,hB,_hinj,_hnroot,hk⟩
  · exact ReducedSpec.empty h
  · exact single i U ha hb hk
  · rcases reduce_pair ht hf T htrans z B with ⟨i,he⟩ | ⟨h01,h10⟩
    · exact single i (B i) (hB i).1 (hB i).2 (fun x y => (hk x y).trans (he x y))
    · obtain ⟨R,hR⟩ := ext 0 (B 0) (hB 0).1 (hB 0).2
      obtain ⟨U,hU⟩ := ext 1 (B 1) (hB 1).1 (hB 1).2
      refine ReducedSpec.pair R U ?_ ?_ ?_ ?_ ?_
      · rw [hR]; exact (hB 0).2
      · rw [hU]; exact (hB 1).2
      · rw [hR,hU]; exact h01
      · rw [hR,hU]; exact h10
      · intro x y
        rw [hR,hU,hk]
        constructor
        · intro h; exact ⟨h 0,h 1⟩
        · rintro ⟨h0,h1⟩ i
          rcases fin2_cases i with rfl | rfl
          · exact h0
          · exact h1

end Reduce

section Native
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : Data A s) (hi : Infinite (X s)) (p : ExternalPair D)
variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable {b : Bool} (o : StateFibre (RelativeBottomSites.projection D p) b)
local notation "Q" => RelativeBottomSites.projection D p
local notation "C" => RelativeBottomSites.cuts D p hi
local notation "Z" => NativeSite Q C ht hf o
local notation "T" => siteAction ht hf (OwnerSiteOrbit.readPair Q C ht hf o.val)
local notation "W" => OwnerSiteCoarsening.action ht hf
local notation "P" => Point A ht hf
local instance : PartialOrder P := OwnerSiteCoarsening.instPartialOrderPointOfFiniteColour ht hf
variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)]
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
local notation "geom" => siteGeometry ht hf hn hh hno (OwnerSiteOrbit.readPair Q C ht hf o.val)
variable (par : Hom (siteAction ht hf (OwnerSiteOrbit.readPair (RelativeBottomSites.projection D p) (RelativeBottomSites.cuts D p hi) ht hf o.val)) (OwnerSiteCoarsening.action ht hf))
variable (z : NativeSite (RelativeBottomSites.projection D p) (RelativeBottomSites.cuts D p hi) ht hf o)

/-- Strictly below the parent implies nonroot, so the existing actual
    ancestor map extends every retained readout to both colour states. -/
theorem actual_extends : Extends ht hf T geom (fun R : SlotRead D hi => nativeHom R p ht hf o) par z := by
  intro i U ha hb
  have hnroot : U z ≠ Point.root := by
    intro e
    have he : par z ≤ U z := by rw [e]; trivial
    exact (not_le_of_gt hb) he
  obtain ⟨R,_,hR⟩ := extend_readout p ht hf o z i U ha hnroot
  exact ⟨R,hR⟩

variable (K : Setoid (NativeSite (RelativeBottomSites.projection D p) (RelativeBottomSites.cuts D p hi) ht hf o))

/-- The extension is inhabited on the actual native site, so the reduced
    readout classification has no additional extension hypothesis. -/
theorem native_reduce_ordered
    (h : ParentOrdered ht hf T geom K z par) :
    ReducedSpec (fun R : SlotRead D hi => nativeHom R p ht hf o) K par z := by
  exact reduce_ordered ht hf T (site_transitive ht hf _) geom _ K par z
    (actual_extends D hi p ht hf o hn hh hno par z) h

end Native
end
end NspFormalization.RelativeReducedReadouts

namespace NspFormalization.RelativeReducedReadouts
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern NativeBottomFamily RelativeBottomSites RelativeLowerSlices OwnerBoundedCoarsening CanonicalCutOperations Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : ∀ t, Data A t) (p : ExternalPair (D s)) (hi : Infinite (X s))
variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable {b : Bool} (o : StateFibre (RelativeBottomSites.projection (D s) p) b)
local notation "Q" => RelativeBottomSites.projection (D s) p
local notation "C" => RelativeBottomSites.cuts (D s) p hi
local notation "Z" => NativeSite Q C ht hf o
variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (href : Refines (D s).cut E)
variable (r : ParentRead D hi ht hf E hE href)
local notation "pr" => parent D p hi ht hf o E hE href r
variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)]
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (within : ∀ a : FineDomain (D s) p, E.r a.val.1 a.val.2)
variable {f : Operation X 2} (hpoly : ListPreserving A f) (hcanon : Canonical A f)
variable (hinj : ∀ t, Function.Injective ((D t).coord.induced f ()))

include hn hh hno within hpoly hcanon hinj in
/-- The actual reduced readouts exist from strictly lower alignment, not an
    assumed classification at the present class height. -/
theorem native_reduced (lower : LowerAlign D E) (z : Z)
    (hforest : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f)) :
    ReducedSpec (fun R : SlotRead (D s) hi => nativeHom R p ht hf o) (parentKernel Q C ht hf o pr) pr z := by
  exact native_reduce_ordered (D s) hi p ht hf o hn hh hno pr z _
    (RelativeLowerSlices.native_ordered D p hi ht hf o E hE href r within hn hh hno hpoly hcanon hinj lower z hforest)

end
end NspFormalization.RelativeReducedReadouts
