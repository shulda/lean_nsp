import NspFormalization.RelativeBottomSites
import NspFormalization.OwnerBoundedCoarsening

namespace NspFormalization.RelativeLowerSlices
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices
open CanonicalCutOperations
universe v u
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable [∀ s t, Finite (A.Colour s t)]
local notation "P" => Point A ht hf
local notation "W" => OwnerSiteCoarsening.action ht hf

private theorem subgroup_ext {G : Type u} [Group G] {H L : SubgroupData G}
    (h : ∀ g, H.mem g ↔ L.mem g) : H = L := by
  have he : H.mem = L.mem := funext (fun g => propext (h g))
  cases H; cases L; cases he; rfl

section Readout
variable (c : CutIndex A) [Infinite c.Point]

/-- Extend an ancestor value from one actual cut value to its entire orbit. -/
def ancestorRead (a : c.Point) (b : P) (hb : encode ht hf c a ≤ b) : Hom c.action W :=
  Hom.ofFixed (CutIndex.transitive c ht) a b (fun g hg =>
    fixed_of_le ht hf hb g ((encode ht hf c).fixed a g hg))

theorem ancestorRead_base (a : c.Point) (b : P) (hb : encode ht hf c a ≤ b) :
    ancestorRead ht hf c a b hb a = b :=
  Hom.ofFixed_apply _ _ _ _

/-- Nonroot readouts are actual maps to one fixed canonical quotient. -/
theorem ancestorRead_value (a : c.Point) (b : Value A) (hb : encode ht hf c a ≤ Point.value b) :
    ∃ m : CutIndex.Map c (index b), ∀ x, ancestorRead ht hf c a (.value b) hb x = Point.value ⟨b.1,m x⟩ := by
  let e := canonicalEquiv ht hf c
  change ∃ m : CutIndex.Map (pick c.kind) (index b), m (e.equiv a) = b.2 at hb
  obtain ⟨m,hm⟩ := hb
  let r : CutIndex.Map c (index b) := m.comp e.hom
  let U : Hom (index b).action W := ⟨fun q => .value ⟨b.1,q⟩,fun _ _ => rfl⟩
  have he : ancestorRead ht hf c a (.value b) (show encode ht hf c a ≤ .value b from ⟨m,hm⟩) = U.comp r := by
    apply Hom.ext_at (CutIndex.transitive c ht) a
    rw [ancestorRead_base]
    exact (congrArg (fun q => (Point.value ⟨b.1,q⟩ : P)) hm).symm
  exact ⟨r,fun x => congrArg (fun d : Hom c.action W => d x) he⟩

theorem ancestorRead_root (a : c.Point) (hb : encode ht hf c a ≤ Point.root) (x : c.Point) :
    ancestorRead ht hf c a Point.root hb x = Point.root := by
  obtain ⟨g,rfl⟩ := CutIndex.transitive c ht a x
  rw [(ancestorRead ht hf c a Point.root hb).equivariant,ancestorRead_base,act_root]

/-- The nonroot readout respects the induced operation in every arity. -/
theorem ancestorRead_commutes (a : c.Point) (b : Value A) (hb : encode ht hf c a ≤ Point.value b)
    {n : Nat} {f : Operation X n} (h : ListPreserving A f) (xs : Fin n → c.Point) :
    ∃ m : CutIndex.Map c (index b),
      (∀ x, ancestorRead ht hf c a (.value b) hb x = Point.value ⟨b.1,m x⟩) ∧
      ancestorRead ht hf c a (.value b) hb (induced c f xs) =
        Point.value ⟨b.1,induced (index b) f (fun i => m (xs i))⟩ := by
  obtain ⟨m,hm⟩ := ancestorRead_value ht hf c a b hb
  refine ⟨m,hm,?_⟩
  rw [hm,map_commutes c ht m h]

/-- The equality kernel of a readout is an invariant cut on the original
    real sort, including when its canonical representative uses another sort. -/
def realReadCut (r : Hom c.action W) : Setoid (X c.sort) :=
  Hom.kernel (r.comp (TopCuts.toCut c.cut c.invariant))

omit [∀ s t, Finite (A.Colour s t)] [Infinite c.Point] in
theorem realReadCut_invariant (r : Hom c.action W) :
    ColourInvariant (A.colour c.sort c.sort) (realReadCut ht hf c r) :=
  real_kernel_invariant _ _ ht

omit [∀ s t, Finite (A.Colour s t)] [Infinite c.Point] in
theorem realReadCut_refines (r : Hom c.action W) : Refines c.cut (realReadCut ht hf c r) := by
  intro x y he
  exact congrArg r (Quotient.sound he)

omit [∀ s t, Finite (A.Colour s t)] [Infinite c.Point] in
theorem realReadCut_stabilizer (r : Hom c.action W) (a : X c.sort) (g : Relabelling A) :
    (realReadCut ht hf c r).r (g.forward c.sort a) a ↔
      (W).act g (r (Quotient.mk c.cut a)) = r (Quotient.mk c.cut a) := by
  change r (Quotient.mk c.cut (g.forward c.sort a)) = r (Quotient.mk c.cut a) ↔ _
  exact Iff.of_eq (congrArg (fun x => x = r (Quotient.mk c.cut a)) (r.equivariant g (Quotient.mk c.cut a)))

omit [Infinite c.Point] in
/-- A coarsening relation between actual readouts follows from their order
    at just one base point. -/
theorem realReadCut_mono (r t : Hom c.action W) (a : c.Point) (h : r a ≤ t a) :
    Refines (realReadCut ht hf c r) (realReadCut ht hf c t) := by
  intro x y he
  exact kernel_mono ht hf c.action (CutIndex.transitive c ht) a r t h _ _ he

/-- A nonroot readout has a proper equality kernel on the original sort. -/
theorem ancestorRead_proper (a : c.Point) (b : Value A) (hb : encode ht hf c a ≤ Point.value b) :
    TopCuts.Proper (realReadCut ht hf c (ancestorRead ht hf c a (.value b) hb)) := by
  obtain ⟨m,hm⟩ := ancestorRead_value ht hf c a b hb
  obtain ⟨x,y,hxy⟩ := (index b).proper
  obtain ⟨u,hu⟩ := CutIndex.map_surj ht m (Quotient.mk (index b).cut x)
  obtain ⟨v,hv⟩ := CutIndex.map_surj ht m (Quotient.mk (index b).cut y)
  obtain ⟨u,rfl⟩ := Quotient.mk_surjective u
  obtain ⟨v,rfl⟩ := Quotient.mk_surjective v
  refine ⟨u,v,?_⟩
  intro he
  change ancestorRead ht hf c a (.value b) hb (Quotient.mk c.cut u) =
    ancestorRead ht hf c a (.value b) hb (Quotient.mk c.cut v) at he
  rw [hm,hm,hu,hv] at he
  exact hxy (Quotient.exact (eq_of_heq (Sigma.mk.inj (Point.value.inj he)).2))

end Readout

open Cslib.Complexity
variable [Finite S] [DecidableEq S] [∀ s, Countable (X s)]
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hn hh hno in
/-- Singleton stabilizer inclusion is actual ancestry, by unary algebraicity. -/
theorem le_of_stabilizer (x y : P) (h : ∀ g, (W).act g x = x → (W).act g y = y) : x ≤ y := by
  let L : List P := [x]
  let O := (W).Orbit ((W).fixing (· ∈ L)) y
  have all (z : O) : z.val = y := by
    obtain ⟨g,hg,hz⟩ := z.property
    exact hz.symm.trans (h g (hg x (by simp [L])))
  have fin : Finite O := Finite.of_injective (fun _ : O => ()) (by
    intro a b _; exact Subtype.ext ((all a).trans (all b).symm))
  obtain ⟨z,hz,hzy⟩ := unary ht hf hn hh hno L (by simp [L]) y fin
  have he : z = x := by simpa [L] using hz
  exact he ▸ hzy

section Strict
variable (c : CutIndex A) [Infinite c.Point]

include hn hh hno in
omit [Infinite c.Point] in
/-- Refinement of real kernels implies ancestry at the base, even after
    canonical folding of coordinate types. -/
theorem le_of_realReadCut (r t : Hom c.action W) (a : c.Point)
    (h : Refines (realReadCut ht hf c r) (realReadCut ht hf c t)) : r a ≤ t a := by
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
  apply le_of_stabilizer ht hf hn hh hno
  intro g hg
  exact (realReadCut_stabilizer ht hf c t x g).mp
    (h _ _ ((realReadCut_stabilizer ht hf c r x g).mpr hg))

omit [Finite S] [DecidableEq S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)] [Infinite c.Point] in
/-- The native readout of an actual coarser cut has exactly that kernel. -/
theorem realReadCut_eq (E : Setoid (X c.sort)) (hE : ColourInvariant (A.colour c.sort c.sort) E)
    (href : Refines c.cut E) (r : Hom c.action W)
    (ker : ∀ x y, r x = r y ↔ TopCuts.project c.invariant hE href x = TopCuts.project c.invariant hE href y) :
    realReadCut ht hf c r = E := by
  apply Setoid.ext
  intro x y
  change r (Quotient.mk c.cut x) = r (Quotient.mk c.cut y) ↔ E.r x y
  rw [ker]
  exact ⟨Quotient.exact,Quotient.sound⟩

include hn hh hno in
/-- Strictly intermediate ancestors give strictly intermediate actual
    cuts on the original sort. The parent may be the universal root. -/
theorem strict_lower_cut (E : Setoid (X c.sort)) (hE : ColourInvariant (A.colour c.sort c.sort) E)
    (href : Refines c.cut E) (r : Hom c.action W)
    (ker : ∀ x y, r x = r y ↔ TopCuts.project c.invariant hE href x = TopCuts.project c.invariant hE href y)
    (a : X c.sort) (b : P) (hbot : encode ht hf c (Quotient.mk c.cut a) < b)
    (hpar : b < r (Quotient.mk c.cut a)) :
    ∃ (F : Setoid (X c.sort)) (hF : ColourInvariant (A.colour c.sort c.sort) F),
      Refines c.cut F ∧ ¬ Refines F c.cut ∧ Refines F E ∧ ¬ Refines E F ∧ TopCuts.Proper F ∧
      (W).stabilizer b = (RootedMaps.cutAction F hF).stabilizer (Quotient.mk F a) := by
  let q : c.Point := Quotient.mk c.cut a
  let t := ancestorRead ht hf c q b (le_of_lt hbot)
  have htbase : t q = b := ancestorRead_base ht hf c q b _
  let F := realReadCut ht hf c t
  have hF := realReadCut_invariant ht hf c t
  have hFr := realReadCut_refines ht hf c t
  have hEker := realReadCut_eq ht hf c E hE href r ker
  have hbker : realReadCut ht hf c (encode ht hf c) = c.cut := by
    apply Setoid.ext
    intro x y
    change encode ht hf c (Quotient.mk c.cut x) = encode ht hf c (Quotient.mk c.cut y) ↔ c.cut.r x y
    exact ⟨fun he => Quotient.exact (encode_injective ht hf c he),fun he => congrArg (encode ht hf c) (Quotient.sound he)⟩
  have hnF : ¬ Refines F c.cut := by
    intro he
    rw [← hbker] at he
    have hb := le_of_realReadCut ht hf hn hh hno c t (encode ht hf c) q he
    rw [htbase] at hb
    exact (not_le_of_gt hbot) hb
  have hFE : Refines F E := by
    rw [← hEker]
    apply realReadCut_mono ht hf c t r q
    rw [htbase]
    exact le_of_lt hpar
  have hnE : ¬ Refines E F := by
    intro he
    rw [← hEker] at he
    have hb := le_of_realReadCut ht hf hn hh hno c r t q he
    rw [htbase] at hb
    exact (not_le_of_gt hpar) hb
  have proper : TopCuts.Proper F := by
    by_contra hp
    apply hnE
    intro x y _
    by_contra hxy
    exact hp ⟨x,y,hxy⟩
  refine ⟨F,hF,hFr,hnF,hFE,hnE,proper,?_⟩
  have he : ∀ g, ((W).stabilizer b).mem g ↔ ((RootedMaps.cutAction F hF).stabilizer (Quotient.mk F a)).mem g := by
    intro g
    change (W).act g b = b ↔ Quotient.mk F (g.forward c.sort a) = Quotient.mk F a
    rw [← htbase]
    exact (realReadCut_stabilizer ht hf c t a g).symm.trans ⟨Quotient.sound,Quotient.exact⟩
  exact subgroup_ext he

end Strict
end
end NspFormalization.RelativeLowerSlices

namespace NspFormalization.RelativeLowerSlices
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open NativeBottomFamily RelativeBottomSites OwnerBoundedCoarsening CanonicalCutOperations Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : ∀ t, Data A t) (p : ExternalPair (D s)) (hi : Infinite (X s))
variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable {b : Bool} (o : StateFibre (RelativeBottomSites.projection (D s) p) b)
local notation "Q" => RelativeBottomSites.projection (D s) p
local notation "C" => RelativeBottomSites.cuts (D s) p hi
local notation "Z" => NativeSite Q C ht hf o
local notation "T" => siteAction ht hf (OwnerSiteOrbit.readPair Q C ht hf o.val)
local notation "slot" => siteSlot ht hf (OwnerSiteOrbit.readPair Q C ht hf o.val)
local notation "W" => OwnerSiteCoarsening.action ht hf
local notation "I" => Data.index (D s) hi
local notation "P" => Point A ht hf
local notation "ρ" => RelativeBottomSites.slotHom (D s) p hi ht hf o
local instance : Infinite (Data.index (D s) hi).Point := (D s).index_infinite hi
variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (href : Refines (D s).cut E)

/-- The selected native parent remembers its actual cut readout, including
    the universal parent. -/
structure ParentRead where
  read : Hom (I).action W
  above : ∀ q, encode ht hf I q ≤ read q
  kernel : ∀ x y, read x = read y ↔ TopCuts.project (D s).invariant hE href x = TopCuts.project (D s).invariant hE href y

def chooseParent : ParentRead D hi ht hf E hE href := by
  let h := cut_readout ht hf I E hE href
  exact ⟨Classical.choose h,(Classical.choose_spec h).1,(Classical.choose_spec h).2⟩

variable (r : ParentRead D hi ht hf E hE href)
def parent : Hom T W := r.read.comp (ρ 0)

variable (within : ∀ a : FineDomain (D s) p, E.r a.val.1 a.val.2)

include within in
/-- Both original slots have this very parent, not only an abstract
    equality kernel isomorphic to the current cut. -/
theorem parent_above (z : Z) (i : Fin 2) : slot i z ≤ parent D p hi ht hf o E hE href r z := by
  have equal : r.read (ρ 0 z) = r.read (ρ 1 z) := by
    change r.read (readSlot (D s) p hi ht hf o 0 z) = r.read (readSlot (D s) p hi ht hf o 1 z)
    rw [r.kernel,readSlot_rep,readSlot_rep,two_zero,two_one]
    exact Quotient.sound (within (nativeRep Q C ht hf o z))
  rw [← slotHom_encode (D s) p hi ht hf o i,Hom.comp_apply]
  change encode ht hf I (ρ i z) ≤ r.read (ρ 0 z)
  rcases fin2_cases i with rfl | rfl
  · exact r.above _
  · rw [equal]
    exact r.above _

/-- The parent's equality kernel is exactly equality at the real cut E. -/
theorem parent_kernel (x y : Z) : parent D p hi ht hf o E hE href r x = parent D p hi ht hf o E hE href r y ↔
    ((D s).higherCut E).r (nativeOwner (D s) p hi ht hf o x).val.1 (nativeOwner (D s) p hi ht hf o y).val.1 := by
  change r.read (readSlot (D s) p hi ht hf o 0 x) = r.read (readSlot (D s) p hi ht hf o 0 y) ↔ _
  rw [r.kernel,readSlot_rep,readSlot_rep,nativeOwner_rep,nativeOwner_rep,two_zero,two_zero]
  change Quotient.mk E (nativeRep Q C ht hf o x).val.1 = Quotient.mk E (nativeRep Q C ht hf o y).val.1 ↔
    ((D s).higherCut E).r ((D s).coord.value (nativeRep Q C ht hf o x).val.1) ((D s).coord.value (nativeRep Q C ht hf o y).val.1)
  exact ⟨fun h => ((D s).higherCut_iff E href _ _).mp (Quotient.exact h),
    fun h => Quotient.sound (((D s).higherCut_iff E href _ _).mpr h)⟩

variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)]
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {f : Operation X 2} (hpoly : ListPreserving A f) (hcanon : Canonical A f)
variable (hinj : ∀ t, Function.Injective ((D t).coord.induced f ()))

/-- The induction hypothesis is restricted to strict intermediate cuts of
    the original real sort. -/
def LowerAlign : Prop := ∀ F : Setoid (X s), ColourInvariant (A.colour s s) F →
  Refines (D s).cut F → ¬ Refines F (D s).cut → Refines F E → ¬ Refines E F →
  HiddenSpokeRepresentatives.Aligns A F

include hn hh hno hpoly hcanon hinj in
/-- Classify a slice over the one genuinely coarsened opposite parameter.
    No alignment at the current cut or on a different alias sort is used. -/
theorem intermediate_slice (lower : LowerAlign D E) (z : Z) (K : Setoid Z)
    (hK : SiteCoarseningWitness.Invariant T K) (B : Hom T W)
    (hb : slot 0 z < B z) (hp : B z < parent D p hi ht hf o E hE href r z)
    (ker : ∀ x y, B x = B y → slot 1 x = slot 1 y → K.r x y) :
    SliceClassification ht hf T K B (slot 1) := by
  let a := nativeRep Q C ht hf o z
  have left : slot 0 z = encode ht hf I (Quotient.mk (D s).cut a.val.1) := by
    rw [← readSlot_encode (D s) p hi ht hf o 0 z,readSlot_rep,two_zero]
  have right : ρ 1 z = Quotient.mk (D s).cut a.val.2 := by
    change readSlot (D s) p hi ht hf o 1 z = _
    rw [readSlot_rep,two_one]
  have par : parent D p hi ht hf o E hE href r z = r.read (Quotient.mk (D s).cut a.val.1) := by
    change r.read (readSlot (D s) p hi ht hf o 0 z) = _
    rw [readSlot_rep,two_zero]
  obtain ⟨F,hF,hBF,hnBF,hFE,hnFE,hproper,hstab⟩ := strict_lower_cut ht hf hn hh hno I E hE href r.read r.kernel a.val.1 (B z)
    (left ▸ hb) (par ▸ hp)
  have floor : TopCuts.AboveFloor A s F := fun L hL hTwo x y h => hBF _ _ ((D s).floor L hL hTwo x y h)
  let d : CutIndex A := ⟨⟨s,⟨F,hF⟩⟩,floor,hproper⟩
  have base : OrbitCuts I ((W).stabilizer (B z)) (ρ 1 z) := by
    rw [hstab,right]
    exact aligned_orbit hn hh hno (fun t => (D t).coord) hpoly hcanon I d (D s).cut (D s).invariant
      (D s).kernel ((D s).bottom hi) hinj (lower F hF hBF hnBF hFE hnFE) _ _
  have h := slice_of_base ht hf T (site_transitive ht hf _) K hK I (ρ 1) B z
    (fun x y hB he => ker x y hB (by rw [← slotHom_encode (D s) p hi ht hf o 1,Hom.comp_apply,Hom.comp_apply,he])) base
  rw [slotHom_encode] at h
  exact h

include hn hh hno hpoly hcanon hinj in
/-- All three actual slice inputs of the bounded classification. -/
theorem lower_slices (lower : LowerAlign D E) (z : Z) (K : Setoid Z)
    (hK : SiteCoarseningWitness.Invariant T K) :
    LowerSlices ht hf T (siteGeometry ht hf hn hh hno (OwnerSiteOrbit.readPair Q C ht hf o.val)) K z
      (parent D p hi ht hf o E hE href r z) := by
  refine ⟨original_slice (D s) p hi ht hf o hn hh hno z K hK 0 1 (by decide),
    original_slice (D s) p hi ht hf o hn hh hno z K hK 1 0 (by decide),?_⟩
  intro B hb hp ker
  exact intermediate_slice D p hi ht hf o E hE href r hn hh hno hpoly hcanon hinj lower z K hK B hb hp ker

include hn hh hno hpoly hcanon hinj within in
/-- Actual ordered support classification at the current class, with only
    strictly lower alignment as the inductive geometric premise. -/
theorem native_ordered (lower : LowerAlign D E) (z : Z)
    (hforest : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f)) :
    ParentOrdered ht hf T (siteGeometry ht hf hn hh hno (OwnerSiteOrbit.readPair Q C ht hf o.val))
      (parentKernel Q C ht hf o (parent D p hi ht hf o E hE href r)) z
      (parent D p hi ht hf o E hE href r) := by
  let pr := parent D p hi ht hf o E hE href r
  exact native_parent_ordered Q C ht hf o pr hn hh hno z
    (parent_above D p hi ht hf o E hE href r within z) f hpoly hforest
    (lower_slices D p hi ht hf o E hE href r hn hh hno hpoly hcanon hinj lower z _
      (parentKernel_invariant Q C ht hf o pr))

end
end NspFormalization.RelativeLowerSlices

namespace NspFormalization.RelativeLowerSlices
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open NativeBottomFamily RelativeBottomSites OwnerBoundedCoarsening CanonicalCutOperations Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : ∀ t, Data A t) (p : ExternalPair (D s)) (hi : Infinite (X s))
variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable {b : Bool} (o : StateFibre (RelativeBottomSites.projection (D s) p) b)
local notation "Q" => RelativeBottomSites.projection (D s) p
local notation "C" => RelativeBottomSites.cuts (D s) p hi
local notation "Z" => NativeSite Q C ht hf o
local notation "T" => siteAction ht hf (OwnerSiteOrbit.readPair Q C ht hf o.val)
local notation "slot" => siteSlot ht hf (OwnerSiteOrbit.readPair Q C ht hf o.val)
local notation "W" => OwnerSiteCoarsening.action ht hf
local notation "I" => Data.index (D s) hi
local notation "P" => Point A ht hf
local notation "ρ" => RelativeBottomSites.slotHom (D s) p hi ht hf o
local instance : Infinite (Data.index (D s) hi).Point := (D s).index_infinite hi
variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (href : Refines (D s).cut E)
variable (r : ParentRead D hi ht hf E hE href)
local notation "pr" => parent D p hi ht hf o E hE href r
variable (within : ∀ a : FineDomain (D s) p, E.r a.val.1 a.val.2)
variable (a₀ : X s)
local notation "LS" => RelativeKernelGlobalization.LocalSite (Data.higherCut (D s) E) (Coordinate.value (Data.coord (D s)) a₀) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "forget" => RelativeKernelGlobalization.forget (Data.higherCut (D s) E) (Coordinate.value (Data.coord (D s)) a₀) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "LK" => RelativeKernelGlobalization.localKernel (Data.coord (D s)) (Data.higherCut (D s) E) (Coordinate.value (Data.coord (D s)) a₀) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)

/-- The selected class has a single parent value on all native images. -/
theorem local_parent (x y : LS) (hx : state (forget x) = b) (hy : state (forget y) = b) :
    pr (toNative (D s) p hi ht hf o (forget x) hx) = pr (toNative (D s) p hi ht hf o (forget y) hy) := by
  apply (parent_kernel D p hi ht hf o E hE href r _ _).mpr
  rw [nativeOwner_toNative,nativeOwner_toNative]
  exact ((D s).higherCut E).iseqv.trans
    (((D s).higherCut E).iseqv.symm x.val.1.property) y.val.1.property

include within in
/-- On the fixed-state class, the refined native kernel is exactly the
    largest kernel of the actual relative clone. -/
theorem local_parentKernel (x y : LS) (hx : state (forget x) = b) (hy : state (forget y) = b) :
    (LK).r x y ↔ (parentKernel Q C ht hf o pr).r
      (toNative (D s) p hi ht hf o (forget x) hx) (toNative (D s) p hi ht hf o (forget y) hy) := by
  have hk := localKernel_native (D s) p E href hi ht hf o a₀ hE within x y hx hy
  exact ⟨fun h => ⟨hk.mp h,local_parent D p hi ht hf o E hE href r a₀ x y hx hy⟩,fun h => hk.mpr h.1⟩

end
end NspFormalization.RelativeLowerSlices
