import NspFormalization.OwnerTupleRootedCuts
import NspFormalization.OwnerOrderedCancellation
import NspFormalization.FineEdgeAlgebraicSupport

namespace NspFormalization.OwnerTupleSupports
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction
open OwnerSiteCoarsening OwnerTupleCoarsening SiteCoarseningWitness Cslib.Complexity
universe v u
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable [Finite S] [∀ s t, Finite (A.Colour s t)]
local notation "P" => Point A ht hf
local notation "W" => OwnerSiteCoarsening.action ht hf

/-- The nonconstant minimal generators of the algebraic ancestor set. -/
def IsGenerator (H : SubgroupData (Relabelling A)) (x : P) : Prop :=
  x ≠ Point.root ∧ Alg (W) H x ∧ ∀ y, Alg (W) H y → y ≤ x → x ≤ y

abbrev Generators (H : SubgroupData (Relabelling A)) := {x : P // IsGenerator ht hf H x}

omit [Finite S] in
theorem antichain (H : SubgroupData (Relabelling A)) {x y : P}
    (hx : IsGenerator ht hf H x) (hy : IsGenerator ht hf H y) (hle : x ≤ y) : x = y :=
  le_antisymm hle (hy.2.2 x hx.2.1 hle)

omit [Finite S] in
theorem generator_move {H : SubgroupData (Relabelling A)} {a : Relabelling A} (ha : (H).mem a) (x : P) :
    IsGenerator ht hf H ((W).act a x) ↔ IsGenerator ht hf H x := by
  have move (b : Relabelling A) (hb : (H).mem b) {z : P} (hz : IsGenerator ht hf H z) :
      IsGenerator ht hf H ((W).act b z) := by
    refine ⟨fun he => hz.1 ((W).act_injective b (he.trans (act_root ht hf b).symm)),
      (alg_move (W) H hb _).mpr hz.2.1,?_⟩
    intro y hy he
    have hh := hz.2.2 ((W).act b⁻¹ y)
      ((alg_move (W) H ((H).inv_mem hb) y).mpr hy) (by
        have h := (order_move ht hf b⁻¹ _ _).mpr he
        rwa [(W).inv_act] at h)
    simpa only [(W).act_inv] using (order_move ht hf b _ _).mpr hh
  exact ⟨fun h => by simpa only [(W).inv_act] using move a⁻¹ ((H).inv_mem ha) h,move a ha⟩

variable {Z : Type u} (T : Action (Relabelling A) Z)
variable (htrans : Hom.Transitive T) (K : Setoid Z) (hK : SiteCoarseningWitness.Invariant T K) (s : Z)
variable {k : Nat} (slot : Fin k → Hom T (OwnerSiteCoarsening.action ht hf))
local notation "ClassStabilizer" => classStab T K hK s
local notation "Al" => Alg (W) ClassStabilizer
local notation "Gen" => Generators ht hf ClassStabilizer
local notation "Readouts" => Fin k → Hom T (W)

theorem alg_finite (hu : Unary ht hf) (joint : ∀ x y, (∀ i, slot i x = slot i y) → x = y) :
    Finite {x : P // Al x} := by
  classical
  let : Finite {x : P // ∃ i, slot i s ≤ x} := upper_finite ht hf T s slot
  let f (x : {x : P // Al x}) : Option {x : P // ∃ i, slot i s ≤ x} :=
    if h : x.val = Point.root then none
    else some ⟨x.val,(alg_from_slots ht hf T K hK s slot hu joint x.val x.property).resolve_left h⟩
  apply Finite.of_injective f
  intro a b he
  by_cases ha : a.val = Point.root <;> by_cases hb : b.val = Point.root
  · exact Subtype.ext (ha.trans hb.symm)
  · simp [f,ha,hb] at he
  · simp [f,ha,hb] at he
  · have ra := (alg_from_slots ht hf T K hK s slot hu joint a.val a.property).resolve_left ha
    have rb := (alg_from_slots ht hf T K hK s slot hu joint b.val b.property).resolve_left hb
    have eq := Option.some.inj (show some (⟨a.val,ra⟩ : {x : P // ∃ i, slot i s ≤ x}) =
        some ⟨b.val,rb⟩ from by simpa only [f,dite_eq_right ha,dite_eq_right hb] using he)
    exact Subtype.ext (congrArg (fun z : {x : P // ∃ i, slot i s ≤ x} => z.val) eq)

/-- Every nonconstant algebraic value is above a minimal nonconstant generator. -/
theorem generated (hfin : Finite {x : P // Al x}) (x : P) (hx : Al x) (hn : x ≠ Point.root) :
    ∃ b : Gen, b.val ≤ x := by
  classical
  let Y := {y : P // Al y}
  let : Finite Y := hfin
  let : Fintype Y := Fintype.ofFinite Y
  let F : Finset Y := Finset.univ.filter (fun y => y.val ≤ x)
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image F (fun y => height ht hf y.val)
    ⟨⟨x,hx⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩⟩
  have hbx := (Finset.mem_filter.mp hb).2
  have hbroot : b.val ≠ Point.root := by
    intro he
    rw [he] at hbx
    cases x with
    | root => exact hn rfl
    | value x => exact False.elim hbx
  refine ⟨⟨b.val,hbroot,b.property,?_⟩,hbx⟩
  intro y hy hyb
  by_contra he
  have hlt : y < b.val := lt_of_le_not_ge hyb he
  have hyF : (⟨y,hy⟩ : Y) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hyb.trans hbx⟩
  exact (not_lt_of_ge (hmax _ hyF)) (height_lt ht hf hlt)

omit [Finite S] in
/-- Each support generator has an original slot, and these slots are distinct. -/
theorem card_generators (hu : Unary ht hf) (joint : ∀ x y, (∀ i, slot i x = slot i y) → x = y) :
    Finite Gen ∧ Nat.card Gen ≤ k := by
  classical
  have read (x : Gen) : ∃ i, slot i s ≤ x.val :=
    (alg_from_slots ht hf T K hK s slot hu joint _ x.property.2.1).resolve_left x.property.1
  let f (x : Gen) : Fin k := Classical.choose (read x)
  have he (x : Gen) : slot (f x) s ≤ x.val := Classical.choose_spec (read x)
  have hi : Function.Injective f := by
    intro x y heq
    have e : slot (f y) s ≤ x.val := heq ▸ he x
    rcases upper_chain ht hf e (he y) with h | h
    · exact Subtype.ext (antichain ht hf ClassStabilizer x.property y.property h)
    · exact Subtype.ext ((antichain ht hf ClassStabilizer y.property x.property h).symm)
  exact ⟨Finite.of_injective f hi,by simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hi⟩

include htrans in
/-- The pointwise fixer of the canonical antichain fixes the imaginary.
    Its class stabilizer preserves the antichain setwise. -/
theorem supports (hu : Unary ht hf) (joint : ∀ x y, (∀ i, slot i x = slot i y) → x = y)
    (classify : ∀ B : Readouts, (∀ i, slot i s ≤ B i s) →
      RefinesKernel ht hf T K B → ∀ i, SliceCuts ht hf T K B i) :
    (∀ a, ((W).fixing (IsGenerator ht hf ClassStabilizer)).mem a → (ClassStabilizer).mem a) ∧
    (∀ a, (ClassStabilizer).mem a → ((W).preserving (IsGenerator ht hf ClassStabilizer)).mem a) := by
  obtain ⟨B,hB,ker⟩ := algebraic_readouts ht hf T htrans K hK s slot hu joint classify
  refine ⟨?_,fun a ha x => generator_move ht hf ha x⟩
  intro a ha
  change K.r (T.act a s) s
  apply ker
  intro i
  rw [(B i).equivariant]
  by_cases hr : B i s = Point.root
  · rw [hr,act_root]
  · obtain ⟨b,hb⟩ := generated ht hf T K hK s (alg_finite ht hf T K hK s slot hu joint)
      (B i s) (hB i).2 hr
    exact fixed_of_le ht hf hb a (ha _ b.property)

omit [Finite S] in
def stabilizerSubgroup (H : SubgroupData (Relabelling A)) : Subgroup (Relabelling A) where
  carrier := {a | (H).mem a}
  one_mem' := H.one_mem
  mul_mem' := H.mul_mem
  inv_mem' := (H).inv_mem

omit [Finite S] in
def generatorHom (H : SubgroupData (Relabelling A)) :
    stabilizerSubgroup H →* Equiv.Perm (Generators ht hf H) where
  toFun a := {
    toFun := fun x => ⟨(W).act a.val x.val,(generator_move ht hf a.property x.val).mpr x.property⟩
    invFun := fun x => ⟨(W).act a.val⁻¹ x.val,(generator_move ht hf ((H).inv_mem a.property) x.val).mpr x.property⟩
    left_inv := fun x => Subtype.ext ((W).inv_act a.val x.val)
    right_inv := fun x => Subtype.ext ((W).act_inv a.val x.val) }
  map_one' := Equiv.ext (fun x => Subtype.ext ((W).one_act x.val))
  map_mul' a b := Equiv.ext (fun x => Subtype.ext ((W).mul_act a.val b.val x.val))

omit [Finite S] in
theorem fixes_generators (H : SubgroupData (Relabelling A))
    (a : stabilizerSubgroup H) :
    a ∈ (generatorHom ht hf H).ker ↔ ((W).fixing (IsGenerator ht hf H)).mem a.val := by
  rw [MonoidHom.mem_ker]
  exact ⟨fun he x hx => congrArg (fun f : Equiv.Perm (Generators ht hf H) => (f ⟨x,hx⟩).val) he,
    fun he => Equiv.ext (fun x => Subtype.ext (he x.val x.property))⟩

include htrans in
/-- Any finite refinement has index dividing the factorial of the number
    of original slots. The finer equivalence must also be invariant. -/
theorem refinement_index_dvd (hu : Unary ht hf) (joint : ∀ x y, (∀ i, slot i x = slot i y) → x = y)
    (classify : ∀ (L : Setoid Z), SiteCoarseningWitness.Invariant T L → ∀ B,
      (∀ i, slot i s ≤ B i s) → RefinesKernel ht hf T L B → ∀ i, SliceCuts ht hf T L B i)
    (L : Setoid Z) (hL : SiteCoarseningWitness.Invariant T L) (href : ∀ x y, L.r x y → K.r x y)
    (hfin : (stabilizerSubgroup (classStab T L hL s)).relIndex (stabilizerSubgroup ClassStabilizer) ≠ 0) :
    (stabilizerSubgroup (classStab T L hL s)).relIndex (stabilizerSubgroup ClassStabilizer) ∣ k.factorial := by
  let K' := stabilizerSubgroup (classStab T L hL s)
  let H' := stabilizerSubgroup ClassStabilizer
  have hsub : K' ≤ H' := fun _ h => href _ _ h
  have same (x : P) : Alg (W) (classStab T L hL s) x ↔ Al x :=
    FineEdgeAlgebraicSupport.alg_iff_finite_index (W) hsub hfin x
  have sameGen (x : P) : IsGenerator ht hf (classStab T L hL s) x ↔ IsGenerator ht hf ClassStabilizer x := by
    simp only [IsGenerator,same]
  let f := generatorHom ht hf ClassStabilizer
  have sub : f.ker ≤ K'.subgroupOf H' := by
    intro a ha
    apply (supports ht hf T htrans L hL s slot hu joint (classify L hL)).1
    intro x hx
    exact (fixes_generators ht hf ClassStabilizer a).mp ha x ((sameGen x).mp hx)
  obtain ⟨hfinite,hcard⟩ := card_generators ht hf T K hK s slot hu joint
  let : Finite Gen := hfinite
  have first := Subgroup.relIndex_dvd_of_le_left (⊤ : Subgroup H') sub
  have eq : (K'.subgroupOf H').relIndex ⊤ = K'.relIndex H' := by
    simpa only [Subgroup.subgroupOf_self] using
      (Subgroup.relIndex_subgroupOf (H := K') (K := H') (L := H') le_rfl)
  have fidx : f.ker.relIndex ⊤ = Nat.card f.range := by
    rw [Subgroup.relIndex_top_right,Subgroup.index_ker]
  rw [eq,fidx] at first
  have next := Subgroup.card_subgroup_dvd_card f.range
  rw [Nat.card_perm] at next
  exact first.trans (next.trans (Nat.factorial_dvd_factorial hcard))

section Native
open OwnerTupleRootedCuts
variable [DecidableEq S] [∀ t, Countable (X t)]
variable (hn : ∀ F : S → Type v, TriangleNormal A F)
variable (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : NativeSiteRecurrence.RecurrentRanks A)
variable (noPackets : ∀ s (E : Setoid (X s)), ColourInvariant (A.colour s s) E →
  ¬ PacketSwaps.TwoPointClasses E)
local notation "ht'" => full_edge_transitive hh
local notation "hf'" => StandardNonhard.obstructionFree hno hh
local notation "P'" => Point A ht' hf'
local notation "W'" => OwnerSiteCoarsening.action ht' hf'

omit [∀ t, Countable (X t)] in
include hh hno noPackets in
/-- Packet-free finite real sorts contribute no nonconstant values. -/
theorem finite_sort_subsingleton (s : S) [Finite (X s)] : Subsingleton (X s) := by
  refine ⟨fun a b => ?_⟩
  by_contra h
  let E := NativeBottomFamily.allCut (X := X) s
  have inv : ColourInvariant (A.colour s s) E := fun _ _ _ _ _ => Iff.rfl
  have cover (x : X s) : x = a ∨ x = b := by
    rcases StandardNonhard.finite_no_three hno hh s a b x with hab | hax | hbx
    · exact (h hab).elim
    · exact Or.inl hax.symm
    · exact Or.inr hbx.symm
  have two : PacketSwaps.TwoPointClasses E := by
    intro x
    rcases cover x with rfl | rfl
    · exact ⟨b,trivial,(fun e => h e.symm),fun y _ => cover y⟩
    · exact ⟨a,trivial,h,fun y _ => (cover y).symm⟩
  exact noPackets s E inv two

/-- Literal real points occupy their equality-cut slot, except that a
    constant real sort is represented by the root. -/
def realRead (s : S) : Hom (sortAction A s) (W') := by
  classical
  refine ⟨fun x => if h : Infinite (X s) then
    let B := NativeBottomFamily.chooseData s hh hno
    let c := B.index h
    let : Infinite c.Point := B.index_infinite h
    encode ht' hf' c (Quotient.mk c.cut x)
    else Point.root,?_⟩
  intro a x
  by_cases h : Infinite (X s)
  · simp only [dite_eq_left h]
    let B := NativeBottomFamily.chooseData s hh hno
    let c := B.index h
    let : Infinite c.Point := B.index_infinite h
    exact (encode ht' hf' c).equivariant a (Quotient.mk c.cut x)
  · simp only [dite_eq_right h,act_root]

omit [∀ t, Countable (X t)] in
include hh hno noPackets in
theorem realRead_injective (s : S) : Function.Injective (realRead hh hno s) := by
  classical
  intro x y he
  by_cases h : Infinite (X s)
  · let B := NativeBottomFamily.chooseData s hh hno
    let c := B.index h
    let : Infinite c.Point := B.index_infinite h
    have e : encode ht' hf' c (Quotient.mk c.cut x) = encode ht' hf' c (Quotient.mk c.cut y) := by
      simpa [realRead,h] using he
    obtain ⟨eq,_⟩ := (B.bottom h).resolve_left (noPackets s B.cut B.invariant)
    exact (eq x y).mp (Quotient.exact (encode_injective ht' hf' c e))
  · let : Finite (X s) := not_infinite_iff_finite.mp h
    exact (finite_sort_subsingleton hh hno noPackets s).allEq _ _

/-- The diagonal orbit of a tuple of actual points of the cut forest. -/
abbrev Site (p : Fin k → P') := (tupleAction (W') (Fin k)).Orbit SubgroupData.top p

def siteAction (p : Fin k → P') : Action (Relabelling A) (Site hh hno p) where
  act g x := ⟨(tupleAction (W') (Fin k)).act g x.val,by
    obtain ⟨a,_,he⟩ := x.property
    exact ⟨g*a,trivial,by rw [(tupleAction (W') (Fin k)).mul_act,he]⟩⟩
  one_act x := Subtype.ext ((tupleAction (W') (Fin k)).one_act x.val)
  mul_act g a x := Subtype.ext ((tupleAction (W') (Fin k)).mul_act g a x.val)

/-- Equivariant readout of one of the original tuple slots. -/
def siteSlot (p : Fin k → P') (i : Fin k) : Hom (siteAction hh hno p) (W') :=
  ⟨fun x => x.val i,fun _ _ => rfl⟩

omit [∀ t, Countable (X t)] in
theorem site_transitive (p : Fin k → P') : Hom.Transitive (siteAction hh hno p) := by
  intro x y
  obtain ⟨a,_,ha⟩ := x.property
  obtain ⟨b,_,hb⟩ := y.property
  refine ⟨b*a⁻¹,Subtype.ext ?_⟩
  change (tupleAction (W') (Fin k)).act (b*a⁻¹) x.val = y.val
  rw [(tupleAction (W') (Fin k)).mul_act,← ha,(tupleAction (W') (Fin k)).inv_act,hb]

variable (p : Fin k → Point A (full_edge_transitive hh) (StandardNonhard.obstructionFree hno hh))
variable (E : Setoid (Site hh hno p))
variable (hE : SiteCoarseningWitness.Invariant (siteAction hh hno p) E) (x : Site hh hno p)
local notation "T'" => siteAction hh hno p
local notation "H'" => classStab (T') E hE x

include hn hh hno hre noPackets in
/-- The weak imaginary coding statement for an actual tuple orbit, with
    a canonical antichain of at most the original number of slots. -/
theorem native_support :
    Finite (Generators ht' hf' H') ∧ Nat.card (Generators ht' hf' H') ≤ k ∧
    (∀ a, ((W').fixing (IsGenerator ht' hf' H')).mem a → (H').mem a) ∧
    (∀ a, (H').mem a → ((W').preserving (IsGenerator ht' hf' H')).mem a) := by
  have joint (x y : Site hh hno p) (he : ∀ i, siteSlot hh hno p i x = siteSlot hh hno p i y) :
      x = y := Subtype.ext (funext he)
  have hu := unary_native ht' hf' hn hh hno
  obtain ⟨hfinite,hcard⟩ :=
    card_generators ht' hf' (T') E hE x (siteSlot hh hno p) hu joint
  refine ⟨hfinite,hcard,?_⟩
  apply supports ht' hf' (T') (site_transitive hh hno p) E hE x (siteSlot hh hno p) hu joint
  intro B _ ker i
  exact slice_cuts hn hh hno hre noPackets (T') (site_transitive hh hno p) E hE B ker i

include hn hh hno hre noPackets hE in
theorem native_refinement_index_dvd (D : Setoid (Site hh hno p))
    (hD : SiteCoarseningWitness.Invariant (T') D)
    (href : ∀ a b, D.r a b → E.r a b)
    (hfin : Finite (Quotient (FineOrbitIndex.refinement D E x))) :
    Nat.card (Quotient (FineOrbitIndex.refinement D E x)) ∣ k.factorial := by
  have joint (a b : Site hh hno p) (he : ∀ i, siteSlot hh hno p i a = siteSlot hh hno p i b) :
      a = b := Subtype.ext (funext he)
  have subgroupEq (L : Setoid (Site hh hno p)) (hL : SiteCoarseningWitness.Invariant (T') L) :
      stabilizerSubgroup (classStab (T') L hL x) = FineOrbitIndex.classSubgroup (T') L hL x := by
    ext a
    change L.r ((T').act a x) x ↔ L.r x ((T').act a x)
    exact ⟨L.iseqv.symm,L.iseqv.symm⟩
  have idx : (stabilizerSubgroup (classStab (T') D hD x)).relIndex
        (stabilizerSubgroup H') = Nat.card (Quotient (FineOrbitIndex.refinement D E x)) := by
    rw [subgroupEq D hD,subgroupEq E hE,FineOrbitIndex.refinement_index (T')
      (site_transitive hh hno p) D E hD hE x]
  let : Finite (Quotient (FineOrbitIndex.refinement D E x)) := hfin
  let : Nonempty (Quotient (FineOrbitIndex.refinement D E x)) := ⟨Quotient.mk _ ⟨x,E.iseqv.refl _⟩⟩
  rw [← idx]
  have classify (L : Setoid (Site hh hno p)) (hL : SiteCoarseningWitness.Invariant (T') L)
      (B : Fin k → Hom (T') (W')) (_ : ∀ i, siteSlot hh hno p i x ≤ B i x)
      (ker : RefinesKernel ht' hf' (T') L B) (i : Fin k) : SliceCuts ht' hf' (T') L B i :=
    slice_cuts hn hh hno hre noPackets (T') (site_transitive hh hno p) L hL B ker i
  exact refinement_index_dvd ht' hf' (T') (site_transitive hh hno p) E hE x (siteSlot hh hno p)
    (unary_native ht' hf' hn hh hno) joint classify D hD href (by rw [idx]; exact Nat.ne_of_gt Nat.card_pos)

end Native

section Ordered
open OwnerOrderedCancellation

variable {f : Operation X 2}
variable (combine : Z → Z → Z)
variable (hslots : ∀ i x y, Combines f (slot i x) (slot i y) (slot i (combine x y)))
variable (hpres : ∀ a b x y, K.r a b → K.r x y → K.r (combine a x) (combine b y))

include htrans hK hslots hpres in
/-- A common owner injection distinguishes the roles of the support
    generators. The resulting ordered support is read from the original slots. -/
theorem ordered (hu : Unary ht hf) (joint : ∀ x y, (∀ i, slot i x = slot i y) → x = y)
    (classify : ∀ B : Readouts, (∀ i, slot i s ≤ B i s) →
      RefinesKernel ht hf T K B → ∀ i, SliceCuts ht hf T K B i)
    (hhf : ListPreserving A f)
    (hi : ∀ k : OwnerSupportStabilizers.InfiniteKind A,
      Function.Injective (CanonicalCutOperations.induced (OwnerSupportStabilizers.pick k.val) f)) :
    ∃ m ≤ k, ∃ B : Fin m → Hom T (W),
      (∀ j, ∃ i, slot i s ≤ B j s) ∧ (∀ x y, K.r x y ↔ ∀ j, B j x = B j y) := by
  classical
  have read (x : Gen) : ∃ i, slot i s ≤ x.val :=
    (alg_from_slots ht hf T K hK s slot hu joint _ x.property.2.1).resolve_left x.property.1
  let idx (x : Gen) : Fin k := Classical.choose (read x)
  have ancestor (x : Gen) : slot (idx x) s ≤ x.val := Classical.choose_spec (read x)
  let B (x : Gen) : Hom T (W) :=
    Hom.ofFixed htrans s x.val (fun a ha => fixed_of_le ht hf (ancestor x) a ((slot (idx x)).fixed s a ha))
  have base (x : Gen) : B x s = x.val := Hom.ofFixed_apply htrans _ _ _
  have sub (x : Gen) : slot (idx x) s ≤ B x s := by rw [base]; exact ancestor x
  have support_eq {x y : Z} (hxy : K.r x y) (b : Gen) : ∃ j : Gen, B b x = B j y := by
    obtain ⟨a,ha⟩ := htrans s x
    obtain ⟨g,hg⟩ := htrans s y
    have hh : (ClassStabilizer).mem (g⁻¹*a) := by
      change K.r (T.act (g⁻¹*a) s) s
      rw [T.mul_act,ha]
      simpa only [← hg,T.inv_act] using hK g⁻¹ x y hxy
    let j : Gen := ⟨(W).act (g⁻¹*a) b.val,
      (generator_move ht hf hh b.val).mpr b.property⟩
    refine ⟨j,?_⟩
    rw [← ha,← hg,(B b).equivariant,(B j).equivariant,base,base]
    change (W).act a b.val = (W).act g ((W).act (g⁻¹*a) b.val)
    rw [← (W).mul_act,← mul_assoc, mul_inv_cancel,one_mul]
  have forward (x y : Z) (hxy : K.r x y) (b : Gen) : B b x = B b y := by
    have h := hpres s s x y (K.iseqv.refl _) hxy
    obtain ⟨j,hj⟩ := support_eq h b
    have hx := coarsening_combines htrans (slot (idx b)) (B b) s hhf (sub b) s x _ (hslots (idx b) s x)
    have hy := coarsening_combines htrans (slot (idx j)) (B j) s hhf (sub j) s y _ (hslots (idx j) s y)
    have hn : B b (combine s x) ≠ Point.root := by
      obtain ⟨a,ha⟩ := htrans s (combine s x)
      rw [← ha,(B b).equivariant,base]
      exact fun he => b.property.1 ((W).act_injective a (he.trans (act_root ht hf a).symm))
    obtain ⟨h0,h1⟩ := cancel_value hi hn hx hy hj
    rw [base,base] at h0
    exact h1.trans (congrArg (fun q : Gen => B q y) (Subtype.ext h0.symm))
  have back (x y : Z) (he : ∀ b : Gen, B b x = B b y) : K.r x y := by
    obtain ⟨a,ha⟩ := htrans s x
    obtain ⟨g,hg⟩ := htrans s y
    have fix : ((W).fixing (IsGenerator ht hf ClassStabilizer)).mem (g⁻¹*a) := by
      intro b hb
      let z : Gen := ⟨b,hb⟩
      have hh := he z
      rw [← ha,← hg,(B z).equivariant,(B z).equivariant,base] at hh
      change (W).act a b = (W).act g b at hh
      rw [(W).mul_act,hh,(W).inv_act]
    have rel := (supports ht hf T htrans K hK s slot hu joint classify).1 _ fix
    have h := hK g _ _ rel
    simpa only [T.mul_act,T.act_inv,ha,hg] using h
  obtain ⟨hfinite,hcard⟩ := card_generators ht hf T K hK s slot hu joint
  let : Finite Gen := hfinite
  let : Fintype Gen := Fintype.ofFinite Gen
  let e := Fintype.equivFin Gen
  refine ⟨Fintype.card Gen,by rwa [← Nat.card_eq_fintype_card],B ∘ e.symm,fun j => ⟨_,sub (e.symm j)⟩,?_⟩
  intro x y
  exact ⟨fun h j => forward x y h (e.symm j),fun h => back x y (fun b => by simpa [e] using h (e b))⟩

end Ordered

section NativeOrdered
open OwnerTupleRootedCuts OwnerOrderedCancellation
variable [DecidableEq S] [∀ t, Countable (X t)]
variable (hn : ∀ F : S → Type v, TriangleNormal A F)
variable (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : NativeSiteRecurrence.RecurrentRanks A)
variable (noPackets : ∀ s (E : Setoid (X s)), ColourInvariant (A.colour s s) E →
  ¬ PacketSwaps.TwoPointClasses E)
local notation "ht'" => full_edge_transitive hh
local notation "hf'" => StandardNonhard.obstructionFree hno hh
local notation "P'" => Point A ht' hf'
local notation "W'" => OwnerSiteCoarsening.action ht' hf'
variable (p : Fin k → Point A (full_edge_transitive hh) (StandardNonhard.obstructionFree hno hh))
variable (E : Setoid (Site hh hno p))
variable (hE : SiteCoarseningWitness.Invariant (siteAction hh hno p) E) (x : Site hh hno p)
local notation "T'" => siteAction hh hno p

include hn hh hno hre noPackets hE in
/-- If the invariant equivalence is preserved by the common owner
    injection, its support can be read in a fixed order on the whole orbit. -/
theorem native_ordered {f : Operation X 2} (hlists : ListPreserving A f)
    (hi : ∀ k : OwnerSupportStabilizers.InfiniteKind A,
      Function.Injective (CanonicalCutOperations.induced (OwnerSupportStabilizers.pick k.val) f))
    (combine : Site hh hno p → Site hh hno p → Site hh hno p)
    (hslots : ∀ i a b, Combines f (siteSlot hh hno p i a) (siteSlot hh hno p i b)
      (siteSlot hh hno p i (combine a b)))
    (hpres : ∀ a b c d, E.r a b → E.r c d → E.r (combine a c) (combine b d)) :
    ∃ m ≤ k, ∃ B : Fin m → Hom (T') (W'),
      (∀ j, ∃ i, siteSlot hh hno p i x ≤ B j x) ∧ (∀ a b, E.r a b ↔ ∀ j, B j a = B j b) := by
  apply ordered ht' hf' (T') (site_transitive hh hno p) E hE x (siteSlot hh hno p) combine hslots hpres
    (unary_native ht' hf' hn hh hno) (fun _ _ h => Subtype.ext (funext h)) _ hlists hi
  intro B _ ker i
  exact slice_cuts hn hh hno hre noPackets (T') (site_transitive hh hno p) E hE B ker i

end NativeOrdered


end
end NspFormalization.OwnerTupleSupports
