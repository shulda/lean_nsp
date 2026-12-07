import NspFormalization.OwnerSiteCoarsening
import NspFormalization.NativeHiddenRootedClassification
import NspFormalization.CanonicalCutOperations
import NspFormalization.OwnerOrderedKernel

namespace NspFormalization.OwnerRootedSlices
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction
open RootedQuotientDescent RootedSquares RootedMaps RootedCuts Cslib.Complexity
open CoordinateCharts OrderPlacement
universe v u
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- The actual cut conclusion on one orbit of a real subgroup. -/
def OrbitCuts (c : CutIndex A) (H : SubgroupData (Relabelling A)) (q : c.Point) : Prop :=
  ∀ (K : Setoid (c.action.Orbit H q)), OrbitInvariant c.action H q K →
    ∃ (F : Setoid (X c.sort)) (hF : ColourInvariant (A.colour c.sort c.sort) F) (hEF : Refines c.cut F),
      ∀ x y, K.r x y ↔ TopCuts.project c.invariant hF hEF x.val = TopCuts.project c.invariant hF hEF y.val

private theorem subgroup_ext {G : Type u} [Group G] {H L : SubgroupData G}
    (h : ∀ g, H.mem g ↔ L.mem g) : H = L := by
  have he : H.mem = L.mem := funext (fun g => propext (h g))
  cases H; cases L; cases he; rfl

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hn hh hno in
/-- A real frame whose fixer is contained in H suffices if its one-point
    rooted orbit equals the actual H-orbit. No quotient homogeneity is used. -/
theorem real_frame_orbit (c : CutIndex A) (H : SubgroupData (Relabelling A)) (b : X c.sort)
    {J : S → Type v} (g : Assignment J X) (hJ : FiniteFamily J)
    (fix : ∀ a : Relabelling A, (∀ t j, a.forward t (g t j) = g t j) → H.mem a)
    (orb : ∀ z : X c.sort, (∃ a : Relabelling A, H.mem a ∧ a.forward c.sort b = z) ↔
      SameRoot (A := A) g z b) : OrbitCuts c H (Quotient.mk c.cut b) := by
  intro K hK
  apply RootedQuotientDescent.descend c.cut c.invariant K hK
  · intro L hL
    let inc (x : Root (A := A) g b) : (sortAction A c.sort).Orbit H b :=
      ⟨x.val,(orb x.val).mpr x.property⟩
    let R : Setoid (Root (A := A) g b) := ⟨fun x y => L.r (inc x) (inc y),
      ⟨fun _ => L.iseqv.refl _,L.iseqv.symm,L.iseqv.trans⟩⟩
    have inv : RootInvariant g R := by
      intro x y a ha z w hz hw hxy
      exact hL a (fix a ha) (inc x) (inc y) (inc z) (inc w) hz hw hxy
    obtain ⟨F,hF,hcut⟩ := StandardRootedCuts.rooted_cut g hJ hn hh hno R inv
    refine ⟨F,hF,?_⟩
    intro x y
    let a : Root (A := A) g b := ⟨x.val,(orb x.val).mp x.property⟩
    let d : Root (A := A) g b := ⟨y.val,(orb y.val).mp y.property⟩
    have ha : inc a = x := Subtype.ext rfl
    have hd : inc d = y := Subtype.ext rfl
    have he := hcut a d
    change L.r (inc a) (inc d) ↔ F.r x.val y.val at he
    rwa [ha,hd] at he
  · intro F hF
    exact StandardNonhard.comparable hno hh c.cut F c.invariant hF

include hn hh hno in
/-- The universal/root parameter requires no hidden alignment at all. -/
theorem root_orbit (c : CutIndex A) (q : c.Point) : OrbitCuts c SubgroupData.top q := by
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective q
  let J : S → Type v := fun _ => PEmpty
  let g : Assignment J X := fun _ j => PEmpty.elim j
  apply real_frame_orbit hn hh hno c SubgroupData.top b g
  · exact ⟨[],fun z => PEmpty.elim z.2⟩
  · intro _ _; trivial
  · intro z
    constructor
    · intro _ t j; exact PEmpty.elim j
    · intro _
      obtain ⟨a,ha⟩ := sort_transitive (full_edge_transitive hh) c.sort b z
      exact ⟨a,trivial,ha⟩

include hn hh hno in
/-- For an actual fixed owner with a constant-spoke real preimage, a
    chosen real representative suffices. This covers literal and inactive
    packet owners without a higher-cut alignment assumption. -/
theorem constant_orbit (c d : CutIndex A) (b : X c.sort) (a : X d.sort)
    (constant : ∀ x z, d.cut.r a x → A.colour d.sort c.sort x z = A.colour d.sort c.sort a b →
      A.colour d.sort c.sort a z = A.colour d.sort c.sort a b) :
    OrbitCuts c (d.action.stabilizer (Quotient.mk d.cut a)) (Quotient.mk c.cut b) := by
  let H := d.action.stabilizer (Quotient.mk d.cut a)
  let g := unaryAssignment a
  apply real_frame_orbit hn hh hno c H b g (refSlot_finite d.sort)
  · intro e he
    have ha : e.forward d.sort a = a := he d.sort ⟨⟨rfl⟩⟩
    exact congrArg (Quotient.mk d.cut) ha
  · intro z
    change (∃ e : Relabelling A, (anchorFixer d.cut d.invariant a).mem e ∧ e.forward c.sort b = z) ↔ _
    rw [inactive_orbit d.cut d.invariant a b (full_edge_transitive hh) constant z]
    constructor
    · intro he t j
      rcases j with ⟨⟨rfl⟩⟩
      exact he
    · intro he
      exact he d.sort ⟨⟨rfl⟩⟩

include hn hh hno in
theorem inactive_packet_orbit (c d : CutIndex A) (b : X c.sort) (a : X d.sort)
    (two : PacketSwaps.TwoPointClasses d.cut)
    (inactive : (PacketSwaps.Packet.ofCut two d.invariant (full_edge_transitive hh) a).swap
      (full_edge_transitive hh) (A.colour d.sort c.sort a b) = A.colour d.sort c.sort a b) :
    OrbitCuts c (d.action.stabilizer (Quotient.mk d.cut a)) (Quotient.mk c.cut b) :=
  constant_orbit hn hh hno c d b a (inactive_fibre d.cut d.invariant a b two (full_edge_transitive hh) inactive)

section Hidden
variable {Y : S → Type u} {B : ∀ t, Palette Unit (fun _ => Y t)}
variable (Q : ∀ t, Coordinate A t (B t))
variable {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)

include hn hh hno hf hc in
/-- Only one hidden parameter is needed for either direct coarsening.
    Its actual cut alignment is the remaining geometric input. -/
theorem aligned_orbit (c d : CutIndex A) [Infinite c.Point]
    (F : Setoid (X c.sort)) (hF : ColourInvariant (A.colour c.sort c.sort) F)
    (hker : ∀ x y : X c.sort, F.r x y ↔ (Q c.sort).value x = (Q c.sort).value y)
    (bottom : PacketSwaps.TwoPointClasses F ∨ ((∀ x y : X c.sort, F.r x y ↔ x = y) ∧
      ∀ D : Setoid (X c.sort), ColourInvariant (A.colour c.sort c.sort) D → ¬ PacketSwaps.TwoPointClasses D))
    (hi : ∀ t, Function.Injective ((Q t).induced f ()))
    (align : HiddenSpokeRepresentatives.Aligns A d.cut) (q : c.Point) (r : d.Point) :
    OrbitCuts c (d.action.stabilizer r) q := by
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective q
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective r
  let I := ULift.{v} Unit
  let σ : I → S := fun _ => d.sort
  let E : ∀ i, Setoid (X (σ i)) := fun _ => d.cut
  let hE : ∀ i, ColourInvariant (A.colour (σ i) (σ i)) (E i) := fun _ => d.invariant
  let o : ∀ i, X (σ i) := fun _ => a
  have hH : d.action.stabilizer (Quotient.mk d.cut a) = HiddenFrameRealization.stabilizer σ E hE o := by
    apply subgroup_ext
    intro g
    exact ⟨fun he _ => he,fun he => he ⟨()⟩⟩
  let : Infinite (X c.sort) := Infinite.of_surjective (Quotient.mk c.cut) Quotient.mk_surjective
  rw [hH]
  intro K hK
  exact NativeHiddenRootedClassification.quotient_classification σ E hE o Q hn hh hf hc hno hF hker bottom hi
    (fun _ => align) c.cut c.invariant K hK

end Hidden

section Conjugacy
omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
/-- The cut conclusion is transported by an actual ambient relabelling,
    including the subgroup conjugation and the cut projection. -/
theorem orbitCuts_move (c : CutIndex A) {Z : Type u} (T : Action (Relabelling A) Z)
    (r : Z) (q : c.Point) (g : Relabelling A)
    (h : OrbitCuts c (T.stabilizer r) q) :
    OrbitCuts c (T.stabilizer (T.act g r)) (c.action.act g q) := by
  let H := T.stabilizer r
  let H' := T.stabilizer (T.act g r)
  let W := c.action
  have conj (a : Relabelling A) (ha : H.mem a) : H'.mem (g * (a * g⁻¹)) := by
    change T.act a r = r at ha
    change T.act (g * (a * g⁻¹)) (T.act g r) = T.act g r
    rw [T.mul_act,T.mul_act,T.inv_act,ha]
  have conj' (a : Relabelling A) (ha : H'.mem a) : H.mem (g⁻¹ * (a * g)) := by
    change T.act a (T.act g r) = T.act g r at ha
    change T.act (g⁻¹ * (a * g)) r = r
    rw [T.mul_act,T.mul_act,ha,T.inv_act]
  let lift (x : W.Orbit H q) : W.Orbit H' (W.act g q) := ⟨W.act g x.val,by
    obtain ⟨a,ha,hx⟩ := x.property
    exact ⟨g * (a * g⁻¹),conj a ha,by rw [W.mul_act,W.mul_act,W.inv_act,hx]⟩⟩
  have onto : Function.Surjective lift := by
    intro x
    obtain ⟨a,ha,hx⟩ := x.property
    let y : W.Orbit H q := ⟨W.act g⁻¹ x.val,by
      exact ⟨g⁻¹ * (a * g),conj' a ha,by rw [W.mul_act,W.mul_act,hx]⟩⟩
    exact ⟨y,Subtype.ext (W.act_inv g x.val)⟩
  intro K hK
  let L : Setoid (W.Orbit H q) := ⟨fun x y => K.r (lift x) (lift y),
    ⟨fun _ => K.iseqv.refl _,K.iseqv.symm,K.iseqv.trans⟩⟩
  have inv : OrbitInvariant W H q L := by
    intro a ha x y z w hz hw hxy
    apply hK (g * (a * g⁻¹)) (conj a ha) (lift x) (lift y) (lift z) (lift w) _ _ hxy
    · change W.act (g * (a * g⁻¹)) (W.act g x.val) = W.act g z.val
      rw [W.mul_act,W.mul_act,W.inv_act,hz]
    · change W.act (g * (a * g⁻¹)) (W.act g y.val) = W.act g w.val
      rw [W.mul_act,W.mul_act,W.inv_act,hw]
  obtain ⟨F,hF,hEF,hcut⟩ := h L inv
  refine ⟨F,hF,hEF,?_⟩
  intro x y
  obtain ⟨a,rfl⟩ := onto x
  obtain ⟨b,rfl⟩ := onto y
  have e := hcut a b
  let p : Hom c.action (cutAction F hF) := TopCuts.project c.invariant hF hEF
  change K.r (lift a) (lift b) ↔ p (W.act g a.val) = p (W.act g b.val)
  have ha : p (W.act g a.val) = (cutAction F hF).act g (p a.val) := p.equivariant g a.val
  have hb : p (W.act g b.val) = (cutAction F hF).act g (p b.val) := p.equivariant g b.val
  rw [ha,hb]
  exact e.trans ⟨congrArg ((cutAction F hF).act g),fun he => (cutAction F hF).act_injective g he⟩

end Conjugacy

section Forest
open OwnerSiteCoarsening SiteCoarseningWitness OwnerSupportStabilizers
variable (ht : (full A).EdgeTransitive) (hf' : CutChain.ObstructionFree A)
local notation "P" => Point A ht hf'
local notation "W" => OwnerSiteCoarsening.action ht hf'

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
/-- Stabilizer of the constant root is the entire real group. -/
theorem stabilizer_root : (W).stabilizer (Point.root : P) = SubgroupData.top := by
  apply subgroup_ext
  intro g
  exact ⟨fun _ => trivial,fun _ => rfl⟩

omit [Finite S] [DecidableEq S] [∀ s, Countable (X s)] in
/-- The forest fold of an actual owner quotient preserves the entire
    stabilizer, not just its finite orbits. -/
theorem stabilizer_encode (d : CutIndex A) [Infinite d.Point] (r : d.Point) :
    (W).stabilizer (encode ht hf' d r) = d.action.stabilizer r := by
  apply subgroup_ext
  intro g
  change (W).act g (encode ht hf' d r) = encode ht hf' d r ↔ d.action.act g r = r
  rw [← (encode ht hf' d).equivariant]
  exact ⟨fun h => encode_injective ht hf' d h,congrArg (encode ht hf' d)⟩

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
/-- Stabilizer of a nonroot forest point is the stabilizer in its actual
    representative cut. -/
theorem stabilizer_value (x : Value A) : (W).stabilizer (Point.value x) = (index x).action.stabilizer x.2 := by
  rcases x with ⟨k,x⟩
  apply subgroup_ext
  intro g
  change Point.value ⟨k,(pick k.val).action.act g x⟩ = (Point.value ⟨k,x⟩ : P) ↔ (pick k.val).action.act g x = x
  exact ⟨fun he => eq_of_heq (Sigma.mk.inj_iff.mp (Point.value.inj he)).2,
    fun he => congrArg (fun y => (Point.value ⟨k,y⟩ : P)) he⟩

omit [Finite S] [DecidableEq S] [∀ s, Countable (X s)] in
/-- A coarsened nonroot opposite slot can always be represented by an
    actual cut on its ORIGINAL real sort. In particular folding aliases
    does not force the height induction to use a different parameter sort. -/
theorem ancestor_stabilizer (d : CutIndex A) [Infinite d.Point] (a : X d.sort)
    (x : Value A) (he : encode ht hf' d (Quotient.mk d.cut a) ≤ Point.value x) :
    ∃ (F : Setoid (X d.sort)) (hF : ColourInvariant (A.colour d.sort d.sort) F),
      Refines d.cut F ∧ TopCuts.Proper F ∧
      (W).stabilizer (Point.value x) = (cutAction F hF).stabilizer (Quotient.mk F a) := by
  let e := canonicalEquiv ht hf' d
  change ∃ m : CutIndex.Map (pick d.kind) (index x), m (e.equiv (Quotient.mk d.cut a)) = x.2 at he
  obtain ⟨m,hm⟩ := he
  let ψ : CutIndex.Map d (index x) := m.comp e.hom
  let φ : Hom (sortAction A d.sort) (index x).action := ψ.comp (TopCuts.toCut d.cut d.invariant)
  let F := Hom.kernel φ
  have hF : ColourInvariant (A.colour d.sort d.sort) F := real_kernel_invariant _ φ ht
  have href : Refines d.cut F := by
    intro b c h
    change ψ (Quotient.mk d.cut b) = ψ (Quotient.mk d.cut c)
    rw [Quotient.sound h]
  have hs : Function.Surjective φ := (CutIndex.map_surj ht ψ).comp (TopCuts.toCut_surjective d.cut d.invariant)
  have hp : TopCuts.Proper F := by
    obtain ⟨b,c,hbc⟩ := (index x).proper
    obtain ⟨z,hz⟩ := hs (Quotient.mk (index x).cut b)
    obtain ⟨w,hw⟩ := hs (Quotient.mk (index x).cut c)
    refine ⟨z,w,?_⟩
    intro h
    change φ z = φ w at h
    rw [hz,hw] at h
    exact hbc (Quotient.exact h)
  have ha : φ a = x.2 := hm
  refine ⟨F,hF,href,hp,?_⟩
  rw [stabilizer_value]
  apply subgroup_ext
  intro g
  change (index x).action.act g x.2 = x.2 ↔ Quotient.mk F (g.forward d.sort a) = Quotient.mk F a
  rw [← ha,← φ.equivariant]
  exact ⟨fun h => Quotient.sound (s := F) h,fun h => Quotient.exact (s := F) h⟩

section AncestorOrbit
variable {Y : S → Type u} {B : ∀ t, Palette Unit (fun _ => Y t)}
variable (Q : ∀ t, Coordinate A t (B t))
variable {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)

include hn hh hno hf hc in
/-- The original parameter orbit, together with alignment at its proper
    strictly coarser cuts in the SAME real sort, suffices for every
    possible opposite-slot coarsening, including the universal cut. -/
theorem ancestor_orbit (c d : CutIndex A) [Infinite c.Point] [Infinite d.Point]
    (F : Setoid (X c.sort)) (hF : ColourInvariant (A.colour c.sort c.sort) F)
    (hker : ∀ x y : X c.sort, F.r x y ↔ (Q c.sort).value x = (Q c.sort).value y)
    (bottom : PacketSwaps.TwoPointClasses F ∨ ((∀ x y : X c.sort, F.r x y ↔ x = y) ∧
      ∀ D : Setoid (X c.sort), ColourInvariant (A.colour c.sort c.sort) D → ¬ PacketSwaps.TwoPointClasses D))
    (hi : ∀ t, Function.Injective ((Q t).induced f ()))
    (b : X c.sort) (a : X d.sort)
    (original : OrbitCuts c (d.action.stabilizer (Quotient.mk d.cut a)) (Quotient.mk c.cut b))
    (higher : ∀ E : Setoid (X d.sort), ColourInvariant (A.colour d.sort d.sort) E →
      Refines d.cut E → ¬ Refines E d.cut → TopCuts.Proper E → HiddenSpokeRepresentatives.Aligns A E)
    (p : P) (hp : encode ht hf' d (Quotient.mk d.cut a) ≤ p) :
    OrbitCuts c ((W).stabilizer p) (Quotient.mk c.cut b) := by
  cases p with
  | root =>
    rw [stabilizer_root]
    exact root_orbit hn hh hno c _
  | value x =>
    obtain ⟨E,hE,href,hproper,hstab⟩ := ancestor_stabilizer ht hf' d a x hp
    rw [hstab]
    by_cases hback : Refines E d.cut
    · have he : E = d.cut := Setoid.ext (fun x y => ⟨hback x y,href x y⟩)
      subst E
      exact original
    · have floor : TopCuts.AboveFloor A d.sort E := fun D hD hTwo x y h => href x y (d.floor D hD hTwo x y h)
      let e : CutIndex A := ⟨⟨d.sort,⟨E,hE⟩⟩,floor,hproper⟩
      exact aligned_orbit hn hh hno Q hf hc c e F hF hker bottom hi (higher E hE href hback hproper) _ _

end AncestorOrbit

variable {Z : Type u} (T : Action (Relabelling A) Z)
variable (htrans : Hom.Transitive T) (K : Setoid Z) (hK : Invariant T K)

omit [Finite S] [DecidableEq S] [∀ s, Countable (X s)] in
include htrans hK in
/-- One actual rooted classification at the chosen base site supplies all
    slices of the same opposite readout, by real group conjugation. -/
theorem slice_of_base (c : CutIndex A) [Infinite c.Point] (ρ : Hom T c.action)
    (opp : Hom T (W)) (s : Z)
    (ker : ∀ x y, opp x = opp y → ρ x = ρ y → K.r x y)
    (base : OrbitCuts c ((W).stabilizer (opp s)) (ρ s)) :
    SliceClassification ht hf' T K opp ((encode ht hf' c).comp ρ) := by
  apply rooted_slice ht hf' T htrans K hK c ρ opp ker
  intro t L hL
  obtain ⟨g,hg⟩ := htrans s t
  have h := orbitCuts_move c (W) (opp s) (ρ s) g base
  rw [← opp.equivariant,← ρ.equivariant,hg] at h
  exact h L hL

end Forest
end
end NspFormalization.OwnerRootedSlices

namespace NspFormalization.OwnerRootedSlices
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction
open OwnerSiteCoarsening SiteCoarseningWitness OwnerSiteOrbit FinitaryOwnerTransport
open FinitaryImplications FinitarySiteTransport RootedQuotientDescent CoordinateCharts
open Cslib.Complexity
universe v u
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y : S → Type u} {B : ∀ t, Palette Unit (fun _ => Y t)}
variable (C : ∀ t, Coordinate A t (B t))

/-- The selected actual bottom coordinate, with the exact two alternatives
    for its real cut. -/
structure BottomSpec (s : S) where
  cut : Setoid (X s)
  invariant : ColourInvariant (A.colour s s) cut
  kernel : ∀ x y, cut.r x y ↔ (C s).value x = (C s).value y
  bottom : PacketSwaps.TwoPointClasses cut ∨ ((∀ x y, cut.r x y ↔ x = y) ∧
    ∀ D : Setoid (X s), ColourInvariant (A.colour s s) D → ¬ PacketSwaps.TwoPointClasses D)

/-- At the original fixed slot use either actual alignment or a single
    representative whose spoke is constant on the fibre. -/
def AnchorReady (c d : CutIndex A) (b : X c.sort) (a : X d.sort) : Prop :=
  HiddenSpokeRepresentatives.Aligns A d.cut ∨
    (∀ x z, d.cut.r a x → A.colour d.sort c.sort x z = A.colour d.sort c.sort a b →
      A.colour d.sort c.sort a z = A.colour d.sort c.sort a b)

/-- Strictly higher proper cuts of the original sort only. -/
def HigherAlign (d : CutIndex A) : Prop :=
  ∀ E : Setoid (X d.sort), ColourInvariant (A.colour d.sort d.sort) E →
    Refines d.cut E → ¬ Refines E d.cut → TopCuts.Proper E → HiddenSpokeRepresentatives.Aligns A E

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)
variable (hi : ∀ t, Function.Injective ((C t).induced f ()))

include hn hh hno hf hc hi in
theorem ready_orbit (c d : CutIndex A) [Infinite c.Point] (L : BottomSpec C c.sort)
    (b : X c.sort) (a : X d.sort) (ready : AnchorReady c d b a) :
    OrbitCuts c (d.action.stabilizer (Quotient.mk d.cut a)) (Quotient.mk c.cut b) := by
  rcases ready with ha | hs
  · exact aligned_orbit hn hh hno C hf hc c d L.cut L.invariant L.kernel L.bottom hi ha _ _
  · exact constant_orbit hn hh hno c d b a hs

section Readout
variable (ht : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
variable {Z : Type u} (T : Action (Relabelling A) Z)
variable (htrans : Hom.Transitive T)

omit [Finite S] [DecidableEq S] [∀ s, Countable (X s)] in
include htrans in
/-- Unfold a canonical owner readout on a transitive orbit back into its
    specified original actual cut, without choosing representatives at
    each site or demanding a quotient automorphism lift. -/
theorem unfold_readout (c : CutIndex A) [Infinite c.Point] (s : Z) (q : c.Point)
    (slot : Hom T (OwnerSiteCoarsening.action ht hfree))
    (he : slot s = encode ht hfree c q) :
    ∃ ρ : Hom T c.action, ρ s = q ∧ (encode ht hfree c).comp ρ = slot := by
  have fixed : Hom.Fixed T c.action s q := by
    intro a ha
    apply encode_injective ht hfree c
    rw [(encode ht hfree c).equivariant,← he]
    exact slot.fixed s a ha
  let ρ := Hom.ofFixed htrans s q fixed
  have hr : ρ s = q := Hom.ofFixed_apply htrans s q fixed
  exact ⟨ρ,hr,Hom.ext_at htrans s (by rw [Hom.comp_apply,hr,← he])⟩

end Readout

section Native
variable {p : Word A} (Q : Projection p) (D : Cuts Q)
variable (ht : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
variable {b : Bool} (o : StateFibre Q b)
local notation "P" => Point A ht hfree
local notation "Z" => NativeSite Q D ht hfree o
local notation "W" => OwnerSiteCoarsening.action ht hfree
local notation "T" => siteAction ht hfree (OwnerSiteOrbit.readPair Q D ht hfree o.val)
local notation "K" => nativeKernel Q D ht hfree o
local notation "slot" => siteSlot ht hfree (OwnerSiteOrbit.readPair Q D ht hfree o.val)
local notation "L" => leftIndex Q D
local notation "R" => rightIndex Q D

include hn hh hno hf hc hi in
/-- Both concrete slice classifications needed for the ordered kernel
    follow from alignment/constant-spoke hypotheses at the original
    slots and higher alignment on the original first-slot sort. -/
theorem native_slices (s : Z) (BL : BottomSpec C p.s) (BR : BottomSpec C p.t)
    (leftReady : AnchorReady R L (nativeRep Q D ht hfree o s).val.2 (nativeRep Q D ht hfree o s).val.1)
    (rightReady : AnchorReady L R (nativeRep Q D ht hfree o s).val.1 (nativeRep Q D ht hfree o s).val.2)
    (higher : HigherAlign L) : OwnerOrderedKernel.SliceInputs Q D ht hfree o := by
  let a := nativeRep Q D ht hfree o s
  let ql : (leftIndex Q D).Point := Quotient.mk Q.left a.val.1
  let qr : (rightIndex Q D).Point := Quotient.mk Q.right a.val.2
  have hsl : slot 0 s = encode ht hfree L ql := by
    change s.val 0 = _
    rw [← nativeRep_read Q D ht hfree o s]
    rfl
  have hsr : slot 1 s = encode ht hfree R qr := by
    change s.val 1 = _
    rw [← nativeRep_read Q D ht hfree o s]
    rfl
  let trans := site_transitive ht hfree (OwnerSiteOrbit.readPair Q D ht hfree o.val)
  let inv := nativeKernel_invariant Q D ht hfree o
  obtain ⟨ρl,hrl,hcompL⟩ := unfold_readout ht hfree (T) trans L s ql (slot 0) hsl
  obtain ⟨ρr,hrr,hcompR⟩ := unfold_readout ht hfree (T) trans R s qr (slot 1) hsr
  have originalL : OrbitCuts L ((rightIndex Q D).action.stabilizer qr) ql := ready_orbit C hn hh hno hf hc hi L R BL a.val.1 a.val.2 rightReady
  have originalR : OrbitCuts R ((leftIndex Q D).action.stabilizer ql) qr := ready_orbit C hn hh hno hf hc hi R L BR a.val.2 a.val.1 leftReady
  constructor
  · have base : OrbitCuts L ((W).stabilizer (slot 1 s)) (ρl s) := by
      rw [hrl,hsr,stabilizer_encode]
      exact originalL
    have ker (x y : Z) (hopp : slot 1 x = slot 1 y) (hvar : ρl x = ρl y) : (K).r x y := by
      have hl : slot 0 x = slot 0 y := by
        rw [← hcompL,Hom.comp_apply,Hom.comp_apply,hvar]
      have he : x = y := Subtype.ext (funext (fun i => by
        rcases fin2_cases i with rfl | rfl
        · exact hl
        · exact hopp))
      rw [he]
    have h := slice_of_base ht hfree (T) trans K inv L ρl (slot 1) s ker base
    rw [hcompL] at h
    exact h
  · intro opp hb hk
    have base : OrbitCuts R ((W).stabilizer (opp s)) (ρr s) := by
      rw [hrr]
      have he : encode ht hfree L ql ≤ opp s := hsl ▸ hb s
      exact ancestor_orbit hn hh hno ht hfree C hf hc R L BR.cut BR.invariant BR.kernel BR.bottom hi a.val.2 a.val.1
        originalR higher (opp s) he
    have ker (x y : Z) (hopp : opp x = opp y) (hvar : ρr x = ρr y) : (K).r x y := by
      apply hk x y hopp
      rw [← hcompR,Hom.comp_apply,Hom.comp_apply,hvar]
    have h := slice_of_base ht hfree (T) trans K inv R ρr opp s ker base
    rw [hcompR] at h
    exact h

include hn hh hno hf hc hi in
/-- The native ordered kernel, with concrete rooted alignment inputs in
    place of the two abstract slice classifications. The same genuine
    ambient injection is used throughout. -/
theorem native_ordered (s : Z) (BL : BottomSpec C p.s) (BR : BottomSpec C p.t)
    (leftReady : AnchorReady R L (nativeRep Q D ht hfree o s).val.2 (nativeRep Q D ht hfree o s).val.1)
    (rightReady : AnchorReady L R (nativeRep Q D ht hfree o s).val.1 (nativeRep Q D ht hfree o s).val.2)
    (higher : HigherAlign L)
    (hforest : ∀ k : OwnerSupportStabilizers.InfiniteKind A,
      Function.Injective (CanonicalCutOperations.induced (OwnerSupportStabilizers.pick k.val) f)) :
    OwnerOrderedKernel.Ordered Q D ht hfree o s :=
  OwnerOrderedKernel.ordered_of_injection Q D ht hfree o hn hh hno s
    (native_slices C hn hh hno hf hc hi Q D ht hfree o s BL BR leftReady rightReady higher) f hf hforest

end Native
end
end NspFormalization.OwnerRootedSlices
