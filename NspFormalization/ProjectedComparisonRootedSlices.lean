import NspFormalization.OwnerRootedSlices
import NspFormalization.RelativeResetDriver
import NspFormalization.ProjectedComparisonCuts

set_option maxHeartbeats 2000000

namespace NspFormalization.ProjectedComparisonRootedSlices
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction
open RootedQuotientDescent RootedSquares RootedMaps RootedCuts Cslib.Complexity
open CoordinateCharts OrderPlacement
universe v u
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s t : S}

/-- Rooted cut classification also allowing a literal real slot or an omitted slot. -/
def OrbitCuts (U : Setoid (X s)) (hU : ColourInvariant (A.colour s s) U)
    (H : SubgroupData (Relabelling A)) (q : Quotient U) : Prop :=
  ∀ (K : Setoid ((cutAction U hU).Orbit H q)), OrbitInvariant (cutAction U hU) H q K →
    ∃ (F : Setoid (X s)) (hF : ColourInvariant (A.colour s s) F) (hUF : Refines U F),
      ∀ x y, K.r x y ↔ TopCuts.project hU hF hUF x.val = TopCuts.project hU hF hUF y.val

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
theorem real_frame_orbit (U : Setoid (X s)) (hU : ColourInvariant (A.colour s s) U) (H : SubgroupData (Relabelling A)) (b : X s)
    {J : S → Type v} (g : Assignment J X) (hJ : FiniteFamily J)
    (fix : ∀ a : Relabelling A, (∀ t j, a.forward t (g t j) = g t j) → H.mem a)
    (orb : ∀ z : X s, (∃ a : Relabelling A, H.mem a ∧ a.forward s b = z) ↔
      SameRoot (A := A) g z b) : OrbitCuts U hU H (Quotient.mk U b) := by
  intro K hK
  apply RootedQuotientDescent.descend U hU K hK
  · intro L hL
    let inc (x : Root (A := A) g b) : (sortAction A s).Orbit H b :=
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
    exact StandardNonhard.comparable hno hh U F hU hF

include hn hh hno in
/-- The universal/root parameter requires no hidden alignment at all. -/
theorem root_orbit (U : Setoid (X s)) (hU : ColourInvariant (A.colour s s) U) (q : Quotient U) : OrbitCuts U hU SubgroupData.top q := by
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective q
  let J : S → Type v := fun _ => PEmpty
  let g : Assignment J X := fun _ j => PEmpty.elim j
  apply real_frame_orbit hn hh hno U hU SubgroupData.top b g
  · exact ⟨[],fun z => PEmpty.elim z.2⟩
  · intro _ _; trivial
  · intro z
    constructor
    · intro _ t j; exact PEmpty.elim j
    · intro _
      obtain ⟨a,ha⟩ := sort_transitive (full_edge_transitive hh) s b z
      exact ⟨a,trivial,ha⟩

include hn hh hno in
/-- For an actual fixed owner with a constant-spoke real preimage, a
    chosen real representative suffices. This covers literal and inactive
    packet owners without a higher-cut alignment assumption. -/
theorem constant_orbit (U : Setoid (X s)) (hU : ColourInvariant (A.colour s s) U)
    (B : Setoid (X t)) (hB : ColourInvariant (A.colour t t) B) (b : X s) (a : X t)
    (constant : ∀ x z, B.r a x → A.colour t s x z = A.colour t s a b →
      A.colour t s a z = A.colour t s a b) :
    OrbitCuts U hU ((cutAction B hB).stabilizer (Quotient.mk B a)) (Quotient.mk U b) := by
  let H := (cutAction B hB).stabilizer (Quotient.mk B a)
  let g := unaryAssignment a
  apply real_frame_orbit hn hh hno U hU H b g (refSlot_finite t)
  · intro e he
    have ha : e.forward t a = a := he t ⟨⟨rfl⟩⟩
    exact congrArg (Quotient.mk B) ha
  · intro z
    change (∃ e : Relabelling A, (anchorFixer B hB a).mem e ∧ e.forward s b = z) ↔ _
    rw [inactive_orbit B hB a b (full_edge_transitive hh) constant z]
    constructor
    · intro he t j
      rcases j with ⟨⟨rfl⟩⟩
      exact he
    · intro he
      exact he t ⟨⟨rfl⟩⟩

include hn hh hno in
theorem inactive_packet_orbit (U : Setoid (X s)) (hU : ColourInvariant (A.colour s s) U)
    (B : Setoid (X t)) (hB : ColourInvariant (A.colour t t) B) (b : X s) (a : X t)
    (two : PacketSwaps.TwoPointClasses B)
    (inactive : (PacketSwaps.Packet.ofCut two hB (full_edge_transitive hh) a).swap
      (full_edge_transitive hh) (A.colour t s a b) = A.colour t s a b) :
    OrbitCuts U hU ((cutAction B hB).stabilizer (Quotient.mk B a)) (Quotient.mk U b) :=
  constant_orbit hn hh hno U hU B hB b a (inactive_fibre B hB a b two (full_edge_transitive hh) inactive)


include hn hh hno in
theorem literal_orbit (U : Setoid (X s)) (hU : ColourInvariant (A.colour s s) U)
    (B : Setoid (X t)) (hB : ColourInvariant (A.colour t t) B) (b : X s) (a : X t)
    (literal : ∀ x y, B.r x y → x = y) :
    OrbitCuts U hU (anchorFixer B hB a) (Quotient.mk U b) := by
  apply constant_orbit hn hh hno U hU B hB b a
  intro x z hx hz
  rwa [← literal a x hx] at hz

include hn hh hno in
theorem omitted_orbit (U : Setoid (X s)) (hU : ColourInvariant (A.colour s s) U)
    (B : Setoid (X t)) (hB : ColourInvariant (A.colour t t) B) (b : X s) (a : X t)
    (omitted : ∀ x y, B.r x y) :
    OrbitCuts U hU (anchorFixer B hB a) (Quotient.mk U b) := by
  have he : anchorFixer B hB a = SubgroupData.top := by
    apply subgroup_ext
    intro g
    exact ⟨fun _ => trivial,fun _ => Quotient.sound (omitted _ _)⟩
  rw [he]
  exact root_orbit hn hh hno U hU _

omit [∀ s, Countable (X s)] in
include hh hno in
/-- Even a moving real slot on a finite sort has an actual cut classifier. -/
theorem finite_orbit [Finite (X s)] (U : Setoid (X s)) (hU : ColourInvariant (A.colour s s) U)
    (H : SubgroupData (Relabelling A)) (b : X s) : OrbitCuts U hU H (Quotient.mk U b) := by
  classical
  intro K hK
  apply RootedQuotientDescent.descend U hU K hK
  · intro L _
    let Z := (sortAction A s).Orbit H b
    by_cases h : ∃ a c : Z, L.r a c ∧ a ≠ c
    · obtain ⟨a,c,hac,hne⟩ := h
      let E : Setoid (X s) := ⟨fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩⟩
      refine ⟨E,fun _ _ _ _ _ => Iff.rfl,fun x y => ⟨fun _ => trivial,fun _ => ?_⟩⟩
      have cover (x : Z) : x = a ∨ x = c := by
        rcases StandardNonhard.finite_no_three hno hh s x.val a.val c.val with ha | hc | he
        · exact Or.inl (Subtype.ext ha)
        · exact Or.inr (Subtype.ext hc)
        · exact (hne (Subtype.ext he)).elim
      rcases cover x with rfl | rfl <;> rcases cover y with rfl | rfl
      · exact L.iseqv.refl _
      · exact hac
      · exact L.iseqv.symm hac
      · exact L.iseqv.refl _
    · let E : Setoid (X s) := ⟨Eq,⟨fun _ => rfl,Eq.symm,Eq.trans⟩⟩
      refine ⟨E,?_,fun x y => ⟨?_,?_⟩⟩
      · intro a b c d hcol
        change a = b ↔ c = d
        rw [← A.identity_iff s a b,← A.identity_iff s c d,hcol]
      · intro he
        by_contra hn
        exact h ⟨x,y,he,fun eq => hn (congrArg Subtype.val eq)⟩
      · intro eq
        have he : x = y := Subtype.ext eq
        rw [he]
  · intro F hF
    exact StandardNonhard.comparable hno hh U F hU hF

include hn hh hno in
/-- At every strictly higher anchor, the alignment and common injection
    are provided by the recurrent normal palette itself. -/
theorem higher_orbit (hre : NativeSiteRecurrence.RecurrentRanks A)
    (U : Setoid (X s)) (hU : ColourInvariant (A.colour s s) U)
    (B : Setoid (X t)) (hB : ColourInvariant (A.colour t t) B) (b : X s) (a : X t)
    (href : Refines (NativeBottomFamily.chooseData t hh hno).cut B)
    (hstrict : ¬ Refines B (NativeBottomFamily.chooseData t hh hno).cut) :
    OrbitCuts U hU (anchorFixer B hB a) (Quotient.mk U b) := by
  classical
  by_cases hfin : Finite (X s)
  · let : Finite (X s) := hfin
    exact finite_orbit hh hno U hU _ b
  · let : Infinite (X s) := not_finite_iff_infinite.mp hfin
    let I := ULift.{v} Unit
    let σ : I → S := fun _ => t
    let E : ∀ i, Setoid (X (σ i)) := fun _ => B
    let hE : ∀ i, ColourInvariant (A.colour (σ i) (σ i)) (E i) := fun _ => hB
    let o : ∀ i, X (σ i) := fun _ => a
    have hH : anchorFixer B hB a = HiddenFrameRealization.stabilizer σ E hE o := by
      apply subgroup_ext
      intro g
      exact ⟨fun he _ => he,fun he => he ⟨()⟩⟩
    let D (r : S) := NativeBottomFamily.chooseData r hh hno
    let Q (r : S) := (D r).coord
    obtain ⟨f,hf,hc,_,hi⟩ := NativeBottomFamily.common_of_recurrentRanks hh hno hre
    have ha := RelativeResetDriver.native_alignment hn hh hno hre t B hB href hstrict
    rw [hH]
    intro K hK
    exact NativeHiddenRootedClassification.quotient_classification σ E hE o Q hn hh hf hc hno
      (D s).invariant (D s).kernel ((D s).bottom inferInstance) hi (fun _ => ha) U hU K hK


include hn hh hno in
/-- The only unhandled anchor alternative is a nonconstant spoke at the
    bottom two-point cut of an infinite sort. -/
theorem normal_orbit (hre : NativeSiteRecurrence.RecurrentRanks A)
    (U : Setoid (X s)) (hU : ColourInvariant (A.colour s s) U)
    (B : Setoid (X t)) (hB : ColourInvariant (A.colour t t) B) (b : X s) (a : X t)
    (ready : PacketSwaps.TwoPointClasses B → Infinite (X t) →
      ∀ x z, B.r a x → A.colour t s x z = A.colour t s a b → A.colour t s a z = A.colour t s a b) :
    OrbitCuts U hU (anchorFixer B hB a) (Quotient.mk U b) := by
  classical
  by_cases hs : Finite (X s)
  · let : Finite (X s) := hs
    exact finite_orbit hh hno U hU _ b
  let : Infinite (X s) := not_finite_iff_infinite.mp hs
  by_cases ht : Finite (X t)
  · let : Finite (X t) := ht
    let : Nonempty (X t) := ⟨a⟩
    apply constant_orbit hn hh hno U hU B hB b a
    intro x z _ hz
    have he := StandardNonhard.mixed_constant hno hh s t z z a x
    exact (A.colour_converse _ _ _ _).trans ((congrArg (A.converse s t) he).trans ((A.colour_converse _ _ _ _).symm.trans hz))
  let : Infinite (X t) := not_finite_iff_infinite.mp ht
  let D := NativeBottomFamily.chooseData t hh hno
  rcases StandardNonhard.comparable hno hh D.cut B D.invariant hB with hDB | hBD
  · by_cases hback : Refines B D.cut
    · have he : B = D.cut := Setoid.ext (fun x y => ⟨hback x y,hDB x y⟩)
      rcases D.bottom inferInstance with hp | ⟨hid,_⟩
      · exact constant_orbit hn hh hno U hU B hB b a (ready (he.symm ▸ hp) inferInstance)
      · exact literal_orbit hn hh hno U hU B hB b a (fun x y h => (hid x y).mp (hback x y h))
    · exact higher_orbit hn hh hno hre U hU B hB b a hDB hback
  · rcases D.bottom inferInstance with hp | ⟨hid,_⟩
    · by_cases htwo : PacketSwaps.TwoPointClasses B
      · exact constant_orbit hn hh hno U hU B hB b a (ready htwo inferInstance)
      · apply literal_orbit hn hh hno U hU B hB b a
        intro x y he
        by_contra hne
        apply htwo
        -- A single distinct pair in the subcut of a matching transports to all fibres.
        intro z
        obtain ⟨g,hg⟩ := sort_transitive (full_edge_transitive hh) t x z
        change g.forward t x = z at hg
        let w := g.forward t y
        have hw : w ≠ z := by
          intro eq
          apply hne
          have hxy : g.forward t x = g.forward t y := hg.trans eq.symm
          simpa only [g.backward_forward] using congrArg (g.backward t) hxy
        have hzw : B.r z w := by
          rw [← hg]
          exact (hB _ _ _ _ (g.preserves t t x y).symm).mp he
        refine ⟨w,hzw,hw,fun u hu => ?_⟩
        rcases (PacketSwaps.cutMate_spec hp z).2.2 w (hBD _ _ hzw) with h | h
        · exact (hw h).elim
        · exact ((PacketSwaps.cutMate_spec hp z).2.2 u (hBD _ _ hu)).imp_right (fun k => k.trans h.symm)
    · exact literal_orbit hn hh hno U hU B hB b a (fun x y h => (hid x y).mp (hBD x y h))

section Slices
open SiteCoarseningWitness
variable {Z : Type u} (T : Action (Relabelling A) Z)
variable (htrans : Hom.Transitive T) (K : Setoid Z) (hK : Invariant T K)
variable (U : Setoid (X s)) (hU : ColourInvariant (A.colour s s) U)
variable (B : Setoid (X t)) (hB : ColourInvariant (A.colour t t) B)
variable (ρ : Hom T (cutAction U hU)) (opp : Hom T (cutAction B hB))

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
include htrans hK in
/-- A classifier on one actual rooted orbit of a varying slot suffices for
    a uniform coarsening on all slices, by transitivity of the site action. -/
theorem slice_of_base (z : Z)
    (ker : ∀ x y, opp x = opp y → ρ x = ρ y → K.r x y)
    (classify : OrbitCuts U hU ((cutAction B hB).stabilizer (opp z)) (ρ z)) :
    ∃ (F : Setoid (X s)) (hF : ColourInvariant (A.colour s s) F) (hUF : Refines U F),
      ∀ x y, opp x = opp y →
        (K.r x y ↔ TopCuts.project hU hF hUF (ρ x) = TopCuts.project hU hF hUF (ρ y)) := by
  let H := (cutAction B hB).stabilizer (opp z)
  let W := {x : Z // opp x = opp z}
  let Q := (cutAction U hU).Orbit H (ρ z)
  let p (x : W) : Q := ⟨ρ x.val,by
    obtain ⟨a,ha⟩ := htrans z x.val
    refine ⟨a,?_,?_⟩
    · change (cutAction B hB).act a (opp z) = opp z
      rw [← opp.equivariant,ha]
      exact x.property
    · rw [← ρ.equivariant,ha]⟩
  have onto : Function.Surjective p := by
    intro q
    obtain ⟨a,ha,hq⟩ := q.property
    let x : W := ⟨T.act a z,by rw [opp.equivariant]; exact ha⟩
    exact ⟨x,Subtype.ext ((ρ.equivariant a z).trans hq)⟩
  let L : Setoid W := ⟨fun x y => K.r x.val y.val,
    ⟨fun _ => K.iseqv.refl _,K.iseqv.symm,K.iseqv.trans⟩⟩
  have pker (x y : W) (he : p x = p y) : L.r x y :=
    ker x.val y.val (x.property.trans y.property.symm) (congrArg Subtype.val he)
  let R := descendSetoid L p onto
  have inv : OrbitInvariant (cutAction U hU) H (ρ z) R := by
    intro a ha x y x' y' hx hy hr
    obtain ⟨b,rfl⟩ := onto x
    obtain ⟨d,rfl⟩ := onto y
    let move (w : W) : W := ⟨T.act a w.val,by rw [opp.equivariant,w.property]; exact ha⟩
    have hb : p (move b) = x' := Subtype.ext ((ρ.equivariant a b.val).trans hx)
    have hd : p (move d) = y' := Subtype.ext ((ρ.equivariant a d.val).trans hy)
    rw [← hb,← hd]
    apply (descend_iff L p onto pker _ _).mpr
    exact hK a b.val d.val ((descend_iff L p onto pker _ _).mp hr)
  obtain ⟨F,hF,hUF,hcut⟩ := classify R inv
  let proj := TopCuts.project hU hF hUF
  have base (x y : Z) (hx : opp x = opp z) (hy : opp y = opp z) :
      K.r x y ↔ proj (ρ x) = proj (ρ y) := by
    let a : W := ⟨x,hx⟩
    let b : W := ⟨y,hy⟩
    exact (descend_iff L p onto pker a b).symm.trans (hcut (p a) (p b))
  refine ⟨F,hF,hUF,fun x y he => ?_⟩
  obtain ⟨g,hg⟩ := htrans x z
  have hx : opp (T.act g x) = opp z := congrArg opp hg
  have hy : opp (T.act g y) = opp z := by
    rw [opp.equivariant,← he,← opp.equivariant,hg]
  have hk : K.r x y ↔ K.r (T.act g x) (T.act g y) := by
    refine ⟨hK g x y,fun h => ?_⟩
    have hh := hK g⁻¹ _ _ h
    rwa [T.inv_act,T.inv_act] at hh
  have hp : proj (ρ (T.act g x)) = proj (ρ (T.act g y)) ↔ proj (ρ x) = proj (ρ y) := by
    have move (q : Quotient U) : proj ((cutAction U hU).act g q) = (cutAction F hF).act g (proj q) :=
      proj.equivariant g q
    rw [ρ.equivariant,ρ.equivariant,move,move]
    exact ⟨fun h => (cutAction F hF).act_injective g h,congrArg ((cutAction F hF).act g)⟩
  exact hk.trans ((base _ _ hx hy).trans hp)

end Slices

section Sites
open NativeSiteRecurrence SiteCyclicDiagram SiteCoarseningWitness
variable {σ : Bool → S} (w : Site X σ)

/-- The actual two-role orbit, with the ambient group acting on both roles. -/
def siteAction : Action (Relabelling A) (FixedSite A w) where
  act := NativeSiteRecurrence.act
  one_act _ := Subtype.ext rfl
  mul_act _ _ _ := Subtype.ext rfl

def slotRead (j : Bool) (U : Setoid (X (σ j)))
    (hU : ColourInvariant (A.colour (σ j) (σ j)) U) : Hom (siteAction w) (cutAction U hU) where
  toFun x := Quotient.mk U (x.val j)
  equivariant _ _ := rfl

include hh in
omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem site_transitive : Hom.Transitive (siteAction (A := A) w) :=
  (pair_data hh w).transitive

include hn hh hno in
/-- On the real comparison site orbit a one-role descent is represented
    by an invariant cut of that role, uniformly on every opposite slice. -/
theorem normal_slice (hre : RecurrentRanks A) (j k : Bool)
    (U : Setoid (X (σ j))) (hU : ColourInvariant (A.colour (σ j) (σ j)) U)
    (B : Setoid (X (σ k))) (hB : ColourInvariant (A.colour (σ k) (σ k)) B)
    (K : Setoid (FixedSite A w)) (hK : Invariant (siteAction w) K)
    (ker : ∀ x y : FixedSite A w, B.r (x.val k) (y.val k) → U.r (x.val j) (y.val j) → K.r x y)
    (ready : PacketSwaps.TwoPointClasses B → Infinite (X (σ k)) →
      ∀ x z, B.r (w k) x → A.colour (σ k) (σ j) x z = A.colour (σ k) (σ j) (w k) (w j) →
      A.colour (σ k) (σ j) (w k) z = A.colour (σ k) (σ j) (w k) (w j)) :
    ∃ (F : Setoid (X (σ j))), ColourInvariant (A.colour (σ j) (σ j)) F ∧ Refines U F ∧
      ∀ x y : FixedSite A w, B.r (x.val k) (y.val k) → (K.r x y ↔ F.r (x.val j) (y.val j)) := by
  let z : FixedSite A w := ⟨w,fun _ _ => rfl⟩
  obtain ⟨F,hF,hUF,hcut⟩ := slice_of_base (siteAction w) (site_transitive hh w) K hK U hU B hB
    (slotRead (A := A) w j U hU) (slotRead (A := A) w k B hB) z
    (fun x y hb hu => ker x y (Quotient.exact hb) (Quotient.exact hu))
    (normal_orbit hn hh hno hre U hU B hB (w j) (w k) ready)
  refine ⟨F,hF,hUF,fun x y hb => ?_⟩
  exact (hcut x y (Quotient.sound hb)).trans ⟨Quotient.exact,Quotient.sound⟩

end Sites

end
end NspFormalization.ProjectedComparisonRootedSlices

namespace NspFormalization.ProjectedComparisonRootedSlices
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge HierarchicalRankCoverage
open ProjectedComparisonMasks ProjectedComparisonLimit ProjectedComparisonCuts
open SiteCyclicDiagram NativeSiteRecurrence SiteCoarseningWitness CutGeometry
open SafeBandProjectedAge (Scheme Copy copyLanguage copy_finite projected_finite)
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable {n : (allHierarchy hom normal nonhard).Rank → Nat} (P : Scheme S n) {c e : Copy P} (p : ProjectedComparisonMasks.Site (allHierarchy hom normal nonhard) P c e)
variable (M N : Model.{0,v,0} (copyLanguage P A))
variable (haM : ExactAge (allHierarchy hom normal nonhard) P M) (haN : ExactComparisonAge (allHierarchy hom normal nonhard) P p N)
variable {σ : Bool → Copy P} (w : SiteCyclicDiagram.Site N.Point σ)

/-- The selected comparison itself supplies all normality, nonhardness,
    and recurrence premises of the one-role classification. Its resulting
    cut is inherited from an actual original cut on the varying sort. -/
theorem comparison_slice
    (hcount : Countable (Sigma N.Point))
    (hh : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette I)
    (j k : Bool) (hj : σ j = c ∨ σ j = e)
    (U : Setoid (N.Point (σ j))) (hU : ColourInvariant (N.colour (σ j) (σ j)) U)
    (B : Setoid (N.Point (σ k))) (hB : ColourInvariant (N.colour (σ k) (σ k)) B)
    (K : Setoid (FixedSite N.palette w)) (hK : Invariant (siteAction w) K)
    (ker : ∀ x y : FixedSite N.palette w, B.r (x.val k) (y.val k) → U.r (x.val j) (y.val j) → K.r x y)
    (ready : PacketSwaps.TwoPointClasses B → Infinite (N.Point (σ k)) →
      ∀ x z, B.r (w k) x → N.colour (σ k) (σ j) x z = N.colour (σ k) (σ j) (w k) (w j) →
      N.colour (σ k) (σ j) (w k) z = N.colour (σ k) (σ j) (w k) (w j)) :
    ∃ (D : Setoid (X (σ j).1)) (hD : ColourInvariant (A.colour (σ j).1 (σ j).1) D),
      let F := inherited (allHierarchy hom normal nonhard) P p M N (σ j) haM haN D hD
      Refines U F ∧ ∀ x y : FixedSite N.palette w, B.r (x.val k) (y.val k) →
        (K.r x y ↔ F.r (x.val j) (y.val j)) := by
  classical
  let : Finite (Copy P) := copy_finite P
  let : ∀ d e, Finite (N.palette.Colour d e) := fun d e => projected_finite d.1 e.1
  let : Countable (Sigma N.Point) := hcount
  let : ∀ d : Copy P, Countable (N.Point d) := fun d =>
    Function.Injective.countable (f := fun x => (⟨d,x⟩ : Sigma N.Point)) (by
      intro x y he
      exact eq_of_heq (Sigma.mk.inj he).2)
  obtain ⟨F,hF,hUF,hcut⟩ := normal_slice (A := N.palette)
    (fun I => limit_normal (allHierarchy hom normal nonhard) P p M N haM haN I) hh (comparison_nonhard (allHierarchy hom normal nonhard) P p M N haM haN) w
    (recurrentRanks_of_self (comparison_self_returns (allHierarchy hom normal nonhard) P p M N haM haN (all_recurrent hom normal nonhard P M haM)))
    j k U hU B hB K hK ker ready
  obtain ⟨D,hD,he⟩ := cuts_exhausted (allHierarchy hom normal nonhard) P p M N (σ j) haM haN hj F hF
  refine ⟨D,hD,?_⟩
  dsimp only
  rw [he]
  exact ⟨hUF,hcut⟩

end NspFormalization.ProjectedComparisonRootedSlices
