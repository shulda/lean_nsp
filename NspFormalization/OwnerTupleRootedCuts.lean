import NspFormalization.OwnerTupleCoarsening
import NspFormalization.OwnerRootedSlices
import NspFormalization.SuccessiveHiddenAlignment

namespace NspFormalization.OwnerTupleRootedCuts
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction
open OwnerSiteCoarsening OwnerSupportStabilizers RootedQuotientDescent OwnerRootedSlices Cslib.Complexity
universe v u
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hn : ∀ F : S → Type v, TriangleNormal A F)
variable (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : NativeSiteRecurrence.RecurrentRanks A)
variable (noPackets : ∀ s (E : Setoid (X s)), ColourInvariant (A.colour s s) E →
  ¬ PacketSwaps.TwoPointClasses E)
local notation "ht" => full_edge_transitive hh
local notation "hf" => StandardNonhard.obstructionFree hno hh
local notation "P" => Point A ht hf
local notation "W" => OwnerSiteCoarsening.action ht hf

include hn hh hno hre noPackets in
/-- Each named cut in the mixed frame aligns. In an infinite sort the
    selected bottom cut is equality when there are no two-point packets. -/
theorem aligns (c : CutIndex A) [Infinite c.Point] : HiddenSpokeRepresentatives.Aligns A c.cut := by
  let : Infinite (X c.sort) := Infinite.of_surjective (Quotient.mk c.cut) Quotient.mk_surjective
  let b := NativeBottomFamily.chooseData c.sort hh hno
  obtain ⟨eq,_⟩ := (b.bottom inferInstance).resolve_left (noPackets c.sort b.cut b.invariant)
  have he : Refines b.cut c.cut := fun x y h => (eq x y).mp h ▸ c.cut.iseqv.refl _
  by_cases h : Refines c.cut b.cut
  · exact HiddenFrameRealization.literal_aligns
      (fun x y => ⟨fun hxy => (eq x y).mp (h x y hxy),fun hxy => hxy ▸ c.cut.iseqv.refl _⟩) hh
  · exact SuccessiveHiddenAlignment.native_alignment hn hh hno hre c.cut c.invariant he h

include hn hh hno hre noPackets in
/-- The selected common injection supplies the cut classification over
    any finite frame of actual proper cuts in the packet-free case. -/
theorem frame_orbit {I : Type v} [Finite I] (c : CutIndex A) [Infinite c.Point]
    (d : I → CutIndex A) (inf : ∀ j, Infinite (d j).Point)
    (o : ∀ j, X (d j).sort) (q : c.Point) :
    OrbitCuts c (HiddenFrameRealization.stabilizer (fun j => (d j).sort)
      (fun j => (d j).cut) (fun j => (d j).invariant) o) q := by
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective q
  let D (s : S) := NativeBottomFamily.chooseData s hh hno
  let : Infinite (X c.sort) := Infinite.of_surjective (Quotient.mk c.cut) Quotient.mk_surjective
  obtain ⟨f,hf',hc,_,hi⟩ := NativeBottomFamily.common_of_recurrentRanks hh hno hre
  intro L hL
  exact NativeHiddenRootedClassification.quotient_classification (fun j => (d j).sort)
    (fun j => (d j).cut) (fun j => (d j).invariant) o (fun s => (D s).coord)
    hn hh hf' hc hno (D c.sort).invariant (D c.sort).kernel ((D c.sort).bottom inferInstance) hi
    (fun j => by
      let : Infinite (d j).Point := inf j
      exact aligns hn hh hno hre noPackets (d j)) c.cut c.invariant L hL

variable {Z : Type u} (T : Action (Relabelling A) Z)
variable (htrans : Hom.Transitive T) (K : Setoid Z) (hK : SiteCoarseningWitness.Invariant T K)
variable {k : Nat}
local notation "Readouts" => Fin k → Hom T (W)

include hn hh hno hre noPackets htrans hK in
/-- The actual mixed-frame classification supplies the slice hypothesis for
    every coarsening of a packet-free tuple, with no quotient lift premise. -/
theorem slice_cuts (B : Readouts) (ker : OwnerTupleCoarsening.RefinesKernel ht hf T K B)
    (i : Fin k) : OwnerTupleCoarsening.SliceCuts ht hf T K B i := by
  classical
  intro t
  cases hval : B i t with
  | root =>
    refine ⟨B i,by simpa only [hval] using (le_rfl : B i t ≤ B i t),?_⟩
    intro x y hx hy
    have root (z : Z) : B i z = Point.root := by
      obtain ⟨g,rfl⟩ := htrans t z
      rw [(B i).equivariant,hval,act_root]
    rw [root x,root y]
    refine ⟨fun _ => rfl,fun _ => ker x y (fun j => ?_)⟩
    by_cases hj : j = i
    · subst j
      exact (root x).trans (root y).symm
    · exact (hx j hj).trans (hy j hj).symm
  | value v =>
    let c := index v
    let : Infinite c.Point := v.1.property
    let e : Hom c.action (W) := ⟨fun x => Point.value ⟨v.1,x⟩,fun _ _ => rfl⟩
    have einj : Function.Injective e := fun _ _ he => eq_of_heq (Sigma.mk.inj (Point.value.inj he)).2
    have fixed : Hom.Fixed T c.action t v.2 := by
      intro a ha
      apply einj
      have hh := (B i).fixed t a ha
      rw [hval] at hh
      exact hh
    let ρ := Hom.ofFixed htrans t v.2 fixed
    have hρ : ρ t = v.2 := Hom.ofFixed_apply htrans _ _ _
    have rh : e.comp ρ = B i := Hom.ext_at htrans t (by rw [Hom.comp_apply,hρ,hval])
    let I := ULift.{v} {j : Fin k // j ≠ i ∧ ∃ x, B j t = Point.value x}
    let : Finite I := Finite.of_injective
      (fun j : I => j.down.val) (fun _ _ h => ULift.ext (Subtype.ext h))
    let vals (j : I) := Classical.choose j.down.property.2
    have hvals (j : I) : B j.down.val t = Point.value (vals j) := Classical.choose_spec j.down.property.2
    let σ (j : I) := (index (vals j)).sort
    let E (j : I) : Setoid (X (σ j)) := (index (vals j)).cut
    let hE (j : I) : ColourInvariant (A.colour (σ j) (σ j)) (E j) := (index (vals j)).invariant
    let o (j : I) : X (σ j) := Classical.choose (Quotient.mk_surjective (vals j).2)
    have ho (j : I) : Quotient.mk (E j) (o j) = (vals j).2 :=
      Classical.choose_spec (Quotient.mk_surjective (vals j).2)
    let H := HiddenFrameRealization.stabilizer σ E hE o
    have hH (a : Relabelling A) : (H).mem a ↔ ∀ j, j ≠ i → (W).act a (B j t) = B j t := by
      have eq (j : I) : ((index (vals j)).action).act a (vals j).2 = (vals j).2 ↔
          (W).act a (B j.down.val t) = B j.down.val t := by
        rw [hvals]
        exact ⟨fun h => congrArg (fun z => (Point.value ⟨(vals j).1,z⟩ : P)) h,
          fun h => eq_of_heq (Sigma.mk.inj (Point.value.inj h)).2⟩
      constructor
      · intro ha j hj
        cases hB : B j t with
        | root => rfl
        | value z =>
          let b : I := ⟨⟨j,hj,z,hB⟩⟩
          have h : ((index (vals b)).action).act a (Quotient.mk (E b) (o b)) =
              Quotient.mk (E b) (o b) := ha b
          rw [ho] at h
          have he : (W).act a (B j t) = B j t := (eq b).mp h
          simpa only [hB] using he
      · intro ha j
        have h := (eq j).mpr (ha j.down.val j.down.property.1)
        change ((index (vals j)).action).act a (Quotient.mk (E j) (o j)) = Quotient.mk (E j) (o j)
        rwa [ho]
    let U := {x : Z // ∀ j, j ≠ i → B j x = B j t}
    let Q := c.action.Orbit H (ρ t)
    let p (x : U) : Q := ⟨ρ x.val,by
      obtain ⟨a,ha⟩ := htrans t x.val
      refine ⟨a,(hH a).mpr (fun j hj => ?_),?_⟩
      · rw [← (B j).equivariant,ha]
        exact x.property j hj
      · rw [← ρ.equivariant,ha]⟩
    have onto : Function.Surjective p := by
      intro q
      obtain ⟨a,ha,hq⟩ := q.property
      let x : U := ⟨T.act a t,fun j hj => ((B j).equivariant a t).trans ((hH a).mp ha j hj)⟩
      exact ⟨x,Subtype.ext ((ρ.equivariant a t).trans hq)⟩
    let L : Setoid U := ⟨fun x y => K.r x.val y.val,
      ⟨fun _ => K.iseqv.refl _,K.iseqv.symm,K.iseqv.trans⟩⟩
    have pker (x y : U) (he : p x = p y) : L.r x y := by
      apply ker
      intro j
      by_cases hj : j = i
      · subst j
        rw [← rh,Hom.comp_apply,Hom.comp_apply]
        exact congrArg e (congrArg (fun z : Q => z.val) he)
      · exact (x.property j hj).trans (y.property j hj).symm
    let R := SiteCoarseningWitness.descendSetoid L p onto
    have hR : OrbitInvariant c.action H (ρ t) R := by
      intro a ha x y x' y' hx hy hr
      obtain ⟨b,rfl⟩ := onto x
      obtain ⟨d,rfl⟩ := onto y
      let move (z : U) : U := ⟨T.act a z.val,fun j hj => by
        rw [(B j).equivariant,z.property j hj]
        exact (hH a).mp ha j hj⟩
      have hb : p (move b) = x' := Subtype.ext ((ρ.equivariant a b.val).trans hx)
      have hd : p (move d) = y' := Subtype.ext ((ρ.equivariant a d.val).trans hy)
      rw [← hb,← hd]
      apply (SiteCoarseningWitness.descend_iff L p onto pker _ _).mpr
      exact hK a b.val d.val ((SiteCoarseningWitness.descend_iff L p onto pker _ _).mp hr)
    have cuts : OrbitCuts c H (ρ t) :=
      frame_orbit hn hh hno hre noPackets c (fun j => index (vals j))
        (fun j => (vals j).1.property) o (ρ t)
    obtain ⟨F,hF,hEF,hcut⟩ := cuts R hR
    have readout : ∃ r : Hom c.action (W), (∀ q, e q ≤ r q) ∧
        ∀ x y, r x = r y ↔ TopCuts.project c.invariant hF hEF x = TopCuts.project c.invariant hF hEF y := by
      by_cases hp : TopCuts.Proper F
      · let d : CutIndex A := ⟨⟨c.sort,⟨F,hF⟩⟩,fun G hG hTwo x y h => hEF _ _ (c.floor G hG hTwo x y h),hp⟩
        let : Infinite (X c.sort) := Infinite.of_surjective (Quotient.mk c.cut) Quotient.mk_surjective
        let : Infinite d.Point := TopCuts.proper_quotient_infinite hf
          (BinarySections.pointAlign_of_homogeneous hh c.sort) F hF hp
        let f : CutIndex.Map c d := TopCuts.project c.invariant hF hEF
        refine ⟨(encode ht hf d).comp f,fun q => ⟨(canonicalEquiv ht hf d).hom.comp f,rfl⟩,?_⟩
        intro x y
        exact ⟨fun h => encode_injective ht hf d h,congrArg (encode ht hf d)⟩
      · have hall (x y : X c.sort) : F.r x y := by
          by_contra he
          exact hp ⟨x,y,he⟩
        refine ⟨⟨fun _ => Point.root,fun _ _ => rfl⟩,fun _ => trivial,?_⟩
        intro x y
        obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
        obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
        exact ⟨fun _ => Quotient.sound (hall a b),fun _ => rfl⟩
    obtain ⟨r,hr,hker⟩ := readout
    refine ⟨r.comp ρ,?_ ,?_⟩
    · have he : e (ρ t) = Point.value v :=
        (congrArg (fun m : Hom T (W) => m t) rh).trans hval
      rw [← he,Hom.comp_apply]
      exact hr (ρ t)
    · intro x y hx hy
      let a : U := ⟨x,hx⟩
      let b : U := ⟨y,hy⟩
      exact (SiteCoarseningWitness.descend_iff L p onto pker a b).symm.trans
        ((hcut (p a) (p b)).trans (hker (ρ x) (ρ y)).symm)

end
end NspFormalization.OwnerTupleRootedCuts
