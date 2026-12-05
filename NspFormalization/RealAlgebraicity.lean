import NspFormalization.TopSlice
import NspFormalization.RootedCopy
import NspFormalization.TopLocalization
import NspFormalization.RootedOwnerOrbits
import NspFormalization.StandardRootedBridge

namespace NspFormalization.RealAlgebraicity
open CutGeometry RootedSquares BinaryExtraction TopSlice CoordinateForest
universe u v w y
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

abbrev Frame (X : S → Type v) := Finset (Sigma X)

def Fixes (L : Frame X) (g : Relabelling A) : Prop :=
  ∀ p ∈ L, g.forward p.1 p.2 = p.2

/-- The actual orbit of a cut value over a finite real frame. -/
abbrev Orbit (A : Palette S X) (L : Frame X) {s : S} (E : Setoid (X s)) (a : X s) :=
  {q : Quotient E // ∃ g : Relabelling A, Fixes L g ∧ Quotient.mk E (g.forward s a) = q}

abbrev Alg (A : Palette S X) (L : Frame X) {s : S} (E : Setoid (X s)) (a : X s) : Prop :=
  Finite (Orbit A L E a)

def Fixed (A : Palette S X) (L : Frame X) {s : S} (E : Setoid (X s)) (a : X s) : Prop :=
  ∀ g : Relabelling A, Fixes L g → E.r a (g.forward s a)

/-- The occurrence family is indexed by the actual points of each sort. -/
abbrev Family (L : Frame X) (t : S) := {x : X t // (⟨t,x⟩ : Sigma X) ∈ L}

def assignment (L : Frame X) : Assignment (Family L) X := fun _ p => p.val

theorem family_finite (L : Frame X) : FiniteFamily (Family L) := by
  let e : Sigma (Family L) → ↥L := fun p => ⟨⟨p.1,p.2.val⟩,p.2.property⟩
  let : Finite (Sigma (Family L)) := Finite.of_injective e (by
    rintro ⟨s,a⟩ ⟨t,b⟩ h
    have he : (⟨s,a.val⟩ : Sigma X) = ⟨t,b.val⟩ := congrArg Subtype.val h
    have ht : s = t := congrArg Sigma.fst he
    subst t
    have hval : a.val = b.val := eq_of_heq (Sigma.mk.inj he).2
    exact congrArg (Sigma.mk s) (Subtype.ext hval))
  exact FiniteFamily.of_finite

theorem fixes_iff (L : Frame X) (g : Relabelling A) :
    Fixes L g ↔ ∀ t (p : Family L t), g.forward t (assignment L t p) = assignment L t p := by
  constructor
  · intro h t p; exact h ⟨t,p.val⟩ p.property
  · intro h p hp; exact h p.1 ⟨p.2,hp⟩

/-- This is exactly the image of the real rooted type, not a projected orbit. -/
def orbitEquiv (L : Frame X) {s : S} (E : Setoid (X s)) (a : X s)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) :
    Orbit A L E a ≃ RootedCopy.OwnerOrbit (A := A) (assignment L) E a where
  toFun p := ⟨p.val,(RootedCopy.ownerOrbit_iff (assignment L) E a p.val (family_finite L)
    (fun _ => relocates_of_homogeneous hh)).mpr (by
      obtain ⟨g,hg,hp⟩ := p.property
      exact ⟨g,(fixes_iff L g).mp hg,hp⟩)⟩
  invFun p := ⟨p.val,by
    obtain ⟨g,hg,hp⟩ := (RootedCopy.ownerOrbit_iff (assignment L) E a p.val (family_finite L)
      (fun _ => relocates_of_homogeneous hh)).mp p.property
    exact ⟨g,(fixes_iff L g).mpr hg,hp⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem alg_iff_ownerOrbit (L : Frame X) {s : S} (E : Setoid (X s)) (a : X s)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) :
    Alg A L E a ↔ Finite (RootedCopy.OwnerOrbit (A := A) (assignment L) E a) := by
  let e := orbitEquiv L E a hh
  exact ⟨fun h => letI := h; Finite.of_surjective e e.surjective,
    fun h => letI := h; Finite.of_injective e e.injective⟩

theorem alg_of_fixed {L : Frame X} {s : S} {E : Setoid (X s)} {a : X s} (h : Fixed A L E a) : Alg A L E a := by
  apply Finite.of_injective (fun _ : Orbit A L E a => ())
  intro x y _
  apply Subtype.ext
  have read (z : Orbit A L E a) : z.val = Quotient.mk E a := by
    obtain ⟨g,hg,hz⟩ := z.property
    exact hz.symm.trans (Quotient.sound (E.iseqv.symm (h g hg)))
  exact (read x).trans (read y).symm

theorem alg_mono {L K : Frame X} {s : S} {E : Setoid (X s)} {a : X s}
    (hLK : L ⊆ K) (h : Alg A L E a) : Alg A K E a := by
  let : Finite (Orbit A L E a) := h
  apply Finite.of_injective (fun z : Orbit A K E a => (⟨z.val,by
    obtain ⟨g,hg,hz⟩ := z.property
    exact ⟨g,fun p hp => hg p (hLK hp),hz⟩⟩ : Orbit A L E a))
  intro x y he; exact Subtype.ext (congrArg (fun z : Orbit A L E a => z.val) he)

theorem alg_of_finite_quotient {L : Frame X} {s : S} (E : Setoid (X s)) (a : X s)
    [Finite (Quotient E)] : Alg A L E a := Finite.of_injective Subtype.val Subtype.val_injective

noncomputable def without (L : Frame X) (z : Sigma X) : Frame X := by
  classical
  exact L.erase z

theorem without_subset (L : Frame X) (z : Sigma X) : without L z ⊆ L := by
  classical
  exact Finset.erase_subset _ _

theorem fixes_without (L : Frame X) (z : Sigma X) (g : Relabelling A) :
    Fixes (without L z) g → g.forward z.1 z.2 = z.2 → Fixes L g := by
  classical
  intro h hz p hp
  by_cases e : p = z
  · subst p; exact hz
  · exact h p (Finset.mem_erase.mpr ⟨e,hp⟩)

/-- A smallest witnessing subframe exists, and every one of its members
    is indispensable. This does not assume unary algebraicity. -/
theorem minimal_frame {L : Frame X} {s : S} {E : Setoid (X s)} {a : X s} (h : Alg A L E a) :
    ∃ K : Frame X, K ⊆ L ∧ Alg A K E a ∧ ∀ z ∈ K, ¬ Alg A (without K z) E a := by
  classical
  let P (n : Nat) := ∃ K : Frame X, K ⊆ L ∧ K.card = n ∧ Alg A K E a
  have hp : ∃ n, P n := ⟨L.card,L,Finset.Subset.refl L,rfl,h⟩
  obtain ⟨K,hK,hcard,ha⟩ := Nat.find_spec hp
  refine ⟨K,hK,ha,fun z hz hsmall => ?_⟩
  have he : P (without K z).card := ⟨without K z,fun _ hp => hK (without_subset K z hp),rfl,hsmall⟩
  have hn := Nat.find_min' hp he
  have hlt : (without K z).card < K.card := Finset.card_erase_lt_of_mem hz
  omega

/-- Algebraicity over the empty frame is impossible on an infinite cut
    quotient of a transitive real sort. -/
theorem not_alg_empty {s : S} (hh : (full A).EdgeTransitive) (E : Setoid (X s)) (a : X s)
    [Infinite (Quotient E)] : ¬ Alg A ∅ E a := by
  intro h
  let : Finite (Orbit A ∅ E a) := h
  have existsOrbit (q : Quotient E) : ∃ z : Orbit A ∅ E a, z.val = q := by
    obtain ⟨b,rfl⟩ := Quotient.mk_surjective q
    obtain ⟨g,hg⟩ := sort_transitive hh s a b
    exact ⟨⟨Quotient.mk E b,g,by simp [Fixes],congrArg (Quotient.mk E) hg⟩,rfl⟩
  exact Infinite.not_finite (Finite.of_surjective Subtype.val existsOrbit)

/-- A cut coarsening cannot destroy algebraicity. -/
theorem alg_coarser {L : Frame X} {s : S} {E F : Setoid (X s)} {a : X s}
    (href : Refines E F) (h : Alg A L E a) : Alg A L F a := by
  let : Finite (Orbit A L E a) := h
  let f : Quotient E → Quotient F := Quotient.map id (fun _ _ h => href _ _ h)
  let k (z : Orbit A L E a) : Orbit A L F a := ⟨f z.val,by
    obtain ⟨g,hg,hz⟩ := z.property
    exact ⟨g,hg,congrArg f hz⟩⟩
  apply Finite.of_surjective k
  intro z
  obtain ⟨g,hg,hz⟩ := z.property
  exact ⟨⟨Quotient.mk E (g.forward s a),g,hg,rfl⟩,Subtype.ext hz⟩

/-- A finite real fibre over each coarser class transfers algebraicity
    back to a finer cut. No quotient-palette assumption is needed. -/
theorem alg_finer_finite {L : Frame X} {s : S} {E F : Setoid (X s)} {a : X s}
    (href : Refines E F) (fibres : ∀ x : X s, Finite (CutClass F x))
    (h : Alg A L F a) : Alg A L E a := by
  classical
  let : Finite (Orbit A L F a) := h
  let p : Quotient E → Quotient F := Quotient.map id (fun _ _ h => href _ _ h)
  let k (z : Orbit A L E a) : Orbit A L F a := ⟨p z.val,by
    obtain ⟨g,hg,hz⟩ := z.property
    exact ⟨g,hg,congrArg p hz⟩⟩
  let rep (z : Orbit A L F a) : X s := Classical.choose (Quotient.mk_surjective z.val)
  have hrep (z : Orbit A L F a) : Quotient.mk F (rep z) = z.val := Classical.choose_spec (Quotient.mk_surjective z.val)
  let : Fintype (Orbit A L F a) := Fintype.ofFinite _
  let : ∀ z : Orbit A L F a, Fintype (CutClass F (rep z)) := fun z => @Fintype.ofFinite _ (fibres (rep z))
  let : Finite (Σ z : Orbit A L F a, CutClass F (rep z)) := Finite.of_fintype _
  let r (z : Orbit A L E a) : X s := Classical.choose (Quotient.mk_surjective z.val)
  have hr (z : Orbit A L E a) : Quotient.mk E (r z) = z.val := Classical.choose_spec (Quotient.mk_surjective z.val)
  let lift (z : Orbit A L E a) : Σ u : Orbit A L F a, CutClass F (rep u) :=
    ⟨k z,⟨r z,by
      apply Quotient.exact
      rw [hrep]
      change p z.val = Quotient.mk F (r z)
      rw [← hr z]; rfl⟩⟩
  apply Finite.of_injective lift
  intro x y he
  have hv : r x = r y := congrArg (fun z : Σ u : Orbit A L F a, CutClass F (rep u) => z.2.val) he
  apply Subtype.ext
  rw [← hr x,← hr y,hv]

theorem packet_fibre_finite {s : S} {F : Setoid (X s)} (hF : PacketSwaps.TwoPointClasses F) (a : X s) :
    Finite (CutClass F a) := by
  classical
  obtain ⟨b,_,_,hb⟩ := hF a
  let k (z : CutClass F a) : Bool := decide (z.val = a)
  apply Finite.of_injective k
  intro x y he
  apply Subtype.ext
  have hx := hb x.val x.property
  have hy := hb y.val y.property
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact hx.trans hy.symm
  · by_cases h : b = a
    · exact hx.trans (hy.trans h).symm
    · simp [k,hx,hy,h] at he
  · by_cases h : b = a
    · exact (hx.trans h).trans hy.symm
    · simp [k,hx,hy,h] at he
  · exact hx.trans hy.symm

section Slice
variable {Y : Type y} (C : Chart A Y) (q : Y)

abbrev forgetPoint (p : Sigma (C.Point q)) : Sigma X := ⟨p.1,p.2.val⟩

noncomputable def forgetFrame (L : Frame (C.Point q)) : Frame X := by
  classical
  exact L.image (forgetPoint C q)

noncomputable def liftFrame (K : Frame X) (hK : ∀ p ∈ K, C.value p.1 p.2 = some q) : Frame (C.Point q) := by
  classical
  exact K.attach.image (fun p => ⟨p.val.1,⟨p.val.2,hK p.val p.property⟩⟩)

theorem forget_lift (K : Frame X) (hK : ∀ p ∈ K, C.value p.1 p.2 = some q) :
    forgetFrame C q (liftFrame C q K hK) = K := by
  classical
  ext p
  simp only [forgetFrame,liftFrame,Finset.mem_image,Finset.mem_attach,true_and]
  constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    exact z.property
  · intro hp
    exact ⟨⟨p.1,⟨p.2,hK p hp⟩⟩,⟨⟨p,hp⟩,rfl⟩,rfl⟩

theorem forget_singleton (b : Sigma (C.Point q)) :
    forgetFrame C q {b} = {forgetPoint C q b} := by
  classical
  simp [forgetFrame]

def fibreCut {s : S} (E : Setoid (X s)) : Setoid (C.Point q s) where
  r x z := E.r x.val z.val
  iseqv := ⟨fun _ => E.iseqv.refl _,fun h => E.iseqv.symm h,fun h k => E.iseqv.trans h k⟩

theorem fibreCut_invariant {s : S} {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E) :
    ColourInvariant ((C.palette q).colour s s) (fibreCut C q E) :=
  fun a b c d he => hE a.val b.val c.val d.val he

def fibreRead {s : S} (E : Setoid (X s)) : Quotient (fibreCut C q E) → Quotient E :=
  Quotient.map Subtype.val (fun _ _ h => h)

theorem fibreRead_injective {s : S} (E : Setoid (X s)) : Function.Injective (fibreRead C q E) := by
  intro x z h
  revert h
  refine Quotient.inductionOn₂ x z ?_
  intro x z he
  exact Quotient.sound (Quotient.exact (s := E) he)

/-- On any prescribed finite real fibre diagram an actual fibre
    automorphism agrees with an ambient automorphism. -/
theorem extend_slice_map (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (L : Frame (C.Point q)) (e : Relabelling (C.palette q)) :
    ∃ g : Relabelling A, ∀ p ∈ L, g.forward p.1 p.2.val = (e.forward p.1 p.2).val := by
  let f : Assignment (Family L) X := fun _ p => p.val.val
  let h : Assignment (Family L) X := fun t p => (e.forward t p.val).val
  obtain ⟨g,hg⟩ := relocates_of_homogeneous hh (family_finite L) f h (fun t u x z => (e.preserves t u x.val z.val).symm)
  exact ⟨g,fun p hp => hg p.1 ⟨p.2,hp⟩⟩

/-- Ambient algebraicity over a frame inside the fibre implies fibre
    algebraicity over the same frame. Only finite homogeneity is used. -/
theorem alg_in_slice (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (L : Frame (C.Point q)) {s : S} (E : Setoid (X s)) (a : C.Point q s)
    (h : Alg A (forgetFrame C q L) E a.val) : Alg (C.palette q) L (fibreCut C q E) a := by
  classical
  let : Finite (Orbit A (forgetFrame C q L) E a.val) := h
  let lift (z : Orbit (C.palette q) L (fibreCut C q E) a) : Orbit A (forgetFrame C q L) E a.val :=
    ⟨fibreRead C q E z.val,by
      obtain ⟨e,he,hz⟩ := z.property
      obtain ⟨g,hg⟩ := extend_slice_map C q hh (insert ⟨s,a⟩ L) e
      refine ⟨g,?_,?_⟩
      · intro p hp
        obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hp
        change g.forward b.1 b.2.val = b.2.val
        rw [hg b (Finset.mem_insert_of_mem hb),he b hb]
      · rw [hg ⟨s,a⟩ (Finset.mem_insert_self _ _)]
        exact congrArg (fibreRead C q E) hz⟩
  exact Finite.of_injective lift (fun _ _ h => Subtype.ext (fibreRead_injective C q E (congrArg Subtype.val h)))

/-- For an ambient frame containing a real point of the selected fibre,
    every frame-fixing automorphism fixes the common coordinate value. -/
theorem fixes_value {K : Frame X} {t : S} (b : C.Point q t) (hb : (⟨t,b.val⟩ : Sigma X) ∈ K)
    (g : Relabelling A) (hg : Fixes K g) : C.action.act g q = q := by
  have he := C.forward_value g b.property
  rw [hg ⟨t,b.val⟩ hb,b.property] at he
  exact (Option.some.inj he).symm

/-- A fibre algebraic dependency transfers back over any ambient frame
    containing its real parameters and at least one real point in the
    selected fibre. In particular empty-frame algebraicity in the fibre
    gives algebraicity over any one of the original anchors. -/
theorem alg_out_slice (L : Frame (C.Point q)) (K : Frame X)
    (hLK : forgetFrame C q L ⊆ K) {t : S} (b : C.Point q t) (hb : (⟨t,b.val⟩ : Sigma X) ∈ K)
    {s : S} (E : Setoid (X s)) (a : C.Point q s)
    (h : Alg (C.palette q) L (fibreCut C q E) a) : Alg A K E a.val := by
  classical
  let : Finite (Orbit (C.palette q) L (fibreCut C q E) a) := h
  have ex (z : Orbit A K E a.val) : ∃ w : Orbit (C.palette q) L (fibreCut C q E) a,
      fibreRead C q E w.val = z.val := by
    obtain ⟨g,hg,hz⟩ := z.property
    let e := C.restrict g (fixes_value C q b hb g hg)
    have he : Fixes L e := by
      intro p hp
      apply Subtype.ext
      exact hg (forgetPoint C q p) (hLK (Finset.mem_image_of_mem _ hp))
    exact ⟨⟨Quotient.mk _ (e.forward s a),e,he,rfl⟩,hz⟩
  let lift (z : Orbit A K E a.val) := Classical.choose (ex z)
  apply Finite.of_injective lift
  intro x y he
  apply Subtype.ext
  exact (Classical.choose_spec (ex x)).symm.trans ((congrArg (fun w : Orbit (C.palette q) L (fibreCut C q E) a => fibreRead C q E w.val) he).trans (Classical.choose_spec (ex y)))

end Slice
end NspFormalization.RealAlgebraicity

namespace NspFormalization.RealAlgebraicity
open CutGeometry RootedSquares BinaryExtraction TopCuts TopLocalization BipartiteComponents
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)]
variable [∀ s, Countable (X s)]

/-- The earlier rooted singleton-orbit theorem gives actual fixedness over
    a finite set of tagged real points in the native nonhard template. -/
theorem fixed_of_alg {s : S} [Infinite (X s)]
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (L : Frame X) (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (floor : AboveFloor A s E) (a : X s) (h : Alg A L E a) : Fixed A L E a := by
  let : Finite (RootedCopy.OwnerOrbit (A := A) (assignment L) E a) := (alg_iff_ownerOrbit L E a hh).mp h
  intro g hg
  apply E.iseqv.symm
  exact Quotient.exact (RootedOwnerOrbits.owner_fixed (assignment L) (family_finite L) hn hh hno E hE floor a g ((fixes_iff L g).mp hg))

/-- An indispensable anchor of an algebraic above-floor target in an
    infinite sort lies at its actual matched top value. No separate
    rooted-bridge or fixedness hypothesis remains. -/
theorem matched_essential {s : S} [Infinite (X s)]
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (L : Frame X) (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (floor : AboveFloor A s E) (a : X s) {T : Setoid (X s)} (hT : IsTop A s T)
    (h : Alg A L E a) (b : Sigma X) (hessential : ¬ Alg A (without L b) E a) :
    Infinite (X b.1) ∧ ∃ U : Setoid (X b.1), ∃ hU : IsTop A b.1 U,
      ∃ d : CutEquiv hT.invariant hU.invariant, d.equiv (Quotient.mk T a) = Quotient.mk U b.2 := by
  classical
  have hfixed := fixed_of_alg hn hh hno L E hE floor a h
  let K := without L b
  have hnfixed : ¬ Fixed A K E a := fun e => hessential (alg_of_fixed e)
  obtain ⟨g,hg,hne⟩ : ∃ g : Relabelling A, Fixes K g ∧ ¬ E.r a (g.forward s a) := by
    by_contra hn
    apply hnfixed
    intro e he
    by_contra hne
    exact hn ⟨e,he,hne⟩
  apply indispensable_anchor (assignment K) (family_finite K) hh (StandardNonhard.obstructionFree hno hh) a b.2 E hE hT
  · intro e he hb
    exact hfixed e (fixes_without L b e ((fixes_iff K e).mpr he) hb)
  · exact ⟨g,(fixes_iff K g).mp hg,hne⟩
  · intro x y he
    exact ((StandardRootedBridge.rooted_bridge (assignment K) (family_finite K) hn hh hno
      (p := A.colour s b.1 a b.2) (a := a) (b := b.2) rfl).1 x y).mpr he

end NspFormalization.RealAlgebraicity
