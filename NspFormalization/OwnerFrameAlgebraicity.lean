import NspFormalization.RootedOwnerOrbits
import NspFormalization.RootedMaps

namespace NspFormalization.OwnerFrameAlgebraicity
open OrbitAvoidance CoordinateForest CutGeometry BinaryExtraction
universe g u v w i j
section Abstract
variable {G : Type g} [Group G] {I : Type i}
variable {Y : I → Type u} {Z : I → Type v} {B : Type w}

/-- The pointwise stabilizer of a dependent tuple of actual values. -/
def fixingTuple (R : ∀ i, Action G (Y i)) (b : ∀ i, Y i) : SubgroupData G where
  mem a := ∀ i, (R i).act a (b i) = b i
  one_mem i := (R i).one_act (b i)
  mul_mem := by intro a d ha hd i; rw [(R i).mul_act,hd i,ha i]
  inv_mem := by intro a ha i; exact ((R i).stabilizer (b i)).inv_mem (ha i)

theorem orbit_finite_mono (T : Action G B) {H K : SubgroupData G}
    (incl : ∀ a, H.mem a → K.mem a) (y : B) (h : Finite (T.Orbit K y)) :
    Finite (T.Orbit H y) := by
  let f (z : T.Orbit H y) : T.Orbit K y :=
    ⟨z.val,by obtain ⟨a,ha,he⟩ := z.property; exact ⟨a,incl a ha,he⟩⟩
  exact @Finite.of_injective (T.Orbit H y) (T.Orbit K y) h f
    (fun _ _ h => Subtype.ext (congrArg (fun z : T.Orbit K y => z.val) h))

/-- Conjugate a unary finite orbit, using the original group actions. -/
theorem orbit_finite_transport {D : Type j} (R : Action G D) (T : Action G B)
    (b : D) (y : B) (a : G) (h : Finite (T.Orbit (R.stabilizer b) y)) :
    Finite (T.Orbit (R.stabilizer (R.act a b)) (T.act a y)) := by
  let := h
  let f (z : T.Orbit (R.stabilizer (R.act a b)) (T.act a y)) : T.Orbit (R.stabilizer b) y :=
    ⟨T.act a⁻¹ z.val,by
      obtain ⟨d,hd,hz⟩ := z.property
      refine ⟨a⁻¹ * (d * a),?_,?_⟩
      · change R.act (a⁻¹ * (d * a)) b = b
        change R.act d (R.act a b) = R.act a b at hd
        rw [R.mul_act,R.mul_act,hd,R.inv_act]
      · rw [T.mul_act,T.mul_act,hz]⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (T.act_injective _ (congrArg (fun z : T.Orbit (R.stabilizer b) y => z.val) h)))

/-- If every choice of representatives has unary algebraicity, then an
    owner frame does as well. Finiteness of the unary algebraic target set
    at each real anchor is the sole extra input; it is proved below for
    actual finite-colour palettes. The assertion allows any target cut,
    including equality and cuts below the matching floor. -/
theorem lift_unary (R : ∀ i, Action G (Y i)) (Q : ∀ i, Action G (Z i))
    (π : ∀ i, Hom (R i) (Q i)) (onto : ∀ i, Function.Surjective (π i))
    (T : Action G B) (z : ∀ i, Z i) (y : B)
    (unaryFinite : ∀ i (b : Y i), Finite {x : B // Finite (T.Orbit ((R i).stabilizer b) x)})
    (realUnary : ∀ b : ∀ i, Y i, (∀ i, π i (b i) = z i) → Finite (T.Orbit (fixingTuple R b) y) →
      Finite (T.Orbit SubgroupData.top y) ∨ ∃ i, Finite (T.Orbit ((R i).stabilizer (b i)) y))
    (alg : Finite (T.Orbit (fixingTuple Q z) y)) :
    Finite (T.Orbit SubgroupData.top y) ∨ ∃ i, Finite (T.Orbit ((Q i).stabilizer (z i)) y) := by
  classical
  by_cases he : Finite (T.Orbit SubgroupData.top y)
  · exact Or.inl he
  right
  have any_rep (b : ∀ i, Y i) (hb : ∀ i, π i (b i) = z i) :
      ∃ i, Finite (T.Orbit ((R i).stabilizer (b i)) y) := by
    have incl (a : G) (ha : (fixingTuple R b).mem a) : (fixingTuple Q z).mem a := by
      intro i
      rw [← hb i,← (π i).equivariant,ha i]
    exact (realUnary b hb (orbit_finite_mono T incl y alg)).resolve_left he
  have good : ∃ i, ∀ b : Y i, π i b = z i → Finite (T.Orbit ((R i).stabilizer b) y) := by
    by_contra hn
    have bad : ∀ i, ∃ b : Y i, π i b = z i ∧ ¬ Finite (T.Orbit ((R i).stabilizer b) y) := by
      intro i
      by_contra hk
      apply hn
      refine ⟨i,fun b hb => ?_⟩
      by_contra h
      exact hk ⟨b,hb,h⟩
    let b (i : I) := Classical.choose (bad i)
    obtain ⟨i,hi⟩ := any_rep b (fun i => (Classical.choose_spec (bad i)).1)
    exact (Classical.choose_spec (bad i)).2 hi
  obtain ⟨i,hi⟩ := good
  obtain ⟨b,hb⟩ := onto i (z i)
  let D := {x : B // Finite (T.Orbit ((R i).stabilizer b) x)}
  let : Finite D := unaryFinite i b
  let f (x : T.Orbit ((Q i).stabilizer (z i)) y) : D := ⟨x.val,by
    obtain ⟨a,ha,hx⟩ := x.property
    have hr : π i ((R i).act a⁻¹ b) = z i := by
      rw [(π i).equivariant,hb]
      exact ((Q i).stabilizer (z i)).inv_mem ha
    have h := orbit_finite_transport (R i) T ((R i).act a⁻¹ b) y a (hi _ hr)
    rw [(R i).act_inv,hx] at h
    exact h⟩
  exact ⟨i,Finite.of_injective f (fun _ _ h => Subtype.ext (congrArg (fun z : D => z.val) h))⟩

end Abstract
section Actual
open RootedMaps
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {s t : S}

/-- Finite algebraic closure inside a fixed actual target quotient over a
    single real anchor: classify representatives by their fine cross
    colours, then take the finite union of the finite quotient orbits.
    No normal quotient colour table is needed. -/
theorem unary_algebraic_finite [Finite (A.Colour t s)]
    (hh : (full A).EdgeTransitive) (E : Setoid (X s))
    (hE : ColourInvariant (A.colour s s) E) (b : X t) :
    Finite {q : Quotient E // Finite ((cutAction E hE).Orbit ((sortAction A t).stabilizer b) q)} := by
  classical
  let T := cutAction E hE
  let H := (sortAction A t).stabilizer b
  let D := {q : Quotient E // Finite (T.Orbit H q)}
  let rep (x : D) : X s := Classical.choose (Quotient.mk_surjective x.val)
  have hr (x : D) : Quotient.mk E (rep x) = x.val := Classical.choose_spec (Quotient.mk_surjective x.val)
  let col (x : D) := A.colour t s b (rep x)
  let C := {p : A.Colour t s // ∃ x : D, col x = p}
  let pick (p : C) : D := Classical.choose p.property
  have hp (p : C) : col (pick p) = p.val := Classical.choose_spec p.property
  let : Finite C := Finite.of_injective Subtype.val Subtype.val_injective
  let : Fintype C := Fintype.ofFinite C
  let (p : C) : Fintype (T.Orbit H (pick p).val) := @Fintype.ofFinite _ (pick p).property
  let V := Σ p : C, T.Orbit H (pick p).val
  let : Finite V := Finite.of_fintype V
  let f (x : D) : V := by
    let p : C := ⟨col x,x,rfl⟩
    refine ⟨p,⟨x.val,?_⟩⟩
    obtain ⟨a,_,ha⟩ := hh t s (b,rep (pick p)) (b,rep x) (hp p)
    have hb : a.forward t b = b := congrArg Prod.fst ha
    have hx : a.forward s (rep (pick p)) = rep x := congrArg Prod.snd ha
    refine ⟨a,hb,?_⟩
    rw [← hr (pick p),← hr x]
    exact congrArg (Quotient.mk E) hx
  exact Finite.of_injective f (fun x z h => Subtype.ext (congrArg (fun p : V => p.2.val) h))

/-- A frame of arbitrary actual quotient values, with one cut per
    named position, shares the original automorphism action. -/
theorem owner_frame_unary {I : Type i} (σ : I → S) (F : ∀ i, Setoid (X (σ i)))
    (hF : ∀ i, ColourInvariant (A.colour (σ i) (σ i)) (F i))
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    [∀ t, Finite (A.Colour t s)] (hh : (full A).EdgeTransitive)
    (z : ∀ i, Quotient (F i)) (y : Quotient E)
    (realUnary : ∀ b : ∀ i, X (σ i), (∀ i, Quotient.mk (F i) (b i) = z i) →
      Finite ((cutAction E hE).Orbit (fixingTuple (fun i => sortAction A (σ i)) b) y) →
      Finite ((cutAction E hE).Orbit SubgroupData.top y) ∨
        ∃ i, Finite ((cutAction E hE).Orbit ((sortAction A (σ i)).stabilizer (b i)) y))
    (alg : Finite ((cutAction E hE).Orbit (fixingTuple (fun i => cutAction (F i) (hF i)) z) y)) :
    Finite ((cutAction E hE).Orbit SubgroupData.top y) ∨
      ∃ i, Finite ((cutAction E hE).Orbit ((cutAction (F i) (hF i)).stabilizer (z i)) y) :=
  lift_unary (fun i => sortAction A (σ i)) (fun i => cutAction (F i) (hF i))
    (fun i => TopCuts.toCut (F i) (hF i)) (fun _ => Quotient.mk_surjective)
    (cutAction E hE) z y (fun _ b => unary_algebraic_finite hh E hE b) realUnary alg

/-- Uniqueness of global maps from a nonempty real sort to a target
    quotient above the matching floor. The original real kernels suffice
    even when the source has a bottom matching. -/
theorem real_map_unique [Finite (A.Colour s s)] (hh : (full A).EdgeTransitive)
    (hno : CutChain.ObstructionFree A) (E : Setoid (X s))
    (hE : ColourInvariant (A.colour s s) E) (floor : TopCuts.AboveFloor A s E)
    (b : X t) (f k : Hom (sortAction A t) (cutAction E hE)) : f = k := by
  have hp : PointAlign (A.colour t t) := by
    intro x y
    obtain ⟨a,ha⟩ := sort_transitive hh t x y
    exact ⟨⟨a.forward t,a.backward t,a.backward_forward t,a.forward_backward t⟩,ha,a.preserves t t⟩
  have hf := f.surjective (TopCuts.quotient_transitive hh E hE) b
  have hk := k.surjective (TopCuts.quotient_transitive hh E hE) b
  rcases CutChain.comparable hno (Hom.kernel f) (Hom.kernel k)
    (real_kernel_invariant _ f hh) (real_kernel_invariant _ k hh) hp with h | h
  · have hid := TopCuts.quotient_self_id hh hno E hE floor (Hom.factor f k hf h)
    apply Hom.ext
    intro x
    have he := Hom.factor_apply f k hf h x
    exact (congrArg (fun m : Hom (cutAction E hE) (cutAction E hE) => m (f x)) hid).symm.trans he
  · have hid := TopCuts.quotient_self_id hh hno E hE floor (Hom.factor k f hk h)
    apply Hom.ext
    intro x
    have he := Hom.factor_apply k f hk h x
    exact he.symm.trans (congrArg (fun m : Hom (cutAction E hE) (cutAction E hE) => m (k x)) hid)

end Actual
section Native
open Cslib.Complexity RootedMaps RootedCopy OrderPlacement
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)]
variable {s t : S} [Countable (X s)] [Infinite (X s)]

/-- A finite orbit over one real anchor fixes the target quotient value
    above the matching floor. Specialize the actual rooted owner lemma
    to a one-point frame. -/
theorem real_anchor_fixed
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (floor : TopCuts.AboveFloor A s E) (b : X t) (y : Quotient E)
    (fin : Finite ((cutAction E hE).Orbit ((sortAction A t).stabilizer b) y)) :
    Hom.Fixed (sortAction A t) (cutAction E hE) b y := by
  obtain ⟨o,rfl⟩ := Quotient.mk_surjective y
  let g : Assignment (RefSlot.{0,v} t) X := unaryAssignment b
  let O := OwnerOrbit (A := A) g E o
  let T := cutAction E hE
  let H := (sortAction A t).stabilizer b
  let f (q : O) : T.Orbit H (Quotient.mk E o) := ⟨q.val,by
    obtain ⟨a,ha,hq⟩ := (ownerOrbit_iff g E o q.val (refSlot_finite t)
      (fun _ => relocates_of_homogeneous hh)).mp q.property
    exact ⟨a,ha t ⟨⟨rfl⟩⟩,hq⟩⟩
  let : Finite O := @Finite.of_injective O (T.Orbit H (Quotient.mk E o)) fin f
    (fun _ _ he => Subtype.ext (congrArg (fun z : T.Orbit H (Quotient.mk E o) => z.val) he))
  intro a ha
  exact RootedOwnerOrbits.owner_fixed g (refSlot_finite t) hn hh h E hE floor o a (by
    intro r j
    rcases j with ⟨⟨he⟩⟩
    subst r
    exact ha)

/-- Finite unary algebraicity on actual owner values above the floor
    gives a global equivariant map, not merely a rooted map. Every real
    representative of the anchor fixes the output; uniqueness of the
    global real maps forces their agreement. -/
theorem unary_owner_iff_map
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (F : Setoid (X t)) (hF : ColourInvariant (A.colour t t) F)
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (floor : TopCuts.AboveFloor A s E) (z : Quotient F) (y : Quotient E) :
    Finite ((cutAction E hE).Orbit ((cutAction F hF).stabilizer z) y) ↔
    ∃ f : Hom (cutAction F hF) (cutAction E hE), f z = y := by
  constructor
  · intro alg
    obtain ⟨b,hb⟩ := Quotient.mk_surjective z
    let T := cutAction E hE
    let Q := cutAction F hF
    let R := sortAction A t
    have real (c : X t) (hc : Quotient.mk F c = z) : Hom.Fixed R T c y := by
      apply real_anchor_fixed hn hh h E hE floor c y
      apply orbit_finite_mono T _ y alg
      intro a ha
      change a.forward t c = c at ha
      change Q.act a z = z
      rw [← hc]
      exact congrArg (Quotient.mk F) ha
    have ht := sort_transitive (full_edge_transitive hh) t
    obtain ⟨f,hf⟩ := (Hom.exists_map_iff_fixed ht b y).mpr (real b hb)
    have fixed : Hom.Fixed Q T z y := by
      intro a ha
      have hc : Quotient.mk F (R.act a b) = z := by
        change Q.act a (Quotient.mk F b) = z
        rw [hb]
        exact ha
      obtain ⟨k,hk⟩ := (Hom.exists_map_iff_fixed ht (R.act a b) y).mpr (real _ hc)
      have he := real_map_unique (full_edge_transitive hh) (StandardNonhard.obstructionFree h hh) E hE floor b f k
      calc
        T.act a y = T.act a (f b) := congrArg (T.act a) hf.symm
        _ = f (R.act a b) := (f.equivariant a b).symm
        _ = k (R.act a b) := congrArg (fun m : Hom R T => m (R.act a b)) he
        _ = y := hk
    exact (Hom.exists_map_iff_fixed (TopCuts.quotient_transitive (full_edge_transitive hh) F hF) z y).mpr fixed
  · rintro ⟨f,rfl⟩
    apply Finite.of_injective (fun _ : (cutAction E hE).Orbit ((cutAction F hF).stabilizer z) (f z) => ())
    intro a b _
    apply Subtype.ext
    have read (x : (cutAction E hE).Orbit ((cutAction F hF).stabilizer z) (f z)) : x.val = f z := by
      obtain ⟨e,he,hx⟩ := x.property
      exact hx.symm.trans (f.fixed z e he)
    exact (read a).trans (read b).symm

end Native
end NspFormalization.OwnerFrameAlgebraicity
