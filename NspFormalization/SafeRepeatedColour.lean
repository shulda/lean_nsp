import NspFormalization.ExteriorSpokeExtrema

namespace NspFormalization.SafeRepeatedColour
open CutGeometry RankTransversal RankOrdered ReferenceRankPlacement ExteriorSpokeExtrema
open CoordinateForest RootedMaps OrbitAvoidance OwnerFrameAlgebraicity BinaryExtraction
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {E F : Setoid (X s)} {h : Adjacent (A := A) E F} {o : X s}

/-- The actual child values of one fine spoke in the named parent. -/
def FibreValues (h : Adjacent (A := A) E F) (o : X s) {t : S}
    (p : A.Colour s t) (y : X t) : Set (Owner h o) :=
  {q | ∃ x, F.r o x ∧ A.colour s t x y = p ∧ value h o x = q}

/-- Read the actual child quotient inside the global cut quotient. -/
def globalRead (h : Adjacent (A := A) E F) (o : X s) : Owner h o → Quotient E :=
  Quotient.lift (fun b => Quotient.mk E b.val) (fun _ _ he => Quotient.sound he)

theorem globalRead_injective : Function.Injective (globalRead h o) := by
  intro u v he
  revert he
  refine Quotient.inductionOn₂ u v ?_
  intro x y he
  exact Quotient.sound (Quotient.exact (s := E) he)

theorem globalRead_value {x : X s} (hx : F.r o x) :
    globalRead h o (value h o x) = Quotient.mk E x := by
  rw [value_of_class hx]
  rfl

/-- Actual fine edge alignment injects the child-value fibre into the
    orbit of the base child under the single real anchor stabilizer. -/
theorem anchor_orbit_infinite {t : S} {p : A.Colour s t} {y : X t}
    (hh : (full A).EdgeTransitive) {a : X s} (ha : A.colour s t a y = p)
    (hinf : Infinite (FibreValues h o p y)) :
    Infinite ((cutAction E h.lower).Orbit ((sortAction A t).stabilizer y) (Quotient.mk E a)) := by
  let T := cutAction E h.lower
  let G := (sortAction A t).stabilizer y
  let f (z : FibreValues h o p y) : T.Orbit G (Quotient.mk E a) :=
    ⟨globalRead h o z.val,by
      obtain ⟨b,hb,hp,hv⟩ := z.property
      obtain ⟨g,_,hg⟩ := hh s t (a,y) (b,y) (ha.trans hp.symm)
      refine ⟨g,congrArg Prod.snd hg,?_⟩
      change Quotient.mk E (g.forward s a) = globalRead h o z.val
      have hga : g.forward s a = b := congrArg Prod.fst hg
      rw [hga,← hv,globalRead_value hb]⟩
  let := hinf
  exact Infinite.of_injective f (fun _ _ he => Subtype.ext (globalRead_injective (congrArg Subtype.val he)))

variable (D : Data h o)

/-- An open end of a nonempty actual spoke fibre gives infinitely many
    child values. It suffices that each member has a larger member. -/
theorem fibre_infinite {t : S} {p : A.Colour s t} {y : X t}
    (hne : ∃ q, q ∈ FibreValues h o p y)
    (hopen : ∀ q ∈ FibreValues h o p y, ∃ r ∈ FibreValues h o p y,
      @LT.lt _ D.ownerOrder.toLT q r) : Infinite (FibreValues h o p y) := by
  let := D.ownerOrder
  apply not_finite_iff_infinite.mp
  intro hfin
  let : Finite (FibreValues h o p y) := hfin
  have hne' : Nonempty (FibreValues h o p y) := by
    obtain ⟨q,hq⟩ := hne
    exact ⟨⟨q,hq⟩⟩
  let := hne'
  obtain ⟨q,hq⟩ := Finite.exists_max (fun q : FibreValues h o p y => q.val)
  obtain ⟨r,hr,hlt⟩ := hopen q.val q.property
  exact not_lt_of_ge (hq ⟨r,hr⟩) hlt

section Native
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (floor : TopCuts.AboveFloor A s E)
include hn hh hno floor

/-- One forward colour works for every repeated relevant fine spoke.
    Only the infinitude of its actual child fibre is required, not a
    homogeneous structure on the quotient or on the mixed palettes. -/
theorem common_repeated (relevant : ∀ t, A.Colour s t → Prop)
    (infinitude : ∀ t (p : A.Colour s t) (y : X t), relevant t p →
      A.colour s t o y = p → Infinite (FibreValues h o p y)) :
    ∃ d : A.Colour s s, D.Forward d ∧ ∀ t (p : A.Colour s t), relevant t p →
      (∃ x y, F.r o x ∧ A.colour s t x y = p) → Triangle A s s t d p p := by
  classical
  let I := {z : Sigma (A.Colour s) // relevant z.1 z.2 ∧
    ∃ x : X s, ∃ y : X z.1, F.r o x ∧ A.colour s z.1 x y = z.2}
  let : Finite I := inferInstance
  have witness (i : I) : ∃ y : X i.val.1, A.colour s i.val.1 o y = i.val.2 := by
    obtain ⟨x,y,_,hp⟩ := i.property.2
    obtain ⟨g,hg⟩ := sort_transitive (full_edge_transitive hh) s x o
    change g.forward s x = o at hg
    refine ⟨g.forward i.val.1 y,?_⟩
    calc
      _ = A.colour s i.val.1 (g.forward s x) (g.forward i.val.1 y) :=
        congrArg (fun a => A.colour s i.val.1 a (g.forward i.val.1 y)) hg.symm
      _ = _ := (g.preserves _ _ _ _).trans hp
  let b (i : I) := Classical.choose (witness i)
  have hb (i : I) : A.colour s i.val.1 o (b i) = i.val.2 := Classical.choose_spec (witness i)
  let σ : Unit ⊕ I → S := Sum.elim (fun _ => s) (fun i => i.val.1)
  let K (j : Unit ⊕ I) : Setoid (X (σ j)) := by
    cases j with
    | inl _ => exact F
    | inr i => exact ⟨Eq,⟨Eq.refl,Eq.symm,Eq.trans⟩⟩
  have hK (j : Unit ⊕ I) : ColourInvariant (A.colour (σ j) (σ j)) (K j) := by
    cases j with
    | inl _ => exact h.upper
    | inr i =>
      intro a b c d he
      change a = b ↔ c = d
      rw [← A.identity_iff _ a b,← A.identity_iff _ c d,he]
  let z (j : Unit ⊕ I) : Quotient (K j) := by
    cases j with
    | inl _ => exact Quotient.mk F o
    | inr i => exact Quotient.mk _ (b i)
  let T := cutAction E h.lower
  let G := fixingTuple (fun j => cutAction (K j) (hK j)) z
  let hpinf := parent_orbit_infinite (h := h) (o := o) hh hno floor (F.iseqv.refl o)
  have hGinf : ¬ Finite (T.Orbit G (Quotient.mk E o)) := by
    intro hfin
    rcases UnaryOwnerAlgebraicity.unary_algebraicity hn hh hno σ K hK E h.lower z (Quotient.mk E o) hfin with
      he | ⟨j,hj⟩
    · exact (not_finite_iff_infinite.mpr hpinf) (orbit_finite_mono T (fun _ _ => trivial) _ he)
    cases j with
    | inl u =>
      cases u
      have inc (g : Relabelling A) (hg : (fixingTuple (fun _ : Unit => cutAction F h.upper)
          (fun _ => Quotient.mk F o)).mem g) : ((cutAction (K (.inl ())) (hK (.inl ()))).stabilizer (z (.inl ()))).mem g := hg ()
      exact (not_finite_iff_infinite.mpr hpinf) (orbit_finite_mono T inc _ hj)
    | inr i =>
      let hi := anchor_orbit_infinite (h := h) (o := o) (full_edge_transitive hh) (hb i)
        (infinitude i.val.1 i.val.2 (b i) i.property.1 (hb i))
      have inc (g : Relabelling A) (hg : ((sortAction A i.val.1).stabilizer (b i)).mem g) :
          ((cutAction (K (.inr i)) (hK (.inr i))).stabilizer (z (.inr i))).mem g := by
        change Quotient.mk (K (.inr i)) (g.forward i.val.1 (b i)) = Quotient.mk (K (.inr i)) (b i)
        exact congrArg (Quotient.mk _) hg
      exact (not_finite_iff_infinite.mpr hi) (orbit_finite_mono T inc _ hj)
  have move : ∃ g : Relabelling A, G.mem g ∧ ¬ E.r o (g.forward s o) := by
    by_contra he
    apply hGinf
    apply Finite.of_injective (fun _ : T.Orbit G (Quotient.mk E o) => ())
    intro u v _
    have read (x : T.Orbit G (Quotient.mk E o)) : x.val = Quotient.mk E o := by
      obtain ⟨g,hg,hx⟩ := x.property
      have hs : E.r o (g.forward s o) := by
        by_contra hneg; exact he ⟨g,hg,hneg⟩
      exact hx.symm.trans (Quotient.sound (E.iseqv.symm hs))
    exact Subtype.ext ((read u).trans (read v).symm)
  obtain ⟨g,hg,hne⟩ := move
  have hparent : F.r o (g.forward s o) := by
    have he := hg (.inl ())
    exact F.iseqv.symm (Quotient.exact (s := F) he)
  have fixed (i : I) : g.forward i.val.1 (b i) = b i :=
    Quotient.exact (s := K (.inr i)) (hg (.inr i))
  have hspoke (i : I) : A.colour s i.val.1 (g.forward s o) (b i) = i.val.2 := by
    rw [← fixed i,g.preserves,hb]
  let := D.ownerOrder
  have hneq : value h o o ≠ value h o (g.forward s o) :=
    fun eq => hne ((value_eq (h := h) (F.iseqv.refl o) hparent).mp eq)
  rcases lt_or_gt_of_ne hneq with hlt | hlt
  · refine ⟨A.colour s s o (g.forward s o),((value_lt D (F.iseqv.refl o) hparent).mp hlt).2,?_⟩
    intro t p hr hp
    let i : I := ⟨⟨t,p⟩,hr,hp⟩
    exact ⟨o,g.forward s o,b i,rfl,hspoke i,hb i⟩
  · refine ⟨A.colour s s (g.forward s o) o,((value_lt D hparent (F.iseqv.refl o)).mp hlt).2,?_⟩
    intro t p hr hp
    let i : I := ⟨⟨t,p⟩,hr,hp⟩
    exact ⟨g.forward s o,o,b i,rfl,hb i,hspoke i⟩

end Native
end NspFormalization.SafeRepeatedColour
