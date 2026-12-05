import NspFormalization.TopCuts
import NspFormalization.RootedMaps

namespace NspFormalization.ActualCutForest
open CutGeometry CoordinateForest OrbitAvoidance BinaryExtraction TopCuts
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

/-- Actual nontrivial cut quotients above the matching floor. In contrast
    to a family of coloured coordinates, these indices do not assert that
    quotient pair colours are well defined. -/
abbrev CutIndex (A : Palette S X) :=
  {c : Σ s : S, {E : Setoid (X s) // ColourInvariant (A.colour s s) E} //
    AboveFloor A c.1 c.2.val ∧ Proper c.2.val}

namespace CutIndex
variable (c : CutIndex A)
abbrev sort : S := c.val.1
abbrev cut : Setoid (X c.sort) := c.val.2.val
theorem invariant : ColourInvariant (A.colour c.sort c.sort) c.cut := c.val.2.property
theorem floor : AboveFloor A c.sort c.cut := c.property.1
theorem proper : Proper c.cut := c.property.2
abbrev Point := Quotient c.cut

def action : Action (Relabelling A) c.Point := RootedMaps.cutAction c.cut c.invariant
abbrev Map (c d : CutIndex A) := Hom c.action d.action

omit c in
theorem finite [Finite S] [∀ s, Finite (A.Colour s s)] : Finite (CutIndex A) := by
  classical
  let C (s : S) := {E : Setoid (X s) // ColourInvariant (A.colour s s) E}
  let : ∀ s, Finite (C s) := fun s => CutChain.finite_cuts _
  let : Fintype S := Fintype.ofFinite S
  let (s : S) : Fintype (C s) := Fintype.ofFinite _
  let : Finite (Sigma C) := Finite.of_fintype _
  exact Finite.of_injective Subtype.val Subtype.val_injective

theorem transitive (hh : (full A).EdgeTransitive) : Hom.Transitive c.action :=
  TopCuts.quotient_transitive hh c.cut c.invariant

theorem nonempty : Nonempty c.Point := by
  obtain ⟨x,_,_⟩ := c.proper
  exact ⟨Quotient.mk _ x⟩

omit c in
theorem map_surj (hh : (full A).EdgeTransitive) {c d : CutIndex A} (f : Map c d) : Function.Surjective f :=
  f.surjective (d.transitive hh) (Classical.choice c.nonempty)

omit c in
/-- Outgoing maps factor through one another by comparing their kernels
    on the actual fine source sort. No quotient orbital table is used. -/
theorem factor_alternatives (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    {c d e : CutIndex A} (f : Map c d) (h : Map c e) :
    (∃ k : Map d e, k.comp f = h) ∨ (∃ k : Map e d, k.comp h = f) := by
  let p := TopCuts.toCut c.cut c.invariant
  let fp := f.comp p
  let hp := h.comp p
  have align : PointAlign (A.colour c.sort c.sort) := by
    intro a b
    obtain ⟨r,hr⟩ := sort_transitive hh c.sort a b
    exact ⟨⟨r.forward _,r.backward _,r.backward_forward _,r.forward_backward _⟩,hr,r.preserves _ _⟩
  rcases CutChain.comparable hno (Hom.kernel fp) (Hom.kernel hp)
      (real_kernel_invariant _ fp hh) (real_kernel_invariant _ hp hh) align with he | he
  · left
    have hk (x y : c.Point) (hxy : f x = f y) : h x = h y := by
      obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
      obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
      exact he a b hxy
    exact ⟨Hom.factor f h (map_surj hh f) hk,Hom.ext (Hom.factor_apply f h (map_surj hh f) hk)⟩
  · right
    have hk (x y : c.Point) (hxy : h x = h y) : f x = f y := by
      obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
      obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
      exact he a b hxy
    exact ⟨Hom.factor h f (map_surj hh h) hk,Hom.ext (Hom.factor_apply h f (map_surj hh h) hk)⟩

omit c in
theorem map_unique {c d : CutIndex A} [Finite (A.Colour d.sort d.sort)]
    (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    (f h : Map c d) : f = h :=
  TopCuts.quotient_map_unique hh hno c.invariant d.invariant d.floor f h

omit c in
/-- Mutual maps give an actual equivariant bijection, not just a pair of
    maps between abstract indices. -/
def cutEquiv_of_maps {c d : CutIndex A} [Finite (A.Colour c.sort c.sort)] [Finite (A.Colour d.sort d.sort)]
    (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    (f : Map c d) (h : Map d c) : TopCuts.CutEquiv c.invariant d.invariant where
  equiv := {
    toFun := f
    invFun := h
    left_inv := fun x => congrArg (fun k : Map c c => k x) (map_unique hh hno (h.comp f) (Hom.id _))
    right_inv := fun x => congrArg (fun k : Map d d => k x) (map_unique hh hno (f.comp h) (Hom.id _)) }
  equivariant := f.equivariant

omit c in
def Ancestor (c d : CutIndex A) : Prop := Nonempty (Map c d)

theorem ancestor_refl : Ancestor c c := ⟨Hom.id _⟩

omit c in
theorem ancestor_trans {c d e : CutIndex A} (h : Ancestor c d) (k : Ancestor d e) : Ancestor c e :=
  ⟨k.some.comp h.some⟩

omit c in
theorem ancestor_chain (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    {c d e : CutIndex A} (h : Ancestor c d) (k : Ancestor c e) : Ancestor d e ∨ Ancestor e d := by
  rcases factor_alternatives hh hno h.some k.some with ⟨f,_⟩ | ⟨f,_⟩
  · exact Or.inl ⟨f⟩
  · exact Or.inr ⟨f⟩

omit c in
def isoSetoid (A : Palette S X) : Setoid (CutIndex A) where
  r c d := Ancestor c d ∧ Ancestor d c
  iseqv := ⟨fun c => ⟨ancestor_refl c,ancestor_refl c⟩,fun h => ⟨h.2,h.1⟩,
    fun h k => ⟨ancestor_trans h.1 k.1,ancestor_trans k.2 h.2⟩⟩

omit c in
abbrev Kind (A : Palette S X) := Quotient (isoSetoid A)

def kind : Kind A := Quotient.mk _ c

omit c in
theorem kind_eq_iff (c d : CutIndex A) : c.kind = d.kind ↔ Ancestor c d ∧ Ancestor d c :=
  ⟨fun h => Quotient.exact (s := isoSetoid A) h, fun h => Quotient.sound (s := isoSetoid A) h⟩

omit c in
def kindLE (c d : Kind A) : Prop := Quotient.liftOn₂ c d Ancestor (by
  intro a b a' b' ha hb
  apply propext
  constructor
  · intro h; exact ancestor_trans ha.2 (ancestor_trans h hb.1)
  · intro h; exact ancestor_trans ha.1 (ancestor_trans h hb.2))

omit c in
instance : PartialOrder (Kind A) where
  le := kindLE
  le_refl c := by induction c using Quotient.inductionOn with | _ a => exact ancestor_refl a
  le_trans c d e hc hd := by
    induction c,d,e using Quotient.inductionOn₃ with
    | _ a b c => exact ancestor_trans hc hd
  le_antisymm c d hc hd := by
    induction c,d using Quotient.inductionOn₂ with
    | _ a b => exact (kind_eq_iff a b).mpr ⟨hc,hd⟩

omit c in
theorem kind_finite [Finite S] [∀ s, Finite (A.Colour s s)] : Finite (Kind A) :=
  letI : Finite (CutIndex A) := finite
  Finite.of_surjective kind Quotient.mk_surjective

omit c in
/-- The order on actual coordinate kinds is a finite forest: every
    upper cone is a chain. Unary algebraicity is a separate assertion
    connecting this forest to all algebraic dependencies. -/
theorem upper_chain (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    (c d e : Kind A) (h : c ≤ d) (k : c ≤ e) : d ≤ e ∨ e ≤ d := by
  induction c,d,e using Quotient.inductionOn₃ with
  | _ a b c => exact ancestor_chain hh hno h k

end CutIndex
end NspFormalization.ActualCutForest
