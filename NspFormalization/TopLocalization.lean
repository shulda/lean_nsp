import NspFormalization.RootedMaps
import NspFormalization.TopCuts

namespace NspFormalization.TopLocalization
open CutGeometry RootedSquares RootedMaps TopCuts BipartiteComponents CoordinateForest BinaryExtraction
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {J : S → Type v} (g : Assignment J X) {s t : S}

private theorem align (hh : (full A).EdgeTransitive) (s : S) : PointAlign (A.colour s s) := by
  intro x y
  obtain ⟨a,ha⟩ := sort_transitive hh s x y
  exact ⟨⟨a.forward s,a.backward s,a.backward_forward s,a.forward_backward s⟩,ha,a.preserves s s⟩

/-- Fixedness over the frame is equivalent to constancy on the actual
    rooted real type modulo the target cut. -/
theorem fixed_iff_root_constant (hJ : FiniteFamily J)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (a : X s) (E : Setoid (X s)) :
    (∀ e : Relabelling A, (∀ r j, e.forward r (g r j) = g r j) → E.r a (e.forward s a)) ↔
    ∀ x : Root (A := A) g a, E.r a x.val := by
  constructor
  · intro h x
    obtain ⟨e,he,hx⟩ := (sameRoot_iff_orbit g hJ (fun _ => relocates_of_homogeneous hh) a x.val).mp
      (fun r j => (x.property r j).symm)
    rw [← hx]
    exact h e he
  · intro h e he
    apply h ⟨e.forward s a,?_⟩
    intro r j
    rw [← he r j]
    have hp := e.preserves r s (g r j) a
    rw [he r j] at hp
    rw [he r j]
    exact hp

/-- A proper real cut quotient that is equivariantly bijective to a quotient
    of an infinite real sort must itself be over an infinite real sort. -/
theorem infinite_source_of_equiv [Infinite (X s)]
    (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    {E : Setoid (X s)} {F : Setoid (X t)}
    (hE : ColourInvariant (A.colour s s) E) (hpE : Proper E) (e : Quotient E ≃ Quotient F) :
    Infinite (X t) := by
  let : Infinite (Quotient E) := proper_quotient_infinite hno (align hh s) E hE hpE
  apply not_finite_iff_infinite.mp
  intro hfin
  let : Finite (X t) := hfin
  let : Finite (Quotient F) := Finite.of_surjective (Quotient.mk F) Quotient.mk_surjective
  exact Infinite.not_finite (Finite.of_injective e e.injective)

/-- One indispensable real anchor has the same actual top value as the
    target owner. In particular its real sort is infinite. This is the
    top-localization step, not a claim about a quotient colour table. -/
theorem matched_top_of_fixed [Infinite (X s)] [Finite (A.Colour t t)]
    (hJ : FiniteFamily J) (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : CutChain.ObstructionFree A) (a : X s) (b : X t)
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    {T : Setoid (X s)} (hT : IsTop A s T)
    (fixed : ∀ e : Relabelling A, (∀ r j, e.forward r (g r j) = g r j) → e.forward t b = b → E.r a (e.forward s a))
    (nonconstant : ∃ x y : Root (A := A) g a, ¬ E.r x.val y.val)
    (bridge : ∀ x y : Root (A := A) g a, Connected (orbital (A.colour s t a b)) x.val y.val →
      Connected (rootedOrbital g (a := a) (b := b) (A.colour s t a b)) x y) :
    Infinite (X t) ∧ ∃ U : Setoid (X t), ∃ hU : IsTop A t U,
      ∃ d : CutEquiv hT.invariant hU.invariant, d.equiv (Quotient.mk T a) = Quotient.mk U b := by
  obtain ⟨f,hf⟩ := map_of_fixed g hJ hh a b E hE fixed
  obtain ⟨N⟩ := normal_form g hJ hh hno (a := a) (b := b) rfl E hE (Setoid.ker id) f hf bridge
  obtain ⟨hp,hq⟩ := proper_of_nonconstant g N nonconstant
  have hinf := infinite_source_of_equiv (full_edge_transitive hh) hno N.target_inv hp N.globalEquiv
  have hdiv : ∃ x y : X t, x ≠ y := by
    obtain ⟨x,y,hxy⟩ := hq
    exact ⟨x,y,fun h => hxy (h ▸ N.source.iseqv.refl x)⟩
  obtain ⟨U,hU⟩ := exists_top hno (align (full_edge_transitive hh) t) hdiv
  let e : CutEquiv N.target_inv N.source_inv := ⟨N.globalEquiv,N.equivariant⟩
  obtain ⟨d,hd⟩ := top_transport (full_edge_transitive hh) N.target_inv N.source_inv hp hq hT hU e
  exact ⟨hinf,U,hU,d,hd a b (N.global_edges a b rfl)⟩

/-- The indispensable-anchor form of localization: the value is not fixed
    over the smaller frame, but becomes fixed after the additional point. -/
theorem indispensable_anchor [Infinite (X s)] [Finite (A.Colour t t)]
    (hJ : FiniteFamily J) (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : CutChain.ObstructionFree A) (a : X s) (b : X t)
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    {T : Setoid (X s)} (hT : IsTop A s T)
    (fixed : ∀ e : Relabelling A, (∀ r j, e.forward r (g r j) = g r j) → e.forward t b = b → E.r a (e.forward s a))
    (not_fixed : ∃ e : Relabelling A, (∀ r j, e.forward r (g r j) = g r j) ∧ ¬ E.r a (e.forward s a))
    (bridge : ∀ x y : Root (A := A) g a, Connected (orbital (A.colour s t a b)) x.val y.val →
      Connected (rootedOrbital g (a := a) (b := b) (A.colour s t a b)) x y) :
    Infinite (X t) ∧ ∃ U : Setoid (X t), ∃ hU : IsTop A t U,
      ∃ d : CutEquiv hT.invariant hU.invariant, d.equiv (Quotient.mk T a) = Quotient.mk U b := by
  apply matched_top_of_fixed g hJ hh hno a b E hE hT fixed _ bridge
  obtain ⟨e,he,hn⟩ := not_fixed
  let x : Root (A := A) g a := ⟨a,fun _ _ => rfl⟩
  let y : Root (A := A) g a := ⟨e.forward s a,by
    intro r j
    have hp := e.preserves r s (g r j) a
    rw [he r j] at hp
    exact hp⟩
  exact ⟨x,y,hn⟩

/-- Composing actual top identifications gives an identification of the
    same actions. Uniqueness above the floor forces coherence. -/
def compose {r : S} {T : Setoid (X s)} {U : Setoid (X t)} {V : Setoid (X r)}
    {hT : ColourInvariant (A.colour s s) T} {hU : ColourInvariant (A.colour t t) U}
    {hV : ColourInvariant (A.colour r r) V}
    (d : CutEquiv hT hU) (e : CutEquiv hU hV) : CutEquiv hT hV where
  equiv := d.equiv.trans e.equiv
  equivariant a q := by
    change e.equiv (d.equiv _) = _
    rw [d.equivariant,e.equivariant]
    rfl

theorem coherent {r : S} [Finite (A.Colour r r)] [Infinite (X r)]
    (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    {T : Setoid (X s)} {U : Setoid (X t)} {V : Setoid (X r)}
    (hT : IsTop A s T) (hU : IsTop A t U) (hV : IsTop A r V)
    (d : CutEquiv hT.invariant hU.invariant) (e : CutEquiv hU.invariant hV.invariant)
    (f : CutEquiv hT.invariant hV.invariant) : (compose d e).equiv = f.equiv :=
  top_transport_unique hh hno hT hV (compose d e) f

end NspFormalization.TopLocalization
