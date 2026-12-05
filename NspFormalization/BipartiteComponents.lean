import NspFormalization.CoordinateForest
import NspFormalization.AlternatingWalks

namespace NspFormalization.BipartiteComponents
open AlternatingWalks OrbitAvoidance CutGeometry
universe u v g w
variable {L : Type u} {R : Type v}

/-- The left component relation is the closure of the two-step relation,
    with real intermediate witnesses in the other carrier. -/
def Connected (p : L → R → Prop) (x y : L) : Prop := ∃ n, Walk p p x n y

abbrev flip (p : L → R → Prop) : R → L → Prop := fun y x => p x y

variable {p : L → R → Prop}

namespace Connected

theorem refl (x : L) : Connected p x x := ⟨0,.nil x⟩

theorem symm {x y : L} (h : Connected p x y) : Connected p y x := by
  obtain ⟨n,h⟩ := h
  exact ⟨n,h.reverse⟩

theorem trans {x y z : L} (h : Connected p x y) (k : Connected p y z) : Connected p x z := by
  obtain ⟨m,h⟩ := h
  obtain ⟨n,k⟩ := k
  exact ⟨m+n,h.append k⟩

theorem step {x y : L} {z : R} (hx : p x z) (hy : p y z) : Connected p x y :=
  ⟨1,.cons z hx hy (.nil y)⟩

theorem transport {x y : L} (h : Connected p x y) (f : L → L) (k : R → R)
    (hp : ∀ a b, p a b → p (f a) (k b)) : Connected p (f x) (f y) := by
  obtain ⟨n,hw⟩ := h
  exact ⟨n,hw.transport f k hp hp⟩

end Connected

def components (p : L → R → Prop) : Setoid L :=
  ⟨Connected p,⟨Connected.refl,Connected.symm,Connected.trans⟩⟩

/-- Cross the two components at any chosen incident edges. No choice or
    normality is used in this transfer of an actual alternating path. -/
theorem walk_cross {x x' : L} {n : Nat} (h : Walk p p x n x') :
    ∀ {y y' : R}, p x y → p x' y' → Connected (flip p) y y' := by
  induction h with
  | nil x =>
    intro y y' hy hy'
    exact Connected.step (p := flip p) hy hy'
  | @cons x z w n r hxr hzr _ ih =>
    intro y y' hy hy'
    exact (Connected.step (p := flip p) hy hxr).trans (ih hzr hy')

theorem cross_iff {x x' : L} {y y' : R} (hx : p x y) (hx' : p x' y') :
    Connected p x x' ↔ Connected (flip p) y y' := by
  constructor
  · rintro ⟨n,h⟩
    exact walk_cross h hx hx'
  · rintro ⟨n,h⟩
    exact walk_cross (p := flip p) h hx hx'

/-- The component cut is the least equivalence containing the square. -/
theorem components_least (E : Setoid L)
    (h : ∀ x y z, p x z → p y z → E.r x y) : Refines (components p) E := by
  intro x y he
  obtain ⟨n,hw⟩ := he
  induction hw with
  | nil x => exact E.iseqv.refl x
  | @cons x z w n r hxr hzr _ ih => exact E.iseqv.trans (h x z r hxr hzr) ih

/-- The quotient bijection only needs that both sides have neighbours. -/
structure Total (p : L → R → Prop) : Prop where
  left : ∀ x, ∃ y, p x y
  right : ∀ y, ∃ x, p x y

namespace Total
variable (h : Total p)

include h in
theorem swap : Total (flip p) := ⟨h.right,h.left⟩

noncomputable def componentMap : Quotient (components p) → Quotient (components (flip p)) :=
  Quotient.lift (fun x => Quotient.mk _ (Classical.choose (h.left x))) (by
    intro x x' he
    apply Quotient.sound
    exact (cross_iff (Classical.choose_spec (h.left x)) (Classical.choose_spec (h.left x'))).mp he)

theorem map_edge {x : L} {y : R} (he : p x y) :
    h.componentMap (Quotient.mk _ x) = Quotient.mk _ y := by
  change Quotient.mk _ (Classical.choose (h.left x)) = Quotient.mk _ y
  exact Quotient.sound (Connected.step (p := flip p) (Classical.choose_spec (h.left x)) he)

theorem left_inverse : Function.LeftInverse h.swap.componentMap h.componentMap := by
  intro a
  refine Quotient.inductionOn a ?_
  intro x
  obtain ⟨y,hy⟩ := h.left x
  change h.swap.componentMap (h.componentMap (Quotient.mk (components p) x)) = Quotient.mk (components p) x
  rw [h.map_edge hy,h.swap.map_edge hy]

theorem right_inverse : Function.RightInverse h.swap.componentMap h.componentMap :=
  h.swap.left_inverse

noncomputable def componentEquiv : Quotient (components p) ≃ Quotient (components (flip p)) where
  toFun := h.componentMap
  invFun := h.swap.componentMap
  left_inv := h.left_inverse
  right_inv := h.right_inverse

@[simp] theorem equiv_edge {x : L} {y : R} (he : p x y) :
    h.componentEquiv (Quotient.mk _ x) = Quotient.mk _ y := h.map_edge he

end Total

section Actions
variable {G : Type g} [Group G] (T : Action G L) (U : Action G R)
variable (hp : ∀ a x y, p x y → p (T.act a x) (U.act a y))

include U hp in
theorem connected_invariant (a : G) {x y : L} (h : Connected p x y) :
    Connected p (T.act a x) (T.act a y) := h.transport (T.act a) (U.act a) (hp a)

include U hp in
theorem connected_invariant_iff (a : G) (x y : L) :
    Connected p (T.act a x) (T.act a y) ↔ Connected p x y := by
  constructor
  · intro h
    have he := connected_invariant T U hp a⁻¹ h
    simpa only [T.inv_act] using he
  · exact connected_invariant T U hp a

/-- Quotient action for any invariant setoid, in the existing action API. -/
def quotientAction (E : Setoid L) (hE : ∀ a x y, E.r x y → E.r (T.act a x) (T.act a y)) :
    Action G (Quotient E) where
  act a := Quotient.lift (fun x => Quotient.mk _ (T.act a x)) (fun x y h => Quotient.sound (hE a x y h))
  one_act q := Quotient.inductionOn q (fun x => by change Quotient.mk _ (T.act 1 x) = Quotient.mk _ x; rw [T.one_act])
  mul_act a b q := Quotient.inductionOn q (fun x => by change Quotient.mk _ (T.act (a*b) x) = Quotient.mk _ (T.act a (T.act b x)); rw [T.mul_act])

def leftAction : Action G (Quotient (components p)) :=
  quotientAction T _ (fun a _ _ => connected_invariant T U hp a)

def rightAction : Action G (Quotient (components (flip p))) :=
  quotientAction U _ (fun a _ _ => connected_invariant (p := flip p) U T (fun b x y h => hp b y x h) a)

theorem componentEquiv_equivariant (h : Total p) (a : G) (q : Quotient (components p)) :
    h.componentEquiv ((leftAction T U hp).act a q) = (rightAction T U hp).act a (h.componentEquiv q) := by
  refine Quotient.inductionOn q ?_
  intro x
  obtain ⟨y,hy⟩ := h.left x
  change h.componentEquiv (Quotient.mk _ (T.act a x)) = (rightAction T U hp).act a (h.componentEquiv (Quotient.mk _ x))
  rw [h.equiv_edge (hp a x y hy),h.equiv_edge hy]
  rfl

noncomputable def componentHom (h : Total p) : CoordinateForest.Hom (leftAction T U hp) (rightAction T U hp) :=
  ⟨h.componentEquiv,componentEquiv_equivariant T U hp h⟩

end Actions

section Factor
variable (h : Total p) (E : Setoid L) (H : Setoid R)

/-- The relational criterion for a map specified by this orbital:
    the right square components are below H, and E is contained in p H p^op. -/
def Compatible : Prop := Refines (components (flip p)) H ∧
  ∀ x x', E.r x x' → ∃ y y', p x y ∧ p x' y' ∧ H.r y y'

def Respects (f : Quotient E → Quotient H) : Prop :=
  ∀ x y, p x y → f (Quotient.mk _ x) = Quotient.mk _ y

theorem all_neighbours (hc : Compatible (p := p) E H) {x x' : L} {y y' : R}
    (he : E.r x x') (hy : p x y) (hy' : p x' y') : H.r y y' := by
  obtain ⟨z,z',hz,hz',hzz'⟩ := hc.2 x x' he
  exact H.iseqv.trans (hc.1 _ _ (Connected.step (p := flip p) hy hz))
    (H.iseqv.trans hzz' (hc.1 _ _ (Connected.step (p := flip p) hz' hy')))

namespace Total

noncomputable def factorMap (hc : Compatible (p := p) E H) : Quotient E → Quotient H :=
  Quotient.lift (fun x => Quotient.mk _ (Classical.choose (h.left x))) (by
    intro x x' he
    exact Quotient.sound (all_neighbours E H hc he (Classical.choose_spec (h.left x)) (Classical.choose_spec (h.left x'))))

theorem factorMap_respects (hc : Compatible (p := p) E H) : Respects (p := p) E H (h.factorMap E H hc) := by
  intro x y he
  change Quotient.mk _ (Classical.choose (h.left x)) = Quotient.mk _ y
  exact Quotient.sound (all_neighbours E H hc (E.iseqv.refl x) (Classical.choose_spec (h.left x)) he)

include h in
theorem compatible_iff_map : Compatible (p := p) E H ↔ ∃ f, Respects (p := p) E H f := by
  constructor
  · intro hc
    exact ⟨h.factorMap E H hc,h.factorMap_respects E H hc⟩
  · rintro ⟨f,hf⟩
    constructor
    · apply components_least
      intro y y' x hy hy'
      exact Quotient.exact ((hf x y hy).symm.trans (hf x y' hy'))
    · intro x x' he
      obtain ⟨y,hy⟩ := h.left x
      obtain ⟨y',hy'⟩ := h.left x'
      refine ⟨y,y',hy,hy',Quotient.exact ?_⟩
      rw [← hf x y hy,← hf x' y' hy',Quotient.sound he]

include h in
theorem respects_unique {f k : Quotient E → Quotient H} (hf : Respects (p := p) E H f) (hk : Respects (p := p) E H k) : f = k := by
  funext q
  refine Quotient.inductionOn q ?_
  intro x
  obtain ⟨y,hy⟩ := h.left x
  rw [hf x y hy,hk x y hy]

include h in
theorem respects_surjective {f : Quotient E → Quotient H} (hf : Respects (p := p) E H f) : Function.Surjective f := by
  intro q
  refine Quotient.inductionOn q ?_
  intro y
  obtain ⟨x,hx⟩ := h.right y
  exact ⟨Quotient.mk _ x,hf x y hx⟩

/-- Transport a coarsening of the left component relation to the right.
    The chosen neighbours do not matter. -/
noncomputable def transportCut (_hE : Refines (components p) E) : Setoid R where
  r y y' := E.r (Classical.choose (h.right y)) (Classical.choose (h.right y'))
  iseqv := ⟨fun _ => E.iseqv.refl _,fun e => E.iseqv.symm e,fun e f => E.iseqv.trans e f⟩

theorem transportCut_edge_iff (hE : Refines (components p) E) {x x' : L} {y y' : R}
    (hy : p x y) (hy' : p x' y') : (h.transportCut E hE).r y y' ↔ E.r x x' := by
  have ha := hE _ _ (Connected.step (Classical.choose_spec (h.right y)) hy)
  have hb := hE _ _ (Connected.step (Classical.choose_spec (h.right y')) hy')
  constructor
  · intro he
    exact E.iseqv.trans (E.iseqv.symm ha) (E.iseqv.trans he hb)
  · intro he
    exact E.iseqv.trans ha (E.iseqv.trans he (E.iseqv.symm hb))

theorem transportCut_refines (hE : Refines (components p) E) :
    Refines (components (flip p)) (h.transportCut E hE) := by
  intro y y' he
  obtain ⟨x,hx⟩ := h.right y
  obtain ⟨x',hx'⟩ := h.right y'
  exact (h.transportCut_edge_iff E hE hx hx').mpr (hE _ _ ((cross_iff hx hx').mpr he))

/-- The transported cut is exactly the one making the two quotients
    match on every edge of the orbital. -/
theorem transportCut_compatible (hE : Refines (components p) E) :
    Compatible (p := p) E (h.transportCut E hE) := by
  refine ⟨h.transportCut_refines E hE,?_⟩
  intro x x' he
  obtain ⟨y,hy⟩ := h.left x
  obtain ⟨y',hy'⟩ := h.left x'
  exact ⟨y,y',hy,hy',(h.transportCut_edge_iff E hE hy hy').mpr he⟩

noncomputable def transportCutEquiv (hE : Refines (components p) E) :
    Quotient E ≃ Quotient (h.transportCut E hE) := by
  let H := h.transportCut E hE
  let f := h.factorMap E H (h.transportCut_compatible E hE)
  have hf : Respects (p := p) E H f := h.factorMap_respects E H _
  refine Equiv.ofBijective f ⟨?_,h.respects_surjective E H hf⟩
  intro q q' he
  revert he
  refine Quotient.inductionOn₂ q q' ?_
  intro x x' he
  obtain ⟨y,hy⟩ := h.left x
  obtain ⟨y',hy'⟩ := h.left x'
  rw [hf x y hy,hf x' y' hy'] at he
  exact Quotient.sound ((h.transportCut_edge_iff E hE hy hy').mp (Quotient.exact he))

theorem transportCutEquiv_edge (hE : Refines (components p) E) {x : L} {y : R} (hy : p x y) :
    h.transportCutEquiv E hE (Quotient.mk E x) = Quotient.mk _ y :=
  h.factorMap_respects E (h.transportCut E hE) (h.transportCut_compatible E hE) x y hy

end Total
end Factor

section FactorActions
variable {G : Type g} [Group G] (T : Action G L) (U : Action G R)
variable (hp : ∀ a x y, p x y → p (T.act a x) (U.act a y))
variable (h : Total p) (E : Setoid L) (H : Setoid R)

include hp h in
/-- Any map determined by all actual edges is automatically equivariant. -/
theorem respects_equivariant
    (hE : ∀ a x y, E.r x y → E.r (T.act a x) (T.act a y))
    (hH : ∀ a x y, H.r x y → H.r (U.act a x) (U.act a y))
    {f : Quotient E → Quotient H} (hf : Respects (p := p) E H f)
    (a : G) (q : Quotient E) :
    f ((quotientAction T E hE).act a q) = (quotientAction U H hH).act a (f q) := by
  refine Quotient.inductionOn q ?_
  intro x
  obtain ⟨y,hy⟩ := h.left x
  change f (Quotient.mk E (T.act a x)) = (quotientAction U H hH).act a (f (Quotient.mk E x))
  rw [hf _ _ (hp a x y hy),hf x y hy]
  rfl

include hp in
theorem transportCut_invariant (hE : Refines (components p) E)
    (hInv : ∀ a x y, E.r x y → E.r (T.act a x) (T.act a y))
    (a : G) (y y' : R) (he : (h.transportCut E hE).r y y') :
    (h.transportCut E hE).r (U.act a y) (U.act a y') := by
  obtain ⟨x,hx⟩ := h.right y
  obtain ⟨x',hx'⟩ := h.right y'
  have he' := (h.transportCut_edge_iff E hE hx hx').mp he
  exact (h.transportCut_edge_iff E hE (hp a x y hx) (hp a x' y' hx')).mpr (hInv a x x' he')

end FactorActions

section Actual
open BinaryExtraction CoordinateForest
universe z
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {s t : S} (c : A.Colour s t)

def orbital (x : X s) (y : X t) : Prop := A.colour s t x y = c

theorem orbital_total (hh : (full A).EdgeTransitive) (hc : ∃ x y, orbital c x y) : Total (orbital c) := by
  obtain ⟨x,y,hxy⟩ := hc
  constructor
  · intro x'
    obtain ⟨a,ha⟩ := sort_transitive hh s x x'
    refine ⟨a.forward t y,?_⟩
    change a.forward s x = x' at ha
    change A.colour s t x' (a.forward t y) = c
    rw [← ha,a.preserves]
    exact hxy
  · intro y'
    obtain ⟨a,ha⟩ := sort_transitive hh t y y'
    refine ⟨a.forward s x,?_⟩
    change a.forward t y = y' at ha
    change A.colour s t (a.forward s x) y' = c
    rw [← ha,a.preserves]
    exact hxy

theorem orbital_invariant (a : Relabelling A) (x : X s) (y : X t) (h : orbital c x y) :
    orbital c (a.forward s x) (a.forward t y) := by
  change A.colour s t (a.forward s x) (a.forward t y) = c
  rw [a.preserves]
  exact h

theorem left_colourInvariant (hh : (full A).EdgeTransitive) :
    ColourInvariant (A.colour s s) (components (orbital c)) := by
  intro a b d e he
  obtain ⟨g,_,hg⟩ := hh s s (a,b) (d,e) he
  have h₁ : g.forward s a = d := congrArg Prod.fst hg
  have h₂ : g.forward s b = e := congrArg Prod.snd hg
  change Connected (orbital c) a b ↔ Connected (orbital c) d e
  rw [← h₁,← h₂]
  exact (connected_invariant_iff (sortAction A s) (sortAction A t) (orbital_invariant c) g a b).symm

theorem right_colourInvariant (hh : (full A).EdgeTransitive) :
    ColourInvariant (A.colour t t) (components (flip (orbital c))) := by
  intro a b d e he
  obtain ⟨g,_,hg⟩ := hh t t (a,b) (d,e) he
  have h₁ : g.forward t a = d := congrArg Prod.fst hg
  have h₂ : g.forward t b = e := congrArg Prod.snd hg
  change Connected (flip (orbital c)) a b ↔ Connected (flip (orbital c)) d e
  rw [← h₁,← h₂]
  exact (connected_invariant_iff (p := flip (orbital c)) (sortAction A t) (sortAction A s)
    (fun g y x h => orbital_invariant c g x y h) g a b).symm

noncomputable def orbitalEquiv (hh : (full A).EdgeTransitive) (hc : ∃ x y, orbital c x y) :
    Quotient (components (orbital c)) ≃ Quotient (components (flip (orbital c))) :=
  (orbital_total c hh hc).componentEquiv

theorem orbitalEquiv_equivariant (hh : (full A).EdgeTransitive) (hc : ∃ x y, orbital c x y)
    (g : Relabelling A) (q : Quotient (components (orbital c))) :
    orbitalEquiv c hh hc ((leftAction (sortAction A s) (sortAction A t) (orbital_invariant c)).act g q) =
    (rightAction (sortAction A s) (sortAction A t) (orbital_invariant c)).act g (orbitalEquiv c hh hc q) :=
  componentEquiv_equivariant _ _ _ (orbital_total c hh hc) g q

/-- A coarsening of one actual component cut transports to an invariant
    coarsening on the other real sort. -/
theorem orbital_transportCut_invariant (hh : (full A).EdgeTransitive)
    (hc : ∃ x y, orbital c x y) (E : Setoid (X s))
    (hE : Refines (components (orbital c)) E) (hi : ColourInvariant (A.colour s s) E) :
    ColourInvariant (A.colour t t) ((orbital_total c hh hc).transportCut E hE) := by
  intro a b d e he
  obtain ⟨g,_,hg⟩ := hh t t (a,b) (d,e) he
  have h₁ : g.forward t a = d := congrArg Prod.fst hg
  have h₂ : g.forward t b = e := congrArg Prod.snd hg
  have hinv (a : Relabelling A) (x y : X s) (hxy : E.r x y) : E.r (a.forward s x) (a.forward s y) :=
    (hi _ _ _ _ (a.preserves s s x y)).mpr hxy
  let tot := orbital_total c hh hc
  change (tot.transportCut E hE).r a b ↔ (tot.transportCut E hE).r d e
  constructor
  · intro h
    rw [← h₁,← h₂]
    exact transportCut_invariant (sortAction A s) (sortAction A t) (orbital_invariant c) tot E hE hinv g a b h
  · intro h
    rw [← h₁,← h₂] at h
    have h' := transportCut_invariant (sortAction A s) (sortAction A t) (orbital_invariant c) tot E hE hinv g⁻¹ _ _ h
    change (tot.transportCut E hE).r ((sortAction A t).act g⁻¹ ((sortAction A t).act g a))
      ((sortAction A t).act g⁻¹ ((sortAction A t).act g b)) at h'
    simpa only [Action.inv_act] using h'

end Actual
end NspFormalization.BipartiteComponents
