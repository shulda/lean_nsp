import NspFormalization.FinitaryImplications
import NspFormalization.NativeTransportQuotient

namespace NspFormalization.FinitarySiteTransport

open BinaryExtraction RelativeOperations FinitaryImplications
open TransportReturns TransportQuotient NativeTransportQuotient TransportWitnessImage
open DirectedWalks AlternatingWalks
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

abbrev Domain (p : Word A) := {e : BinaryExtraction.Edge X p.s p.t // colour A e = p.first ∨ colour A e = p.second}

noncomputable def state {p : Word A} (e : Domain p) : Bool := by
  classical
  exact decide (colour A e.val = p.second)

theorem state_true {p : Word A} (e : Domain p) : state e = true ↔ colour A e.val = p.second := by
  classical
  simp [state]

theorem state_false {p : Word A} (e : Domain p) : state e = false ↔ colour A e.val = p.first := by
  classical
  rcases e.property with h | h <;> simp [state,h,p.distinct,Ne.symm p.distinct]

theorem state_eq {p : Word A} (e d : Domain p) : state e = state d ↔ colour A e.val = colour A d.val := by
  constructor
  · intro h
    cases he : state e
    · exact ((state_false e).mp he).trans ((state_false d).mp (h.symm.trans he)).symm
    · exact ((state_true e).mp he).trans ((state_true d).mp (h.symm.trans he)).symm
  · intro h
    classical
    simp only [state,h]

variable (K : AmbientClone A)
abbrev Action := {a : Relabelling A // K.action a}

def act (p : Word A) (a : Action K) (e : Domain p) : Domain p :=
  ⟨mapEdge a.val e.val, by simpa only [colour_mapEdge] using e.property⟩

theorem act_state (p : Word A) (a : Action K) (e : Domain p) : state (act K p a e) = state e :=
  (state_eq _ _).mpr (colour_mapEdge a.val e.val)

/-- The actual restriction of one allowed sorted operation to a two-colour
    site domain. -/
def op (p : Word A) {n : Nat} (f : Operation X n) (hf : K.allowed n f) (xs : Fin n → Domain p) : Domain p :=
  ⟨edgeOp f (fun i => (xs i).val),by
    obtain ⟨i,hi⟩ := edgeOp_colour (K.preserves n f hf) (fun i => (xs i).val)
    rw [hi]; exact (xs i).property⟩

def ops (p : Word A) : OpFamily (Domain p) := fun n f => ∃ h : Operation X n, ∃ hh : K.allowed n h, f = op K p h hh

/-- Both sides use exactly the same ambient operation, not two unrelated
    operations with independently selected Boolean effects. -/
def coupled (p q : Word A) (n : Nat) (f : (Fin n → Domain p) → Domain p) (g : (Fin n → Domain q) → Domain q) : Prop :=
  ∃ h : Operation X n, ∃ hh : K.allowed n h, f = op K p h hh ∧ g = op K q h hh

theorem left_ops (p q : Word A) : LeftOps (coupled K p q) = ops K p := by
  funext n f
  apply propext
  constructor
  · rintro ⟨g,h,hh,hf,_⟩; exact ⟨h,hh,hf⟩
  · rintro ⟨h,hh,rfl⟩; exact ⟨op K q h hh,h,hh,rfl,rfl⟩

theorem right_ops (p q : Word A) : RightOps (coupled K p q) = ops K q := by
  funext n g
  apply propext
  constructor
  · rintro ⟨f,h,hh,_,hg⟩; exact ⟨h,hh,hg⟩
  · rintro ⟨h,hh,rfl⟩; exact ⟨op K p h hh,h,hh,rfl,rfl⟩

/-- Recurrence on actual real or chart edge orbitals, using the permitted
    action, before restricting to the two-state subtype. -/
def Recurrent (p : Word A) : Prop :=
  ∀ x y : Domain p, state x = state y →
    ∃ n, Directed (PairOrbit (fun a : Action K => mapEdge a.val) x.val y.val) y.val n x.val

private theorem lift_walk {p : Word A} (a b : Domain p) {x y : BinaryExtraction.Edge X p.s p.t} {n : Nat}
    (h : Directed (PairOrbit (fun g : Action K => mapEdge g.val) a.val b.val) x n y)
    (hx : colour A x = p.first ∨ colour A x = p.second) :
    ∃ hy : colour A y = p.first ∨ colour A y = p.second,
      Directed (PairOrbit (act K p) a b) ⟨x,hx⟩ n ⟨y,hy⟩ := by
  induction h with
  | nil _ => exact ⟨hx,.nil _⟩
  | @cons x z y n hed _ ih =>
    obtain ⟨g,hx',hz'⟩ := hed
    have hz : colour A z = p.first ∨ colour A z = p.second := by
      rw [← hz',colour_mapEdge]; exact b.property
    obtain ⟨hy,hw⟩ := ih hz
    have hstep : PairOrbit (act K p) a b ⟨x,hx⟩ ⟨z,hz⟩ :=
      ⟨g,Subtype.ext hx',Subtype.ext hz'⟩
    exact ⟨hy,.cons hstep hw⟩

theorem state_inputs (p : Word A) (ht : (binary K).EdgeTransitive) (hp : Nonempty (Test p))
    (hr : Recurrent K p) : StateInputs (act K p) (state (p := p)) := by
  constructor
  · exact act_state K p
  · intro x y he
    obtain ⟨a,ha,hmap⟩ := ht p.s p.t x.val y.val ((state_eq _ _).mp he)
    exact ⟨⟨a,ha⟩,Subtype.ext hmap⟩
  · intro x y he
    obtain ⟨n,hw⟩ := hr x y he
    obtain ⟨_,h⟩ := lift_walk K x y hw y.property
    exact ⟨n,h⟩
  · obtain ⟨t⟩ := hp
    intro b
    cases b
    · exact ⟨⟨t.first,Or.inl t.first_colour⟩,(state_false _).mpr t.first_colour⟩
    · exact ⟨⟨t.second,Or.inr t.second_colour⟩,(state_true _).mpr t.second_colour⟩

variable {K}

def rel {p q : Word A} (W : FinitaryImplications.Witness K p q) (e : Domain p) (d : Domain q) : Prop := W.rel e.val d.val

theorem rel_invariant {p q : Word A} (W : FinitaryImplications.Witness K p q) :
    ∀ a e d, rel W e d → rel W (act K p a e) (act K q a d) :=
  fun a e d h => W.invariant a.val a.property e.val d.val h

theorem rel_preserved {p q : Word A} (W : FinitaryImplications.Witness K p q) :
    CrossPreserved (coupled K p q) (rel W) := by
  rintro n f g ⟨h,hh,rfl,rfl⟩ xs ys hxy
  exact W.preserved n h hh (fun i => (xs i).val) (fun i => (ys i).val) hxy

theorem rel_no01 {p q : Word A} (W : FinitaryImplications.Witness K p q) :
    ∀ e d, rel W e d → state e = false → state d = false := by
  intro e d h he
  exact (state_false d).mpr (d.property.resolve_right (W.forbidden _ _ h ((state_false e).mp he)))

theorem rel_branches {p q : Word A} (W : FinitaryImplications.Witness K p q) :
    ∀ b : Bool, ∃ e d, rel W e d ∧ state e = b ∧ state d = b := by
  intro b
  cases b
  · obtain ⟨e,d,h,he,hd⟩ := W.first_corner
    exact ⟨⟨e,Or.inl he⟩,⟨d,Or.inl hd⟩,h,(state_false _).mpr he,(state_false _).mpr hd⟩
  · obtain ⟨e,d,h,he,hd⟩ := W.second_corner
    exact ⟨⟨e,Or.inr he⟩,⟨d,Or.inr hd⟩,h,(state_true _).mpr he,(state_true _).mpr hd⟩

noncomputable def kernel (K : AmbientClone A) (p : Word A) : Setoid (Domain p) := largest (act K p) (ops K p) state

/-- Actual quotient graphs, equivariance and equality of matched stabilizers. -/
def Conclusion {p q : Word A} (W : FinitaryImplications.Witness K p q) (V : FinitaryImplications.Witness K q p) : Prop :=
    ∃ (f : Quotient (kernel K p) ≃ Quotient (kernel K q)) (g : Quotient (kernel K q) ≃ Quotient (kernel K p)),
      (∀ e d, CrossStraight state state (Saturated (Quotient.mk (kernel K p)) (Quotient.mk (kernel K q)) (rel W)) e d ↔
        f (Quotient.mk (kernel K p) e) = Quotient.mk (kernel K q) d) ∧
      (∀ d e, CrossStraight state state (Saturated (Quotient.mk (kernel K q)) (Quotient.mk (kernel K p)) (rel V)) d e ↔
        g (Quotient.mk (kernel K q) d) = Quotient.mk (kernel K p) e) ∧
      (∀ a x, f (qAction (kernel K p) largest_invariant a x) = qAction (kernel K q) largest_invariant a (f x)) ∧
      (∀ a x, g (qAction (kernel K q) largest_invariant a x) = qAction (kernel K p) largest_invariant a (g x)) ∧
      (∀ e d, CrossStraight state state (Saturated (Quotient.mk (kernel K p)) (Quotient.mk (kernel K q)) (rel W)) e d →
        ∀ a, (kernel K p).r (act K p a e) e ↔ (kernel K q).r (act K q a d) d) ∧
      (∀ d e, CrossStraight state state (Saturated (Quotient.mk (kernel K q)) (Quotient.mk (kernel K p)) (rel V)) d e →
        ∀ a, (kernel K q).r (act K q a d) d ↔ (kernel K p).r (act K p a e) e)

/-- Transport on the actual largest invariant congruence of each of the
    two presentations. -/
theorem transport {p q : Word A} (W : FinitaryImplications.Witness K p q) (V : FinitaryImplications.Witness K q p)
    (ht : (binary K).EdgeTransitive) (hp : Nonempty (Test p)) (hq : Nonempty (Test q))
    (hrp : Recurrent K p) (hrq : Recurrent K q) : Conclusion W V := by
  have hswap : (fun n g f => coupled K p q n f g) = coupled K q p := by
    funext n g f
    apply propext
    constructor <;> rintro ⟨h,hh,hf,hg⟩ <;> exact ⟨h,hh,hg,hf⟩
  have hv := rel_preserved V
  rw [← hswap] at hv
  have h := transport_original (ops := coupled K p q) (state_inputs K p ht hp hrp) (state_inputs K q ht hq hrq)
    (rel_invariant W) (rel_invariant V) (rel_preserved W) hv (rel_no01 W) (rel_no01 V)
    (rel_branches W) (rel_branches V)
  rw [left_ops K p q,right_ops K p q] at h
  exact h

theorem recurrent_opposite (p : Word A) (hr : Recurrent K p) : Recurrent K (opposite p) := by
  intro x y he
  let x' : Domain p := ⟨x.val,x.property.symm⟩
  let y' : Domain p := ⟨y.val,y.property.symm⟩
  have hcol : colour A x'.val = colour A y'.val := (state_eq x y).mp he
  exact hr x' y' ((state_eq x' y').mpr hcol)

/-- Rigidity supplies actual opposite finitary witnesses before quotienting.
    No binary-only preserved relation or separate operation choice is used. -/
theorem rigid_transport (hcompact : (binary K).ChoiceCompact) (ht : (binary K).EdgeTransitive)
    (p : Word A) (hp : Nonempty (Test p)) (hr : Recurrent K p)
    (hrigid : ∀ f, K.allowed 2 f →
      (∀ q : Word A, ∃ r : Fin 2, ∀ t : Test q, t.chooses f r) →
      ¬ ((∀ t : Test p, t.chooses f 0) ∧ (∀ t : Test (opposite p), t.chooses f 1)) ∧
      ¬ ((∀ t : Test p, t.chooses f 1) ∧ (∀ t : Test (opposite p), t.chooses f 0))) :
    ∃ W : FinitaryImplications.Witness K p (opposite p), ∃ V : FinitaryImplications.Witness K (opposite p) p,
      Conclusion W V := by
  obtain ⟨⟨W⟩,⟨V⟩⟩ := rigid_opposite K hcompact ht p hp hrigid
  exact ⟨W,V,transport W V ht hp (opposite_actual hp) hr (recurrent_opposite p hr)⟩

end NspFormalization.FinitarySiteTransport
