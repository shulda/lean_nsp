import NspFormalization.TransportQuotient
import NspFormalization.TransportWitnessImage

namespace NspFormalization.NativeTransportQuotient
open TransportReturns TransportQuotient TransportWitnessImage DirectedWalks AlternatingWalks
universe u v w
variable {D : Type u} {E : Type v} {G : Type w}
section Operations
variable {ops : Coupled D E}
variable (K : Setoid D) (L : Setoid E)

theorem factors_qOp {V : Type u} (T : Setoid V) {n : Nat} {f : (Fin n → V) → V}
    (hf : ∀ x y, (∀ i, T.r (x i) (y i)) → T.r (f x) (f y)) :
    Factors (Quotient.mk T) f (qOp T f) := fun x => (qOp_mk T hf x).symm

theorem left_image_ops (hK : Preserved (LeftOps ops) K.r) (hL : Preserved (RightOps ops) L.r) :
    LeftOps (ImageOps (Quotient.mk K) (Quotient.mk L) ops) = qOps K (LeftOps ops) := by
  funext n f'
  apply propext
  constructor
  · rintro ⟨g',f,g,hfg,hf,_⟩
    exact ⟨f,⟨g,hfg⟩,factors_unique Quotient.mk_surjective hf (factors_qOp K (hK n f ⟨g,hfg⟩))⟩
  · rintro ⟨f,⟨g,hfg⟩,rfl⟩
    exact ⟨qOp L g,f,g,hfg,factors_qOp K (hK n f ⟨g,hfg⟩),factors_qOp L (hL n g ⟨f,hfg⟩)⟩

theorem right_image_ops (hK : Preserved (LeftOps ops) K.r) (hL : Preserved (RightOps ops) L.r) :
    RightOps (ImageOps (Quotient.mk K) (Quotient.mk L) ops) = qOps L (RightOps ops) := by
  funext n g'
  apply propext
  constructor
  · rintro ⟨f',f,g,hfg,_,hg⟩
    exact ⟨g,⟨f,hfg⟩,factors_unique Quotient.mk_surjective hg (factors_qOp L (hL n g ⟨f,hfg⟩))⟩
  · rintro ⟨g,⟨f,hfg⟩,rfl⟩
    exact ⟨qOp K f,f,g,hfg,factors_qOp K (hK n f ⟨g,hfg⟩),factors_qOp L (hL n g ⟨f,hfg⟩)⟩

/-- Quotient saturation is preserved by the same coupled operations. -/
theorem saturated_preserved {P : D → E → Prop} (hp : CrossPreserved ops P)
    (hK : Preserved (LeftOps ops) K.r) (hL : Preserved (RightOps ops) L.r) :
    CrossPreserved ops (Saturated (Quotient.mk K) (Quotient.mk L) P) := by
  apply saturation_preserved hp
  intro n f g hfg
  exact ⟨qOp K f,qOp L g,factors_qOp K (hK n f ⟨g,hfg⟩),factors_qOp L (hL n g ⟨f,hfg⟩)⟩

end Operations

/-- Original action inputs, without the quotient maximality assumption. -/
structure StateInputs (act : G → D → D) (s : D → Bool) : Prop where
  state_move : ∀ g x, s (act g x) = s x
  trans : ∀ x y, s x = s y → ∃ g, act g x = y
  recur : ∀ x y, s x = s y → ∃ n, Directed (PairOrbit act x y) y n x
  onto : Function.Surjective s

section Native
variable {actD : G → D → D} {actE : G → E → E} {ops : Coupled D E}
variable {s : D → Bool} {t : E → Bool}
local notation "KD" => largest actD (LeftOps ops) s
local notation "KE" => largest actE (RightOps ops) t
local notation "pD" => Quotient.mk KD
local notation "pE" => Quotient.mk KE
local notation "aD" => qAction KD largest_invariant
local notation "aE" => qAction KE largest_invariant
local notation "sD" => qState KD largest_same_state
local notation "sE" => qState KE largest_same_state

/-- Transport on the actual largest eligible quotients. The original
    action, coupled operations, and cross witnesses are the only inputs. -/
theorem transport_native {P : D → E → Prop} {Q : E → D → Prop}
    (d : StateInputs actD s) (e : StateInputs actE t)
    (hpInv : ∀ g x y, P x y → P (actD g x) (actE g y))
    (hqInv : ∀ g x y, Q x y → Q (actE g x) (actD g y))
    (hpPres : CrossPreserved ops P) (hqPres : CrossPreserved (fun n g f => ops n f g) Q)
    (hpNo : ∀ x y, P x y → s x = false → t y = false)
    (hqNo : ∀ x y, Q x y → t x = false → s y = false)
    (hpBranches : ∀ b : Bool, ∃ x y, P x y ∧ s x = b ∧ t y = b)
    (hqBranches : ∀ b : Bool, ∃ x y, Q x y ∧ t x = b ∧ s y = b) :
    ∃ (f : Quotient KD ≃ Quotient KE) (g : Quotient KE ≃ Quotient KD),
      (∀ a b, CrossStraight sD sE (Image pD pE P) a b ↔ f a = b) ∧
      (∀ a b, CrossStraight sE sD (Image pE pD Q) a b ↔ g a = b) ∧
      (∀ h a, f (aD h a) = aE h (f a)) ∧ (∀ h a, g (aE h a) = aD h (g a)) := by
  have d' := return_inputs (ops := LeftOps ops) d.state_move d.trans d.recur d.onto
  have e' := return_inputs (ops := RightOps ops) e.state_move e.trans e.recur e.onto
  rw [← left_image_ops KD KE largest_preserved largest_preserved] at d'
  rw [← right_image_ops KD KE largest_preserved largest_preserved] at e'
  exact transport_image (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) d' e'
    hpInv hqInv hpPres hqPres hpNo hqNo hpBranches hqBranches

/-- A matched pair of actual classes has exactly the same stabilizer in
    the original action, expressed without choosing quotient representatives. -/
theorem matched_stabilizer (f : Quotient KD ≃ Quotient KE)
    (equiv : ∀ h a, f (aD h a) = aE h (f a)) {x : D} {y : E}
    (match_eq : f (pD x) = pE y) (h : G) :
    (KD).r (actD h x) x ↔ (KE).r (actE h y) y := by
  constructor
  · intro hx
    have he := congrArg f (Quotient.sound hx)
    change f (aD h (pD x)) = f (pD x) at he
    rw [equiv,match_eq] at he
    exact Quotient.exact he
  · intro hy
    apply Quotient.exact
    apply f.injective
    change f (aD h (pD x)) = f (pD x)
    rw [equiv,match_eq]
    exact Quotient.sound hy

/-- Read the two quotient graphs directly on original sites: their straight
    saturated witnesses identify the class stabilizers. -/
theorem transport_original {P : D → E → Prop} {Q : E → D → Prop}
    (d : StateInputs actD s) (e : StateInputs actE t)
    (hpInv : ∀ g x y, P x y → P (actD g x) (actE g y))
    (hqInv : ∀ g x y, Q x y → Q (actE g x) (actD g y))
    (hpPres : CrossPreserved ops P) (hqPres : CrossPreserved (fun n g f => ops n f g) Q)
    (hpNo : ∀ x y, P x y → s x = false → t y = false)
    (hqNo : ∀ x y, Q x y → t x = false → s y = false)
    (hpBranches : ∀ b : Bool, ∃ x y, P x y ∧ s x = b ∧ t y = b)
    (hqBranches : ∀ b : Bool, ∃ x y, Q x y ∧ t x = b ∧ s y = b) :
    ∃ (f : Quotient KD ≃ Quotient KE) (g : Quotient KE ≃ Quotient KD),
      (∀ x y, CrossStraight s t (Saturated pD pE P) x y ↔ f (pD x) = pE y) ∧
      (∀ x y, CrossStraight t s (Saturated pE pD Q) x y ↔ g (pE x) = pD y) ∧
      (∀ h a, f (aD h a) = aE h (f a)) ∧ (∀ h a, g (aE h a) = aD h (g a)) ∧
      (∀ x y, CrossStraight s t (Saturated pD pE P) x y → ∀ h, (KD).r (actD h x) x ↔ (KE).r (actE h y) y) ∧
      (∀ x y, CrossStraight t s (Saturated pE pD Q) x y → ∀ h, (KE).r (actE h x) x ↔ (KD).r (actD h y) y) := by
  obtain ⟨f,g,hf,hg,ef,eg⟩ := transport_native d e hpInv hqInv hpPres hqPres hpNo hqNo hpBranches hqBranches
  have hP (x : D) (y : E) : CrossStraight s t (Saturated pD pE P) x y ↔ f (pD x) = pE y := by
    rw [← hf]
    change Saturated pD pE P x y ∧ s x = t y ↔ Image pD pE P (pD x) (pE y) ∧ s x = t y
    rw [image_saturation]
  have hQ (x : E) (y : D) : CrossStraight t s (Saturated pE pD Q) x y ↔ g (pE x) = pD y := by
    rw [← hg]
    change Saturated pE pD Q x y ∧ t x = s y ↔ Image pE pD Q (pE x) (pD y) ∧ t x = s y
    rw [image_saturation]
  refine ⟨f,g,hP,hQ,ef,eg,fun x y h a => matched_stabilizer f ef ((hP x y).mp h) a,?_⟩
  intro x y h a
  have he := (hQ x y).mp h
  constructor
  · intro hx
    have hh := congrArg g (Quotient.sound hx)
    change g (aE a (pE x)) = g (pE x) at hh
    rw [eg,he] at hh
    exact Quotient.exact hh
  · intro hy
    apply Quotient.exact
    apply g.injective
    change g (aE a (pE x)) = g (pE x)
    rw [eg,he]
    exact Quotient.sound hy

end Native
end NspFormalization.NativeTransportQuotient
