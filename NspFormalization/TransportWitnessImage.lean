import NspFormalization.TransportReturns

namespace NspFormalization.TransportWitnessImage
open TransportReturns
universe u v w t z
variable {D : Type u} {E : Type v} {D' : Type w} {E' : Type t} {G : Type z}

abbrev Coupled (D : Type u) (E : Type v) :=
  ∀ n : Nat, ((Fin n → D) → D) → ((Fin n → E) → E) → Prop

def Image (p : D → D') (q : E → E') (P : D → E → Prop) (a : D') (b : E') : Prop :=
  ∃ x y, P x y ∧ p x = a ∧ q y = b

def Saturated (p : D → D') (q : E → E') (P : D → E → Prop) (a : D) (b : E) : Prop :=
  ∃ x y, p x = p a ∧ P x y ∧ q y = q b

theorem image_saturation (p : D → D') (q : E → E') (P : D → E → Prop) (a : D) (b : E) :
    Image p q P (p a) (q b) ↔ Saturated p q P a b := by
  constructor
  · rintro ⟨x,y,h,hx,hy⟩
    exact ⟨x,y,hx,h,hy⟩
  · rintro ⟨x,y,hx,h,hy⟩
    exact ⟨x,y,h,hx,hy⟩

theorem saturation_contains (p : D → D') (q : E → E') {P : D → E → Prop} {a : D} {b : E}
    (h : P a b) : Saturated p q P a b := ⟨a,b,rfl,h,rfl⟩

theorem saturation_congr {p : D → D'} {q : E → E'} {P : D → E → Prop} {a a' : D} {b b' : E}
    (ha : p a = p a') (hb : q b = q b') : Saturated p q P a b ↔ Saturated p q P a' b' := by
  rw [← image_saturation,← image_saturation,ha,hb]

def Factors {n : Nat} (p : D → D') (f : (Fin n → D) → D) (f' : (Fin n → D') → D') : Prop :=
  ∀ x, p (f x) = f' (fun i => p (x i))

def ImageOps (p : D → D') (q : E → E') (ops : Coupled D E) : Coupled D' E' :=
  fun n f' g' => ∃ f g, ops n f g ∧ Factors p f f' ∧ Factors q g g'

theorem factors_unique {p : D → D'} (hp : Function.Surjective p) {n : Nat} {f : (Fin n → D) → D}
    {f' g' : (Fin n → D') → D'} (hf : Factors p f f') (hg : Factors p f g') : f' = g' := by
  classical
  funext x
  let r (i : Fin n) := Classical.choose (hp (x i))
  have he : (fun i => p (r i)) = x := funext fun i => Classical.choose_spec (hp (x i))
  rw [← he,← hf,← hg]

variable {p : D → D'} {q : E → E'} {P : D → E → Prop} {ops : Coupled D E}

theorem image_preserved (hP : CrossPreserved ops P) : CrossPreserved (ImageOps p q ops) (Image p q P) := by
  classical
  rintro n f' g' ⟨f,g,hfg,hf,hg⟩ a b h
  let x (i : Fin n) := Classical.choose (h i)
  let y (i : Fin n) := Classical.choose (Classical.choose_spec (h i))
  have hs (i : Fin n) : P (x i) (y i) ∧ p (x i) = a i ∧ q (y i) = b i :=
    Classical.choose_spec (Classical.choose_spec (h i))
  have ha : (fun i => p (x i)) = a := funext fun i => (hs i).2.1
  have hb : (fun i => q (y i)) = b := funext fun i => (hs i).2.2
  refine ⟨f x,g y,hP n f g hfg x y (fun i => (hs i).1),?_ ,?_⟩
  · rw [hf,ha]
  · rw [hg,hb]

theorem saturation_preserved (hP : CrossPreserved ops P)
    (compatible : ∀ n f g, ops n f g → ∃ f' g', Factors p f f' ∧ Factors q g g') :
    CrossPreserved ops (Saturated p q P) := by
  intro n f g hfg a b h
  obtain ⟨f',g',hf,hg⟩ := compatible n f g hfg
  apply (image_saturation p q P _ _).mp
  rw [hf,hg]
  exact image_preserved hP n f' g' ⟨f,g,hfg,hf,hg⟩ _ _ (fun i => (image_saturation p q P _ _).mpr (h i))

theorem image_invariant {actD : G → D → D} {actE : G → E → E}
    {actD' : G → D' → D'} {actE' : G → E' → E'}
    (ep : ∀ g x, p (actD g x) = actD' g (p x)) (eq : ∀ g y, q (actE g y) = actE' g (q y))
    (hP : ∀ g x y, P x y → P (actD g x) (actE g y)) :
    ∀ g a b, Image p q P a b → Image p q P (actD' g a) (actE' g b) := by
  rintro g a b ⟨x,y,h,hx,hy⟩
  exact ⟨actD g x,actE g y,hP g x y h,(ep g x).trans (congrArg (actD' g) hx),
    (eq g y).trans (congrArg (actE' g) hy)⟩

theorem saturation_invariant {actD : G → D → D} {actE : G → E → E}
    {actD' : G → D' → D'} {actE' : G → E' → E'}
    (ep : ∀ g x, p (actD g x) = actD' g (p x)) (eq : ∀ g y, q (actE g y) = actE' g (q y))
    (hP : ∀ g x y, P x y → P (actD g x) (actE g y)) :
    ∀ g a b, Saturated p q P a b → Saturated p q P (actD g a) (actE g b) := by
  intro g a b h
  apply (image_saturation p q P _ _).mp
  rw [ep,eq]
  exact image_invariant ep eq hP g _ _ ((image_saturation p q P _ _).mpr h)

theorem image_no01 {s : D → Bool} {t : E → Bool} {s' : D' → Bool} {t' : E' → Bool}
    (hs : ∀ x, s' (p x) = s x) (ht : ∀ y, t' (q y) = t y)
    (hP : ∀ x y, P x y → s x = false → t y = false) :
    ∀ a b, Image p q P a b → s' a = false → t' b = false := by
  rintro a b ⟨x,y,h,rfl,rfl⟩ hfalse
  rw [hs] at hfalse
  rw [ht]
  exact hP x y h hfalse

theorem image_branches {s : D → Bool} {t : E → Bool} {s' : D' → Bool} {t' : E' → Bool}
    (hs : ∀ x, s' (p x) = s x) (ht : ∀ y, t' (q y) = t y)
    (hP : ∀ b : Bool, ∃ x y, P x y ∧ s x = b ∧ t y = b) :
    ∀ b : Bool, ∃ a c, Image p q P a c ∧ s' a = b ∧ t' c = b := by
  intro b
  obtain ⟨x,y,h,hx,hy⟩ := hP b
  exact ⟨p x,q y,⟨x,y,h,rfl,rfl⟩,(hs x).trans hx,(ht y).trans hy⟩

theorem imageOps_swap (p : D → D') (q : E → E') (ops : Coupled D E) :
    ImageOps q p (fun n g f => ops n f g) = (fun n g f => ImageOps p q ops n f g) := by
  funext n g f
  apply propext
  constructor
  · rintro ⟨b,a,h,ha,hb⟩
    exact ⟨a,b,h,hb,ha⟩
  · rintro ⟨a,b,h,ha,hb⟩
    exact ⟨b,a,h,hb,ha⟩

/-- The two projected witnesses use one and the same admitted pair of
    operations. Both straight branches become equivariant bijections. -/
theorem transport_image {s : D → Bool} {t : E → Bool} {s' : D' → Bool} {t' : E' → Bool}
    {Q : E → D → Prop} {actD : G → D → D} {actE : G → E → E}
    {actD' : G → D' → D'} {actE' : G → E' → E'}
    (ep : ∀ g x, p (actD g x) = actD' g (p x)) (eq : ∀ g y, q (actE g y) = actE' g (q y))
    (hs : ∀ x, s' (p x) = s x) (ht : ∀ y, t' (q y) = t y)
    (d : ReturnInputs actD' (LeftOps (ImageOps p q ops)) s')
    (e : ReturnInputs actE' (RightOps (ImageOps p q ops)) t')
    (hpInv : ∀ g x y, P x y → P (actD g x) (actE g y))
    (hqInv : ∀ g x y, Q x y → Q (actE g x) (actD g y))
    (hpPres : CrossPreserved ops P) (hqPres : CrossPreserved (fun n g f => ops n f g) Q)
    (hpNo : ∀ x y, P x y → s x = false → t y = false)
    (hqNo : ∀ x y, Q x y → t x = false → s y = false)
    (hpBranches : ∀ b : Bool, ∃ x y, P x y ∧ s x = b ∧ t y = b)
    (hqBranches : ∀ b : Bool, ∃ x y, Q x y ∧ t x = b ∧ s y = b) :
    ∃ (f : D' ≃ E') (g : E' ≃ D'),
      (∀ a b, CrossStraight s' t' (Image p q P) a b ↔ f a = b) ∧
      (∀ a b, CrossStraight t' s' (Image q p Q) a b ↔ g a = b) ∧
      (∀ h a, f (actD' h a) = actE' h (f a)) ∧ (∀ h a, g (actE' h a) = actD' h (g a)) := by
  have hq : CrossPreserved (fun n g f => ImageOps p q ops n f g) (Image q p Q) := by
    rw [← imageOps_swap]
    exact image_preserved hqPres
  exact transport d e (image_invariant ep eq hpInv) (image_invariant eq ep hqInv)
    (image_preserved hpPres) hq (image_no01 hs ht hpNo) (image_no01 ht hs hqNo)
    (image_branches hs ht hpBranches) (image_branches ht hs hqBranches)

end NspFormalization.TransportWitnessImage
