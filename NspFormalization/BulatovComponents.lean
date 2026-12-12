import NspFormalization.BulatovPairTerms
import NspFormalization.TransportReturns

namespace NspFormalization.BulatovComponents

open BulatovPairTerms DirectedWalks
open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3)
open TransportReturns (Reach)

universe u v i

variable {A : Type u} {B : Type v}

/-- Bulatov's binary selector and ternary operation for affine pairs. -/
def select (w : A → A → A → A) (a b : A) : A := selectionTerm.eval w ![a,b]

def minority (w : A → A → A → A) (a b c : A) : A := minorityTerm.eval w ![a,b,c]

/-- On a scalar pair this says that the step follows the semilattice
    orientation or that the pair is affine. A product can mix the modes. -/
def Step (w : A → A → A → A) (a b : A) : Prop := select w b a = b

/-- These identities suffice for component projection and rectangle closure.
    They also hold on products, whose operations need not be conservative. -/
structure Laws (w : A → A → A → A) : Prop where
  idem : ∀ a, w a a a = a
  select_step : ∀ a b, Step w a (select w b a)
  select_absorb : ∀ a b, select w a (select w a b) = select w a b
  minority_step : ∀ {a b}, Step w a b → minority w a a b = b ∧ minority w b a a = b

theorem laws_of_wnu {w : A → A → A → A} (hc : Term.Conservative w) (hw : WNU3 w) : Laws w := by
  have idem (a : A) := (hw a a).1
  have same (a : A) : select w a a = a := by
    simp [select,selectionTerm,Term.eval,idem]
  have table (a b : A) : Step w a (select w b a) ∧
      select w a (select w a b) = select w a b ∧
      (Step w a b → minority w a a b = b ∧ minority w b a a = b) := by
    obtain ⟨kind,_,_,hm,hs⟩ := normalized_on_pair hc hw a b
    have ab : select w a b = pairValue a b (selectionBehaviour kind ![false,true]) := by
      simpa [select,selectionTerm,Term.eval,pairValue] using hs ![false,true]
    have ba : select w b a = pairValue a b (selectionBehaviour kind ![true,false]) := by
      simpa [select,selectionTerm,Term.eval,pairValue] using hs ![true,false]
    have aab : minority w a a b = pairValue a b (minorityBehaviour kind ![false,false,true]) := by
      simpa [minority,minorityTerm,Term.eval,pairValue] using hm ![false,false,true]
    have baa : minority w b a a = pairValue a b (minorityBehaviour kind ![true,false,false]) := by
      simpa [minority,minorityTerm,Term.eval,pairValue] using hm ![true,false,false]
    cases kind <;> simp [selectionBehaviour,binaryBehaviour,minorityBehaviour,pairValue,pairOp] at ab ba aab baa
    all_goals simp [Step,ab,ba,aab,baa,same]
  exact ⟨idem,fun a b => (table a b).1,fun a b => (table a b).2.1,fun {a b} => (table a b).2.2⟩

private theorem select_map {w : A → A → A → A} {w' : B → B → B → B}
    (e : A → B) (he : ∀ a b c, e (w a b c) = w' (e a) (e b) (e c)) (a b : A) :
    e (select w a b) = select w' (e a) (e b) := he a b b

private theorem minority_map {w : A → A → A → A} {w' : B → B → B → B}
    (e : A → B) (he : ∀ a b c, e (w a b c) = w' (e a) (e b) (e c)) (a b c : A) :
    e (minority w a b c) = minority w' (e a) (e b) (e c) := by
  change e (w a a (w a b c)) = w' (e a) (e a) (w' (e a) (e b) (e c))
  rw [he,he]

theorem Laws.of_injective {w : A → A → A → A} {w' : B → B → B → B}
    (h : Laws w') (e : A → B) (hinj : Function.Injective e)
    (he : ∀ a b c, e (w a b c) = w' (e a) (e b) (e c)) : Laws w := by
  have hp := select_map e he
  have hm := minority_map e he
  refine ⟨fun a => hinj ((he a a a).trans (h.idem (e a))),?_,?_,?_⟩
  · intro a b
    apply hinj
    simp only [hp]
    exact h.select_step (e a) (e b)
  · intro a b
    apply hinj
    simp only [hp]
    exact h.select_absorb (e a) (e b)
  · intro a b hab
    have hab' : Step w' (e a) (e b) := (hp b a).symm.trans (congrArg e hab)
    exact ⟨hinj ((hm a a b).trans (h.minority_step hab').1),
      hinj ((hm b a a).trans (h.minority_step hab').2)⟩

/-- The identities pass to the actual sorted tuple operation. -/
theorem Laws.pi {I : Type i} {D : I → Type u} {ws : ∀ j, D j → D j → D j → D j}
    (h : ∀ j, Laws (ws j)) : Laws (fun a b c j => ws j (a j) (b j) (c j)) := by
  let w (a b c : ∀ j, D j) j := ws j (a j) (b j) (c j)
  have hp (j : I) := select_map (w := w) (w' := ws j) (fun a => a j) (fun _ _ _ => rfl)
  have hm (j : I) := minority_map (w := w) (w' := ws j) (fun a => a j) (fun _ _ _ => rfl)
  change Laws w
  refine ⟨fun a => funext (fun j => (h j).idem (a j)),?_,?_,?_⟩
  · intro a b
    funext j
    simp only [hp]
    exact (h j).select_step (a j) (b j)
  · intro a b
    funext j
    simp only [hp]
    exact (h j).select_absorb (a j) (b j)
  · intro a b hab
    have edge (j : I) : Step (ws j) (a j) (b j) := by
      change select (ws j) (b j) (a j) = b j
      rw [← hp j b a]
      exact congrFun hab j
    exact ⟨funext (fun j => (hm j a a b).trans ((h j).minority_step (edge j)).1),
      funext (fun j => (hm j b a a).trans ((h j).minority_step (edge j)).2)⟩

def Closed (w : A → A → A → A) (C : Set A) : Prop :=
  ∀ ⦃a b c⦄, a ∈ C → b ∈ C → c ∈ C → w a b c ∈ C

theorem Closed.term {w : A → A → A → A} {C : Set A} (h : Closed w C)
    {n : Nat} (t : Term n) (x : Fin n → A) (hx : ∀ i, x i ∈ C) : t.eval w x ∈ C := by
  induction t with
  | var i => exact hx i
  | app a b c ha hb hc => exact h ha hb hc

def restrictOp {w : A → A → A → A} {C : Set A} (h : Closed w C) (a b c : C) : C :=
  ⟨w a b c,h a.property b.property c.property⟩

theorem Laws.restrict {w : A → A → A → A} (h : Laws w) {C : Set A} (hC : Closed w C) :
    Laws (restrictOp hC) := h.of_injective Subtype.val Subtype.val_injective (fun _ _ _ => rfl)

@[simp] theorem step_restrict {w : A → A → A → A} {C : Set A} (hC : Closed w C) (a b : C) :
    Step (restrictOp hC) a b ↔ Step w a.val b.val := by
  have h := select_map (w := restrictOp hC) (w' := w) Subtype.val (fun _ _ _ => rfl) b a
  exact ⟨fun hs => h.symm.trans (congrArg Subtype.val hs),fun hs => Subtype.ext (h.trans hs)⟩

def Compatible (f : A → A → A → A) (g : B → B → B → B) (R : A → B → Prop) : Prop :=
  ∀ ⦃a b c x y z⦄, R a x → R b y → R c z → R (f a b c) (g x y z)

theorem Compatible.select {f : A → A → A → A} {g : B → B → B → B} {R : A → B → Prop}
    (h : Compatible f g R) {a b : A} {x y : B} (ha : R a x) (hb : R b y) :
    R (select f a b) (select g x y) := h ha hb hb

theorem Compatible.minority {f : A → A → A → A} {g : B → B → B → B} {R : A → B → Prop}
    (h : Compatible f g R) {a b c : A} {x y z : B} (ha : R a x) (hb : R b y) (hc : R c z) :
    R (minority f a b c) (minority g x y z) := h ha ha (h ha hb hc)

theorem Compatible.swap {f : A → A → A → A} {g : B → B → B → B} {R : A → B → Prop}
    (h : Compatible f g R) : Compatible g f (fun b a => R a b) := by
  intro _ _ _ _ _ _ ha hb hc
  exact h ha hb hc

structure IsTerminalComponent (w : A → A → A → A) (C : Set A) : Prop where
  nonempty : C.Nonempty
  connected : ∀ ⦃a b⦄, a ∈ C → b ∈ C → Reach (Step w) a b
  forward_closed : ∀ ⦃a b⦄, a ∈ C → Step w a b → b ∈ C

section Rectangles

variable {f : A → A → A → A} {g : B → B → B → B} {R : A → B → Prop}
variable {C : Set A} {D : Set B}

/-- A forward-closed component on the right makes its preimage forward
    closed on the left. The selector uses a new left witness while staying
    inside the right component. -/
theorem preimage_step (hg : Laws g) (hR : Compatible f g R) (hD : IsTerminalComponent g D)
    (hleft : ∀ a, ∃ b, R a b) {a a' : A} (ha : ∃ b ∈ D, R a b) (he : Step f a a') :
    ∃ b ∈ D, R a' b := by
  obtain ⟨b,hb,hab⟩ := ha
  obtain ⟨b',hab'⟩ := hleft a'
  exact ⟨select g b' b,hD.forward_closed hb (hg.select_step b b'),he ▸ hR.select hab' hab⟩

private theorem left_projection (hg : Laws g) (hR : Compatible f g R)
    (hleft : ∀ a, ∃ b, R a b) (hC : IsTerminalComponent f C) (hD : IsTerminalComponent g D)
    (hmeet : ∃ a ∈ C, ∃ b ∈ D, R a b) : ∀ a ∈ C, ∃ b ∈ D, R a b := by
  obtain ⟨u,hu,hrow⟩ := hmeet
  intro a ha
  obtain ⟨n,hw⟩ := hC.connected hu ha
  clear hu ha
  induction hw with
  | nil => exact hrow
  | cons he _ ih => exact ih (preimage_step hg hR hD hleft hrow he)

/-- Bulatov's component projection lemma. A nonempty rectangle restriction
    still projects onto both entire terminal components. -/
theorem restrict_subdirect (hf : Laws f) (hg : Laws g) (hR : Compatible f g R)
    (hleft : ∀ a, ∃ b, R a b) (hright : ∀ b, ∃ a, R a b)
    (hC : IsTerminalComponent f C) (hD : IsTerminalComponent g D)
    (hmeet : ∃ a ∈ C, ∃ b ∈ D, R a b) :
    (∀ a ∈ C, ∃ b ∈ D, R a b) ∧ (∀ b ∈ D, ∃ a ∈ C, R a b) := by
  refine ⟨left_projection hg hR hleft hC hD hmeet,left_projection hf hR.swap hright hD hC ?_⟩
  obtain ⟨a,ha,b,hb,hab⟩ := hmeet
  exact ⟨b,hb,a,ha,hab⟩

private theorem row_step (hf : Laws f) (hg : Laws g) (hR : Compatible f g R)
    (hD : IsTerminalComponent g D) {a a' : A} (he : Step f a a')
    (hrow : ∀ b ∈ D, R a b) (hseed : ∃ b ∈ D, R a' b) : ∀ b ∈ D, R a' b := by
  obtain ⟨d,hd,had⟩ := hseed
  intro b hb
  obtain ⟨n,hw⟩ := hD.connected hd hb
  clear hb
  induction hw with
  | nil => exact had
  | @cons x y _ n hs _ ih =>
    have hy := hD.forward_closed hd hs
    have h := hR.minority (hrow y hy) (hrow x hd) had
    rw [(hf.minority_step he).1,(hg.minority_step hs).2] at h
    exact ih hy h

/-- Bulatov's rectangle saturation lemma. The ternary repair works even
    when different coordinates of a product step use different modes. -/
theorem rectangle_of_row (hf : Laws f) (hg : Laws g) (hR : Compatible f g R)
    (hleft : ∀ a, ∃ b, R a b) (hC : IsTerminalComponent f C) (hD : IsTerminalComponent g D)
    {a : A} (ha : a ∈ C) (hrow : ∀ b ∈ D, R a b) : ∀ a' ∈ C, ∀ b ∈ D, R a' b := by
  obtain ⟨d,hd⟩ := hD.nonempty
  have project := left_projection hg hR hleft hC hD ⟨a,ha,d,hd,hrow d hd⟩
  intro a' ha'
  obtain ⟨n,hw⟩ := hC.connected ha ha'
  clear ha'
  induction hw with
  | nil => exact hrow
  | cons hs _ ih =>
    have hb := hC.forward_closed ha hs
    exact ih hb (row_step hf hg hR hD hs hrow (project _ hb))

end Rectangles

end NspFormalization.BulatovComponents
