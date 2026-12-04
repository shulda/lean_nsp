import NspFormalization.DirectedWalks
import NspFormalization.ArityReduction
import NspFormalization.CombineInjections

namespace NspFormalization.RecurrentSeparation
open SignedWalks DirectedWalks ArityReduction BinaryExtraction

universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette S X}

section Local

variable (C : Context A) (s : S)

def OppositeCompatible (a a' b c d d' : X s) : Prop :=
  ∃ f : Operation X 2, C.allowed f ∧
    f s (two a b) ≠ f s (two a' b) ∧ f s (two c d) ≠ f s (two c d')

/-- Independent precomposition on the two inputs is permitted by a context. -/
def precompose (f : Operation X 2) (a b : Relabelling A) : Operation X 2 :=
  compose f (two (postcompose a (projection 0)) (postcompose b (projection 1)))

theorem precompose_allowed (f : Operation X 2) (hf : C.allowed f) (a b : Relabelling A)
    (ha : C.action a) (hb : C.action b) : C.allowed (precompose f a b) :=
  C.mix _ _ _ hf (C.post _ _ ha (C.projections 0)) (C.post _ _ hb (C.projections 1))

@[simp] theorem precompose_eval (f : Operation X 2) (a b : Relabelling A) (x y : X s) :
    precompose f a b s (two x y) = f s (two (a.forward s x) (b.forward s y)) := by
  apply congrArg (f s)
  funext r
  rcases fin2_cases r with rfl | rfl <;> simp [postcompose,projection]

theorem translate_incompatible {a a' b c d d' : X s}
    (hbad : ¬ OppositeCompatible C s a a' b c d d')
    (α β : Relabelling A) (hα : C.action α) (hβ : C.action β)
    {f : Operation X 2} (hf : C.allowed f)
    (hv : f s (two (α.forward s c) (β.forward s d)) ≠ f s (two (α.forward s c) (β.forward s d'))) :
    f s (two (α.forward s a) (β.forward s b)) = f s (two (α.forward s a') (β.forward s b)) := by
  by_contra hh
  apply hbad
  refine ⟨precompose f α β,precompose_allowed C f hf α β hα hβ,?_,?_⟩
  · simpa only [precompose_eval] using hh
  · simpa only [precompose_eval] using hv

/-- Goodness along a vertical line, restricted to a selected colour list. -/
def Good (L : A.Colour s s → Prop) (f : Operation X 2) (p : X s × X s) : Prop :=
  ∀ y, p.2 ≠ y → L (A.colour s s p.2 y) → f s (two p.1 p.2) ≠ f s (two p.1 y)

theorem good_of_collapse (L : A.Colour s s → Prop) {f : Operation X 2}
    (hf : ListPreserving A f) (a a' b : X s) (ha : a ≠ a')
    (he : f s (two a b) = f s (two a' b)) : Good s L f (a,b) := by
  intro y hy _ h
  exact separates_of_both hf s (two a' b) (two a y) (by simpa using ha.symm) (by simpa using hy) (he.symm.trans h)

/-- The two connector orbitals, oriented from the vertical start to the
    horizontal start. A product step is precisely an independently aligned
    copy of the connector pair. -/
def Connector (A : Palette S X) (a b c d : X s) : Digraph (X s × X s) :=
  fun p q => A.colour s s p.1 q.1 = A.colour s s c a ∧ A.colour s s p.2 q.2 = A.colour s s d b

theorem propagate_good (ha : C.EdgeTransitive) (L : A.Colour s s → Prop)
    {a a' b c d d' : X s} (hh : a ≠ a') (hv : d ≠ d') (hl : L (A.colour s s d d'))
    (hbad : ¬ OppositeCompatible C s a a' b c d d') {f : Operation X 2} (hf : C.allowed f)
    {p q : X s × X s} (he : Connector (s := s) A a b c d p q) (hg : Good s L f p) : Good s L f q := by
  obtain ⟨α,hα,hαe⟩ := ha s s (c,a) (p.1,q.1) he.1.symm
  obtain ⟨β,hβ,hβe⟩ := ha s s (d,b) (p.2,q.2) he.2.symm
  have αc : α.forward s c = p.1 := congrArg Prod.fst hαe
  have αa : α.forward s a = q.1 := congrArg Prod.snd hαe
  have βd : β.forward s d = p.2 := congrArg Prod.fst hβe
  have βb : β.forward s b = q.2 := congrArg Prod.snd hβe
  have βdistinct : β.forward s d ≠ β.forward s d' := fun h => hv (by
    have h' := congrArg (β.backward s) h
    simpa only [β.backward_forward] using h')
  have βlist : L (A.colour s s (β.forward s d) (β.forward s d')) := by rwa [β.preserves]
  have pass : f s (two (α.forward s c) (β.forward s d)) ≠ f s (two (α.forward s c) (β.forward s d')) := by
    rw [αc,βd]
    exact hg _ (βd ▸ βdistinct) (βd ▸ βlist)
  have collapse := translate_incompatible C s hbad α β hα hβ hf pass
  have αdistinct : α.forward s a ≠ α.forward s a' := fun h => hh (by
    have h' := congrArg (α.backward s) h
    simpa only [α.backward_forward] using h')
  have hgood := good_of_collapse s L (C.preserves f hf) _ _ _ αdistinct collapse
  rw [αa,βb] at hgood
  exact hgood

theorem propagate_walk (ha : C.EdgeTransitive) (L : A.Colour s s → Prop)
    {a a' b c d d' : X s} (hh : a ≠ a') (hv : d ≠ d') (hl : L (A.colour s s d d'))
    (hbad : ¬ OppositeCompatible C s a a' b c d d') {f : Operation X 2} (hf : C.allowed f)
    {p q : X s × X s} {n : Nat} (hw : Directed (Connector (s := s) A a b c d) p n q) (hg : Good s L f p) :
    Good s L f q := by
  induction hw with
  | nil => exact hg
  | cons he _ ih => exact ih (propagate_good C s ha L hh hv hl hbad hf he hg)

/-- A returning connector suffices once a horizontal test is passed at a
    good point. This does not require period one in the ambient graph. -/
theorem compatible_of_return_seed (ha : C.EdgeTransitive) (L : A.Colour s s → Prop)
    {a a' b c d d' : X s} (hh : a ≠ a') (hv : d ≠ d') (hl : L (A.colour s s d d'))
    (hreturn : ∃ n, Directed (Connector (s := s) A a b c d) (a,b) n (c,d))
    (hseed : ∃ f : Operation X 2, C.allowed f ∧
      f s (two a b) ≠ f s (two a' b) ∧ Good s L f (a,b)) :
    OppositeCompatible C s a a' b c d d' := by
  by_contra hbad
  obtain ⟨f,hf,hs,hg⟩ := hseed
  obtain ⟨n,hw⟩ := hreturn
  have good := propagate_walk C s ha L hh hv hl hbad hf hw hg
  exact hbad ⟨f,hf,hs,good d' hv hl⟩

/-- In a recurrent ambient coordinate both connector edges have a return.
    Together with one bottom-class seed this gives compatibility. -/
theorem compatible_of_recurrent_seed (ha : C.EdgeTransitive) (L : A.Colour s s → Prop)
    {a a' b c d d' : X s} (hh : a ≠ a') (hv : d ≠ d') (hl : L (A.colour s s d d'))
    (hrec : ∀ x y : X s, ∃ n, Directed (orbital A s (A.colour s s x y)) y n x)
    (hseed : ∃ f : Operation X 2, C.allowed f ∧
      f s (two a b) ≠ f s (two a' b) ∧ Good s L f (a,b)) :
    OppositeCompatible C s a a' b c d d' := by
  obtain ⟨n,hn⟩ := hrec c a
  obtain ⟨m,hm⟩ := hrec d b
  exact compatible_of_return_seed C s ha L hh hv hl (product_return (R := orbital A s (A.colour s s c a)) (Q := orbital A s (A.colour s s d b)) rfl hn rfl hm) hseed

end Local

section Essential

variable (s : S)

/-- A non-essentially-unary operation has a passing vertical test on every
    weakly connected orbital. -/
theorem vertical_seed {f : Operation X 2} (he : ¬ EssentiallyUnary (f s))
    (k : A.Colour s s) (hc : Connected (orbital A s k)) :
    ∃ a b b' : X s, A.colour s s b b' = k ∧ f s (two a b) ≠ f s (two a b') := by
  by_contra hn
  have row (a b b' : X s) : f s (two a b) = f s (two a b') := by
    apply connected_invariant hc (P := fun y => f s (two a b) = f s (two a y)) _ b rfl b'
    intro x y hxy
    have e : f s (two a x) = f s (two a y) := by
      by_contra hh
      exact hn ⟨a,x,y,hxy,hh⟩
    rw [e]
  apply he
  refine ⟨0,fun x y h => ?_⟩
  rw [← two_eta x,← two_eta y,h]
  exact row _ _ _

theorem horizontal_seed {f : Operation X 2} (he : ¬ EssentiallyUnary (f s))
    (k : A.Colour s s) (hc : Connected (orbital A s k)) :
    ∃ a a' b : X s, A.colour s s a a' = k ∧ f s (two a b) ≠ f s (two a' b) := by
  by_contra hn
  have col (a a' b : X s) : f s (two a b) = f s (two a' b) := by
    apply connected_invariant hc (P := fun y => f s (two a b) = f s (two y b)) _ a rfl a'
    intro x y hxy
    have e : f s (two x b) = f s (two y b) := by
      by_contra hh
      exact hn ⟨x,y,b,hxy,hh⟩
    rw [e]
  apply he
  refine ⟨1,fun x y h => ?_⟩
  rw [← two_eta x,← two_eta y,h]
  exact col _ _ _

theorem connected_of_strong {α : Type*} {R : Digraph α} (h : StronglyConnected R) : Connected R :=
  fun x y => by obtain ⟨n,hn⟩ := h x y; exact ⟨n,hn.to_signed⟩

variable (C : Context A)

/-- On a class where every diversity orbital is strongly connected and
    aperiodic, no horizontal and vertical diversity tests are incompatible.
    The connectors are assumed non-diagonal here; swapping test endpoints
    removes this restriction in the following theorem. -/
theorem compatible_nondiagonal (ha : C.EdgeTransitive)
    (hconn : ∀ x y : X s, x ≠ y → EventuallyConnected (orbital A s (A.colour s s x y)))
    {f : Operation X 2} (hf : C.allowed f) (he : ¬ EssentiallyUnary (f s))
    {a a' b c d d' : X s} (hh : a ≠ a') (hv : d ≠ d') (hc : c ≠ a) (hd : d ≠ b) :
    OppositeCompatible C s a a' b c d d' := by
  by_contra hbad
  let L : A.Colour s s → Prop := fun _ => True
  have diag (x y : X s) : A.colour s s x x = A.colour s s y y :=
    ((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm
  obtain ⟨u,v,v',hk,hpass⟩ := vertical_seed s he _ (connected_of_strong (eventually_strongly (hconn d d' hv)))
  obtain ⟨α,hα,hαe⟩ := ha s s (c,c) (u,u) (diag c u)
  obtain ⟨β,hβ,hβe⟩ := ha s s (d,d') (v,v') hk.symm
  have αc : α.forward s c = u := congrArg Prod.fst hαe
  have βd : β.forward s d = v := congrArg Prod.fst hβe
  have βd' : β.forward s d' = v' := congrArg Prod.snd hβe
  have pass : f s (two (α.forward s c) (β.forward s d)) ≠ f s (two (α.forward s c) (β.forward s d')) := by
    rwa [αc,βd,βd']
  have collapse := translate_incompatible C s hbad α β hα hβ hf pass
  have αdistinct : α.forward s a ≠ α.forward s a' := fun h => hh (by
    have h' := congrArg (α.backward s) h
    simpa only [α.backward_forward] using h')
  have good := good_of_collapse s L (C.preserves f hf) _ _ _ αdistinct collapse
  have conn : StronglyConnected (Connector (s := s) A a b c d) := eventually_strongly (product_eventually (hconn c a hc) (hconn d b hd))
  have allgood (p : X s × X s) : Good s L f p := by
    obtain ⟨n,hw⟩ := conn (α.forward s a,β.forward s b) p
    exact propagate_walk C s ha L hh hv trivial hbad hf hw good
  obtain ⟨u,u',v,hcol,hpass'⟩ := horizontal_seed s he _ (connected_of_strong (eventually_strongly (hconn a a' hh)))
  obtain ⟨γ,hγ,hγe⟩ := ha s s (a,a') (u,u') hcol.symm
  obtain ⟨δ,hδ,hδe⟩ := ha s s (b,b) (v,v) (diag b v)
  have γa : γ.forward s a = u := congrArg Prod.fst hγe
  have γa' : γ.forward s a' = u' := congrArg Prod.snd hγe
  have δb : δ.forward s b = v := congrArg Prod.fst hδe
  have δdistinct : δ.forward s d ≠ δ.forward s d' := fun h => hv (by
    have h' := congrArg (δ.backward s) h
    simpa only [δ.backward_forward] using h')
  have vertical := allgood (γ.forward s c,δ.forward s d) (δ.forward s d') δdistinct trivial
  have hc' := translate_incompatible C s hbad γ δ hγ hδ hf vertical
  rw [γa,γa',δb] at hc'
  exact hpass' hc'

/-- Compatibility of all opposite tests in an aperiodic recurrent class. -/
theorem compatible_of_essential (ha : C.EdgeTransitive)
    (hconn : ∀ x y : X s, x ≠ y → EventuallyConnected (orbital A s (A.colour s s x y)))
    {f : Operation X 2} (hf : C.allowed f) (he : ¬ EssentiallyUnary (f s))
    {a a' b c d d' : X s} (hh : a ≠ a') (hv : d ≠ d') : OppositeCompatible C s a a' b c d d' := by
  classical
  by_cases hc : c = a
  · have hc' : c ≠ a' := hc ▸ hh
    by_cases hd : d = b
    · have hd' : d' ≠ b := hd ▸ hv.symm
      obtain ⟨g,hg,h₁,h₂⟩ := compatible_nondiagonal s C ha hconn hf he hh.symm hv.symm hc' hd'
      exact ⟨g,hg,h₁.symm,h₂.symm⟩
    · obtain ⟨g,hg,h₁,h₂⟩ := compatible_nondiagonal s C ha hconn hf he hh.symm hv hc' hd
      exact ⟨g,hg,h₁.symm,h₂⟩
  · by_cases hd : d = b
    · have hd' : d' ≠ b := hd ▸ hv.symm
      obtain ⟨g,hg,h₁,h₂⟩ := compatible_nondiagonal s C ha hconn hf he hh hv.symm hc hd'
      exact ⟨g,hg,h₁,h₂.symm⟩
    · exact compatible_nondiagonal s C ha hconn hf he hh hv hc hd

end Essential
section Injection

variable (C : Context A) (s : S)

/-- The selected line tests on one sort admit simultaneous canonical
    separation as soon as every opposite pair is compatible. -/
theorem canonical_separation (ha : C.EdgeTransitive) (hc : C.ChoiceCompact)
    (L : A.Colour s s → Prop)
    (hpair : ∀ (a a' b c d d' : X s), a ≠ a' → d ≠ d' →
      L (A.colour s s a a') → L (A.colour s s d d') → OppositeCompatible C s a a' b c d d') :
    ∃ f : Operation X 2, C.allowed f ∧ Canonical A f ∧
      (∀ a a' b : X s, a ≠ a' → L (A.colour s s a a') → f s (two a b) ≠ f s (two a' b)) ∧
      (∀ c d d' : X s, d ≠ d' → L (A.colour s s d d') → f s (two c d) ≠ f s (two c d')) := by
  classical
  let sel (t : S) (k : A.Colour t t) : Prop := ∃ h : t = s, L (h ▸ k)
  have pairs : ∀ p q, HorizontalWanted sel p → VerticalWanted sel q → ∀ (x : Test p) (y : Test q),
      ∃ f, C.allowed f ∧ x.chooses f 0 ∧ y.chooses f 1 := by
    intro p q hp hq x y
    obtain ⟨_,t,k,hk,⟨ht,hL⟩,hp⟩ := hp
    obtain ⟨_,u,l,hl,⟨hu,hM⟩,hq⟩ := hq
    subst t; subst u; subst p; subst q
    have xeq : x.second.1 = x.second.2 := (A.identity_iff _ _ _).mp x.second_colour
    have yeq : y.first.1 = y.first.2 := (A.identity_iff _ _ _).mp y.first_colour
    have xne : x.first.1 ≠ x.first.2 := fun h => hk (x.first_colour.symm.trans ((A.identity_iff _ _ _).mpr h))
    have yne : y.second.1 ≠ y.second.2 := fun h => hl (y.second_colour.symm.trans ((A.identity_iff _ _ _).mpr h))
    obtain ⟨f,hf,hx,hy⟩ := hpair x.first.1 x.first.2 x.second.1 y.first.1 y.second.1 y.second.2 xne yne
      (by have h : A.colour s s x.first.1 x.first.2 = k := x.first_colour; rw [h]; exact hL)
      (by have h : A.colour s s y.second.1 y.second.2 = l := y.second_colour; rw [h]; exact hM)
    have hx' : colour A (x.output f) ≠ A.identity s := fun h => hx (by
      have e := (A.identity_iff _ _ _).mp h
      change f s (two x.first.1 x.second.1) = f s (two x.first.2 x.second.2) at e
      rwa [← xeq] at e)
    have hy' : colour A (y.output f) ≠ A.identity s := fun h => hy (by
      have e := (A.identity_iff _ _ _).mp h
      change f s (two y.first.1 y.second.1) = f s (two y.first.2 y.second.2) at e
      rwa [← yeq] at e)
    refine ⟨f,hf,?_,?_⟩
    · rcases x.chooses_some (C.preserves f hf) with h | h
      · exact h
      · exact (hx' (h.trans (Word.at_one _))).elim
    · rcases y.chooses_some (C.preserves f hf) with h | h
      · exact (hy' h).elim
      · exact h
  obtain ⟨_,f,hf,hread,hsep⟩ := opposite_separation C hc ha sel pairs
  exact ⟨f,hf,canonical_of_table hread,
    fun a a' b hn hL => hsep.1 s a a' b hn ⟨rfl,hL⟩,
    fun c d d' hn hL => hsep.2 s d d' c hn ⟨rfl,hL⟩⟩

/-- Aperiodic orbital connectivity and one essential binary operation yield
    a canonical injection on the selected sort. -/
theorem canonical_injection_of_essential (ha : C.EdgeTransitive) (hc : C.ChoiceCompact)
    (hconn : ∀ x y : X s, x ≠ y → EventuallyConnected (orbital A s (A.colour s s x y)))
    {f : Operation X 2} (hf : C.allowed f) (he : ¬ EssentiallyUnary (f s)) :
    ∃ g : Operation X 2, C.allowed g ∧ Canonical A g ∧ Function.Injective (g s) := by
  obtain ⟨g,hg,hcan,hh,hv⟩ := canonical_separation C s ha hc (fun _ => True)
    (fun _ _ _ _ _ _ hn hm _ _ => compatible_of_essential s C ha hconn hf he hn hm)
  refine ⟨g,hg,hcan,?_⟩
  apply injective_of_lines (C.preserves g hg) (fun t => t = s) _ s rfl
  constructor
  · intro t a b c hn ht
    subst t
    exact hh a b c hn trivial
  · intro t a b c hn ht
    subst t
    exact hv c a b hn trivial

/-- A specified colour list is the preimage of a cut equality. -/
def CutReads (E : Setoid (X s)) (L : A.Colour s s → Prop) : Prop :=
  ∀ x y, E.r x y ↔ L (A.colour s s x y)

def ClassInjection (E : Setoid (X s)) (root : X s) (f : Operation X 2) : Prop :=
  ∀ a b a' b', E.r root a → E.r root b → E.r root a' → E.r root b' →
    f s (two a b) = f s (two a' b') → a = a' ∧ b = b'

theorem class_seed (ha : C.EdgeTransitive) {E : Setoid (X s)} {L : A.Colour s s → Prop}
    (hread : CutReads s E L) (root : X s) {f : Operation X 2} (hf : C.allowed f)
    (hinj : ClassInjection s E root f) {a a' b : X s} (hh : a ≠ a') (hl : L (A.colour s s a a')) :
    ∃ g : Operation X 2, C.allowed g ∧ g s (two a b) ≠ g s (two a' b) ∧ Good s L g (a,b) := by
  have diag (x y : X s) : A.colour s s x x = A.colour s s y y :=
    ((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm
  obtain ⟨α,hα,hαe⟩ := ha s s (a,a) (root,root) (diag a root)
  obtain ⟨β,hβ,hβe⟩ := ha s s (b,b) (root,root) (diag b root)
  have αa : α.forward s a = root := congrArg Prod.fst hαe
  have βb : β.forward s b = root := congrArg Prod.fst hβe
  have reflE : E.r root root := E.iseqv.refl root
  have ha' : E.r root (α.forward s a') := (hread _ _).mpr (by rw [← αa, α.preserves]; exact hl)
  refine ⟨precompose f α β,precompose_allowed C f hf α β hα hβ,?_,?_⟩
  · intro h
    simp only [precompose_eval,αa,βb] at h
    have e := (hinj root root (α.forward s a') root reflE reflE ha' reflE h).1
    have he := congrArg (α.backward s) (αa.trans e)
    exact hh (by simpa only [α.backward_forward] using he)
  · intro z hz hL h
    have hz' : E.r root (β.forward s z) := (hread _ _).mpr (by rw [← βb,β.preserves]; exact hL)
    change precompose f α β s (two a b) = precompose f α β s (two a z) at h
    simp only [precompose_eval,αa,βb] at h
    have e := (hinj root root root (β.forward s z) reflE reflE reflE hz' h).2
    have he := congrArg (β.backward s) (βb.trans e)
    exact hz (by simpa only [β.backward_forward] using he)

/-- Once bottom lines are separated, any collapse across different cut
    classes would force a bottom collapse. The cut is a colour list and
    every class contains at least two elements. -/
theorem full_lines_of_bottom {E : Setoid (X s)} {L : A.Colour s s → Prop}
    (hread : CutReads s E L) (hnontriv : ∀ x : X s, ∃ y, E.r x y ∧ x ≠ y)
    {f : Operation X 2} (hf : ListPreserving A f)
    (hh : ∀ a a' b : X s, a ≠ a' → L (A.colour s s a a') → f s (two a b) ≠ f s (two a' b))
    (hv : ∀ c d d' : X s, d ≠ d' → L (A.colour s s d d') → f s (two c d) ≠ f s (two c d')) :
    (∀ a a' b : X s, a ≠ a' → f s (two a b) ≠ f s (two a' b)) ∧
    (∀ c d d' : X s, d ≠ d' → f s (two c d) ≠ f s (two c d')) := by
  constructor
  · intro a a' b hn he
    by_cases h : E.r a a'
    · exact hh a a' b hn ((hread _ _).mp h) he
    · obtain ⟨z,haz,hne⟩ := hnontriv a
      have hfar : ¬ E.r a' z := fun h' => h (E.iseqv.trans haz (E.iseqv.symm h'))
      have hc : E.r (f s (two a b)) (f s (two z b)) := by
        apply (hread _ _).mpr
        apply (listPreserving_iff f).mp hf s s L
        intro r; rcases fin2_cases r with rfl | rfl
        · simpa only [two_zero] using (hread _ _).mp haz
        · simpa only [two_one] using (hread _ _).mp (E.iseqv.refl b)
      have far := output_choice hf (s := s) (t := s) (a',z) (b,b)
      change A.colour s s (f s (two a' b)) (f s (two z b)) = A.colour s s a' z ∨
        A.colour s s (f s (two a' b)) (f s (two z b)) = A.colour s s b b at far
      rw [← he] at far
      rcases far with h' | h'
      · exact hfar ((hread _ _).mpr (h' ▸ (hread _ _).mp hc))
      · exact hh a z b hne ((hread _ _).mp haz) ((A.identity_iff _ _ _).mp (h'.trans ((A.identity_iff _ _ _).mpr rfl)))
  · intro c d d' hn he
    by_cases h : E.r d d'
    · exact hv c d d' hn ((hread _ _).mp h) he
    · obtain ⟨z,hdz,hne⟩ := hnontriv d
      have hfar : ¬ E.r d' z := fun h' => h (E.iseqv.trans hdz (E.iseqv.symm h'))
      have hc : E.r (f s (two c d)) (f s (two c z)) := by
        apply (hread _ _).mpr
        apply (listPreserving_iff f).mp hf s s L
        intro r; rcases fin2_cases r with rfl | rfl
        · simpa only [two_zero] using (hread _ _).mp (E.iseqv.refl c)
        · simpa only [two_one] using (hread _ _).mp hdz
      have far := output_choice hf (s := s) (t := s) (c,c) (d',z)
      change A.colour s s (f s (two c d')) (f s (two c z)) = A.colour s s c c ∨
        A.colour s s (f s (two c d')) (f s (two c z)) = A.colour s s d' z at far
      rw [← he] at far
      rcases far with h' | h'
      · exact hv c d z hne ((hread _ _).mp hdz) ((A.identity_iff _ _ _).mp (h'.trans ((A.identity_iff _ _ _).mpr rfl)))
      · exact hfar ((hread _ _).mpr (h' ▸ (hread _ _).mp hc))

/-- Extend an actual bottom-class injection to the entire recurrent sort.
    Only recurrence of the ambient connector orbitals is used here. -/
theorem canonical_injection_of_class (ha : C.EdgeTransitive) (hc : C.ChoiceCompact)
    {E : Setoid (X s)} {L : A.Colour s s → Prop} (hread : CutReads s E L)
    (hnontriv : ∀ x : X s, ∃ y, E.r x y ∧ x ≠ y)
    (hrec : ∀ x y : X s, ∃ n, Directed (orbital A s (A.colour s s x y)) y n x)
    (root : X s) {f : Operation X 2} (hf : C.allowed f) (hinj : ClassInjection s E root f) :
    ∃ g : Operation X 2, C.allowed g ∧ Canonical A g ∧ Function.Injective (g s) := by
  obtain ⟨g,hg,hcan,hh,hv⟩ := canonical_separation C s ha hc L (fun a a' b c d d' hne hneq hL hM =>
    compatible_of_recurrent_seed C s ha L hne hneq hM hrec (class_seed C s ha hread root hf hinj hne hL))
  obtain ⟨hh,hv⟩ := full_lines_of_bottom s hread hnontriv (C.preserves g hg) hh hv
  refine ⟨g,hg,hcan,?_⟩
  apply injective_of_lines (C.preserves g hg) (fun t => t = s) _ s rfl
  constructor
  · intro t a b c hn ht; subst t; exact hh a b c hn
  · intro t a b c hn ht; subst t; exact hv c a b hn

end Injection
section Orbitals

variable (C : Context A) (s : S)

/-- From strong connectivity and exclusion of finite invariant quotients,
    actual orbitals of a finite palette have all sufficiently long walks. -/
theorem orbital_eventually [Finite (A.Colour s s)] (ha : C.EdgeTransitive)
    (hno : ∀ E : Setoid (X s), (∀ a b c d, A.colour s s a b = A.colour s s c d → (E.r a b ↔ E.r c d)) →
      Finite (Quotient E) → ∀ a b, E.r a b)
    (d : A.Colour s s) (hactual : ∃ a b, orbital A s d a b) (hc : StronglyConnected (orbital A s d)) :
    EventuallyConnected (orbital A s d) := by
  obtain ⟨x,y,hxy⟩ := hactual
  have pairs (a b a' b' : X s) (he : A.colour s s a b = A.colour s s a' b') := ha s s (a,b) (a',b') he
  have hpair (a b a' b' : X s) (he : A.colour s s a b = A.colour s s a' b') :
      ∃ e : X s ≃ X s, e a = a' ∧ e b = b' ∧ ∀ z w, orbital A s d z w ↔ orbital A s d (e z) (e w) := by
    obtain ⟨b,_,hm⟩ := pairs a b a' b' he
    let e : X s ≃ X s := ⟨b.forward s,b.backward s,b.backward_forward s,b.forward_backward s⟩
    refine ⟨e,congrArg Prod.fst hm,congrArg Prod.snd hm,?_⟩
    intro z w
    change A.colour s s z w = d ↔ A.colour s s (b.forward s z) (b.forward s w) = d
    rw [b.preserves]
  have diag (a : X s) : A.colour s s a a = A.identity s := (A.identity_iff _ _ _).mpr rfl
  have hn (a : X s) : ∃ b, orbital A s d a b := by
    obtain ⟨b,_,hm⟩ := pairs x x a a ((diag x).trans (diag a).symm)
    refine ⟨b.forward s y,?_⟩
    have he : b.forward s x = a := congrArg Prod.fst hm
    change A.colour s s a (b.forward s y) = d
    rw [← he,b.preserves]
    exact hxy
  have hp (a : X s) : ∃ b, orbital A s d b a := by
    obtain ⟨b,_,hm⟩ := pairs y y a a ((diag y).trans (diag a).symm)
    refine ⟨b.forward s x,?_⟩
    have he : b.forward s y = a := congrArg Prod.fst hm
    change A.colour s s (b.forward s x) a = d
    rw [← he,b.preserves]
    exact hxy
  exact eventually_of_balanced hc (balanced_of_finite_colours (A.colour s s) hpair hno (connected_of_strong hc) hn hp) hn

end Orbitals

section Relative

open RelativeOperations
universe a b c d e
variable {T : Type a} {Y : T → Type b} {B : Palette T Y} {J : S → Type v}

/-- The recurrent primitive-class injection theorem on a relative chart.
    Essentiality is an input on the locally realized clone; the resulting
    injection is induced by one actual pinned ambient polymorphism. -/
theorem relative_primitive_injection [Countable S] [∀ s, Countable (X s)] [Countable T] [∀ s t, Finite (A.Colour s t)]
    (Q : Chart X T Y) (read : ∀ t u, A.Colour (Q.sort t) (Q.sort u) → B.Colour t u)
    (hr : Q.Reads B read) (g : Assignment J X) (hJ : FiniteFamily J)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (hinv : Q.FrameDomainInvariant (A := A) g)
    (htrans : (Q.binaryContext (pinnedClone A g) B read hr).EdgeTransitive)
    (t : T) [Finite (B.Colour t t)] (hdiv : ∃ x y : Y t, x ≠ y)
    (hno : ∀ E : Setoid (Y t), (∀ a b c d, B.colour t t a b = B.colour t t c d → (E.r a b ↔ E.r c d)) →
      Finite (Quotient E) → ∀ a b, E.r a b)
    (hconn : ∀ x y : Y t, x ≠ y → StronglyConnected (orbital B t (B.colour t t x y)))
    (hex : ∃ n, 0 < n ∧ ∃ f : Operation Y n, Q.Local (pinnedClone A g) f ∧ ¬ EssentiallyUnary (f t)) :
    ∃ f : Operation X 2, Pins g f ∧ ListPreserving A f ∧ ∃ h : Operation Y 2,
      (∀ p, Q.Agrees p f h) ∧ Canonical B h ∧ Function.Injective (h t) := by
  let C := Q.binaryContext (pinnedClone A g) B read hr
  obtain ⟨x,y,hxy⟩ := hdiv
  obtain ⟨f,hf,he⟩ := relative_essential_binary Q (pinnedClone A g) B read hr htrans t
    (B.colour t t x y) ⟨x,y,rfl⟩ hno (connected_of_strong (hconn x y hxy)) hex
  have hcompact := Q.relative_choiceCompact read hr g hJ hh hinv
  have hev (x y : Y t) (hne : x ≠ y) : EventuallyConnected (orbital B t (B.colour t t x y)) :=
    orbital_eventually C t htrans hno _ ⟨x,y,rfl⟩ (hconn x y hne)
  obtain ⟨k,hk,hcan,hi⟩ := canonical_injection_of_essential C t htrans hcompact hev hf he
  obtain ⟨f,hp,hpoly,h,hag,hca,hinj⟩ := Q.relative_common_injection read hr g hJ hh hinv [t] (by
    intro u hu
    have he : u = t := by simpa using hu
    subst u
    exact ⟨k,hk,hcan,hi⟩)
  exact ⟨f,hp,hpoly,h,hag,hca,hinj t (by simp)⟩

end Relative
end NspFormalization.RecurrentSeparation
