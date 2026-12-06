import NspFormalization.TransversalRecurrence

namespace NspFormalization.RankFold
open CutGeometry BinaryExtraction PacketSwaps RootedGrid
open Cslib.Complexity
universe v w
variable {α : Type v} {K : Type w}

/-- The properties of the fold needed for a single separating cut. -/
structure Folding (E : Setoid α) (col : α → α → K) (j : α → α → α) : Prop where
  cut : ∀ a b c d, E.r (j a c) (j b d) ↔ E.r a b ∧ E.r c d
  left : ∀ a b c d, ¬ E.r a b → E.r c d → col (j a c) (j b d) = col a b
  right : ∀ a b c d, E.r a b → ¬ E.r c d → col (j a c) (j b d) = col c d

/-- A strict orientation of the edges crossing a cut, with transitivity
    on triangles whose three owner values are different. -/
structure Orientation (E : Setoid α) (R : α → α → Prop) : Prop where
  crosses : ∀ a b, R a b → ¬ E.r a b
  asymm : ∀ a b, R a b → ¬ R b a
  total : ∀ a b, ¬ E.r a b → R a b ∨ R b a
  triangle : ∀ a b c, R a b → R b c → ¬ E.r a c → R a c

def Reads (col : α → α → K) (R : α → α → Prop) : Prop :=
  ∀ a b c d, col a b = col c d → (R a b ↔ R c d)

def Coherent (E : Setoid α) (R : α → α → Prop) : Prop :=
  ∀ a b c d, E.r a c → E.r b d → (R a b ↔ R c d)

/-- Fold the four corners. Exact cut reflection makes the two diagonal
    comparisons available, not only the four successive comparisons. -/
theorem no_opposite {E : Setoid α} {col : α → α → K} {R : α → α → Prop}
    {j : α → α → α} (hf : Folding E col j) (ho : Orientation E R) (hr : Reads col R)
    {a b a' b' : α} (ha : E.r a a') (hb : E.r b b') (h₁ : R a b) (h₂ : R b' a') : False := by
  let x := j a' a
  let y := j a b
  let z := j b b'
  let t := j b' a'
  have he₁ := ho.crosses a b h₁
  have he₂ := ho.crosses b' a' h₂
  have hxy : R x y := (hr _ _ _ _ (hf.right a' a a b (E.iseqv.symm ha) he₁)).mpr h₁
  have hyz : R y z := (hr _ _ _ _ (hf.left a b b b' he₁ hb)).mpr h₁
  have hzt : R z t := (hr _ _ _ _ (hf.right b b' b' a' hb he₂)).mpr h₂
  have htx : R t x := (hr _ _ _ _ (hf.left b' a' a' a he₂ (E.iseqv.symm ha))).mpr h₂
  have hxz : ¬ E.r x z := by
    intro h
    exact he₁ (E.iseqv.trans ha ((hf.cut a' b a b').mp h).1)
  have hxt : ¬ E.r x t := fun h => ho.crosses t x htx (E.iseqv.symm h)
  exact ho.asymm x t (ho.triangle x z t (ho.triangle x y z hxy hyz hxz) hzt hxt) htx

/-- Opposite comparisons on one pair of owners are impossible. -/
theorem coherent {E : Setoid α} {col : α → α → K} {R : α → α → Prop}
    {j : α → α → α} (hf : Folding E col j) (ho : Orientation E R) (hr : Reads col R) : Coherent E R := by
  have step (a b c d : α) (ha : E.r a c) (hb : E.r b d) (hab : R a b) : R c d := by
    have hc : ¬ E.r c d := fun h => ho.crosses a b hab (E.iseqv.trans ha (E.iseqv.trans h (E.iseqv.symm hb)))
    rcases ho.total c d hc with h | h
    · exact h
    · exact (no_opposite hf ho hr ha hb hab h).elim
  intro a b c d ha hb
  exact ⟨step a b c d ha hb, step c d a b (E.iseqv.symm ha) (E.iseqv.symm hb)⟩

/-- The orientation on the actual owner quotient, independent of the
    choice of representatives by coherence. -/
def before (E : Setoid α) (R : α → α → Prop) (hc : Coherent E R) (x y : Quotient E) : Prop :=
  Quotient.liftOn₂ x y R (fun a b c d ha hb => propext (hc a b c d ha hb))

theorem before_mk {E : Setoid α} {R : α → α → Prop} (hc : Coherent E R) (a b : α) :
    before E R hc (Quotient.mk E a) (Quotient.mk E b) ↔ R a b := Iff.rfl

theorem before_irrefl {E : Setoid α} {R : α → α → Prop} (ho : Orientation E R) (hc : Coherent E R) :
    ∀ x, ¬ before E R hc x x := by
  intro x; induction x using Quotient.inductionOn with
  | _ a => exact fun h => ho.crosses a a h (E.iseqv.refl a)

theorem before_trans {E : Setoid α} {R : α → α → Prop} (ho : Orientation E R) (hc : Coherent E R) :
    ∀ x y z, before E R hc x y → before E R hc y z → before E R hc x z := by
  intro x y z
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      induction z using Quotient.inductionOn with
      | _ c =>
        intro hab hbc
        have hac : ¬ E.r a c := by
          intro he
          have hba := (hc b c b a (E.iseqv.refl b) (E.iseqv.symm he)).mp hbc
          exact ho.asymm a b hab hba
        exact ho.triangle a b c hab hbc hac

theorem before_total {E : Setoid α} {R : α → α → Prop} (ho : Orientation E R) (hc : Coherent E R) :
    ∀ x y, x = y ∨ before E R hc x y ∨ before E R hc y x := by
  intro x y
  induction x,y using Quotient.inductionOn₂ with
  | _ a b =>
    by_cases h : E.r a b
    · exact Or.inl (Quotient.sound h)
    · exact Or.inr (ho.total a b h)

/-- Density of comparisons lifts directly to density of the quotient. -/
theorem before_dense {E : Setoid α} {R : α → α → Prop} (hc : Coherent E R)
    (hd : ∀ a b, R a b → ∃ z, R a z ∧ R z b) :
    ∀ x y, before E R hc x y → ∃ z, before E R hc x z ∧ before E R hc z y := by
  intro x y
  induction x,y using Quotient.inductionOn₂ with
  | _ a b =>
    intro h
    obtain ⟨c,hc₁,hc₂⟩ := hd a b h
    exact ⟨Quotient.mk E c,hc₁,hc₂⟩

section Actual
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}

/-- The chosen colour is forced when exactly one input is outside the cut. -/
theorem folding_of_injection {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)
    (hi : Function.Injective (f s)) (ha : PairAlign (A.colour s s))
    {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E) :
    Folding E (A.colour s s) (combine f s) := by
  have hcut := SelfSquares.combine_cut_iff hf hc hi ha hE
  refine ⟨hcut,?_,?_⟩
  · intro a b c d h₁ h₂
    rcases output_choice hf (s := s) (t := s) (a,b) (c,d) with he | he
    · exact he
    · exact (h₁ ((hcut a b c d).mp ((hE _ _ _ _ he).mpr h₂)).1).elim
  · intro a b c d h₁ h₂
    rcases output_choice hf (s := s) (t := s) (a,b) (c,d) with he | he
    · exact (h₂ ((hcut a b c d).mp ((hE _ _ _ _ he).mpr h₁)).2).elim
    · exact he

variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] [Infinite (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E) (floor : TopCuts.AboveFloor A s E)
include hn hh hno hE floor

/-- Use the actual matching-free injection, or the actual single packet
    owner sort. Only external choices are lifted to the fine carrier. -/
theorem native_folding : ∃ j : X s → X s → X s, Folding E (A.colour s s) j := by
  classical
  by_cases hm : ∃ F : Setoid (X s), ColourInvariant (A.colour s s) F ∧ TwoPointClasses F
  · obtain ⟨F,hF,hTwo⟩ := hm
    let o : X s := Infinite.natEmbedding (X s) 0
    let he := full_edge_transitive hh
    let hna := StandardNonhard.no_nae hno (fun _ => relocates_of_homogeneous hh)
    let P := Packet.ofCut hTwo hF he o
    have href : Refines P.setoid E := fun a b h => floor F hF hTwo a b
      ((Packet.ofCut_domain_iff hTwo hF he o a b).mp h)
    obtain ⟨f,hf,hc,hi⟩ := StandardSortFactors.owner_injection P he hna hh hn hno
    have ha := ModuleFreeInjection.pair_align (OwnerQuotient.homogeneous P he hna hh)
    let G : Setoid P.Owner := ⟨fun a b => E.r (P.representative a) (P.representative b),
      ⟨fun a => E.iseqv.refl _,fun h => E.iseqv.symm h,fun h h' => E.iseqv.trans h h'⟩⟩
    have hg : ColourInvariant ((P.ownerPalette he hna).colour () ()) G := by
      intro a b c d h
      apply hE
      exact (P.fine_qcolour he hna a b).symm.trans ((congrArg P.fine h).trans (P.fine_qcolour he hna c d))
    have hrep (a : X s) : E.r (P.representative (P.owner a)) a :=
      href _ _ ((P.owner_eq_iff _ _).mp (P.owner_representative _))
    have hown (a b : X s) : G.r (P.owner a) (P.owner b) ↔ E.r a b := by
      constructor
      · intro h; exact E.iseqv.trans (E.iseqv.symm (hrep a)) (E.iseqv.trans h (hrep b))
      · intro h; exact E.iseqv.trans (hrep a) (E.iseqv.trans h (E.iseqv.symm (hrep b)))
    have hfold := folding_of_injection hf hc hi ha hg
    have external (a b : X s) (hcross : ¬ E.r a b) :
        P.fine (P.qcolour he hna (P.owner a) (P.owner b)) = A.colour s s a b := by
      have hid : A.colour s s a b ≠ A.identity s := fun h => hcross (((A.identity_iff s a b).mp h) ▸ E.iseqv.refl a)
      have hmate : A.colour s s a b ≠ P.m := fun h => hcross (href a b (Or.inr ((P.reads a b).mp h)))
      let p : P.External := ⟨A.colour s s a b,hid,hmate⟩
      rw [(PacketSquares.external_iff P he hna p a b).mp rfl]
      rfl
    let j (a b : X s) := P.representative (combine f () (P.owner a) (P.owner b))
    refine ⟨j,⟨?_,?_,?_⟩⟩
    · intro a b c d
      change G.r (combine f () (P.owner a) (P.owner c)) (combine f () (P.owner b) (P.owner d)) ↔ _
      exact (hfold.cut _ _ _ _).trans (and_congr (hown a b) (hown c d))
    · intro a b c d h₁ h₂
      have h := hfold.left (P.owner a) (P.owner b) (P.owner c) (P.owner d)
        (fun h => h₁ ((hown a b).mp h)) ((hown c d).mpr h₂)
      change P.qcolour he hna (combine f () (P.owner a) (P.owner c))
        (combine f () (P.owner b) (P.owner d)) = P.qcolour he hna (P.owner a) (P.owner b) at h
      change A.colour s s (P.representative (combine f () (P.owner a) (P.owner c)))
        (P.representative (combine f () (P.owner b) (P.owner d))) = _
      rw [← P.fine_qcolour he hna,h]
      exact external a b h₁
    · intro a b c d h₁ h₂
      have h := hfold.right (P.owner a) (P.owner b) (P.owner c) (P.owner d)
        ((hown a b).mpr h₁) (fun h => h₂ ((hown c d).mp h))
      change P.qcolour he hna (combine f () (P.owner a) (P.owner c))
        (combine f () (P.owner b) (P.owner d)) = P.qcolour he hna (P.owner c) (P.owner d) at h
      change A.colour s s (P.representative (combine f () (P.owner a) (P.owner c)))
        (P.representative (combine f () (P.owner b) (P.owner d))) = _
      rw [← P.fine_qcolour he hna,h]
      exact external c d h₂
  · obtain ⟨f,hf,hc,hi⟩ := StandardSortFactors.self_injection hh hn (fun F hF hTwo => hm ⟨F,hF,hTwo⟩) hno
    have ha := ModuleFreeInjection.pair_align (StandardSortFactors.self_homogeneous hh (s := s))
    exact ⟨combine f (),folding_of_injection hf hc hi ha hE⟩

/-- Actual sign coherence, conditional only on the stated local
    orientation properties and colour reading. -/
theorem native_coherent {R : X s → X s → Prop}
    (ho : Orientation E R) (hr : Reads (A.colour s s) R) : Coherent E R := by
  obtain ⟨_,hf⟩ := native_folding hn hh hno hE floor
  exact coherent hf ho hr

end Actual
end NspFormalization.RankFold
