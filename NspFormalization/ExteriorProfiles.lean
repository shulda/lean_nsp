import NspFormalization.DiagramGlue
import NspFormalization.BinaryExtraction
import Mathlib.Data.Fintype.Sigma

namespace NspFormalization.ExteriorProfiles

universe u v w l j
variable {S : Type u} {X : S → Type v} {A : Palette S X} {L : Type l}

abbrev Entry (A : Palette S X) (s t : S) := Σ r : S, A.Colour s r × A.Colour t r

theorem entry_finite [Finite S] [∀ s t, Finite (A.Colour s t)] (s t : S) :
    Finite (Entry A s t) := by
  classical
  let : ∀ a b : S, Fintype (A.Colour a b) := fun _ _ => Fintype.ofFinite _
  let : ∀ r : S, Fintype (A.Colour s r × A.Colour t r) := fun _ => inferInstance
  let : Fintype S := Fintype.ofFinite _
  exact Finite.of_fintype _

def swap {s t : S} (e : Entry A s t) : Entry A t s := ⟨e.1,e.2.2,e.2.1⟩

@[simp] theorem swap_swap {s t : S} (e : Entry A s t) : swap (swap e) = e := by
  rcases e with ⟨r,a,b⟩; rfl

structure Rule (A : Palette S X) (L : Type l) where
  outside : L → (s t : S) → Entry A s t → Prop
  symmetric : ∀ level s t e, outside level t s (swap e) ↔ outside level s t e

namespace Rule

variable (R : Rule A L) (level : L)

def Profile {s t : S} (c : A.Colour s t) (e : Entry A s t) : Prop :=
  R.outside level s t e ∧ Triangle A s t e.1 c e.2.2 e.2.1

def Includes {s t : S} (c d : A.Colour s t) : Prop :=
  ∀ e, R.Profile level c e → R.Profile level d e

theorem includes_refl {s t : S} (c : A.Colour s t) : R.Includes level c c := fun _ h => h

theorem includes_trans {s t : S} {c d f : A.Colour s t}
    (h : R.Includes level c d) (h' : R.Includes level d f) : R.Includes level c f :=
  fun e he => h' e (h e he)

theorem profile_swap {s t : S} {c : A.Colour s t} {e : Entry A s t}
    (h : R.Profile level c e) : R.Profile level (A.converse s t c) (swap e) :=
  ⟨(R.symmetric level s t e).mpr h.1, Triangle.swap12 h.2⟩

theorem profile_swap_iff {s t : S} {c : A.Colour s t} (hc : ∃ x y, A.colour s t x y = c)
    (e : Entry A s t) : R.Profile level (A.converse s t c) (swap e) ↔ R.Profile level c e := by
  constructor
  · intro h
    have h' := R.profile_swap level h
    rwa [swap_swap, DiagramGlue.converse_twice hc] at h'
  · exact R.profile_swap level

theorem includes_converse {s t : S} {c d : A.Colour s t}
    (hc : ∃ x y, A.colour s t x y = c) (h : R.Includes level c d) :
    R.Includes level (A.converse s t c) (A.converse s t d) := by
  intro e he
  have h₁ : R.Profile level (A.converse s t c) (swap (swap e)) := by simpa only [swap_swap] using he
  have h₂ := R.profile_swap level (h (swap e) ((R.profile_swap_iff level hc (swap e)).mp h₁))
  simpa only [swap_swap] using h₂

def spokes {s t r : S} (x : X s) (y : X t) (z : X r) : Entry A s t :=
  ⟨r,A.colour s r x z,A.colour t r y z⟩

theorem actual_entry {s t r : S} (x : X s) (y : X t) (z : X r)
    (h : R.outside level s t (spokes (A := A) x y z)) :
    R.Profile level (A.colour s t x y) (spokes (A := A) x y z) :=
  ⟨h,⟨x,y,z,rfl,rfl,rfl⟩⟩

/-- The witness is over the given real edge, not just some edge of its colour. -/
theorem witness (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {s t : S} (x : X s) (y : X t) {e : Entry A s t}
    (h : R.Profile level (A.colour s t x y) e) :
    ∃ z : X e.1, A.colour s e.1 x z = e.2.1 ∧ A.colour t e.1 y z = e.2.2 := by
  obtain ⟨a,b,c,hab,hbc,hac⟩ := h.2
  obtain ⟨g,_,hg⟩ := BinaryExtraction.full_edge_transitive hh s t (a,b) (x,y) hab
  have hx : g.forward s a = x := congrArg Prod.fst hg
  have hy : g.forward t b = y := congrArg Prod.snd hg
  refine ⟨g.forward e.1 c, ?_, ?_⟩
  · rw [← hx,g.preserves,hac]
  · rw [← hy,g.preserves,hbc]

theorem profile_iff_witness (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {s t : S} (x : X s) (y : X t) (e : Entry A s t) :
    R.Profile level (A.colour s t x y) e ↔
    R.outside level s t e ∧ ∃ z : X e.1,
      A.colour s e.1 x z = e.2.1 ∧ A.colour t e.1 y z = e.2.2 := by
  constructor
  · intro h; exact ⟨h.1,R.witness level hh x y h⟩
  · rintro ⟨he,z,hxz,hyz⟩; exact ⟨he,⟨x,y,z,rfl,hyz,hxz⟩⟩

theorem triangle_of_inclusion {s t r : S} (x : X s) (y : X t) (z : X r)
    {d : A.Colour s t} (ho : R.outside level s t (spokes (A := A) x y z))
    (hi : R.Includes level (A.colour s t x y) d) :
    Triangle A s t r d (A.colour t r y z) (A.colour s r x z) :=
  (hi _ (R.actual_entry level x y z ho)).2

variable {P Q : S → Type v}

/-- The same finite real frame witnesses every old cross-edge profile. -/
def Covers {J : S → Type j} (g : Assignment J X) (p : Assignment P X) (q : Assignment Q X) : Prop :=
  ∀ s t (x : P s) (y : Q t) (e : Entry A s t),
    R.Profile level (A.colour s t (p s x) (q t y)) e →
      ∃ z : J e.1, A.colour s e.1 (p s x) (g e.1 z) = e.2.1 ∧
        A.colour t e.1 (q t y) (g e.1 z) = e.2.2

/-- The exterior test is read from the two old spokes, uniformly for the
    given component. The implication suffices for witness collection. -/
theorem collect [Finite S] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (p : Assignment P X) (q : Assignment Q X) (hp : FiniteFamily P) (hq : FiniteFamily Q)
    (E : (r : S) → X r → Prop)
    (hout : ∀ s t r (x : P s) (y : Q t) (z : X r),
      R.outside level s t (spokes (A := A) (p s x) (q t y) z) → E r z) :
    ∃ (W : S → Type v) (f : Assignment W X),
      FiniteFamily W ∧ (∀ r z, E r (f r z)) ∧ R.Covers level f p q := by
  classical
  let : Finite (Sigma P) := hp.to_finite
  let : Finite (Sigma Q) := hq.to_finite
  let O := Σ a : Sigma P, Σ b : Sigma Q, {e : Entry A a.1 b.1 //
    R.Profile level (A.colour a.1 b.1 (p a.1 a.2) (q b.1 b.2)) e}
  let : ∀ s t : S, Finite (Entry A s t) := entry_finite
  let : Fintype (Sigma P) := Fintype.ofFinite _
  let : Fintype (Sigma Q) := Fintype.ofFinite _
  let : ∀ (a : Sigma P) (b : Sigma Q), Fintype {e : Entry A a.1 b.1 //
      R.Profile level (A.colour a.1 b.1 (p a.1 a.2) (q b.1 b.2)) e} :=
    fun _ _ => Fintype.ofFinite _
  let : Finite O := Finite.of_fintype _
  let : Fintype O := Fintype.ofFinite O
  have ex (o : O) : ∃ z : X o.2.2.val.1,
      A.colour o.1.1 o.2.2.val.1 (p o.1.1 o.1.2) z = o.2.2.val.2.1 ∧
      A.colour o.2.1.1 o.2.2.val.1 (q o.2.1.1 o.2.1.2) z = o.2.2.val.2.2 :=
    R.witness level hh _ _ o.2.2.property
  let anchor (o : O) : Sigma X := ⟨o.2.2.val.1,Classical.choose (ex o)⟩
  let points : List (Sigma X) := Finset.univ.toList.map anchor
  let W (r : S) := {z : X r // Sigma.mk r z ∈ points}
  have hW : FiniteFamily W := by
    have : Finite (Sigma W) := Finite.of_injective
      (fun a : Sigma W => (⟨(⟨a.1,a.2.val⟩ : Sigma X),a.2.property⟩ : {z // z ∈ points})) (by
        intro ⟨s,x⟩ ⟨t,y⟩ he
        have hs : (⟨s,x.val⟩ : Sigma X) = ⟨t,y.val⟩ := congrArg Subtype.val he
        obtain ⟨hs,hxy⟩ := Sigma.mk.inj hs
        subst t
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq hxy))))
    exact FiniteFamily.of_finite
  have hexterior (o : O) : E (anchor o).1 (anchor o).2 := by
    have h := Classical.choose_spec (ex o)
    apply hout o.1.1 o.2.1.1 _ o.1.2 o.2.1.2 _
    change R.outside level o.1.1 o.2.1.1 (spokes (A := A)
      (p o.1.1 o.1.2) (q o.2.1.1 o.2.1.2) (Classical.choose (ex o)))
    unfold spokes
    rw [h.1,h.2]
    exact o.2.2.property.1
  refine ⟨W,fun _ z => z.val,hW,?_,?_⟩
  · intro r z
    have hm := z.property
    obtain ⟨o,_,he⟩ := List.mem_map.mp hm
    have h := hexterior o
    change E (Sigma.mk r z.val).1 (Sigma.mk r z.val).2
    rw [← he]
    exact h
  · intro s t x y e he
    let o : O := ⟨⟨s,x⟩,⟨t,y⟩,⟨e,he⟩⟩
    have hm : anchor o ∈ points := List.mem_map.mpr ⟨o,by simp,rfl⟩
    exact ⟨⟨Classical.choose (ex o),hm⟩,Classical.choose_spec (ex o)⟩

/-- Keep the original frame and adjoin the witnesses without requiring
    the two lists to be disjoint or to have distinct entries. -/
theorem collect_over [Finite S] [∀ s t, Finite (A.Colour s t)]
    {J : S → Type v} (g : Assignment J X) (hg : FiniteFamily J)
    (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (p : Assignment P X) (q : Assignment Q X) (hp : FiniteFamily P) (hq : FiniteFamily Q)
    (E : (r : S) → X r → Prop) (hE : ∀ r z, E r (g r z))
    (hout : ∀ s t r (x : P s) (y : Q t) (z : X r),
      R.outside level s t (spokes (A := A) (p s x) (q t y) z) → E r z) :
    ∃ (W : S → Type v) (f : Assignment W X), FiniteFamily (FrameAnd J W) ∧
      (∀ r z, E r (withFrame g f r z)) ∧ R.Covers level (withFrame g f) p q := by
  obtain ⟨W,f,hW,houtW,hcov⟩ := R.collect level hh p q hp hq E hout
  refine ⟨W,f,hg.sum hW,?_,?_⟩
  · intro r z; cases z with
    | inl z => exact hE r z
    | inr z => exact houtW r z
  · intro s t x y e he
    obtain ⟨z,hx,hy⟩ := hcov s t x y e he
    exact ⟨.inr z,hx,hy⟩

/-- Exact spokes to the witness frame certify inclusion on the new edges. -/
theorem inclusion_of_preserved_spokes {J : S → Type j} {g : Assignment J X}
    {p p' : Assignment P X} {q q' : Assignment Q X}
    (hcov : R.Covers level g p q)
    (hp : ∀ s r x z, A.colour s r (p' s x) (g r z) = A.colour s r (p s x) (g r z))
    (hq : ∀ t r y z, A.colour t r (q' t y) (g r z) = A.colour t r (q t y) (g r z)) :
    ∀ s t x y, R.Includes level (A.colour s t (p s x) (q t y)) (A.colour s t (p' s x) (q' t y)) := by
  intro s t x y e he
  obtain ⟨z,hx,hy⟩ := hcov s t x y e he
  exact ⟨he.1,⟨p' s x,q' t y,g e.1 z,rfl,(hq _ _ _ _).trans hy,(hp _ _ _ _).trans hx⟩⟩

/-- The exterior part of DiagramGlue's mixed triangle condition follows
    from profile inclusion. The two internal mixed triangle conditions
    are separate premises. -/
theorem mixed_triangles_of_inclusion {J : S → Type j}
    (g : Assignment J X) (p : Assignment P X) (q : Assignment Q X)
    (cross : ∀ s t, P s → Q t → A.Colour s t)
    (hout : ∀ s t r x y z, R.outside level s t (spokes (A := A) (p s x) (q t y) (g r z)))
    (hi : ∀ s t x y, R.Includes level (A.colour s t (p s x) (q t y)) (cross s t x y))
    (hppq : ∀ s t r (x : P s) (y : P t) (z : Q r),
      Triangle A s t r (A.colour s t (p s x) (p t y)) (cross t r y z) (cross s r x z))
    (hpqq : ∀ s t r (x : P s) (y : Q t) (z : Q r),
      Triangle A s t r (cross s t x y) (A.colour t r (q t y) (q r z)) (cross s r x z)) :
    DiagramGlue.MixedTriangles (A := A) g p q cross := by
  refine ⟨?_,hppq,hpqq⟩
  intro r s t z x y
  have h := R.triangle_of_inclusion level (p s x) (q t y) (g r z) (hout s t r x y z) (hi s t x y)
  have hcyc := Triangle.swap12 (Triangle.swap23 h)
  rw [← A.colour_converse s r (p s x) (g r z), ← A.colour_converse t r (q t y) (g r z)] at hcyc
  exact hcyc

end Rule

end NspFormalization.ExteriorProfiles
