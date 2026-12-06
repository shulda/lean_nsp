import NspFormalization.StandardNonhard
import NspFormalization.BooleanTerms

namespace NspFormalization.SupportBooleanCode

open BinaryExtraction CutGeometry BooleanTerms
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- Actual real preimage of a support fibre. A missing coordinate is
    represented by the universal cut; multiple readouts can be intersected. -/
structure Support (p : Word A) where
  left : Setoid (X p.s)
  right : Setoid (X p.t)
  left_invariant : ColourInvariant (A.colour p.s p.s) left
  right_invariant : ColourInvariant (A.colour p.t p.t) right
  anchor : Edge X p.s p.t

namespace Support
variable {p : Word A} (K : Support p)

abbrev Slots := PairSlots.{0,v} p.s p.t

def read (t : Assignment (Slots (p := p)) X) : Edge X p.s p.t :=
  (t p.s ⟨.inl ⟨rfl⟩⟩, t p.t ⟨.inr ⟨rfl⟩⟩)

@[simp] theorem read_write (e : Edge X p.s p.t) :
    read (p := p) (pairAssignment.{0,v,v} e) = e := by cases e; rfl

def out {n : Nat} (f : Operation X n) (es : Fin n → Edge X p.s p.t) : Edge X p.s p.t :=
  (f p.s (fun i => (es i).1), f p.t (fun i => (es i).2))

@[simp] theorem read_evaluate {n : Nat} (f : Operation X n) (ts : Fin n → Assignment (Slots (p := p)) X) :
    read (evaluate (columns ts) f) = out f (fun i => read (ts i)) := rfl

@[simp] theorem read_map (a : Relabelling A) (t : Assignment (Slots (p := p)) X) :
    read (fun s i => a.forward s (t s i)) = mapEdge a (read t) := rfl

def domain (e : Edge X p.s p.t) : Prop :=
  K.left.r K.anchor.1 e.1 ∧ K.right.r K.anchor.2 e.2 ∧
    (colour A e = p.first ∨ colour A e = p.second)

noncomputable def bit (e : Edge X p.s p.t) : Bool := by
  classical
  exact decide (colour A e = p.second)

theorem bit_true (e : Edge X p.s p.t) : bit (p := p) e = true ↔ colour A e = p.second := by
  classical
  simp [bit]

theorem bit_false (e : Edge X p.s p.t) (h : K.domain e) : bit (p := p) e = false ↔ colour A e = p.first := by
  classical
  rcases h.2.2 with he | he <;> simp [bit,he,p.distinct,Ne.symm p.distinct]

def Both : Prop := ∀ b : Bool, ∃ e, K.domain e ∧ bit (p := p) e = b

noncomputable def code (h : K.Both) : BooleanCode X (Slots (p := p)) where
  domain t := K.domain (read t)
  bit t := bit (read t)
  onto b := by
    obtain ⟨e,he,hb⟩ := h b
    exact ⟨pairAssignment.{0,v,v} e,by simpa using he,by simpa using hb⟩

/-- Coordinate-diagonal fixation, not pointwise fixation of real representatives. -/
def Fixes {n : Nat} (f : Operation X n) : Prop :=
  K.left.r K.anchor.1 (f p.s (diagonal K.anchor.1)) ∧
    K.right.r K.anchor.2 (f p.t (diagonal K.anchor.2))

theorem fixes_of_pins {J : S → Type v} (g : Assignment J X) {n : Nat} {f : Operation X n}
    (hp : Pins (withFrame g (pairAssignment.{0,v,v} K.anchor)) f) : K.Fixes f := by
  have hl : f p.s (diagonal K.anchor.1) = K.anchor.1 :=
    hp p.s (.inr ⟨.inl ⟨rfl⟩⟩)
  have hr : f p.t (diagonal K.anchor.2) = K.anchor.2 :=
    hp p.t (.inr ⟨.inr ⟨rfl⟩⟩)
  constructor
  · rw [hl]
  · rw [hr]

/-- List preservation on the real cuts proves closure under the full
    coordinate-diagonal clone. -/
theorem closed {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (hfix : K.Fixes f)
    (es : Fin n → Edge X p.s p.t) (he : ∀ i, K.domain (es i)) : K.domain (out f es) := by
  obtain ⟨i,hi⟩ := hf (⟨p.s,diagonal K.anchor.1⟩,⟨p.s,fun i => (es i).1⟩)
  obtain ⟨j,hj⟩ := hf (⟨p.t,diagonal K.anchor.2⟩,⟨p.t,fun i => (es i).2⟩)
  obtain ⟨k,hk⟩ := hf (⟨p.s,fun i => (es i).1⟩,⟨p.t,fun i => (es i).2⟩)
  refine ⟨K.left.iseqv.trans hfix.1 ((K.left_invariant _ _ _ _ hi).mpr (he i).1),
    K.right.iseqv.trans hfix.2 ((K.right_invariant _ _ _ _ hj).mpr (he j).2.1), ?_⟩
  exact (he k).2.2.imp (hk.trans) (hk.trans)

/-- Diagonal fixation of the chosen cut values is stable under genuine term
    composition (without pinning the underlying real points). -/
theorem fixes_compose {n m : Nat} {f : Operation X n} {fs : Fin n → Operation X m}
    (hf : ListPreserving A f) (hfix : K.Fixes f) (hs : ∀ i, K.Fixes (fs i)) : K.Fixes (compose f fs) := by
  obtain ⟨i,hi⟩ := hf (⟨p.s,diagonal K.anchor.1⟩,⟨p.s,fun i => fs i p.s (diagonal K.anchor.1)⟩)
  obtain ⟨j,hj⟩ := hf (⟨p.t,diagonal K.anchor.2⟩,⟨p.t,fun i => fs i p.t (diagonal K.anchor.2)⟩)
  exact ⟨K.left.iseqv.trans hfix.1 ((K.left_invariant _ _ _ _ hi).mpr (hs i).1),
    K.right.iseqv.trans hfix.2 ((K.right_invariant _ _ _ _ hj).mpr (hs j).2)⟩

theorem fixes_projection {n : Nat} (i : Fin n) : K.Fixes (projection i) :=
  ⟨K.left.iseqv.refl _, K.right.iseqv.refl _⟩

/-- The equal-bit relation on the actual fibre must be a congruence. This
    is the input supplied by the largest preserved site equivalence. -/
def Uniform {n : Nat} (f : Operation X n) : Prop :=
  ∀ es ds : Fin n → Edge X p.s p.t, (∀ i, K.domain (es i)) → (∀ i, K.domain (ds i)) →
    (∀ i, bit (p := p) (es i) = bit (p := p) (ds i)) →
      bit (out f es) = bit (out f ds)

noncomputable def representative (h : K.Both) (b : Bool) : Edge X p.s p.t := Classical.choose (h b)

theorem representative_spec (h : K.Both) (b : Bool) :
    K.domain (K.representative h b) ∧ bit (p := p) (K.representative h b) = b := Classical.choose_spec (h b)

noncomputable def rule (h : K.Both) {n : Nat} (f : Operation X n) : Op (Fin n) :=
  fun b => bit (out f (fun i => K.representative h (b i)))

theorem rule_induces (h : K.Both) {n : Nat} {f : Operation X n}
    (hf : ListPreserving A f) (hfix : K.Fixes f) (hu : K.Uniform f) :
    Induces (K.code h) f (K.rule h f) := by
  intro ts ht
  let es : Fin n → Edge X p.s p.t := fun i => read (ts i)
  let ds : Fin n → Edge X p.s p.t := fun i => K.representative h (bit (es i))
  change ∀ i, K.domain (es i) at ht
  exact ⟨K.closed hf hfix es ht, hu es ds ht (fun i => (K.representative_spec h _).1)
    (fun i => (K.representative_spec h _).2.symm)⟩

theorem rule_idempotent (h : K.Both) {n : Nat} {f : Operation X n} (hf : ListPreserving A f) :
    Idempotent (K.rule h f) := by
  intro b
  let e := K.representative h b
  obtain ⟨i,hi⟩ := hf (⟨p.s,diagonal e.1⟩,⟨p.t,diagonal e.2⟩)
  have hcol : colour A (out f (fun _ => e)) = colour A e := hi
  change bit (out f (fun _ => e)) = b
  rw [← (K.representative_spec h b).2]
  classical
  simp only [bit, hcol]
  rfl

/-- Real tuple invariance for the finite-power NAE test. Pinning extra
    real representatives is harmless, including a named class anchor. -/
theorem code_invariant (h : K.Both) {J : S → Type v} (g : Assignment J X) :
    (K.code h).Invariant A (withFrame g (pairAssignment.{0,v,v} K.anchor)) := by
  intro a ha t ht
  let e := read t
  change K.domain e at ht
  have hl : a.forward p.s K.anchor.1 = K.anchor.1 := ha p.s (.inr ⟨.inl ⟨rfl⟩⟩)
  have hr : a.forward p.t K.anchor.2 = K.anchor.2 := ha p.t (.inr ⟨.inr ⟨rfl⟩⟩)
  have hL : K.left.r K.anchor.1 (a.forward p.s e.1) := by
    rw [← hl]
    exact (K.left_invariant _ _ _ _ (a.preserves _ _ _ _)).mpr ht.1
  have hR : K.right.r K.anchor.2 (a.forward p.t e.2) := by
    rw [← hr]
    exact (K.right_invariant _ _ _ _ (a.preserves _ _ _ _)).mpr ht.2.1
  change K.domain (mapEdge a e) ∧ bit (mapEdge a e) = bit e
  refine ⟨⟨hL,hR,?_⟩,?_⟩
  · simpa only [colour_mapEdge] using ht.2.2
  · classical
    simp only [bit,colour_mapEdge]

/-- The nonprojection is an actual pinned real operation, not a presumed
    Boolean operation on a quotient. -/
theorem nonprojection [Countable S] [∀ s, Countable (X s)] [Finite S] [DecidableEq S]
    [∀ s t, Finite (A.Colour s t)]
    (h : K.Both) {J : S → Type v} (g : Assignment J X) (hJ : FiniteFamily J)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hu : ∀ n : Nat, 0 < n → ∀ f : Operation X n,
      Pins (withFrame g (pairAssignment.{0,v,v} K.anchor)) f → ListPreserving A f → K.Uniform f) :
    ∃ (n : Nat) (f : Operation X n), 0 < n ∧ Pins (withFrame g (pairAssignment.{0,v,v} K.anchor)) f ∧
      ListPreserving A f ∧ ¬ Projection (K.rule h f) := by
  classical
  by_contra hn
  apply StandardNonhard.no_nae hno (fun _ => relocates_of_homogeneous hh)
  let frame := withFrame g (pairAssignment.{0,v,v} K.anchor)
  have hV : FiniteFamily (Slots (p := p)) := pairSlots_finite p.s p.t
  have hframe : FiniteFamily (FrameAnd J (Slots (p := p))) := hJ.sum hV
  refine ⟨_,_,frame,hframe,hV,K.code h,?_⟩
  apply (K.code h).nae_pp frame hframe hV hh (relocates_of_homogeneous hh) (K.code_invariant h g)
  intro n hn' f hp hf
  have hproj : Projection (K.rule h f) := by
    by_contra hnp
    exact hn ⟨n,f,hn',hp,hf,hnp⟩
  obtain ⟨i,hi⟩ := hproj
  have hind := K.rule_induces h hf (K.fixes_of_pins g hp) (hu n hn' f hp hf)
  exact ⟨i,fun ts ht => ⟨(hind ts ht).1, (hind ts ht).2.trans (hi _)⟩⟩

/-- The actual code has a cyclic ternary term whenever the template is
    nonhard and the pinned operations preserve its equal-bit congruence. -/
theorem cyclic_term [Countable S] [∀ s, Countable (X s)] [Finite S] [DecidableEq S]
    [∀ s t, Finite (A.Colour s t)]
    (h : K.Both) {J : S → Type v} (g : Assignment J X) (hJ : FiniteFamily J)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hu : ∀ n : Nat, 0 < n → ∀ f : Operation X n,
      Pins (withFrame g (pairAssignment.{0,v,v} K.anchor)) f → ListPreserving A f → K.Uniform f) :
    ∃ (f : Operation X 3) (b : Op (Fin 3)),
      Pins (withFrame g (pairAssignment.{0,v,v} K.anchor)) f ∧ ListPreserving A f ∧
        Induces (K.code h) f b ∧ Idempotent b ∧ Cyclic b := by
  obtain ⟨n,f,hn,hp,hf,hnot⟩ := K.nonprojection h g hJ hh hno hu
  exact exists_cyclic_code_term _ _ hp hf
    (K.rule_induces h hf (K.fixes_of_pins g hp) (hu n hn f hp hf))
    (K.rule_idempotent h hf) hnot

end Support
end NspFormalization.SupportBooleanCode
