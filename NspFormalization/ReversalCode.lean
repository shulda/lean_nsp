import NspFormalization.ReversalMoves
import NspFormalization.PrimitiveDefectSigns
import NspFormalization.StandardNonhard

namespace NspFormalization.ReversalCode
open ReversalMoves CutGeometry OwnerQuotient OrderPlacement BooleanTerms
open PrimitiveForkSigns (sign orientedEdge)
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s t : S}

abbrev Pair (X : S → Type v) (s : S) := X s × X s
abbrev Word (X : S → Type v) (s : S) (n : Nat) := Fin n → Pair X s
abbrev Signed (r : A.Colour s s) (e : Pair X s) := Edge r e.1 e.2 ∨ Edge r e.2 e.1
abbrev Domain (E : Setoid (X s)) (o : X s) (r : A.Colour s s) (e : Pair X s) :=
  E.r o e.1 ∧ E.r o e.2 ∧ Signed r e

def out {n : Nat} (f : Operation X n) (e : Word X s n) : Pair X s :=
  (f s (fun i => (e i).1),f s (fun i => (e i).2))

noncomputable abbrev bit (r : A.Colour s s) (e : Pair X s) := sign (Edge r) e

/-- Uniform forward readout on the actual signed edges in one fixed class. -/
def Uniform (E : Setoid (X s)) (o : X s) (r : A.Colour s s) : Prop :=
  ∀ n : Nat, ∀ f : Operation X n, ListPreserving A f →
    ∀ e d : Word X s n, (∀ i, Domain E o r (e i)) → (∀ i, Domain E o r (d i)) →
    (∀ i, bit r (e i) = bit r (d i)) → bit r (out f e) = bit r (out f d)

/-- Actual anchored path witnesses in the chosen class. -/
def Clause (E : Setoid (X s)) (o : X s) (r : A.Colour s s) (p q : A.Colour s t) : Prop :=
  ∀ w : Fin 3 → Bool, (∃ k, w k = false) →
    ∃ x : Fin 4 → X s, ∃ a : X t, (∀ i, E.r o (x i)) ∧
      (∀ i, State p (x i) a ∨ State q (x i) a) ∧ State q (x 0) a ∧ State p (x 3) a ∧
      ∀ i : Fin 3, if w i then Edge r (x i.castSucc) (x i.succ) else Edge r (x i.succ) (x i.castSucc)

def ClauseSound (r : A.Colour s s) (p q : A.Colour s t) : Prop :=
  ∀ (x : Fin 4 → X s) (a : X t), (∀ i, State p (x i) a ∨ State q (x i) a) →
    State q (x 0) a → State p (x 3) a → (∀ i : Fin 3, Edge r (x i.castSucc) (x i.succ)) → False

theorem bit_true {r : A.Colour s s} (e : Pair X s) : bit r e = true ↔ Edge r e.1 e.2 := by
  classical simp [sign]

theorem bit_false {r : A.Colour s s} (e : Pair X s) : bit r e = false ↔ ¬ Edge r e.1 e.2 := by
  classical simp [sign]

theorem bit_congr {r : A.Colour s s} {e d : Pair X s} (h : Edge r e.1 e.2 ↔ Edge r d.1 d.2) :
    bit r e = bit r d := by
  cases he : bit r e <;> cases hd : bit r d <;> try rfl
  · exact ((bit_false e).mp he (h.mpr ((bit_true d).mp hd))).elim
  · exact ((bit_false d).mp hd (h.mp ((bit_true e).mp he))).elim

theorem asymmetric {r : A.Colour s s} (hne : r ≠ A.converse s s r) {x y : X s}
    (h : Edge r x y) : ¬ Edge r y x := by
  intro h'
  exact hne (h'.symm.trans ((A.colour_converse s s x y).trans (congrArg (A.converse s s) h)))

theorem bit_swap {r : A.Colour s s} (hne : r ≠ A.converse s s r) {e : Pair X s}
    (h : Signed r e) : bit r e.swap = !(bit r e) := by
  rcases h with hp|hm
  · rw [(bit_true e).mpr hp, (bit_false e.swap).mpr (asymmetric hne hp)]
    rfl
  · rw [(bit_true e.swap).mpr hm, (bit_false e).mpr (asymmetric hne hm)]
    rfl

theorem class_closed {E : Setoid (X s)} {o : X s} {n : Nat} {f : Operation X n}
    (hE : ColourInvariant (A.colour s s) E) (hf : ListPreserving A f)
    (hp : Pins (unaryAssignment o) f) (x : Fin n → X s) (hx : ∀ i, E.r o (x i)) : E.r o (f s x) := by
  have hpin : f s (fun _ => o) = o := hp s ⟨⟨rfl⟩⟩
  obtain ⟨i,hi⟩ := hf (⟨s,fun _ => o⟩,⟨s,x⟩)
  change A.colour s s (f s (fun _ => o)) (f s x) = A.colour s s o (x i) at hi
  rw [hpin] at hi
  exact (hE _ _ _ _ hi).mpr (hx i)

theorem domain_closed {E : Setoid (X s)} {o : X s} {r : A.Colour s s} {n : Nat} {f : Operation X n}
    (hE : ColourInvariant (A.colour s s) E) (hf : ListPreserving A f) (hp : Pins (unaryAssignment o) f)
    (e : Word X s n) (he : ∀ i, Domain E o r (e i)) : Domain E o r (out f e) :=
  ⟨class_closed hE hf hp _ (fun i => (he i).1),class_closed hE hf hp _ (fun i => (he i).2.1),
    output_domain hf _ _ (fun i => (he i).2.2)⟩

variable {E : Setoid (X s)} {o b : X s} {r : A.Colour s s}
variable (hE : ColourInvariant (A.colour s s) E) (hrE : ∀ x y, Edge r x y → E.r x y)
variable (hr : Edge r o b) (hne : r ≠ A.converse s s r)

include hrE hr in
private theorem rep_domain (z : Bool) : Domain E o r (orientedEdge z (o,b)) := by
  cases z
  · exact ⟨hrE _ _ hr,E.iseqv.refl _,Or.inr hr⟩
  · exact ⟨E.iseqv.refl _,hrE _ _ hr,Or.inl hr⟩

include hr hne in
private theorem rep_bit (z : Bool) : bit r (orientedEdge z (o,b)) = z := by
  cases z
  · exact (bit_false (b,o)).mpr (asymmetric hne hr)
  · exact (bit_true (o,b)).mpr hr

noncomputable def rule {n : Nat} (f : Operation X n) (w : Fin n → Bool) : Bool :=
  bit r (out f (fun i => orientedEdge (w i) (o,b)))

include hrE hr hne in
theorem reads_rule {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (hu : Uniform E o r)
    (e : Word X s n) (he : ∀ i, Domain E o r (e i)) :
    bit r (out f e) = rule (r := r) (o := o) (b := b) f (fun i => bit r (e i)) :=
  hu n f hf e _ he (fun i => rep_domain hrE hr (bit r (e i))) (fun i => (rep_bit hr hne (bit r (e i))).symm)

include hr hne in
theorem rule_idempotent {n : Nat} {f : Operation X n} (hf : ListPreserving A f) :
    Idempotent (rule (r := r) (o := o) (b := b) f) := by
  intro z
  obtain ⟨i,hi⟩ := hf (⟨s,fun _ => o⟩,⟨s,fun _ => b⟩)
  have he : Edge r (f s (fun _ => o)) (f s (fun _ => b)) := hi.trans hr
  cases z
  · exact (bit_false _).mpr (asymmetric hne he)
  · exact (bit_true _).mpr he

include hr hne in
theorem rule_selfDual {n : Nat} {f : Operation X n} (hf : ListPreserving A f) :
    SelfDual (rule (r := r) (o := o) (b := b) f) := by
  intro w
  let e (i : Fin n) := orientedEdge (w i) (o,b)
  have he (i : Fin n) : Signed r (e i) := by
    change Signed r (orientedEdge (w i) (o,b))
    cases w i <;> first | exact Or.inr hr | exact Or.inl hr
  have hswap (i : Fin n) : orientedEdge (neg w i) (o,b) = (e i).swap := by
    cases h : w i <;> simp [e,neg,orientedEdge,h]
  have eq : out f (fun i => orientedEdge (neg w i) (o,b)) = (out f e).swap := by
    simp only [hswap,out,Prod.swap_prod_mk,Prod.fst_swap,Prod.snd_swap]
  change bit r (out f (fun i => orientedEdge (neg w i) (o,b))) = !(bit r (out f e))
  rw [eq]
  exact bit_swap hne (output_domain hf _ _ he)

include hrE hr hne in
/-- Preservation of the one-sided clause follows from applying the actual
    operation to its finite witnesses and reading the uniform output signs. -/
theorem rule_clause {p q : A.Colour s t} (hc : Clause E o r p q) (hs : ClauseSound r p q)
    {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (hu : Uniform E o r)
    (w : Fin 3 → Fin n → Bool) (hw : ∀ i, ∃ k, w k i = false) :
    ∃ k, rule (r := r) (o := o) (b := b) f (w k) = false := by
  classical
  choose x a hx hstate hq hp hpath using fun i => hc (fun k => w k i) (hw i)
  let e (k : Fin 3) (i : Fin n) : Pair X s := (x i k.castSucc,x i k.succ)
  have he (k : Fin 3) (i : Fin n) : Domain E o r (e k i) := by
    refine ⟨hx i _,hx i _,?_⟩
    have h := hpath i k
    cases h' : w k i
    · exact Or.inr (by simpa only [h',Bool.false_eq_true,ite_false] using h)
    · exact Or.inl (by simpa only [h',ite_true] using h)
  have hb (k : Fin 3) : (fun i => bit r (e k i)) = w k := by
    funext i
    have h := hpath i k
    cases h' : w k i
    · apply (bit_false _).mpr
      exact asymmetric hne (by simpa only [h',Bool.false_eq_true,ite_false] using h)
    · exact (bit_true _).mpr (by simpa only [h',ite_true] using h)
  let y (k : Fin 4) := f s (fun i => x i k)
  let a' := f t a
  have hst (k : Fin 4) : State p (y k) a' ∨ State q (y k) a' := by
    obtain ⟨i,hi⟩ := hf (⟨s,fun i => x i k⟩,⟨t,a⟩)
    exact (hstate i k).imp hi.trans hi.trans
  have hq' : State q (y 0) a' := by
    obtain ⟨i,hi⟩ := hf (⟨s,fun i => x i 0⟩,⟨t,a⟩)
    exact hi.trans (hq i)
  have hp' : State p (y 3) a' := by
    obtain ⟨i,hi⟩ := hf (⟨s,fun i => x i 3⟩,⟨t,a⟩)
    exact hi.trans (hp i)
  by_contra h
  apply hs y a' hst hq' hp'
  intro k
  have htrue : rule (r := r) (o := o) (b := b) f (w k) = true := by
    cases h' : rule (r := r) (o := o) (b := b) f (w k)
    · exact (h ⟨k,h'⟩).elim
    · rfl
  have hu' := reads_rule hrE hr hne hf hu (e k) (he k)
  rw [hb k,htrue] at hu'
  exact (bit_true _).mp hu'

/-- Self-duality changes the negative clause into its positive dual. -/
theorem nae_of_clause {n : Nat} {f : Op (Fin n)} (hd : SelfDual f)
    (h : ∀ w : Fin 3 → Fin n → Bool, (∀ i, ∃ k, w k i = false) → ∃ k, f (w k) = false) :
    PreservesNAE f := by
  apply (preservesNAE_iff_code f).mpr
  intro w hw
  have false_bit (i : Fin n) : ∃ k, w k i = false := by
    obtain ⟨j,k,hjk⟩ := hw i
    cases h' : w j i
    · exact ⟨j,h'⟩
    · cases h'' : w k i
      · exact ⟨k,h''⟩
      · exact (hjk (h'.trans h''.symm)).elim
  have true_bit (i : Fin n) : ∃ k, w k i = true := by
    obtain ⟨j,k,hjk⟩ := hw i
    cases h' : w j i
    · cases h'' : w k i
      · exact (hjk (h'.trans h''.symm)).elim
      · exact ⟨k,h''⟩
    · exact ⟨j,h'⟩
  obtain ⟨j,hj⟩ := h w false_bit
  obtain ⟨k,hk⟩ := h (fun k => neg (w k)) (by intro i; obtain ⟨k,hk⟩ := true_bit i; exact ⟨k,by simp [neg,hk]⟩)
  have hk' : f (w k) = true := by
    rw [hd] at hk
    cases h' : f (w k) <;> simp_all
  exact ⟨j,k,by change f (w j) ≠ f (w k); rw [hj,hk']; decide⟩

abbrev Slots (s : S) := Only s (ULift.{v} Bool)

def read (t : Assignment (Slots.{v} s) X) : Pair X s :=
  (t s (slot _ ⟨false⟩),t s (slot _ ⟨true⟩))

def write (e : Pair X s) : Assignment (Slots.{v} s) X :=
  onlyAssignment (fun i : ULift.{v} Bool => if i.down then e.2 else e.1)

@[simp] theorem read_write (e : Pair X s) : read (write e) = e := by cases e; rfl

noncomputable def code : BooleanCode X (Slots.{v} s) where
  domain u := Domain E o r (read u)
  bit u := bit r (read u)
  onto z := ⟨write (orientedEdge z (o,b)),by rw [read_write]; exact rep_domain hrE hr z,
    by rw [read_write]; exact rep_bit hr hne z⟩

include hE in
theorem code_invariant : (code hrE hr hne).Invariant A (unaryAssignment o) := by
  intro g hg u hu
  change Domain E o r (read u) at hu
  have hfix : g.forward s o = o := hg s ⟨⟨rfl⟩⟩
  have he (x : X s) (hx : E.r o x) : E.r o (g.forward s x) := by
    rw [← hfix]
    exact (hE _ _ _ _ (g.preserves _ _ _ _)).mpr hx
  change Domain E o r (g.forward s (read u).1,g.forward s (read u).2) ∧
    bit r (g.forward s (read u).1,g.forward s (read u).2) = bit r (read u)
  refine ⟨⟨he _ hu.1,he _ hu.2.1,?_⟩,?_⟩
  · exact hu.2.2.imp ((g.preserves _ _ _ _).trans) ((g.preserves _ _ _ _).trans)
  · exact bit_congr (Iff.of_eq (congrArg (fun c => c = r) (g.preserves _ _ _ _)))

include hE in
theorem code_induces {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (hp : Pins (unaryAssignment o) f) (hu : Uniform E o r) :
    Induces (code hrE hr hne) f (rule (r := r) (o := o) (b := b) f) := by
  intro ts ht
  let e (i : Fin n) := read (ts i)
  change ∀ i, Domain E o r (e i) at ht
  exact ⟨domain_closed hE hf hp e ht,reads_rule hrE hr hne hf hu e ht⟩

theorem slots_finite (s : S) : FiniteFamily (Slots.{v} s) := by
  apply only_finite (I := fun _ : Unit => ULift.{v} Bool)
  refine ⟨[⟨(),⟨false⟩⟩,⟨(),⟨true⟩⟩],?_⟩
  rintro ⟨⟨⟩,⟨z⟩⟩; cases z <;> simp

include hE hrE hr hne in
/-- The actual two-valued sign code yields native NAE hardness. -/
theorem obstruction [Countable S] [∀ s, Countable (X s)] [Finite S] [DecidableEq S]
    [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    {p q : A.Colour s t} (hu : Uniform E o r) (hc : Clause E o r p q) (hs : ClauseSound r p q) : False := by
  let C := code hrE hr hne
  let g := unaryAssignment o
  apply StandardNonhard.no_nae hno (fun _ => relocates_of_homogeneous hh)
  refine ⟨_,_,g,refSlot_finite s,slots_finite s,C,?_⟩
  apply C.nae_pp g (refSlot_finite s) (slots_finite s) hh (relocates_of_homogeneous hh)
    (code_invariant hE hrE hr hne)
  intro n _ F hp hf
  exact projectionAction_of_induced_nae C (code_induces hE hrE hr hne hf hp hu)
    (rule_idempotent hr hne hf) (nae_of_clause (rule_selfDual hr hne hf) (rule_clause hrE hr hne hc hs hf hu))

end NspFormalization.ReversalCode
