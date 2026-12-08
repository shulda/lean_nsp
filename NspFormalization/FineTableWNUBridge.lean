import NspFormalization.FineEdgeResidualIndex
import NspFormalization.FineTableMinorityPromotion
import NspFormalization.StandardLeafTable

namespace NspFormalization.FineTableWNUBridge
noncomputable section
open BinaryExtraction FinitaryImplications FinitarySiteTransport
open FineTableMinors FineTableRowAggregation TernaryObstructionTransport
open BooleanTerms PairTerms
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

/-- The palette of actual colours, without unused signature letters. -/
abbrev Colour (A : Palette S X) (p : S × S) :=
  {c : A.Colour p.1 p.2 // ∃ e : Edge X p.1 p.2, colour A e = c}

abbrev actual (A : Palette S X) {s t : S} (e : Edge X s t) : Colour A (s,t) :=
  ⟨colour A e,⟨e,rfl⟩⟩

def rep {p : S × S} (c : Colour A p) : Edge X p.1 p.2 := Classical.choose c.property

theorem rep_colour {p : S × S} (c : Colour A p) : colour A (rep c) = c.val :=
  Classical.choose_spec c.property

abbrev tuple3 {B : Type*} (a b c : B) : Fin 3 → B := Fin.cases a (Fin.cases b (fun _ => c))
@[simp] theorem tuple3_zero {B : Type*} (a b c : B) : tuple3 a b c 0 = a := rfl
@[simp] theorem tuple3_one {B : Type*} (a b c : B) : tuple3 a b c 1 = b := rfl
@[simp] theorem tuple3_two {B : Type*} (a b c : B) : tuple3 a b c 2 = c := rfl

theorem tuple3_eta {B : Type*} (x : Fin 3 → B) : tuple3 (x 0) (x 1) (x 2) = x := by
  funext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl

/-- Genuine list, converse and triangle relations. The triangle has a
    single joint witness, not three unrelated representatives. -/
inductive Rel (A : Palette S X) where
  | list (p : S × S) (L : Set (Colour A p))
  | conv (s t : S)
  | tri (s t r : S)

abbrev pos : Rel A → Type
  | .list _ _ => Fin 1
  | .conv _ _ => Fin 2
  | .tri _ _ _ => Fin 3

abbrev sort : (r : Rel A) → pos r → S × S
  | .list p _, _ => p
  | .conv s t, i => Fin.cases (s,t) (fun _ => (t,s)) i
  | .tri s t r, i => tuple3 (s,t) (t,r) (s,r) i

abbrev table (A : Palette S X) : Table (S × S) (Colour A) where
  Relation := Rel A
  Position := pos
  sort := sort
  holds := fun r => match r with
    | .list _ L => fun x => x 0 ∈ L
    | .conv s t => fun x => (x 1).val = A.converse s t (x 0).val
    | .tri s t r => fun x => Triangle A s t r (x 0).val (x 1).val (x 2).val

instance (r : Rel A) : Fintype (pos r) := by cases r <;> dsimp [pos] <;> infer_instance

/-- Uniformity directly on actual edges of every typed word. -/
def Canonical {n : Nat} (f : Operation X n) : Prop :=
  ∀ (s t : S) (es ds : Fin n → Edge X s t),
    (∀ i, colour A (es i) = colour A (ds i)) →
    colour A (edgeOp f es) = colour A (edgeOp f ds)

theorem canonical_ternary {f : Operation X 3}
    (h : ∀ W : FineWord A 3, Uniform W f) : Canonical (A := A) f := by
  intro s t es ds he
  let W : FineWord A 3 := ⟨s,t,fun i => colour A (es i)⟩
  exact h W ⟨es,fun _ => rfl⟩ ⟨ds,fun i => (he i).symm⟩

theorem canonical_binary {f : Operation X 2} (hf : ListPreserving A f)
    (h : CanonicalBinary (A := A) f) : Canonical (A := A) f := by
  intro s t es ds he
  rw [← two_eta es, ← two_eta ds,edgeOp_two,edgeOp_two]
  rcases FineTableDistinctMinor.binary_same_choice hf h (es 0) (es 1) (ds 0) (ds 1)
    (he 0) (he 1) with h' | h'
  · exact h'.1.trans ((he 0).trans h'.2.symm)
  · exact h'.1.trans ((he 1).trans h'.2.symm)

theorem canonical_projection {n : Nat} (i : Fin n) : Canonical (A := A) (projection i) :=
  fun _ _ _ _ h => h i

theorem canonical_compose {n m : Nat} {f : Operation X n} {gs : Fin n → Operation X m}
    (hf : Canonical (A := A) f) (hg : ∀ i, Canonical (A := A) (gs i)) :
    Canonical (A := A) (compose f gs) := by
  intro s t es ds he
  exact hf s t (fun i => edgeOp (gs i) es) (fun i => edgeOp (gs i) ds)
    (fun i => hg i s t es ds he)

/-- The induced operation is defined by a representative choice, and its
    value on every actual word is independent of that choice. -/
def induced {n : Nat} (f : Operation X n) (p : S × S) (cs : Fin n → Colour A p) : Colour A p :=
  actual A (edgeOp f (fun i => rep (cs i)))

theorem induced_eq {n : Nat} {f : Operation X n} (hf : Canonical (A := A) f)
    (p : S × S) (cs : Fin n → Colour A p) (es : Fin n → Edge X p.1 p.2)
    (he : ∀ i, colour A (es i) = (cs i).val) :
    (induced (A := A) f p cs).val = colour A (edgeOp f es) :=
  hf p.1 p.2 (fun i => rep (cs i)) es (fun i => (rep_colour (cs i)).trans (he i).symm)

theorem induced_choice {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (p : S × S) (cs : Fin n → Colour A p) : ∃ i, induced (A := A) f p cs = cs i := by
  obtain ⟨i,hi⟩ := edgeOp_colour hf (fun i => rep (cs i))
  exact ⟨i,Subtype.ext (hi.trans (rep_colour (cs i)))⟩

def op3 (f : Operation X 3) : Op3 (Colour A) := fun p a b c => induced f p (tuple3 a b c)

theorem conservative3 {f : Operation X 3} (hf : ListPreserving A f) : Conservative (op3 (A := A) f) := by
  intro p a b c
  obtain ⟨i,hi⟩ := induced_choice hf p (tuple3 a b c)
  rcases fin3_cases i with rfl | rfl | rfl
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)

/-- Converse and triangles are preserved by applying the same real
    operation to witnesses in each argument, not by arbitrary lifts. -/
theorem preserves3 {f : Operation X 3} (hf : ListPreserving A f) (hc : Canonical (A := A) f) :
    Preserves (table A) (op3 f) := by
  intro r a b c ha hb hd
  let xs : Fin 3 → (i : pos r) → Colour A (sort r i) := tuple3 a b c
  have hxs (j : Fin 3) : (table A).holds r (xs j) := by
    rcases fin3_cases j with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hd
  cases r with
  | list p L =>
    change (op3 f p (a 0) (b 0) (c 0)) ∈ L
    rcases conservative3 hf p (a 0) (b 0) (c 0) with h | h | h
    · rw [h]; exact ha
    · rw [h]; exact hb
    · rw [h]; exact hd
  | conv s t =>
    let es (j : Fin 3) : Edge X s t := rep (xs j 0)
    have he (j : Fin 3) : colour A (es j) = (xs j 0).val := rep_colour _
    have hr (j : Fin 3) : colour A ((es j).2,(es j).1) = (xs j 1).val := by
      change A.colour t s (es j).2 (es j).1 = _
      rw [A.colour_converse]
      exact (congrArg (A.converse s t) (he j)).trans (hxs j).symm
    change (induced f (t,s) (tuple3 (a 1) (b 1) (c 1))).val =
      A.converse s t (induced f (s,t) (tuple3 (a 0) (b 0) (c 0))).val
    have e₀ := induced_eq hc (s,t) (tuple3 (a 0) (b 0) (c 0)) es (fun j => by
      rcases fin3_cases j with rfl | rfl | rfl <;> apply he)
    have e₁ := induced_eq hc (t,s) (tuple3 (a 1) (b 1) (c 1)) (fun j => ((es j).2,(es j).1)) (fun j => by
      rcases fin3_cases j with rfl | rfl | rfl <;> apply hr)
    exact e₁.trans ((A.colour_converse _ _ _ _).trans (congrArg (A.converse s t) e₀.symm))
  | tri s t r =>
    have hw (j : Fin 3) : Triangle A s t r (xs j 0).val (xs j 1).val (xs j 2).val := hxs j
    choose x y z hxy hyz hxz using hw
    change Triangle A s t r (induced f (s,t) (tuple3 (a 0) (b 0) (c 0))).val
      (induced f (t,r) (tuple3 (a 1) (b 1) (c 1))).val
      (induced f (s,r) (tuple3 (a 2) (b 2) (c 2))).val
    have e₀ := induced_eq hc (s,t) (tuple3 (a 0) (b 0) (c 0)) (fun j => (x j,y j)) (fun j => by
      rcases fin3_cases j with rfl | rfl | rfl <;> apply hxy)
    have e₁ := induced_eq hc (t,r) (tuple3 (a 1) (b 1) (c 1)) (fun j => (y j,z j)) (fun j => by
      rcases fin3_cases j with rfl | rfl | rfl <;> apply hyz)
    have e₂ := induced_eq hc (s,r) (tuple3 (a 2) (b 2) (c 2)) (fun j => (x j,z j)) (fun j => by
      rcases fin3_cases j with rfl | rfl | rfl <;> apply hxz)
    exact ⟨f s x,f t y,f r z,e₀.symm,e₁.symm,e₂.symm⟩

def poly3 {f : Operation X 3} (hf : ListPreserving A f) (hc : Canonical (A := A) f) : Poly (table A) :=
  ⟨op3 f,conservative3 hf,preserves3 hf hc⟩

/-- The two actual colours define a realized test word. -/
abbrev wordOf {s t : S} (a b : Colour A (s,t)) (h : a ≠ b) : Word A :=
  ⟨s,t,a.val,b.val,fun he => h (Subtype.ext he)⟩

theorem wordOf_realized {s t : S} (a b : Colour A (s,t)) (h : a ≠ b) :
    Nonempty (Test (wordOf a b h)) :=
  ⟨⟨rep a,rep b,rep_colour a,rep_colour b⟩⟩

def encodePair {s t : S} (a b : Colour A (s,t)) (d : Bool) : Colour A (s,t) := if d then b else a

theorem encoded_colour {s t : S} (a b : Colour A (s,t)) (h : a ≠ b) (d : Bool) :
    (encodePair a b d).val = bitColour (wordOf a b h) d := by cases d <;> rfl

theorem cyclic_of_reads {s t : S} (a b : Colour A (s,t)) (h : a ≠ b)
    {f : Operation X 3} {g : Op (Fin 3)} (hr : Reads (wordOf a b h) f g) (hg : Cyclic g) :
    CyclicOn (op3 f) (s,t) a b := by
  apply cyclicOn_of_encoded_rule (op3 f) (s,t) (encodePair a b) g hg
  intro l m n
  let ds (i : Fin 3) : Domain (wordOf a b h) := ⟨rep (encodePair a b (triple l m n i)),by
    rw [rep_colour]; cases triple l m n i <;> [exact Or.inl rfl; exact Or.inr rfl]⟩
  have hs (i : Fin 3) : state (ds i) = triple l m n i := by
    apply bitColour_injective (wordOf a b h)
    exact (bitColour_state (wordOf a b h) (ds i)).symm.trans
      ((rep_colour _).trans (encoded_colour a b h _))
  have he : tuple3 (encodePair a b l) (encodePair a b m) (encodePair a b n) =
      fun i => encodePair a b (triple l m n i) := by
    funext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl
  apply Subtype.ext
  change (induced f (s,t) (tuple3 (encodePair a b l) (encodePair a b m) (encodePair a b n))).val = _
  rw [he]
  change colour A (edgeOp f (fun i => (ds i).val)) = _
  rw [hr ds,show (fun i => state (ds i)) = triple l m n from funext hs]
  exact (encoded_colour a b h _).symm

/-- Turn the binary semilattice into a ternary operation by an actual term. -/
def ternarize (f : Operation X 2) : Operation X 3 :=
  compose f (two (compose f (two (projection 0) (projection 1))) (projection 2))

theorem ternarize_preserves {f : Operation X 2} (hf : ListPreserving A f) : ListPreserving A (ternarize f) := by
  unfold ternarize
  apply compose_preserves hf
  intro i; rcases fin2_cases i with rfl | rfl
  · rw [two_zero]; apply compose_preserves hf
    intro j; rcases fin2_cases j with rfl | rfl <;> simp only [two_zero,two_one] <;> apply projection_preserves
  · rw [two_one]; exact projection_preserves 2

theorem ternarize_canonical {f : Operation X 2} (hf : Canonical (A := A) f) : Canonical (A := A) (ternarize f) := by
  unfold ternarize
  apply canonical_compose hf
  intro i; rcases fin2_cases i with rfl | rfl
  · rw [two_zero]; apply canonical_compose hf
    intro j; rcases fin2_cases j with rfl | rfl <;> simp only [two_zero,two_one] <;> apply canonical_projection
  · rw [two_one]; exact canonical_projection 2

def foldBits (g : Op (Fin 2)) : Op (Fin 3) := fun x => g (two (g (two (x 0) (x 1))) (x 2))

theorem ternarize_reads {p : Word A} {f : Operation X 2} {g : Op (Fin 2)}
    (hf : ListPreserving A f) (hr : Reads p f g) : Reads p (ternarize f) (foldBits g) := by
  let gs : Fin 2 → Operation X 3 := two (projection 0) (projection 1)
  let bs : Fin 2 → Op (Fin 3) := two (fun x => x 0) (fun x => x 1)
  have hgs (i : Fin 2) : ListPreserving A (gs i) := by
    rcases fin2_cases i with rfl | rfl <;> simp only [gs,two_zero,two_one] <;> apply projection_preserves
  have hbs (i : Fin 2) : Reads p (gs i) (bs i) := by
    rcases fin2_cases i with rfl | rfl <;> simp only [gs,bs,two_zero,two_one] <;> apply reads_projection
  have hin : Reads p (compose f gs) (fun x => g (two (x 0) (x 1))) := by
    have he (x : Fin 3 → Bool) : (fun i => bs i x) = two (x 0) (x 1) := by
      funext i; rcases fin2_cases i with rfl | rfl <;> simp [bs]
    simpa only [he] using reads_compose hr gs bs hgs hbs
  let fs : Fin 2 → Operation X 3 := two (compose f gs) (projection 2)
  let cs : Fin 2 → Op (Fin 3) := two (fun x => g (two (x 0) (x 1))) (fun x => x 2)
  have hfs (i : Fin 2) : ListPreserving A (fs i) := by
    rcases fin2_cases i with rfl | rfl
    · simpa only [fs,two_zero] using (compose_preserves hf hgs)
    · simpa only [fs,two_one] using (projection_preserves (A := A) (n := 3) 2)
  have hcs (i : Fin 2) : Reads p (fs i) (cs i) := by
    rcases fin2_cases i with rfl | rfl
    · exact hin
    · exact reads_projection p 2
  have he (x : Fin 3 → Bool) : (fun i => cs i x) = two (g (two (x 0) (x 1))) (x 2) := by
    funext i; rcases fin2_cases i with rfl | rfl <;> simp [cs]
  unfold ternarize foldBits
  simpa only [he,fs,gs] using reads_compose hr fs cs hfs hcs

theorem fold_and : foldBits (fun x => x 0 && x 1) = meet3 := by
  funext x; simp [foldBits,meet3]

theorem fold_or : foldBits (fun x => x 0 || x 1) = join3 := by
  funext x; simp [foldBits,join3]

theorem cyclic_pair {s t : S} (a b : Colour A (s,t)) (h : a ≠ b)
    (hp : FineTableMinorityPromotion.CanonicalPromoted (wordOf a b h)) :
    ∃ p : Poly (table A), CyclicOn p.op (s,t) a b := by
  rcases hp with ⟨f,hf,hc,hr⟩ | ⟨f,hf,hr,hc⟩
  · refine ⟨poly3 (ternarize_preserves hf) (ternarize_canonical (canonical_binary hf hc)),?_⟩
    rcases hr with hm | hm
    · have h' := ternarize_reads hf hm
      rw [fold_and] at h'
      exact cyclic_of_reads a b h h' meet3_cyclic
    · have h' := ternarize_reads hf hm
      rw [fold_or] at h'
      exact cyclic_of_reads a b h h' join3_cyclic
  · refine ⟨poly3 hf (canonical_ternary hc),?_⟩
    rcases hr with hm | hm
    · exact cyclic_of_reads a b h hm majority_cyclic
    · exact cyclic_of_reads a b h hm minority_cyclic

variable [Finite S] [∀ s t, Finite (A.Colour s t)]

/-- All realized pairs have actual canonical witnesses, hence one common
    conservative ternary WNU on the full finite list/triangle table. -/
theorem common_wnu (hp : ∀ p : Word A, Nonempty (Test p) → FineTableMinorityPromotion.CanonicalPromoted p) :
    ∃ f : Poly (table A), WNU f.op := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let (p : S × S) : Fintype (Colour A p) := Fintype.ofFinite _
  apply PairTerms.common_wnu
  intro p a b h
  exact cyclic_pair a b h (hp _ (wordOf_realized a b h))

/-- The actual list signature is finite, including every unary subset. -/
abbrev RelCode (A : Palette S X) :=
  (Σ p : S × S, Set (Colour A p)) ⊕ ((S × S) ⊕ (S × S × S))

def encodeRel : Rel A → RelCode A
  | .list p L => .inl ⟨p,L⟩
  | .conv s t => .inr (.inl (s,t))
  | .tri s t r => .inr (.inr (s,t,r))

def decodeRel : RelCode A → Rel A
  | .inl ⟨p,L⟩ => .list p L
  | .inr (.inl (s,t)) => .conv s t
  | .inr (.inr (s,t,r)) => .tri s t r

omit [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem decode_encode (r : Rel A) : decodeRel (encodeRel r) = r := by cases r <;> rfl

theorem finite_rel : Finite (Rel A) := by
  classical
  let (p : S × S) : Finite (Set (Colour A p)) := Finite.of_injective
    (fun L : Set (Colour A p) => fun c => decide (c ∈ L)) (by
      intro L M h
      ext c
      constructor <;> intro hc
      · exact of_decide_eq_true ((congrFun h c).symm.trans (decide_eq_true hc))
      · exact of_decide_eq_true ((congrFun h c).trans (decide_eq_true hc)))
  exact Finite.of_injective encodeRel (Function.LeftInverse.injective decode_encode)

/-- The checked table WNU transfers to the native tagged finite CSP. -/
theorem standard_wnu (hp : ∀ p : Word A, Nonempty (Test p) → FineTableMinorityPromotion.CanonicalPromoted p) :
    ∃ g : StandardLeafTable.Tagged (Colour A) → StandardLeafTable.Tagged (Colour A) →
        StandardLeafTable.Tagged (Colour A) → StandardLeafTable.Tagged (Colour A),
      (∀ a b c, g a b c = a ∨ g a b c = b ∨ g a b c = c) ∧
      StandardLeafTable.WNU3 g ∧
      Cslib.Logic.PL.CSP.HasPolymorphism (StandardLeafTable.arity (table A))
        (StandardLeafTable.sem (table A)) (StandardLeafTable.indexed g) :=
  (StandardLeafTable.conservative_wnu_iff (table A)).mp (common_wnu hp)

end
end NspFormalization.FineTableWNUBridge

namespace NspFormalization.FineTableWNUBridge
noncomputable section
open BinaryExtraction NativeSiteRecurrence PairTerms Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : RecurrentRanks A)
include hn hh hno hre

/-- The actual finite recurrent fine palette has a common conservative WNU,
    with no assumed canonical operations or word-space geometry. -/
theorem native_common_wnu : ∃ f : Poly (table A), WNU f.op :=
  common_wnu (FineEdgeResidualIndex.native_canonical_promotion hn hh hno hre)

/-- The corresponding conservative WNU of the native finite CSP template. -/
theorem native_standard_wnu :
    ∃ g : StandardLeafTable.Tagged (Colour A) → StandardLeafTable.Tagged (Colour A) →
        StandardLeafTable.Tagged (Colour A) → StandardLeafTable.Tagged (Colour A),
      (∀ a b c, g a b c = a ∨ g a b c = b ∨ g a b c = c) ∧
      StandardLeafTable.WNU3 g ∧
      Cslib.Logic.PL.CSP.HasPolymorphism (StandardLeafTable.arity (table A))
        (StandardLeafTable.sem (table A)) (StandardLeafTable.indexed g) :=
  (StandardLeafTable.conservative_wnu_iff (table A)).mp (native_common_wnu hn hh hno hre)

end
end NspFormalization.FineTableWNUBridge
