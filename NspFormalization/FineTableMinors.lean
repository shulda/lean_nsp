import NspFormalization.RelativeFamilyPins

namespace NspFormalization.FineTableMinors
noncomputable section
open BinaryExtraction FinitaryImplications FinitarySiteTransport RelativeOperations
open TernaryObstructionTransport BooleanTerms
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

/-- Actual fine-palette readback of a Boolean table, at arbitrary arity. -/
def Reads (p : Word A) {n : Nat} (f : Operation X n) (b : Op (Fin n)) : Prop :=
  ∀ xs : Fin n → Domain p,
    colour A (edgeOp f (fun i => (xs i).val)) = bitColour p (b (fun i => state (xs i)))

/-- Uniformity is about all actual representatives of the same word. -/
def UniformPair (p : Word A) {n : Nat} (f : Operation X n) : Prop :=
  ∀ xs ys : Fin n → Domain p, (∀ i, state (xs i) = state (ys i)) →
    colour A (edgeOp f (fun i => (xs i).val)) = colour A (edgeOp f (fun i => (ys i).val))

theorem Reads.uniform {p : Word A} {n : Nat} {f : Operation X n} {b : Op (Fin n)}
    (h : Reads p f b) : UniformPair p f := by
  intro xs ys he
  rw [h xs,h ys,show (fun i => state (xs i)) = (fun i => state (ys i)) from funext he]

theorem reads_projection (p : Word A) {n : Nat} (i : Fin n) :
    Reads p (NspFormalization.projection i) (fun x => x i) :=
  fun xs => bitColour_state p (xs i)

theorem reads_of_native (p : Word A) {n : Nat} {f : Operation X n} {b : Op (Fin n)}
    (hf : ListPreserving A f)
    (h : ∀ xs : Fin n → Domain p, state (FinitarySiteTransport.op (unrestrictedClone A) p f hf xs) =
      b (fun i => state (xs i))) : Reads p f b := by
  intro xs
  exact (bitColour_state p (FinitarySiteTransport.op (unrestrictedClone A) p f hf xs)).trans
    (congrArg (bitColour p) (h xs))

/-- All argument positions are real operations and the same composition
    is used at every typed pair. -/
theorem reads_compose {p : Word A} {n m : Nat} {f : Operation X n} {b : Op (Fin n)}
    (h : Reads p f b) (gs : Fin n → Operation X m) (cs : Fin n → Op (Fin m))
    (hg : ∀ i, ListPreserving A (gs i)) (hr : ∀ i, Reads p (gs i) (cs i)) :
    Reads p (compose f gs) (fun x => b (fun i => cs i x)) := by
  intro xs
  let ys (i : Fin n) : Domain p := FinitarySiteTransport.op (unrestrictedClone A) p (gs i) (hg i) xs
  have hy (i : Fin n) : state (ys i) = cs i (fun j => state (xs j)) :=
    bitColour_injective p ((bitColour_state p (ys i)).symm.trans (hr i xs))
  change colour A (edgeOp f (fun i => (ys i).val)) = _
  rw [h ys,show (fun i => state (ys i)) = (fun i => cs i (fun j => state (xs j))) from funext hy]

def movedMinor {n m : Nat} (f : Operation X n) (k : Fin n → Fin m)
    (a : Fin n → Relabelling A) : Operation X m :=
  compose f (fun i => postcompose (a i) (NspFormalization.projection (k i)))

theorem movedMinor_preserves {n m : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (k : Fin n → Fin m) (a : Fin n → Relabelling A) : ListPreserving A (movedMinor f k a) :=
  compose_preserves hf (fun i => postcompose_preserves (a i) (projection_preserves (k i)))

theorem movedMinor_reads {p : Word A} {n m : Nat} {f : Operation X n} {b : Op (Fin n)}
    (h : Reads p f b) (k : Fin n → Fin m) (a : Fin n → Relabelling A) :
    Reads p (movedMinor f k a) (BooleanTerms.minor b k) := by
  apply reads_compose h
  · intro i; exact postcompose_preserves (a i) (projection_preserves (k i))
  · intro i xs
    change colour A (mapEdge (a i) (xs (k i)).val) = _
    exact (colour_mapEdge _ _).trans (bitColour_state p _)

/-- Align repetitions by independently chosen actual automorphisms. -/
theorem align_minor (ht : (full A).EdgeTransitive) {p : Word A} {n m : Nat}
    (f : Operation X n) (xs : Fin n → Domain p) (ys : Fin m → Domain p)
    (k : Fin n → Fin m) (he : ∀ i, state (ys (k i)) = state (xs i)) :
    ∃ a : Fin n → Relabelling A,
      edgeOp (movedMinor f k a) (fun i => (ys i).val) = edgeOp f (fun i => (xs i).val) := by
  classical
  have h (i : Fin n) := ht p.s p.t (ys (k i)).val (xs i).val ((state_eq _ _).mp (he i))
  choose a _ ha using h
  exact ⟨a,congrArg (edgeOp f) (funext ha)⟩

/-- A canonical binary operation has one selector on each ordered mixed word. -/
def CanonicalBinary (f : Operation X 2) : Prop :=
  ∀ p : Word A, ∃ r : Fin 2, ∀ t : Test p, t.chooses f r

def KeepsChoices (f g : Operation X 2) : Prop :=
  ∀ (p : Word A) (r : Fin 2), Context.Uniform f p r → ∀ t : Test p, t.chooses g r

section Extraction
variable [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
variable (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
include hh

theorem canonical_replacement {f : Operation X 2} (hf : ListPreserving A f)
    {p : Word A} (t : Test p) (r : Fin 2) (hr : t.chooses f r) :
    ∃ g : Operation X 2, ListPreserving A g ∧ CanonicalBinary (A := A) g ∧
      (∀ z : Test p, z.chooses g r) ∧ KeepsChoices (A := A) f g := by
  obtain ⟨c,g,hg,ht,hp,hu⟩ := (full A).canonical_replacement (full_compact hh)
    (full_edge_transitive hh) ((full_allowed f).mpr hf) t r hr
  exact ⟨g,(full_allowed g).mp hg,fun q => ⟨c q,ht q⟩,
    fun z => hp ▸ ht p z,fun q k h z => hu q k h ▸ ht q z⟩


end Extraction

theorem binary_edge (p : Word A) (f : Operation X 2) (xs : Fin 2 → Domain p) :
    edgeOp f (fun i => (xs i).val) = applyEdge f (xs 0).val (xs 1).val := by
  rw [← edgeOp_two]
  exact congrArg (edgeOp f) (two_eta (fun i => (xs i).val)).symm

/-- Read the two actual edges of an oriented mixed word in the original
    Boolean coordinates. -/
def testRow (p : Word A) (d : Bool) (t : Test (oriented p d)) : Fin 2 → Domain p :=
  two ⟨t.first,by cases d; exact Or.inl t.first_colour; exact Or.inr t.first_colour⟩
    ⟨t.second,by cases d; exact Or.inr t.second_colour; exact Or.inl t.second_colour⟩

theorem testRow_states (p : Word A) (d : Bool) (t : Test (oriented p d)) :
    (fun i => state (testRow p d t i)) = two d (!d) := by
  funext i
  rcases fin2_cases i with rfl | rfl
  · simp only [testRow,two_zero]
    cases d
    · exact (state_false _).mpr t.first_colour
    · exact (state_true _).mpr t.first_colour
  · simp only [testRow,two_one]
    cases d
    · exact (state_true _).mpr t.second_colour
    · exact (state_false _).mpr t.second_colour

theorem testRow_output (p : Word A) (d : Bool) (t : Test (oriented p d)) (f : Operation X 2) :
    edgeOp f (fun i => (testRow p d t i).val) = t.output f := by
  rw [binary_edge]
  simp only [testRow,two_zero,two_one]
  rfl

def rowTest (p : Word A) (xs : Fin 2 → Domain p) (h : state (xs 0) ≠ state (xs 1)) :
    Test (oriented p (state (xs 0))) where
  first := (xs 0).val
  second := (xs 1).val
  first_colour := bitColour_state p (xs 0)
  second_colour := by
    change colour A (xs 1).val = bitColour p (!(state (xs 0)))
    rw [bitColour_state]
    congr 1
    cases h0 : state (xs 0) <;> cases h1 : state (xs 1) <;> simp_all

theorem rowTest_output (p : Word A) (xs : Fin 2 → Domain p) (h : state (xs 0) ≠ state (xs 1))
    (f : Operation X 2) : (rowTest p xs h).output f = edgeOp f (fun i => (xs i).val) :=
  (binary_edge p f xs).symm

theorem constant_row {p : Word A} {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (xs : Fin n → Domain p) (d : Bool) (he : ∀ i, state (xs i) = d) :
    colour A (edgeOp f (fun i => (xs i).val)) = bitColour p d := by
  obtain ⟨i,hi⟩ := edgeOp_colour hf (fun i => (xs i).val)
  exact hi.trans ((bitColour_state p (xs i)).trans (congrArg (bitColour p) (he i)))

theorem binary_same_states {p : Word A} {f : Operation X 2} (hf : ListPreserving A f)
    (xs : Fin 2 → Domain p) (he : state (xs 0) = state (xs 1)) :
    colour A (edgeOp f (fun i => (xs i).val)) = bitColour p (state (xs 0)) :=
  constant_row hf xs _ (fun i => by rcases fin2_cases i with rfl | rfl; rfl; exact he.symm)

/-- Canonical replacement really retains every entire uniform pair table,
    including both mixed orders and the forced constant words. -/
theorem keeps_reads {p : Word A} {f g : Operation X 2} (hf : ListPreserving A f)
    (hg : ListPreserving A g) (hk : KeepsChoices (A := A) f g)
    {b : Op (Fin 2)} (hr : Reads p f b) : Reads p g b := by
  intro xs
  have old := hr xs
  by_cases h : state (xs 0) = state (xs 1)
  · exact (binary_same_states hg xs h).trans ((binary_same_states hf xs h).symm.trans old)
  let t := rowTest p xs h
  have hnot : state (xs 1) = !(state (xs 0)) := by
    cases h0 : state (xs 0) <;> cases h1 : state (xs 1)
    · exact (h (h0.trans h1.symm)).elim
    · rfl
    · rfl
    · exact (h (h0.trans h1.symm)).elim
  have hbits : (fun i => state (xs i)) = two (state (xs 0)) (!(state (xs 0))) := by
    funext i
    rcases fin2_cases i with rfl | rfl
    · rfl
    · exact hnot.trans (two_one _ _).symm
  have same (z : Test (oriented p (state (xs 0)))) : colour A (z.output f) = colour A (t.output f) := by
    calc
      _ = colour A (edgeOp f (fun i => (testRow p (state (xs 0)) z i).val)) :=
        congrArg (colour A (s := p.s) (t := p.t)) (testRow_output p _ z f).symm
      _ = bitColour p (b (fun i => state (testRow p (state (xs 0)) z i))) := hr _
      _ = bitColour p (b (fun i => state (xs i))) := by rw [testRow_states,hbits]
      _ = colour A (edgeOp f (fun i => (xs i).val)) := old.symm
      _ = _ := congrArg (colour A (s := p.s) (t := p.t)) (rowTest_output p xs h f).symm
  obtain ⟨r,hr'⟩ : ∃ r : Fin 2, t.chooses f r := by
    rcases t.chooses_some hf with h0 | h1
    · exact ⟨0,h0⟩
    · exact ⟨1,h1⟩
  have hu : Context.Uniform f (oriented p (state (xs 0))) r :=
    ⟨⟨t⟩,fun z => (same z).trans hr'⟩
  have eg : colour A (edgeOp g (fun i => (xs i).val)) = colour A (t.output g) :=
    congrArg (colour A (s := p.s) (t := p.t)) (rowTest_output p xs h g).symm
  have ef : colour A (t.output f) = colour A (edgeOp f (fun i => (xs i).val)) :=
    congrArg (colour A (s := p.s) (t := p.t)) (rowTest_output p xs h f)
  exact eg.trans (((hk _ r hu t).trans hr'.symm).trans (ef.trans old))


/-- A binary operation having the prescribed table on a realized pair can
    be made canonical without changing that table. -/
theorem promote_binary [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) {p : Word A}
    (hp : Nonempty (Test p)) {f : Operation X 2} (hf : ListPreserving A f)
    {b : Op (Fin 2)} (hr : Reads p f b) :
    ∃ g : Operation X 2, ListPreserving A g ∧ CanonicalBinary (A := A) g ∧ Reads p g b := by
  obtain ⟨t⟩ := hp
  obtain ⟨r,h⟩ : ∃ r : Fin 2, t.chooses f r := by
    rcases t.chooses_some hf with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  obtain ⟨g,hg,hc,_,hk⟩ := canonical_replacement hh hf t r h
  exact ⟨g,hg,hc,keeps_reads hf hg hk hr⟩

def repeatMinor : Fin 3 → Fin 2 := fun i => if i = 2 then 1 else 0

theorem meet_minor : BooleanTerms.minor meet3 repeatMinor = fun x => x 0 && x 1 := by
  funext x
  change ((x 0 && x 0) && x 1) = (x 0 && x 1)
  cases x 0 <;> rfl

theorem join_minor : BooleanTerms.minor join3 repeatMinor = fun x => x 0 || x 1 := by
  funext x
  change ((x 0 || x 0) || x 1) = (x 0 || x 1)
  cases x 0 <;> rfl

/-- The semilattice case needs only one binary minor and canonical
    replacement. The result is a real operation on the full palette. -/
theorem semilattice_promotion [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) {p : Word A}
    (hp : Nonempty (Test p)) {f : Operation X 3} (hf : ListPreserving A f)
    (b : Op (Fin 3)) (hr : Reads p f b) (hb : b = meet3 ∨ b = join3) :
    ∃ g : Operation X 2, ListPreserving A g ∧ CanonicalBinary (A := A) g ∧
      (Reads p g (fun x => x 0 && x 1) ∨ Reads p g (fun x => x 0 || x 1)) := by
  let a : Fin 3 → Relabelling A := fun _ => Relabelling.id A
  obtain ⟨g,hg,hc,ht⟩ := promote_binary hh hp (movedMinor_preserves hf repeatMinor a)
    (movedMinor_reads hr repeatMinor a)
  refine ⟨g,hg,hc,?_⟩
  rcases hb with rfl | rfl
  · rw [meet_minor] at ht; exact Or.inl ht
  · rw [join_minor] at ht; exact Or.inr ht

/-- A canonical binary operation is uniform on every two-state domain. -/
theorem canonical_reads {f : Operation X 2} (hf : ListPreserving A f)
    (hc : CanonicalBinary (A := A) f) (p : Word A) : ∃ b : Op (Fin 2), Reads p f b := by
  obtain ⟨r,hr⟩ := hc p
  obtain ⟨t,ht⟩ := hc (opposite p)
  let b : Op (Fin 2) := fun x => if x 0 = x 1 then x 0 else
    if x 0 = false then decide (r = 1) else decide (t = 0)
  refine ⟨b,reads_of_native p hf ?_⟩
  intro xs
  have he : FinitarySiteTransport.op (unrestrictedClone A) p f hf xs =
      RelativeNativeTransport.combine (unrestrictedClone A) p f hf (xs 0) (xs 1) := by
    unfold RelativeNativeTransport.combine
    rw [two_eta]
  rw [he,RelativeNativeTransport.bit_table (unrestrictedClone A) p f hf r t hr ht]

theorem canonical_rigid {f : Operation X 2} (hf : ListPreserving A f)
    (hc : CanonicalBinary (A := A) f) (p : Word A)
    (hrig : ¬ RelativeNativeTransport.MixedConstant (unrestrictedClone A) p) :
    Reads p f (fun x => x 0) ∨ Reads p f (fun x => x 1) := by
  obtain ⟨r,hr⟩ := hc p
  obtain ⟨t,ht⟩ := hc (opposite p)
  have he (xs : Fin 2 → Domain p) : FinitarySiteTransport.op (unrestrictedClone A) p f hf xs =
      RelativeNativeTransport.combine (unrestrictedClone A) p f hf (xs 0) (xs 1) := by
    unfold RelativeNativeTransport.combine
    rw [two_eta]
  rcases RelativeNativeTransport.choice_table (unrestrictedClone A) p f hf r t hr ht with h | h | h
  · exact Or.inl (reads_of_native p hf (fun xs => (congrArg state (he xs)).trans (h (xs 0) (xs 1))))
  · exact Or.inr (reads_of_native p hf (fun xs => (congrArg state (he xs)).trans (h (xs 0) (xs 1))))
  · exact (hrig h).elim

/-- Collapse all positions whose bit equals the intended output to the
    first variable, the other positions to the second variable. -/
def selectorIndex (w : Op (Fin 3)) (b : Fin 3 → Bool) : Fin 3 → Fin 2 :=
  fun i => if b i = w b then 0 else 1

theorem selector_minor (w : Op (Fin 3)) (hi : Idempotent w) (hd : SelfDual w)
    (b : Fin 3 → Bool) : BooleanTerms.minor w (selectorIndex w b) = fun x => x 0 := by
  funext x
  unfold BooleanTerms.minor
  by_cases hx : x 0 = x 1
  · have he : (fun i => x (selectorIndex w b i)) = fun _ => x 0 := by
      funext i; rcases fin2_cases (selectorIndex w b i) with h | h <;> rw [h]; exact hx.symm
    rw [he,hi]
  by_cases h : x 0 = w b
  · have he : (fun i => x (selectorIndex w b i)) = b := by
      funext i
      unfold selectorIndex
      by_cases h' : b i = w b
      · rw [ite_eq_left h',h,h']
      · rw [ite_eq_right h']
        cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hb : b i <;> cases hw : w b <;>
          simp_all
    rw [he,h]
  · have he : (fun i => x (selectorIndex w b i)) = neg b := by
      funext i
      unfold selectorIndex neg
      by_cases h' : b i = w b
      · rw [ite_eq_left h',h']
        cases hx0 : x 0 <;> cases hw : w b <;> simp_all
      · rw [ite_eq_right h']
        cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hb : b i <;> cases hw : w b <;>
          simp_all
    rw [he,hd]
    cases hx0 : x 0 <;> cases hw : w b <;> simp_all

def orientTest (p : Word A) (d : Bool) (t : Test p) : Test (oriented p d) := by
  cases d
  · exact t
  · exact ⟨t.second,t.first,t.second_colour,t.first_colour⟩

/-- A disagreeing ternary test gives an actual binary minor whose
    target table is first projection, but which chooses the other colour
    on the indicated oriented test. -/
theorem disagreeing_minor (ht : (full A).EdgeTransitive) {p q : Word A}
    (hp : Nonempty (Test p)) {f : Operation X 3} (hf : ListPreserving A f)
    (w : Op (Fin 3)) (hi : Idempotent w) (hd : SelfDual w) (hq : Reads q f w)
    (xs : Fin 3 → Domain p) (hbad : ¬ Hits p w f xs) :
    ∃ (g : Operation X 2) (d : Bool) (t : Test (oriented p d)),
      ListPreserving A g ∧ Reads q g (fun x => x 0) ∧ t.chooses g 1 := by
  let b : Fin 3 → Bool := fun i => state (xs i)
  let d := w b
  let k := selectorIndex w b
  obtain ⟨t₀⟩ := hp
  let t := orientTest p d t₀
  let ys := testRow p d t
  have hy : (fun i => state (ys i)) = two d (!d) := testRow_states p d t
  have he (i : Fin 3) : state (ys (k i)) = state (xs i) := by
    change (fun j => state (ys j)) (k i) = b i
    rw [hy]
    unfold k selectorIndex
    by_cases h : b i = w b
    · rw [ite_eq_left h,two_zero]; exact h.symm
    · rw [ite_eq_right h,two_one]
      change (!(w b)) = b i
      cases h₁ : b i <;> cases h₂ : w b <;> simp_all
  obtain ⟨a,ha⟩ := align_minor ht f xs ys k he
  let g := movedMinor f k a
  have hg : ListPreserving A g := movedMinor_preserves hf k a
  have hq' := movedMinor_reads hq k a
  rw [selector_minor w hi hd b] at hq'
  refine ⟨g,d,t,hg,hq',?_⟩
  rcases t.chooses_some hg with h0 | h1
  · exfalso
    apply hbad
    unfold Hits output desired
    change colour A (edgeOp f (fun i => (xs i).val)) = bitColour p d
    have e : edgeOp g (fun i => (ys i).val) = t.output g := testRow_output p d t g
    exact (congrArg (colour A (s := p.s) (t := p.t)) ha.symm).trans
      ((congrArg (colour A (s := p.s) (t := p.t)) e).trans h0)
  · exact h1

/-- Canonical replacement of the opposing minor retains the target
    projection. On a rigid pair the opposite witnessed choice forces the
    whole second projection table. -/
theorem opposing_selector [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) {p q : Word A}
    (hp : Nonempty (Test p)) (hrig : ¬ RelativeNativeTransport.MixedConstant (unrestrictedClone A) p)
    {f : Operation X 3} (hf : ListPreserving A f) (w : Op (Fin 3))
    (hi : Idempotent w) (hd : SelfDual w) (hq : Reads q f w)
    (xs : Fin 3 → Domain p) (hbad : ¬ Hits p w f xs) :
    ∃ g : Operation X 2, ListPreserving A g ∧ CanonicalBinary (A := A) g ∧
      Reads q g (fun x => x 0) ∧ Reads p g (fun x => x 1) := by
  obtain ⟨g,d,t,hg,hq',h1⟩ := disagreeing_minor (full_edge_transitive hh) hp hf w hi hd hq xs hbad
  obtain ⟨h,hh',hc,h1',hk⟩ := canonical_replacement hh hg t 1 h1
  refine ⟨h,hh',hc,keeps_reads hg hh' hk hq',?_⟩
  rcases canonical_rigid hh' hc p hrig with h0 | h1''
  · exfalso
    have e := h0 (testRow p d t)
    rw [testRow_states] at e
    change colour A (edgeOp h (fun i => (testRow p d t i).val)) = bitColour p d at e
    have ht : t.chooses h 0 := (congrArg (colour A (s := p.s) (t := p.t))
      (testRow_output p d t h).symm).trans e
    have he := t.chooses_unique ht (h1' t)
    omega
  · exact h1''

/-- The same substitution is performed on the real operation in every
    sort. The first coordinate is the common anchor. -/
def repair (f : Operation X 3) (g : Operation X 2) : Operation X 3 :=
  compose f (fun i => compose g (two (NspFormalization.projection i) (NspFormalization.projection 0)))

theorem repair_preserves {f : Operation X 3} {g : Operation X 2}
    (hf : ListPreserving A f) (hg : ListPreserving A g) : ListPreserving A (repair f g) :=
  compose_preserves hf (fun i => compose_preserves hg (fun j => by
    rcases fin2_cases j with rfl | rfl
    · exact projection_preserves i
    · exact projection_preserves 0))

theorem repair_target {q : Word A} {f : Operation X 3} {g : Operation X 2} {w : Op (Fin 3)}
    (hq : Reads q f w) (hg : ListPreserving A g) (ht : Reads q g (fun x => x 0)) :
    Reads q (repair f g) w := by
  have hr (i : Fin 3) : Reads q (compose g (two (NspFormalization.projection i) (NspFormalization.projection 0))) (fun x => x i) := by
    apply reads_compose (cs := two (fun x => x i) (fun x => x 0)) ht
    · intro j; rcases fin2_cases j with rfl | rfl; exact projection_preserves i; exact projection_preserves 0
    · intro j; rcases fin2_cases j with rfl | rfl; exact reads_projection q i; exact reads_projection q 0
  exact reads_compose hq _ (fun i x => x i) (fun i => compose_preserves hg (fun j => by
    rcases fin2_cases j with rfl | rfl; exact projection_preserves i; exact projection_preserves 0)) hr

theorem repair_pair {p : Word A} {f : Operation X 3} {g : Operation X 2}
    (hf : ListPreserving A f) (ht : Reads p g (fun x => x 1)) :
    Reads p (repair f g) (fun x => x 0) := by
  have hr (i : Fin 3) : Reads p (compose g (two (NspFormalization.projection i) (NspFormalization.projection 0))) (fun x => x 0) := by
    apply reads_compose (cs := two (fun x => x i) (fun x => x 0)) ht
    · intro j; rcases fin2_cases j with rfl | rfl; exact projection_preserves i; exact projection_preserves 0
    · intro j; rcases fin2_cases j with rfl | rfl; exact reads_projection p i; exact reads_projection p 0
  intro xs
  let gs (i : Fin 3) := compose g (two (NspFormalization.projection i) (NspFormalization.projection 0))
  obtain ⟨i,hi⟩ := edgeOp_colour hf (fun i => edgeOp (gs i) (fun j => (xs j).val))
  exact hi.trans (hr i xs)

/-- Uniformity on every previously treated pair is preserved, even when
    its actual table changes under the canonical substitution. -/
theorem repair_uniform {p : Word A} {f : Operation X 3} {g : Operation X 2}
    (hg : ListPreserving A g) (hc : CanonicalBinary (A := A) g) (hu : UniformPair p f) :
    UniformPair p (repair f g) := by
  obtain ⟨b,hb⟩ := canonical_reads hg hc p
  let gs (i : Fin 3) := compose g (two (NspFormalization.projection i) (NspFormalization.projection 0))
  have hs (i : Fin 3) : ListPreserving A (gs i) := compose_preserves hg (fun j => by
    rcases fin2_cases j with rfl | rfl; exact projection_preserves i; exact projection_preserves 0)
  have hr (i : Fin 3) : Reads p (gs i) (fun x => b (two (x i) (x 0))) := by
    apply reads_compose (cs := fun j x => two (x i) (x 0) j) hb
    · intro j; rcases fin2_cases j with rfl | rfl; exact projection_preserves i; exact projection_preserves 0
    · intro j; rcases fin2_cases j with rfl | rfl; exact reads_projection p i; exact reads_projection p 0
  intro xs ys he
  let us (i : Fin 3) := FinitarySiteTransport.op (unrestrictedClone A) p (gs i) (hs i) xs
  let vs (i : Fin 3) := FinitarySiteTransport.op (unrestrictedClone A) p (gs i) (hs i) ys
  have he' (i : Fin 3) : state (us i) = state (vs i) := (state_eq _ _).mpr ((hr i).uniform xs ys he)
  exact hu us vs he'


/-- One complete rigid-pair step. The target table is unchanged; every
    previously uniform pair remains uniform. -/
theorem rigid_promotion [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) {p q : Word A}
    (hp : Nonempty (Test p)) (hrig : ¬ RelativeNativeTransport.MixedConstant (unrestrictedClone A) p)
    {f : Operation X 3} (hf : ListPreserving A f) (w : Op (Fin 3))
    (hi : Idempotent w) (hd : SelfDual w) (hq : Reads q f w) :
    ∃ g : Operation X 3, ListPreserving A g ∧ Reads q g w ∧ UniformPair p g ∧
      ∀ r : Word A, UniformPair r f → UniformPair r g := by
  classical
  by_cases h : Reads p f w
  · exact ⟨f,hf,hq,h.uniform,fun _ e => e⟩
  · have h' : ∃ xs : Triple p, ¬ Hits p w f xs := by
      by_contra hn
      apply h
      intro xs
      by_contra hbad
      exact hn ⟨xs,hbad⟩
    obtain ⟨xs,hbad⟩ := h'
    obtain ⟨g,hg,hc,ht,hp'⟩ := opposing_selector hh hp hrig hf w hi hd hq xs hbad
    exact ⟨repair f g,repair_preserves hf hg,repair_target hq hg ht,
      (repair_pair hf hp').uniform,fun _ hu => repair_uniform hg hc hu⟩

/-- Iterate on a finite family of rigid pairs without resetting previously
    established uniformity. -/
theorem rigid_family [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) {q : Word A}
    (P : List (Word A)) (hP : ∀ p ∈ P, Nonempty (Test p) ∧
      ¬ RelativeNativeTransport.MixedConstant (unrestrictedClone A) p)
    {f : Operation X 3} (hf : ListPreserving A f) (w : Op (Fin 3))
    (hi : Idempotent w) (hd : SelfDual w) (hq : Reads q f w) :
    ∃ g : Operation X 3, ListPreserving A g ∧ Reads q g w ∧
      (∀ p ∈ P, UniformPair p g) ∧ ∀ r : Word A, UniformPair r f → UniformPair r g := by
  induction P generalizing f with
  | nil => exact ⟨f,hf,hq,by simp,fun _ h => h⟩
  | cons p P ih =>
    obtain ⟨g,hg,hgq,hgP,hgu⟩ := ih (fun r hr => hP r (List.mem_cons_of_mem _ hr)) hf hq
    have hp := hP p (List.mem_cons_self ..)
    obtain ⟨g',hg',hgq',hgp',hgu'⟩ := rigid_promotion hh hp.1 hp.2 hg w hi hd hgq
    refine ⟨g',hg',hgq',?_,fun r hr => hgu' r (hgu r hr)⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hgp'
    · exact hgu' r (hgP r hr)

end
end NspFormalization.FineTableMinors
