import NspFormalization.FineTableMinors

namespace NspFormalization.FineTableDistinctMinor
noncomputable section
open BinaryExtraction FinitaryImplications FinitarySiteTransport RelativeOperations
open TernaryObstructionTransport BooleanTerms FineTableMinors
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

/-- The actual domain edge obtained by relabelling one of the inputs. -/
def minorInput {p : Word A} {n m : Nat} (xs : Fin m → Domain p)
    (k : Fin n → Fin m) (a : Fin n → Relabelling A) (i : Fin n) : Domain p :=
  ⟨mapEdge (a i) (xs (k i)).val, by
    rw [colour_mapEdge]; exact (xs (k i)).property⟩

theorem minorInput_state {p : Word A} {n m : Nat} (xs : Fin m → Domain p)
    (k : Fin n → Fin m) (a : Fin n → Relabelling A) (i : Fin n) :
    state (minorInput xs k a i) = state (xs (k i)) :=
  (state_eq _ _).mpr (colour_mapEdge _ _)

/-- Uniformity of the actual ternary table makes every minor uniform,
    without another compactness or canonical-extraction argument. -/
theorem movedMinor_uniform {p : Word A} {n m : Nat} {f : Operation X n}
    (hu : UniformPair p f) (k : Fin n → Fin m) (a : Fin n → Relabelling A) :
    UniformPair p (movedMinor f k a) := by
  intro xs ys he
  exact hu (minorInput xs k a) (minorInput ys k a) (fun i =>
    (minorInput_state xs k a i).trans ((he (k i)).trans (minorInput_state ys k a i).symm))

theorem canonical_of_uniform {g : Operation X 2} (hg : ListPreserving A g)
    (hu : ∀ p : Word A, UniformPair p g) : CanonicalBinary (A := A) g := by
  classical
  intro p
  by_cases hp : Nonempty (Test p)
  · obtain ⟨t⟩ := hp
    obtain ⟨r,hr⟩ : ∃ r : Fin 2, t.chooses g r := by
      rcases t.chooses_some hg with h | h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    refine ⟨r,fun z => ?_⟩
    let xs := testRow p false z
    let ys := testRow p false t
    have e : ∀ i, state (xs i) = state (ys i) := by
      intro i
      exact (congrFun (testRow_states p false z) i).trans (congrFun (testRow_states p false t) i).symm
    have h := hu p xs ys e
    change colour A (edgeOp g (fun i => (testRow p false z i).val)) =
      colour A (edgeOp g (fun i => (testRow p false t i).val)) at h
    exact (congrArg (colour A (s := p.s) (t := p.t)) (testRow_output p false z g).symm).trans
      (h.trans ((congrArg (colour A (s := p.s) (t := p.t)) (testRow_output p false t g)).trans hr))
  · exact ⟨0,fun t => (hp ⟨t⟩).elim⟩

/-- A disagreeing test yields a globally canonical binary minor, now
    without requiring rigidity on the disagreeing pair. Only one ordered
    mixed input on that pair must choose the second colour. -/
theorem distinct_opposing_minor (ht : (full A).EdgeTransitive) {p q : Word A}
    (hp : Nonempty (Test p)) {f : Operation X 3} (hf : ListPreserving A f)
    (hu : ∀ p : Word A, UniformPair p f)
    (w : Op (Fin 3)) (hi : Idempotent w) (hd : SelfDual w) (hq : Reads q f w)
    (xs : Fin 3 → Domain p) (hbad : ¬ Hits p w f xs) :
    ∃ (g : Operation X 2) (d : Bool),
      ListPreserving A g ∧ CanonicalBinary (A := A) g ∧ Reads q g (fun x => x 0) ∧
      ∀ t : Test (oriented p d), t.chooses g 1 := by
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
  have hc := canonical_of_uniform hg (fun p => movedMinor_uniform (hu p) k a)
  have hsecond : t.chooses g 1 := by
    rcases t.chooses_some hg with h0 | h1
    · exfalso
      apply hbad
      unfold Hits output desired
      change colour A (edgeOp f (fun i => (xs i).val)) = bitColour p d
      have e : edgeOp g (fun i => (ys i).val) = t.output g := testRow_output p d t g
      exact (congrArg (colour A (s := p.s) (t := p.t)) ha.symm).trans
        ((congrArg (colour A (s := p.s) (t := p.t)) e).trans h0)
    · exact h1
  obtain ⟨r,hr⟩ := hc (oriented p d)
  have e := t.chooses_unique (hr t) hsecond
  exact ⟨g,d,hg,hc,hq',fun z => e ▸ hr z⟩

/-- Replace only argument i by the binary minor on arguments i and j. -/
def substituteArgs (g : Operation X 2) (i j : Fin 3) (k : Fin 3) : Operation X 3 :=
  if k = i then compose g (two (projection i) (projection j)) else projection k

def substitute (f : Operation X 3) (g : Operation X 2) (i j : Fin 3) : Operation X 3 :=
  compose f (substituteArgs g i j)

theorem substituteArgs_preserves {g : Operation X 2} (hg : ListPreserving A g)
    (i j k : Fin 3) : ListPreserving A (substituteArgs g i j k) := by
  unfold substituteArgs
  split
  · apply compose_preserves hg
    intro r; rcases fin2_cases r with rfl | rfl
    · exact projection_preserves i
    · exact projection_preserves j
  · exact projection_preserves k

theorem substitute_preserves {f : Operation X 3} {g : Operation X 2}
    (hf : ListPreserving A f) (hg : ListPreserving A g) (i j : Fin 3) :
    ListPreserving A (substitute f g i j) :=
  compose_preserves hf (substituteArgs_preserves hg i j)

def substituteBits (b : Op (Fin 2)) (i j k : Fin 3) : Op (Fin 3) :=
  fun x => if k = i then b (two (x i) (x j)) else x k

theorem substituteArgs_reads {p : Word A} {g : Operation X 2} {b : Op (Fin 2)}
    (hr : Reads p g b) (i j k : Fin 3) : Reads p (substituteArgs g i j k) (substituteBits b i j k) := by
  unfold substituteArgs substituteBits
  by_cases e : k = i
  · simp only [ite_eq_left e]
    apply reads_compose (cs := fun r x => two (x i) (x j) r) hr
    · intro r; rcases fin2_cases r with rfl | rfl; exact projection_preserves i; exact projection_preserves j
    · intro r; rcases fin2_cases r with rfl | rfl; exact reads_projection p i; exact reads_projection p j
  · simp only [ite_eq_right e]
    exact reads_projection p k

theorem substitute_target {q : Word A} {f : Operation X 3} {g : Operation X 2} {w : Op (Fin 3)}
    (hq : Reads q f w) (hg : ListPreserving A g) (ht : Reads q g (fun x => x 0))
    (i j : Fin 3) : Reads q (substitute f g i j) w := by
  have hr (k : Fin 3) : Reads q (substituteArgs g i j k) (fun x => x k) := by
    have h := substituteArgs_reads ht i j k
    have e : substituteBits (fun x => x 0) i j k = (fun x => x k) := by
      funext x; unfold substituteBits; by_cases e : k = i <;> simp [e]
    rwa [e] at h
  exact reads_compose hq _ (fun k x => x k) (substituteArgs_preserves hg i j) hr

theorem substitute_uniform {p : Word A} {f : Operation X 3} {g : Operation X 2}
    (hg : ListPreserving A g) (hc : CanonicalBinary (A := A) g) (hu : UniformPair p f)
    (i j : Fin 3) : UniformPair p (substitute f g i j) := by
  obtain ⟨b,hb⟩ := canonical_reads hg hc p
  have hr := substituteArgs_reads hb i j
  intro xs ys he
  let us (k : Fin 3) := FinitarySiteTransport.op (unrestrictedClone A) p (substituteArgs g i j k)
    (substituteArgs_preserves hg i j k) xs
  let vs (k : Fin 3) := FinitarySiteTransport.op (unrestrictedClone A) p (substituteArgs g i j k)
    (substituteArgs_preserves hg i j k) ys
  have he' (k : Fin 3) : state (us k) = state (vs k) :=
    (state_eq _ _).mpr ((hr k).uniform xs ys he)
  exact hu us vs he'

/-- Real readback of a binary substitution, with the other positions
    left exactly unchanged. -/
def substitutedEdges {s t : S} (g : Operation X 2) (i j : Fin 3)
    (es : Fin 3 → Edge X s t) : Fin 3 → Edge X s t :=
  fun k => if k = i then applyEdge g (es i) (es j) else es k

theorem edge_substituteArgs {s t : S} (g : Operation X 2) (i j k : Fin 3)
    (es : Fin 3 → Edge X s t) :
    edgeOp (substituteArgs g i j k) es = substitutedEdges g i j es k := by
  unfold substituteArgs substitutedEdges
  by_cases e : k = i
  · simp only [ite_eq_left e]
    change edgeOp g (fun r => edgeOp (two (projection i) (projection j) r) es) = _
    rw [← edgeOp_two]
    apply congrArg (edgeOp g)
    funext r; rcases fin2_cases r with rfl | rfl <;> rfl
  · simp only [ite_eq_right e]
    rfl

theorem edge_substitute {s t : S} (f : Operation X 3) (g : Operation X 2) (i j : Fin 3)
    (es : Fin 3 → Edge X s t) : edgeOp (substitute f g i j) es =
      edgeOp f (substitutedEdges g i j es) := by
  change edgeOp f (fun k => edgeOp (substituteArgs g i j k) es) = _
  exact congrArg (edgeOp f) (funext (fun k => edge_substituteArgs g i j k es))

/-- Uniformity on all pairs implies uniformity of any real row whose
    input colours lie in the same two-element list. -/
theorem two_colour_edges {s t : S} {f : Operation X 3} (hf : ListPreserving A f)
    (hu : ∀ p : Word A, UniformPair p f) (es ds : Fin 3 → Edge X s t)
    (he : ∀ i, colour A (es i) = colour A (ds i))
    (a b : A.Colour s t) (hab : ∀ i, colour A (es i) = a ∨ colour A (es i) = b) :
    colour A (edgeOp f es) = colour A (edgeOp f ds) := by
  classical
  by_cases eq : a = b
  · obtain ⟨i,hi⟩ := edgeOp_colour hf es
    obtain ⟨j,hj⟩ := edgeOp_colour hf ds
    have e (k : Fin 3) : colour A (es k) = a := (hab k).elim id (fun e => e.trans eq.symm)
    exact hi.trans ((e i).trans ((e j).symm.trans ((he j).trans hj.symm)))
  let p : Word A := ⟨s,t,a,b,eq⟩
  let xs (i : Fin 3) : Domain p := ⟨es i,hab i⟩
  let ys (i : Fin 3) : Domain p := ⟨ds i,(hab i).elim
    (fun e => Or.inl ((he i).symm.trans e)) (fun e => Or.inr ((he i).symm.trans e))⟩
  exact hu p xs ys (fun i => (state_eq _ _).mpr (he i))

theorem third_index (i j : Fin 3) (hij : i ≠ j) :
    ∃ k : Fin 3, ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;> try exact (hij rfl).elim
  · exact ⟨2,fin3_cases⟩
  · exact ⟨1,fun l => (fin3_cases l).elim Or.inl (fun h => h.elim
      (fun e => Or.inr (Or.inr e)) (fun e => Or.inr (Or.inl e)))⟩
  · exact ⟨2,fun l => (fin3_cases l).elim (fun e => Or.inr (Or.inl e)) (fun h => h.elim
      Or.inl (fun e => Or.inr (Or.inr e)))⟩
  · exact ⟨0,fun l => (fin3_cases l).elim (fun e => Or.inr (Or.inr e)) (fun h => h.elim
      Or.inl (fun e => Or.inr (Or.inl e)))⟩
  · exact ⟨1,fun l => (fin3_cases l).elim (fun e => Or.inr (Or.inl e)) (fun h => h.elim
      (fun e => Or.inr (Or.inr e)) Or.inl)⟩
  · exact ⟨0,fun l => (fin3_cases l).elim (fun e => Or.inr (Or.inr e)) (fun h => h.elim
      (fun e => Or.inr (Or.inl e)) Or.inl)⟩

theorem repeated_edges {s t : S} {f : Operation X 3} (hf : ListPreserving A f)
    (hu : ∀ p : Word A, UniformPair p f) (es ds : Fin 3 → Edge X s t)
    (he : ∀ k, colour A (es k) = colour A (ds k)) (i j : Fin 3) (hij : i ≠ j)
    (hr : colour A (es i) = colour A (es j)) :
    colour A (edgeOp f es) = colour A (edgeOp f ds) := by
  obtain ⟨k,hk⟩ := third_index i j hij
  apply two_colour_edges hf hu es ds he (colour A (es i)) (colour A (es k))
  intro l; rcases hk l with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inl hr.symm
  · exact Or.inr rfl

/-- A canonical binary operation chooses one of the two supplied colours
    consistently on all actual inputs with those same ordered colours. -/
theorem binary_same_choice {s t : S} {g : Operation X 2} (hg : ListPreserving A g)
    (hc : CanonicalBinary (A := A) g) (a b a' b' : Edge X s t)
    (ha : colour A a = colour A a') (hb : colour A b = colour A b') :
    (colour A (applyEdge g a b) = colour A a ∧ colour A (applyEdge g a' b') = colour A a') ∨
    (colour A (applyEdge g a b) = colour A b ∧ colour A (applyEdge g a' b') = colour A b') := by
  by_cases h : colour A a = colour A b
  · apply Or.inl
    have h' := ha.symm.trans (h.trans hb)
    constructor
    · obtain ⟨k,hk⟩ := edgeOp_colour hg (two a b)
      rw [edgeOp_two] at hk
      rcases fin2_cases k with rfl | rfl
      · exact hk
      · exact hk.trans h.symm
    · obtain ⟨k,hk⟩ := edgeOp_colour hg (two a' b')
      rw [edgeOp_two] at hk
      rcases fin2_cases k with rfl | rfl
      · exact hk
      · exact hk.trans h'.symm
  let p : Word A := ⟨s,t,colour A a,colour A b,h⟩
  let x : Test p := ⟨a,b,rfl,rfl⟩
  let y : Test p := ⟨a',b',ha.symm,hb.symm⟩
  obtain ⟨r,hr⟩ := hc p
  rcases fin2_cases r with rfl | rfl
  · exact Or.inl ⟨hr x,(hr y).trans ha⟩
  · exact Or.inr ⟨hr x,(hr y).trans hb⟩

/-- The selected word, expressed on real edges rather than on a separate
    abstract palette operation. The later typed-word API uses this lemma. -/
theorem substitute_preserves_word {s t : S} {f : Operation X 3} {g : Operation X 2}
    (hf : ListPreserving A f) (hu : ∀ p : Word A, UniformPair p f)
    (hg : ListPreserving A g) (hc : CanonicalBinary (A := A) g)
    (i j : Fin 3) (hij : i ≠ j) (letters : Fin 3 → A.Colour s t)
    (hword : ∀ es ds : Fin 3 → Edge X s t,
      (∀ k, colour A (es k) = letters k) → (∀ k, colour A (ds k) = letters k) →
      colour A (edgeOp f es) = colour A (edgeOp f ds))
    (es ds : Fin 3 → Edge X s t)
    (hes : ∀ k, colour A (es k) = letters k) (hds : ∀ k, colour A (ds k) = letters k) :
    colour A (edgeOp (substitute f g i j) es) = colour A (edgeOp (substitute f g i j) ds) := by
  rw [edge_substitute,edge_substitute]
  let es' := substitutedEdges g i j es
  let ds' := substitutedEdges g i j ds
  have he (k : Fin 3) := (hes k).trans (hds k).symm
  rcases binary_same_choice hg hc (es i) (es j) (ds i) (ds j) (he i) (he j) with h | h
  · apply hword es' ds'
    · intro k; unfold es' substitutedEdges; by_cases e : k = i
      · rw [ite_eq_left e,e]; exact h.1.trans (hes i)
      · rw [ite_eq_right e]; exact hes k
    · intro k; unfold ds' substitutedEdges; by_cases e : k = i
      · rw [ite_eq_left e,e]; exact h.2.trans (hds i)
      · rw [ite_eq_right e]; exact hds k
  · refine repeated_edges hf hu es' ds' ?_ i j hij ?_
    · intro k; unfold es' ds' substitutedEdges; by_cases e : k = i
      · rw [ite_eq_left e,ite_eq_left e]; exact h.1.trans ((he j).trans h.2.symm)
      · rw [ite_eq_right e,ite_eq_right e]; exact he k
    · unfold es' substitutedEdges
      rw [ite_eq_left rfl,ite_eq_right (Ne.symm hij)]
      exact h.1

/-- In an ordered mixed test on which the minor selects the second
    argument, substitution forces repetition at the selected positions. -/
theorem substitute_forces_repetition {p : Word A} {f : Operation X 3} {g : Operation X 2}
    (hf : ListPreserving A f) (hu : ∀ q : Word A, UniformPair q f)
    (hsecond : ∀ t : Test p, t.chooses g 1) (i j : Fin 3) (hij : i ≠ j)
    (es ds : Fin 3 → Edge X p.s p.t)
    (he : ∀ k, colour A (es k) = colour A (ds k))
    (hi : colour A (es i) = p.first) (hj : colour A (es j) = p.second) :
    colour A (edgeOp (substitute f g i j) es) = colour A (edgeOp (substitute f g i j) ds) := by
  rw [edge_substitute,edge_substitute]
  let es' := substitutedEdges g i j es
  let ds' := substitutedEdges g i j ds
  let x : Test p := ⟨es i,es j,hi,hj⟩
  let y : Test p := ⟨ds i,ds j,(he i).symm.trans hi,(he j).symm.trans hj⟩
  have hx : colour A (applyEdge g (es i) (es j)) = p.second := hsecond x
  have hy : colour A (applyEdge g (ds i) (ds j)) = p.second := hsecond y
  refine repeated_edges hf hu es' ds' ?_ i j hij ?_
  · intro k; unfold es' ds' substitutedEdges; by_cases e : k = i
    · rw [ite_eq_left e,ite_eq_left e]; exact hx.trans hy.symm
    · rw [ite_eq_right e,ite_eq_right e]; exact he k
  · unfold es' substitutedEdges
    rw [ite_eq_left rfl,ite_eq_right (Ne.symm hij)]
    exact hx.trans hj.symm

/-- Uniformity on real rows with the given ordered colour sequence.
    No realizability of the sequence is assumed by this predicate. -/
def UniformAt (f : Operation X 3) {s t : S} (letters : Fin 3 → A.Colour s t) : Prop :=
  ∀ es ds : Fin 3 → Edge X s t,
    (∀ k, colour A (es k) = letters k) → (∀ k, colour A (ds k) = letters k) →
    colour A (edgeOp f es) = colour A (edgeOp f ds)

/-- If one of the pairs of a word disagrees with the target rule, repair
    that word in a single substitution. All old uniform words remain
    uniform (not necessarily with their old output colours). -/
theorem distinct_repair (ht : (full A).EdgeTransitive) {p q : Word A}
    (hp : Nonempty (Test p)) {f : Operation X 3} (hf : ListPreserving A f)
    (hu : ∀ p : Word A, UniformPair p f) (w : Op (Fin 3))
    (hi : Idempotent w) (hd : SelfDual w) (hq : Reads q f w)
    (hbad : ¬ Reads p f w) (letters : Fin 3 → A.Colour p.s p.t)
    (i j : Fin 3) (hij : i ≠ j) (ha : letters i = p.first) (hb : letters j = p.second) :
    ∃ h : Operation X 3, ListPreserving A h ∧ Reads q h w ∧
      (∀ r : Word A, UniformPair r h) ∧
      (∀ (s t : S) (cs : Fin 3 → A.Colour s t), UniformAt (A := A) f cs → UniformAt (A := A) h cs) ∧
      UniformAt (A := A) h letters := by
  classical
  obtain ⟨xs,hxs⟩ : ∃ xs : Fin 3 → Domain p, ¬ Hits p w f xs := by
    by_contra hn
    apply hbad
    intro xs
    by_contra h'
    exact hn ⟨xs,h'⟩
  obtain ⟨g,d,hg,hc,htarg,hop⟩ := distinct_opposing_minor ht hp hf hu w hi hd hq xs hxs
  let i' := if d then j else i
  let j' := if d then i else j
  have hne : i' ≠ j' := by
    cases d
    · exact hij
    · exact Ne.symm hij
  have hfirst : letters i' = (oriented p d).first := by
    cases d
    · exact ha
    · exact hb
  have hsecond : letters j' = (oriented p d).second := by
    cases d
    · exact hb
    · exact ha
  refine ⟨substitute f g i' j',substitute_preserves hf hg i' j',
    substitute_target hq hg htarg i' j',fun r => substitute_uniform hg hc (hu r) i' j',?_,?_⟩
  · intro s t cs hword es ds hes hds
    exact substitute_preserves_word hf hu hg hc i' j' hne cs hword es ds hes hds
  · intro es ds hes hds
    exact substitute_forces_repetition hf hu hop i' j' hne es ds
      (fun k => (hes k).trans (hds k).symm) ((hes i').trans hfirst) ((hes j').trans hsecond)

end
end NspFormalization.FineTableDistinctMinor
