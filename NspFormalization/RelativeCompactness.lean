import NspFormalization.RelativeOperations
import NspFormalization.FinitePower

namespace NspFormalization.RelativeOperations

open BinaryExtraction

universe u v w t y z
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {T : Type t} {Y : T → Type y} {B : Palette T Y}
variable {J V : S → Type v}

/-- A positive finite condition, expressed by its actual diagram over the
    frame even when its evaluation is not itself pinned. -/
noncomputable def requireCondition {n : Nat} (g : Assignment J X) (hJ : FiniteFamily J)
    (hV : FiniteFamily V) (R : Assignment V X → Prop) (term : ∀ s, V s → Power X n s) :
    FiniteCondition A (Power X n) :=
  FiniteCondition.ofDiagram A (fun s => Sum.elim (frameIndex g n s) (term s)) (hJ.sum hV)
    (fun d => ∃ t, R t ∧ frameDiagram A g t = d)

theorem require_iff {n : Nat} (g : Assignment J X) (hJ : FiniteFamily J) (hV : FiniteFamily V)
    (hh : Relocates A (FrameAnd J V)) {R : Assignment V X → Prop} (hR : FrameInvariant A g R)
    (term : ∀ s, V s → Power X n s) {f : Operation X n} (hp : Pins g f) :
    (requireCondition (A := A) g hJ hV R term).test f ↔ R (evaluate term f) := by
  have he : (fun s (x : FrameAnd J V s) => f s (Sum.elim (frameIndex g n s) (term s) x)) =
      withFrame g (evaluate term f) := by
    funext s x
    cases x with
    | inl x => exact hp s x
    | inr _ => rfl
  change (∃ t, R t ∧ frameDiagram A g t = diagram A (fun s x => f s (Sum.elim (frameIndex g n s) (term s) x))) ↔ _
  rw [he]
  constructor
  · rintro ⟨t,ht,hd⟩
    exact invariant_of_same_diagram g hJ hV hh hR hd ht
  · intro ht
    exact ⟨evaluate term f,ht,rfl⟩

namespace Chart

variable (Q : Chart X T Y)
variable (read : ∀ t u, A.Colour (Q.sort t) (Q.sort u) → B.Colour t u)

/-- The representative domains must be invariant over the pinned real frame.
    No homogeneity or normality is assumed of the coordinate chart. -/
def FrameDomainInvariant (g : Assignment J X) : Prop :=
  ∀ a : Relabelling A, (∀ s x, a.forward s (g s x) = g s x) →
    ∀ t x, Q.domain t x → Q.domain t (a.forward (Q.sort t) x)

abbrev InputPair := Q.Input 2 × Q.Input 2

def edgeAt (p q : Q.Input 2) (r : Fin 2) : Edge Y p.1 q.1 :=
  (Q.value p.1 (p.2 r),Q.value q.1 (q.2 r))

noncomputable def target (choice : Word B → Fin 2) (p q : Q.Input 2) : B.Colour p.1 q.1 :=
  readTable choice p.1 q.1 (colour B (Q.edgeAt p q 0)) (colour B (Q.edgeAt p q 1))

/-- Read the two real outputs, imposing domain membership for both. -/
def PairValid (p q : Q.Input 2) (c : B.Colour p.1 q.1) (f : Operation X 2) : Prop :=
  Q.domain p.1 (Q.realOutput p f) ∧ Q.domain q.1 (Q.realOutput q f) ∧
  read p.1 q.1 (A.colour (Q.sort p.1) (Q.sort q.1) (Q.realOutput p f) (Q.realOutput q f)) = c

def pairRelation (t u : T) (c : B.Colour t u) : Assignment (PairSlots.{u,v} (Q.sort t) (Q.sort u)) X → Prop :=
  fun f => Q.domain t (f (Q.sort t) ⟨.inl ⟨rfl⟩⟩) ∧ Q.domain u (f (Q.sort u) ⟨.inr ⟨rfl⟩⟩) ∧
    read t u (A.colour (Q.sort t) (Q.sort u) (f (Q.sort t) ⟨.inl ⟨rfl⟩⟩) (f (Q.sort u) ⟨.inr ⟨rfl⟩⟩)) = c

theorem pairRelation_invariant (g : Assignment J X) (hinv : Q.FrameDomainInvariant (A := A) g)
    (t u : T) (c : B.Colour t u) : FrameInvariant A g (Q.pairRelation read t u c) := by
  intro a ha f hf
  exact ⟨hinv a ha _ _ hf.1,hinv a ha _ _ hf.2.1,(congrArg (read t u) (a.preserves _ _ _ _)).trans hf.2.2⟩

def pairInput (p q : Q.Input 2) : Assignment (PairSlots.{u,v} (Q.sort p.1) (Q.sort q.1)) (Power X 2) :=
  pairAssignment ((fun r => (p.2 r).val),(fun r => (q.2 r).val))

noncomputable def chartCondition (g : Assignment J X) (hJ : FiniteFamily J)
    (p q : Q.Input 2) (c : B.Colour p.1 q.1) : FiniteCondition A (Power X 2) :=
  requireCondition g hJ (pairSlots_finite _ _) (Q.pairRelation read p.1 q.1 c) (Q.pairInput p q)

theorem chartCondition_iff (g : Assignment J X) (hJ : FiniteFamily J)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (hinv : Q.FrameDomainInvariant (A := A) g)
    (p q : Q.Input 2) (c : B.Colour p.1 q.1) {f : Operation X 2} (hp : Pins g f) :
    (Q.chartCondition read g hJ p q c).test f ↔ Q.PairValid read p q c f :=
  require_iff g hJ (pairSlots_finite _ _) (relocates_of_homogeneous hh)
    (Q.pairRelation_invariant read g hinv p.1 q.1 c) (Q.pairInput p q) hp

theorem applyEdge_edgeAt (p q : Q.Input 2) (f : Operation Y 2) :
    applyEdge f (Q.edgeAt p q 0) (Q.edgeAt p q 1) = (f p.1 (Q.values p),f q.1 (Q.values q)) := by
  change (f p.1 (two (Q.values p 0) (Q.values p 1)),f q.1 (two (Q.values q 0) (Q.values q 1))) = _
  rw [two_eta,two_eta]

noncomputable def testOfPair (p q : Q.Input 2) : Option (AnyTest B) := by
  classical
  exact if h : colour B (Q.edgeAt p q 0) = colour B (Q.edgeAt p q 1) then none else
    some ⟨⟨p.1,q.1,colour B (Q.edgeAt p q 0),colour B (Q.edgeAt p q 1),h⟩,
      ⟨Q.edgeAt p q 0,Q.edgeAt p q 1,rfl,rfl⟩⟩

theorem testOfPair_target (choice : Word B → Fin 2) (p q : Q.Input 2) {f : Operation Y 2}
    (hf : ListPreserving B f) (ht : ∀ test, Q.testOfPair (B := B) p q = some test → test.2.chooses f (choice test.1)) :
    B.colour p.1 q.1 (f p.1 (Q.values p)) (f q.1 (Q.values q)) = Q.target choice p q := by
  classical
  change colour B (f p.1 (Q.values p),f q.1 (Q.values q)) = _
  rw [← Q.applyEdge_edgeAt p q f]
  by_cases h : colour B (Q.edgeAt p q 0) = colour B (Q.edgeAt p q 1)
  · simp only [target,readTable,dite_eq_left h]
    exact (output_choice hf _ _).elim id (fun e => e.trans h.symm)
  · let test : AnyTest B := ⟨⟨p.1,q.1,colour B (Q.edgeAt p q 0),colour B (Q.edgeAt p q 1),h⟩,
      ⟨Q.edgeAt p q 0,Q.edgeAt p q 1,rfl,rfl⟩⟩
    have he := ht test (by simp [testOfPair,h,test])
    simp only [target,readTable,dite_eq_right h]
    exact he

theorem valid_of_agrees (hr : Q.Reads B read) {p q : Q.Input 2} {f : Operation X 2} {h : Operation Y 2}
    (hp : Q.Agrees p f h) (hq : Q.Agrees q f h) {c : B.Colour p.1 q.1}
    (hc : B.colour p.1 q.1 (h p.1 (Q.values p)) (h q.1 (Q.values q)) = c) : Q.PairValid read p q c f := by
  refine ⟨hp.in_domain,hq.in_domain,?_⟩
  rw [← hr p.1 q.1 ⟨Q.realOutput p f,hp.in_domain⟩ ⟨Q.realOutput q f,hq.in_domain⟩,
    hp.value_eq,hq.value_eq]
  exact hc

/-- If all finite coordinate choice families have locally realized witnesses,
    then the corresponding real finite diagram conditions are satisfiable.
    Ambient compactness produces one real operation meeting all of them. -/
theorem global_witness [Countable S] [∀ s, Countable (X s)] [Countable T] [∀ s t, Finite (A.Colour s t)]
    (hr : Q.Reads B read) (g : Assignment J X) (hJ : FiniteFamily J)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (hinv : Q.FrameDomainInvariant (A := A) g)
    (choice : Word B → Fin 2)
    (hsat : ∀ tests : Finset (AnyTest B), (Q.binaryContext (pinnedClone A g) B read hr).Feasible choice tests) :
    ∃ f : Operation X 2, Pins g f ∧ ListPreserving A f ∧ ∀ p q, Q.PairValid read p q (Q.target choice p q) f := by
  classical
  let cond (pq : Q.InputPair) := Q.chartCondition read g hJ pq.1 pq.2 (Q.target choice pq.1 pq.2)
  have sat (qs : List (Sum (EvalPair X 2) Q.InputPair)) : ∃ f : Operation X 2,
      Pins g f ∧ ∀ q ∈ qs, (operationCondition cond q).test f := by
    let pick : Sum (EvalPair X 2) Q.InputPair → Option Q.InputPair := fun q => match q with
      | .inl _ => none
      | .inr pq => some pq
    let pairs := qs.filterMap pick
    let tests := (pairs.filterMap (fun pq => Q.testOfPair (B := B) pq.1 pq.2)).toFinset
    obtain ⟨h,hlocal,hchoices⟩ := hsat tests
    obtain ⟨f,hf,hagrees⟩ := hlocal (pairs.flatMap fun pq => [pq.1,pq.2])
    refine ⟨f,hf.1,?_⟩
    intro q hq
    cases q with
    | inl p => exact hf.2 p
    | inr pq =>
      have hm : pq ∈ pairs := List.mem_filterMap.mpr ⟨.inr pq,hq,rfl⟩
      have ha := hagrees pq.1 (List.mem_flatMap.mpr ⟨pq,hm,by simp⟩)
      have hb := hagrees pq.2 (List.mem_flatMap.mpr ⟨pq,hm,by simp⟩)
      have ht := Q.testOfPair_target choice pq.1 pq.2 (Q.local_preserves _ B read hr hlocal) (fun test he =>
        hchoices test (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨pq,hm,he⟩)))
      exact (Q.chartCondition_iff read g hJ hh hinv _ _ _ hf.1).mpr (Q.valid_of_agrees read hr ha hb ht)
  obtain ⟨f,hp,hf,ht⟩ := operation_compactness g hJ hh cond sat
  exact ⟨f,hp,hf,fun p q => (Q.chartCondition_iff read g hJ hh hinv _ _ _ hp).mp (ht (p,q))⟩

noncomputable def liftInput (t : T) (x : Power Y 2 t) : Q.Input 2 := ⟨t,fun r => Q.rep t (x r)⟩

@[simp] theorem liftInput_values (t : T) (x : Power Y 2 t) : Q.values (Q.liftInput t x) = x :=
  funext (fun r => Q.rep_value t (x r))

/-- The diagonal conditions guarantee the representative domains; the
    equal-colour identity conditions guarantee independence of representatives.
    Thus a global witness really descends to one canonical coordinate operation. -/
theorem readout (hr : Q.Reads B read) (choice : Word B → Fin 2) {f : Operation X 2}
    (hv : ∀ p q, Q.PairValid read p q (Q.target choice p q) f) :
    ∃ h : Operation Y 2, (∀ p, Q.Agrees p f h) ∧ ∀ (p : Word B) (test : Test p), test.chooses h (choice p) := by
  classical
  let out (p : Q.Input 2) : Q.Real p.1 := ⟨Q.realOutput p f,(hv p p).1⟩
  have hcol (p q : Q.Input 2) : B.colour p.1 q.1 (Q.value p.1 (out p)) (Q.value q.1 (out q)) = Q.target choice p q :=
    (hr p.1 q.1 (out p) (out q)).trans (hv p q).2.2
  let h : Operation Y 2 := fun t x => Q.value t (out (Q.liftInput t x))
  have agrees (p : Q.Input 2) : Q.Agrees p f h := by
    let q := Q.liftInput p.1 (Q.values p)
    have he (r : Fin 2) : colour B (Q.edgeAt p q r) = B.identity p.1 := by
      change B.colour p.1 p.1 (Q.values p r) (Q.values q r) = B.identity p.1
      rw [show Q.values q = Q.values p from Q.liftInput_values _ _]
      exact (B.identity_iff _ _ _).mpr rfl
    have ht : Q.target choice p q = B.identity p.1 := by
      unfold target
      rw [he 0,he 1]
      exact dite_eq_left rfl
    exact ⟨(hv p p).1,(B.identity_iff _ _ _).mp ((hcol p q).trans ht)⟩
  have table (s t : T) (e d : Edge Y s t) : colour B (applyEdge h e d) = readTable choice s t (colour B e) (colour B d) := by
    let p := Q.liftInput s (two e.1 d.1)
    let q := Q.liftInput t (two e.2 d.2)
    have he : Q.edgeAt p q 0 = e := by
      apply Prod.ext
      · change Q.value s (Q.rep s (two e.1 d.1 0)) = e.1; simp
      · change Q.value t (Q.rep t (two e.2 d.2 0)) = e.2; simp
    have hd : Q.edgeAt p q 1 = d := by
      apply Prod.ext
      · change Q.value s (Q.rep s (two e.1 d.1 1)) = d.1; simp
      · change Q.value t (Q.rep t (two e.2 d.2 1)) = d.2; simp
    have hh := hcol p q
    change colour B (applyEdge h e d) = Q.target choice p q at hh
    rw [hh]
    unfold target
    rw [he,hd]
    rfl
  refine ⟨h,agrees,?_⟩
  intro p test
  change colour B (applyEdge h test.first test.second) = p.pick (choice p)
  rw [table, test.first_colour, test.second_colour]
  simp only [readTable,dite_eq_right p.distinct]

/-- Relative compactness for a chart with domains invariant over a finite
    real frame and exact pair-colour readouts. It uses no homogeneity of the
    quotient, and produces a single ambient operation for the canonical table. -/
theorem relative_choiceCompact [Countable S] [∀ s, Countable (X s)] [Countable T] [∀ s t, Finite (A.Colour s t)]
    (hr : Q.Reads B read) (g : Assignment J X) (hJ : FiniteFamily J)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (hinv : Q.FrameDomainInvariant (A := A) g) :
    (Q.binaryContext (pinnedClone A g) B read hr).ChoiceCompact := by
  intro choice hsat
  obtain ⟨f,hp,hf,hv⟩ := Q.global_witness read hr g hJ hh hinv choice hsat
  obtain ⟨h,ha,ht⟩ := Q.readout read hr choice hv
  exact ⟨h,Q.local_of_global (pinnedClone A g) ⟨hp,hf⟩ ha,ht⟩

/-- The relative canonical replacement can be globally realized by an
    ambient polymorphism under the same chart hypotheses. Edge transitivity
    of the lifted coordinate action remains a separate geometric input. -/
theorem relative_canonical_replacement [Countable S] [∀ s, Countable (X s)] [Countable T] [∀ s t, Finite (A.Colour s t)]
    (hr : Q.Reads B read) (g : Assignment J X) (hJ : FiniteFamily J)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (hinv : Q.FrameDomainInvariant (A := A) g)
    (htrans : (Q.binaryContext (pinnedClone A g) B read hr).EdgeTransitive)
    {old : Operation Y 2} (hold : Q.Local (pinnedClone A g) old)
    {p : Word B} (test : Test p) (r : Fin 2) (ht : test.chooses old r) :
    ∃ choice : Word B → Fin 2, ∃ f : Operation X 2, Pins g f ∧ ListPreserving A f ∧
      ∃ h : Operation Y 2, (∀ p, Q.Agrees p f h) ∧
        (∀ s t (e d : Edge Y s t), colour B (applyEdge h e d) = readTable choice s t (colour B e) (colour B d)) ∧
        choice p = r ∧ ∀ q k, Context.Uniform old q k → choice q = k := by
  let C := Q.binaryContext (pinnedClone A g) B read hr
  obtain ⟨choice,h,hlocal,hchoices,hp,hu⟩ := C.canonical_replacement
    (Q.relative_choiceCompact read hr g hJ hh hinv) htrans hold test r ht
  have hsat (tests : Finset (AnyTest B)) : C.Feasible choice tests := ⟨h,hlocal,fun t _ => hchoices t.1 t.2⟩
  obtain ⟨f,hpin,hpoly,hvalid⟩ := Q.global_witness read hr g hJ hh hinv choice hsat
  obtain ⟨h',ha,ht'⟩ := Q.readout read hr choice hvalid
  have hlocal' := Q.local_of_global (pinnedClone A g) (f := f) (h := h') ⟨hpin,hpoly⟩ ha
  exact ⟨choice,f,hpin,hpoly,h',ha,reads_table (Q.local_preserves _ B read hr hlocal') choice ht',hp,hu⟩

end Chart
end NspFormalization.RelativeOperations
