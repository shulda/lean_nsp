import NspFormalization.RecurrentSeparation

namespace NspFormalization.RelativeOperations

open BinaryExtraction
universe u v w t y
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {T : Type t} {Y : T → Type y} {B : Palette T Y}
variable {J V : S → Type v}

/-- The full ambient list clone, with no restriction on diagonal evaluations. -/
def unrestrictedClone (A : Palette S X) : AmbientClone A where
  allowed _ f := ListPreserving A f
  action _ := True
  preserves _ _ h := h
  projections _ r := projection_preserves r
  compose _ _ _ _ hf hgs := compose_preserves hf hgs
  post _ a _ _ hf := postcompose_preserves a hf

abbrev EvalWithFrame (J : S → Type v) (X : S → Type v) (n : Nat) := FrameAnd J (Power X n)

def evalPart {n : Nat} (f : Assignment (EvalWithFrame J X n) X) : Operation X n :=
  fun s x => f s (.inr x)

/-- The frame variables are disjoint from the evaluation variables. -/
def liftCondition {n : Nat} (C : FiniteCondition A (Power X n)) : FiniteCondition A (EvalWithFrame J X n) where
  support := C.support.map fun p => ⟨p.1,Sum.inr p.2⟩
  test f := C.test (evalPart f)
  invariant := by
    intro f g h hf
    exact C.invariant _ _ (fun s t x y hx hy => h s t (.inr x) (.inr y)
      (List.mem_map.mpr ⟨⟨s,x⟩,hx,rfl⟩) (List.mem_map.mpr ⟨⟨t,y⟩,hy,rfl⟩)) hf

noncomputable def independentCondition {n : Nat} (g : Assignment J X) (hJ : FiniteFamily J)
    (hV : FiniteFamily V) (R : Assignment V X → Prop) (term : ∀ s, V s → Power X n s) :
    FiniteCondition A (EvalWithFrame J X n) :=
  FiniteCondition.ofDiagram A (fun s => Sum.elim Sum.inl (fun x => Sum.inr (term s x))) (hJ.sum hV)
    (fun d => ∃ t, R t ∧ frameDiagram A g t = d)

theorem independent_iff {n : Nat} (g : Assignment J X) (hJ : FiniteFamily J) (hV : FiniteFamily V)
    (hh : Relocates A (FrameAnd J V)) {R : Assignment V X → Prop} (hR : FrameInvariant A g R)
    (term : ∀ s, V s → Power X n s) {f : Assignment (EvalWithFrame J X n) X}
    (hp : FixesFrame (fun _ => Sum.inl) g f) :
    (independentCondition (A := A) g hJ hV R term).test f ↔ R (evaluate term (evalPart f)) := by
  have he : (fun s (x : FrameAnd J V s) => f s (Sum.elim Sum.inl (fun y => Sum.inr (term s y)) x)) =
      withFrame g (evaluate term (evalPart f)) := by
    funext s x
    cases x with
    | inl x => exact hp s x
    | inr _ => rfl
  change (∃ t, R t ∧ frameDiagram A g t = diagram A (fun s x => f s (Sum.elim Sum.inl (fun y => Sum.inr (term s y)) x))) ↔ _
  rw [he]
  constructor
  · rintro ⟨t,ht,hd⟩
    exact invariant_of_same_diagram g hJ hV hh hR hd ht
  · intro ht
    exact ⟨evaluate term (evalPart f),ht,rfl⟩

namespace Chart
variable (Q : Chart X T Y)
variable (read : ∀ t u, A.Colour (Q.sort t) (Q.sort u) → B.Colour t u)

noncomputable def independentChartCondition (g : Assignment J X) (hJ : FiniteFamily J)
    (p q : Q.Input 2) (c : B.Colour p.1 q.1) : FiniteCondition A (EvalWithFrame J X 2) :=
  independentCondition g hJ (pairSlots_finite _ _) (Q.pairRelation read p.1 q.1 c) (Q.pairInput p q)

theorem independentChartCondition_iff (g : Assignment J X) (hJ : FiniteFamily J)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (hinv : Q.FrameDomainInvariant (A := A) g)
    (p q : Q.Input 2) (c : B.Colour p.1 q.1) {f : Assignment (EvalWithFrame J X 2) X}
    (hp : FixesFrame (fun _ => Sum.inl) g f) :
    (Q.independentChartCondition read g hJ p q c).test f ↔ Q.PairValid read p q c (evalPart f) :=
  independent_iff g hJ (pairSlots_finite _ _) (relocates_of_homogeneous hh)
    (Q.pairRelation_invariant read g hinv p.1 q.1 c) (Q.pairInput p q) hp

/-- Compactness with auxiliary frame constants but without pinning the operation. -/
theorem unpinned_global_witness [Countable S] [∀ s, Countable (X s)] [Countable T] [∀ s t, Finite (A.Colour s t)]
    (hr : Q.Reads B read) (g : Assignment J X) (hJ : FiniteFamily J)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (hinv : Q.FrameDomainInvariant (A := A) g)
    (choice : Word B → Fin 2)
    (hsat : ∀ tests : Finset (AnyTest B), (Q.binaryContext (unrestrictedClone A) B read hr).Feasible choice tests) :
    ∃ f : Operation X 2, ListPreserving A f ∧ ∀ p q, Q.PairValid read p q (Q.target choice p q) f := by
  classical
  let : Finite (Sigma J) := hJ.to_finite
  let (s : S) : Finite (J s) := Finite.of_injective (fun x => (⟨s,x⟩ : Sigma J)) (by intro a b h; cases h; rfl)
  let (s : S) : Countable (J s) := inferInstance
  let cond : Sum (EvalPair X 2) Q.InputPair → FiniteCondition A (EvalWithFrame J X 2) := fun q => match q with
    | .inl p => liftCondition (pairCondition A p)
    | .inr pq => Q.independentChartCondition read g hJ pq.1 pq.2 (Q.target choice pq.1 pq.2)
  have sat (qs : List (Sum (EvalPair X 2) Q.InputPair)) : ∃ f : Assignment (EvalWithFrame J X 2) X,
      FixesFrame (fun _ => Sum.inl) g f ∧ ∀ q ∈ qs, (cond q).test f := by
    let pick : Sum (EvalPair X 2) Q.InputPair → Option Q.InputPair := fun q => match q with
      | .inl _ => none
      | .inr pq => some pq
    let pairs := qs.filterMap pick
    let tests := (pairs.filterMap (fun pq => Q.testOfPair (B := B) pq.1 pq.2)).toFinset
    obtain ⟨h,hlocal,hchoices⟩ := hsat tests
    obtain ⟨f,hf,hagrees⟩ := hlocal (pairs.flatMap fun pq => [pq.1,pq.2])
    have hp : FixesFrame (fun _ => Sum.inl) g (withFrame g f) := fun _ _ => rfl
    refine ⟨withFrame g f,hp,?_⟩
    intro q hq
    cases q with
    | inl p => exact hf p
    | inr pq =>
      have hm : pq ∈ pairs := List.mem_filterMap.mpr ⟨.inr pq,hq,rfl⟩
      have ha := hagrees pq.1 (List.mem_flatMap.mpr ⟨pq,hm,by simp⟩)
      have hb := hagrees pq.2 (List.mem_flatMap.mpr ⟨pq,hm,by simp⟩)
      have ht := Q.testOfPair_target choice pq.1 pq.2 (Q.local_preserves _ B read hr hlocal) (fun test he =>
        hchoices test (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨pq,hm,he⟩)))
      exact (Q.independentChartCondition_iff read g hJ hh hinv _ _ _ hp).mpr (Q.valid_of_agrees read hr ha hb ht)
  obtain ⟨f,hp,ht⟩ := Compactness.finite_test_compactness cond (fun _ => Sum.inl) g hJ hh sat
  exact ⟨evalPart f,fun p => ht (.inl p),fun p q =>
    (Q.independentChartCondition_iff read g hJ hh hinv _ _ _ hp).mp (ht (.inr (p,q)))⟩

theorem unpinned_choiceCompact [Countable S] [∀ s, Countable (X s)] [Countable T] [∀ s t, Finite (A.Colour s t)]
    (hr : Q.Reads B read) (g : Assignment J X) (hJ : FiniteFamily J)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (hinv : Q.FrameDomainInvariant (A := A) g) :
    (Q.binaryContext (unrestrictedClone A) B read hr).ChoiceCompact := by
  intro choice hsat
  obtain ⟨f,hf,hv⟩ := Q.unpinned_global_witness read hr g hJ hh hinv choice hsat
  obtain ⟨h,ha,ht⟩ := Q.readout read hr choice hv
  exact ⟨h,Q.local_of_global (unrestrictedClone A) hf ha,ht⟩

/-- Simultaneous coordinate injections without imposing diagonal pins. -/
theorem unpinned_common_injection [Countable S] [∀ s, Countable (X s)] [Countable T] [∀ s t, Finite (A.Colour s t)]
    (hr : Q.Reads B read) (g : Assignment J X) (hJ : FiniteFamily J)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (hinv : Q.FrameDomainInvariant (A := A) g)
    (sorts : List T) (hi : ∀ t ∈ sorts, ∃ h : Operation Y 2, Q.Local (unrestrictedClone A) h ∧ Canonical B h ∧ Function.Injective (h t)) :
    ∃ f : Operation X 2, ListPreserving A f ∧ ∃ h : Operation Y 2,
      (∀ p, Q.Agrees p f h) ∧ Canonical B h ∧ ∀ t ∈ sorts, Function.Injective (h t) := by
  let C := Q.binaryContext (unrestrictedClone A) B read hr
  obtain ⟨k,hk,hcanon,hinj⟩ := finite_common_injection C sorts hi
  obtain ⟨choice,htable⟩ := canonical_table (C.preserves k hk) hcanon
  have hsat (tests : Finset (AnyTest B)) : C.Feasible choice tests := by
    refine ⟨k,hk,?_⟩
    intro test _
    rcases test with ⟨p,test⟩
    change colour B (applyEdge k test.first test.second) = p.pick (choice p)
    rw [htable,test.first_colour,test.second_colour]
    simp only [readTable,dite_eq_right p.distinct]
  obtain ⟨f,hpoly,hvalid⟩ := Q.unpinned_global_witness read hr g hJ hh hinv choice hsat
  obtain ⟨h,ha,ht⟩ := Q.readout read hr choice hvalid
  have hlocal := Q.local_of_global (unrestrictedClone A) (f := f) (h := h) hpoly ha
  have hread := reads_table (Q.local_preserves _ B read hr hlocal) choice ht
  refine ⟨f,hpoly,h,ha,canonical_of_table hread,?_⟩
  intro t hm x y he
  have eq : colour B (applyEdge h (x 0,y 0) (x 1,y 1)) = colour B (applyEdge k (x 0,y 0) (x 1,y 1)) := by
    rw [hread,htable]
  have he' : h t (two (x 0) (x 1)) = h t (two (y 0) (y 1)) := by simpa only [two_eta] using he
  have hid : colour B (applyEdge h (x 0,y 0) (x 1,y 1)) = B.identity t := (B.identity_iff _ _ _).mpr he'
  have hk' : k t (two (x 0) (x 1)) = k t (two (y 0) (y 1)) := (B.identity_iff _ _ _).mp (eq.symm.trans hid)
  exact hinj t hm (by simpa only [two_eta] using hk')


end Chart
end NspFormalization.RelativeOperations

namespace NspFormalization.RecurrentSeparation
open SignedWalks DirectedWalks ArityReduction BinaryExtraction RelativeOperations
universe u v w a b
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {T : Type a} {Y : T → Type b} {B : Palette T Y} {J : S → Type v}

/-- The recurrent primitive-class injection theorem with the entire class stabilizer available. -/
theorem relative_primitive_injection_unpinned [Countable S] [∀ s, Countable (X s)] [Countable T] [∀ s t, Finite (A.Colour s t)]
    (Q : Chart X T Y) (read : ∀ t u, A.Colour (Q.sort t) (Q.sort u) → B.Colour t u)
    (hr : Q.Reads B read) (g : Assignment J X) (hJ : FiniteFamily J)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (hinv : Q.FrameDomainInvariant (A := A) g)
    (htrans : (Q.binaryContext (unrestrictedClone A) B read hr).EdgeTransitive)
    (t : T) [Finite (B.Colour t t)] (hdiv : ∃ x y : Y t, x ≠ y)
    (hno : ∀ E : Setoid (Y t), (∀ a b c d, B.colour t t a b = B.colour t t c d → (E.r a b ↔ E.r c d)) →
      Finite (Quotient E) → ∀ a b, E.r a b)
    (hconn : ∀ x y : Y t, x ≠ y → StronglyConnected (orbital B t (B.colour t t x y)))
    (hex : ∃ n, 0 < n ∧ ∃ f : Operation Y n, Q.Local (unrestrictedClone A) f ∧ ¬ EssentiallyUnary (f t)) :
    ∃ f : Operation X 2, ListPreserving A f ∧ ∃ h : Operation Y 2,
      (∀ p, Q.Agrees p f h) ∧ Canonical B h ∧ Function.Injective (h t) := by
  let C := Q.binaryContext (unrestrictedClone A) B read hr
  obtain ⟨x,y,hxy⟩ := hdiv
  obtain ⟨f,hf,he⟩ := relative_essential_binary Q (unrestrictedClone A) B read hr htrans t
    (B.colour t t x y) ⟨x,y,rfl⟩ hno (connected_of_strong (hconn x y hxy)) hex
  have hcompact := Q.unpinned_choiceCompact read hr g hJ hh hinv
  have hev (x y : Y t) (hne : x ≠ y) : EventuallyConnected (orbital B t (B.colour t t x y)) :=
    orbital_eventually C t htrans hno _ ⟨x,y,rfl⟩ (hconn x y hne)
  obtain ⟨k,hk,hcan,hi⟩ := canonical_injection_of_essential C t htrans hcompact hev hf he
  obtain ⟨f,hpoly,h,hag,hca,hinj⟩ := Q.unpinned_common_injection read hr g hJ hh hinv [t] (by
    intro u hu
    have he : u = t := by simpa using hu
    subst u
    exact ⟨k,hk,hcan,hi⟩)
  exact ⟨f,hpoly,h,hag,hca,hinj t (by simp)⟩


end NspFormalization.RecurrentSeparation
