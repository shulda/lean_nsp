import NspFormalization.Operations

namespace NspFormalization

universe u v w i j
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {J : S → Type j} {V : S → Type i}

abbrev FrameAnd (J : S → Type j) (V : S → Type i) := fun s : S => Sum (J s) (V s)

theorem FiniteFamily.sum (hJ : FiniteFamily J) (hV : FiniteFamily V) : FiniteFamily (FrameAnd J V) := by
  obtain ⟨js,hjs⟩ := hJ
  obtain ⟨vs,hvs⟩ := hV
  refine ⟨js.map (fun p => ⟨p.1,Sum.inl p.2⟩) ++ vs.map (fun p => ⟨p.1,Sum.inr p.2⟩), ?_⟩
  rintro ⟨s,x | x⟩
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨⟨s,x⟩, hjs _, rfl⟩))
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨⟨s,x⟩, hvs _, rfl⟩))

def withFrame (g : Assignment J X) (t : Assignment V X) : Assignment (FrameAnd J V) X :=
  fun s => Sum.elim (g s) (t s)

def frameDiagram (A : Palette S X) (g : Assignment J X) (t : Assignment V X) : Labels A (FrameAnd J V) :=
  diagram A (withFrame g t)

def FrameInvariant (A : Palette S X) (g : Assignment J X) (R : Assignment V X → Prop) : Prop :=
  ∀ a : Relabelling A, (∀ s x, a.forward s (g s x) = g s x) →
    ∀ t, R t → R (fun s x => a.forward s (t s x))

theorem align_frame_tuple (g : Assignment J X) (hJ : FiniteFamily J) (hV : FiniteFamily V)
    (hh : Relocates A (FrameAnd J V)) {t t' : Assignment V X}
    (he : frameDiagram A g t = frameDiagram A g t') :
    ∃ a : Relabelling A, (∀ s x, a.forward s (g s x) = g s x) ∧
      ∀ s x, a.forward s (t s x) = t' s x := by
  obtain ⟨a, ha⟩ := hh (hJ.sum hV) (withFrame g t) (withFrame g t')
    (fun s t x y => congrFun (congrFun (congrFun (congrFun he s) t) x) y)
  exact ⟨a, fun s x => ha s (.inl x), fun s x => ha s (.inr x)⟩

theorem invariant_of_same_diagram (g : Assignment J X) (hJ : FiniteFamily J) (hV : FiniteFamily V)
    (hh : Relocates A (FrameAnd J V)) {R : Assignment V X → Prop} (hR : FrameInvariant A g R)
    {t t' : Assignment V X} (he : frameDiagram A g t = frameDiagram A g t') (ht : R t) : R t' := by
  obtain ⟨a, hp, ha⟩ := align_frame_tuple g hJ hV hh he
  have heq : (fun s x => a.forward s (t s x)) = t' := by funext s x; exact ha s x
  rw [← heq]
  exact hR a hp t ht

/-- A nonempty invariant relation has finitely many representatives for its
    complete diagrams over a finite frame. -/
theorem finite_representatives [∀ s t, Finite (A.Colour s t)]
    (g : Assignment J X) (hJ : FiniteFamily J) (hV : FiniteFamily V)
    (R : Assignment V X → Prop) (hne : ∃ t, R t) :
    ∃ n : Nat, 0 < n ∧ ∃ reps : Fin n → Assignment V X,
      (∀ r, R (reps r)) ∧ ∀ t, R t → ∃ r, frameDiagram A g (reps r) = frameDiagram A g t := by
  classical
  let D := {d : Labels A (FrameAnd J V) // ∃ t, R t ∧ frameDiagram A g t = d}
  have : Finite (Labels A (FrameAnd J V)) := labels_finite A (hJ.sum hV)
  let : Finite D := Finite.of_injective Subtype.val Subtype.val_injective
  let : Fintype D := Fintype.ofFinite D
  let e := Fintype.equivFin D
  let reps : Fin (Fintype.card D) → Assignment V X := fun r => Classical.choose (e.symm r).property
  have spec (r : Fin (Fintype.card D)) : R (reps r) ∧ frameDiagram A g (reps r) = (e.symm r).val :=
    Classical.choose_spec (e.symm r).property
  obtain ⟨t0,ht0⟩ := hne
  have hD : Nonempty D := ⟨⟨frameDiagram A g t0,t0,ht0,rfl⟩⟩
  refine ⟨Fintype.card D, Fintype.card_pos_iff.mpr hD, reps, fun r => (spec r).1, ?_⟩
  intro t ht
  let d : D := ⟨frameDiagram A g t,t,ht,rfl⟩
  exact ⟨e d,(spec (e d)).2.trans (congrArg Subtype.val (e.symm_apply_apply d))⟩

/-- The value of an operation at each column of a family of tuples. -/
def columns {n : Nat} (ts : Fin n → Assignment V X) : ∀ s, V s → Power X n s :=
  fun s x r => ts r s x

def evaluate {n : Nat} (term : ∀ s, V s → Power X n s) (f : Operation X n) : Assignment V X :=
  fun s x => f s (term s x)

def PreservesRelation {n : Nat} (f : Operation X n) (R : Assignment V X → Prop) : Prop :=
  ∀ ts : Fin n → Assignment V X, (∀ r, R (ts r)) → R (evaluate (columns ts) f)

/-- A finite diagram condition expressing avoidance of a frame-invariant
    relation. The test itself only reads colours, even on unpinned assignments. -/
noncomputable def avoidCondition {n : Nat} (g : Assignment J X) (hJ : FiniteFamily J)
    (hV : FiniteFamily V) (R : Assignment V X → Prop) (term : ∀ s, V s → Power X n s) :
    FiniteCondition A (Power X n) :=
  FiniteCondition.ofDiagram A (fun s => Sum.elim (frameIndex g n s) (term s)) (hJ.sum hV)
    (fun d => ¬ ∃ t, R t ∧ frameDiagram A g t = d)

theorem avoid_iff {n : Nat} (g : Assignment J X) (hJ : FiniteFamily J) (hV : FiniteFamily V)
    (hh : Relocates A (FrameAnd J V)) {R : Assignment V X → Prop} (hR : FrameInvariant A g R)
    (term : ∀ s, V s → Power X n s) {f : Operation X n} (hp : Pins g f) :
    (avoidCondition (A := A) g hJ hV R term).test f ↔ ¬ R (evaluate term f) := by
  have he : (fun s (x : FrameAnd J V s) => f s (Sum.elim (frameIndex g n s) (term s) x)) =
      withFrame g (evaluate term f) := by
    funext s x
    cases x with
    | inl x => exact hp s x
    | inr _ => rfl
  change (¬ ∃ t, R t ∧ frameDiagram A g t = diagram A (fun s x => f s (Sum.elim (frameIndex g n s) (term s) x))) ↔ _
  rw [he]
  constructor
  · intro hn ht
    exact hn ⟨evaluate term f,ht,rfl⟩
  · intro hn ⟨t,ht,hd⟩
    exact hn (invariant_of_same_diagram g hJ hV hh hR hd ht)

/-- Compactness turns preservation at one column tuple by every full
    polymorphism into finitely many pair constraints forcing membership. -/
theorem forcing_edges {n : Nat} [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (g : Assignment J X) (hJ : FiniteFamily J) (hV : FiniteFamily V)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (hhF : Relocates A (FrameAnd J V))
    {R : Assignment V X → Prop} (hR : FrameInvariant A g R)
    (term : ∀ s, V s → Power X n s)
    (hforce : ∀ f : Operation X n, Pins g f → ListPreserving A f → R (evaluate term f)) :
    ∃ edges : List (EvalPair X n), ∀ f : Operation X n, Pins g f →
      (∀ p ∈ edges, PairAllowed A f p) → R (evaluate term f) := by
  classical
  by_contra hn
  let C : Unit → FiniteCondition A (Power X n) := fun _ => avoidCondition g hJ hV R term
  have sat (qs : List (Sum (EvalPair X n) Unit)) : ∃ f : Operation X n,
      Pins g f ∧ ∀ q ∈ qs, (operationCondition C q).test f := by
    let pick : Sum (EvalPair X n) Unit → Option (EvalPair X n) := fun q => match q with
      | .inl p => some p
      | .inr _ => none
    let edges := qs.filterMap pick
    have ex : ∃ f : Operation X n, Pins g f ∧ (∀ p ∈ edges, PairAllowed A f p) ∧ ¬ R (evaluate term f) := by
      by_contra hex
      apply hn
      refine ⟨edges, fun f hp he => ?_⟩
      by_contra hr
      exact hex ⟨f,hp,he,hr⟩
    obtain ⟨f,hp,he,hnr⟩ := ex
    refine ⟨f,hp,?_⟩
    intro q hq
    cases q with
    | inl p => exact he p (List.mem_filterMap.mpr ⟨.inl p,hq,rfl⟩)
    | inr _ => exact (avoid_iff g hJ hV hhF hR term hp).mpr hnr
  obtain ⟨f,hp,hpoly,ha⟩ := operation_compactness g hJ hh C sat
  exact ((avoid_iff g hJ hV hhF hR term hp).mp (ha ())) (hforce f hp hpoly)

/-- A finite list of binary colour constraints on a finite sorted variable family. -/
structure BinaryConstraint (A : Palette S X) (W : S → Type v) where
  s : S
  t : S
  left : W s
  right : W t
  allowed : A.Colour s t → Prop

def BinaryConstraint.Holds {W : S → Type v} (c : BinaryConstraint A W) (f : Assignment W X) : Prop :=
  c.allowed (A.colour c.s c.t (f c.s c.left) (f c.t c.right))

/-- A finite pp definition by lists with parameters, using explicit equality
    through shared frame/terminal variables. -/
structure PPDefinition (A : Palette S X) (g : Assignment J X) (R : Assignment V X → Prop) where
  Var : S → Type v
  finite : FiniteFamily Var
  frameVar : ∀ s, J s → Var s
  terminalVar : ∀ s, V s → Var s
  constraints : List (BinaryConstraint A Var)
  correct : ∀ t, R t ↔ ∃ f : Assignment Var X, FixesFrame frameVar g f ∧
    (∀ s x, f s (terminalVar s x) = t s x) ∧ ∀ c ∈ constraints, c.Holds f

/-- A finite-power witness is a finite pp definition, not an infinite formula.
    Only the explicitly mentioned power variables are retained. -/
theorem pp_of_finite_power {n : Nat} (hn : 0 < n)
    (g : Assignment J X) (hJ : FiniteFamily J) (hV : FiniteFamily V) {R : Assignment V X → Prop}
    (term : ∀ s, V s → Power X n s) (edges : List (EvalPair X n))
    (hdef : ∀ t, R t ↔ ∃ f : Operation X n, Pins g f ∧ evaluate term f = t ∧
      ∀ p ∈ edges, PairAllowed A f p) : Nonempty (PPDefinition A g R) := by
  classical
  obtain ⟨js,hjs⟩ := hJ
  obtain ⟨vs,hvs⟩ := hV
  let support : List (Sigma (Power X n)) := js.map (fun p => ⟨p.1,frameIndex g n p.1 p.2⟩) ++
    vs.map (fun p => ⟨p.1,term p.1 p.2⟩) ++ edges.flatMap (fun p => [p.1,p.2])
  let W (s : S) := {x : Power X n s // Sigma.mk s x ∈ support}
  have hW : FiniteFamily W := by
    have : Finite (Sigma W) := Finite.of_injective
      (fun p : Sigma W => (⟨(⟨p.1,p.2.val⟩ : Sigma (Power X n)),p.2.property⟩ : {x // x ∈ support})) (by
        intro ⟨s,x⟩ ⟨t,y⟩ he
        have hs : (⟨s,x.val⟩ : Sigma (Power X n)) = ⟨t,y.val⟩ := congrArg Subtype.val he
        obtain ⟨hs,hxy⟩ := Sigma.mk.inj hs
        subst t
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq hxy))))
    exact FiniteFamily.of_finite
  let frameVar (s : S) (x : J s) : W s := ⟨frameIndex g n s x, by
    dsimp [support]; exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
      (List.mem_map.mpr ⟨⟨s,x⟩,hjs _,rfl⟩))))⟩
  let terminalVar (s : S) (x : V s) : W s := ⟨term s x, by
    dsimp [support]; exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
      (List.mem_map.mpr ⟨⟨s,x⟩,hvs _,rfl⟩))))⟩
  let mkConstraint (p : {p : EvalPair X n // p ∈ edges}) : BinaryConstraint A W := {
    s := p.val.1.1
    t := p.val.2.1
    left := ⟨p.val.1.2, by
      dsimp [support]; exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨p.val,p.property,by simp⟩))⟩
    right := ⟨p.val.2.2, by
      dsimp [support]; exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨p.val,p.property,by simp⟩))⟩
    allowed c := ∃ r : Fin n, c = A.colour p.val.1.1 p.val.2.1 (p.val.1.2 r) (p.val.2.2 r) }
  let constraints := edges.attach.map mkConstraint
  refine ⟨{
    Var := W
    finite := hW
    frameVar := frameVar
    terminalVar := terminalVar
    constraints := constraints
    correct := ?_ }⟩
  intro t
  constructor
  · intro ht
    obtain ⟨f,hp,ht,he⟩ := (hdef t).mp ht
    refine ⟨fun s x => f s x.val, hp, fun s x => congrFun (congrFun ht s) x, ?_⟩
    intro c hc
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hc
    exact he p.val p.property
  · rintro ⟨f,hp,ht,hc⟩
    let total : Operation X n := fun s x => if h : Sigma.mk s x ∈ support then f s ⟨x,h⟩ else x ⟨0,hn⟩
    have he (s : S) (x : W s) : total s x.val = f s x := by
      cases x with
      | mk x hx => simp [total, hx]
    apply (hdef t).mpr
    refine ⟨total, ?_, ?_, ?_⟩
    · intro s x
      exact (he s (frameVar s x)).trans (hp s x)
    · funext s x
      exact (he s (terminalVar s x)).trans (ht s x)
    · intro p hp
      have hm : mkConstraint ⟨p,hp⟩ ∈ constraints := List.mem_map.mpr ⟨⟨p,hp⟩, by simp, rfl⟩
      obtain ⟨r, hr⟩ := hc _ hm
      refine ⟨r,?_⟩
      rw [he _ (mkConstraint ⟨p,hp⟩).left, he _ (mkConstraint ⟨p,hp⟩).right]
      exact hr

/-- Finite-power definability for countable homogeneous binary orbital
    structures: every nonempty frame-invariant relation preserved by all
    positive-arity pinned list polymorphisms admits a finite pp definition. -/
theorem finite_power_definition [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (g : Assignment J X) (hJ : FiniteFamily J) (hV : FiniteFamily V)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (hhF : Relocates A (FrameAnd J V))
    (R : Assignment V X → Prop) (hR : FrameInvariant A g R) (hne : ∃ t, R t)
    (pres : ∀ n : Nat, 0 < n → ∀ f : Operation X n, Pins g f → ListPreserving A f → PreservesRelation f R) :
    Nonempty (PPDefinition A g R) := by
  obtain ⟨n,hn,reps,hr,hcover⟩ := finite_representatives (A := A) g hJ hV R hne
  obtain ⟨edges,he⟩ := forcing_edges g hJ hV hh hhF hR (columns reps)
    (fun f hp hf => pres n hn f hp hf reps hr)
  apply pp_of_finite_power hn g hJ hV (columns reps) edges
  intro t
  constructor
  · intro ht
    obtain ⟨r, hdiag⟩ := hcover t ht
    obtain ⟨a, hp, ha⟩ := align_frame_tuple g hJ hV hhF hdiag
    refine ⟨postcompose a (projection r), hp, ?_, ?_⟩
    · funext s x
      exact ha s x
    · intro p _
      exact postcompose_preserves a (projection_preserves (A := A) r) p
  · rintro ⟨f,hp,hf,hedges⟩
    rw [← hf]
    exact he f hp hedges

end NspFormalization
