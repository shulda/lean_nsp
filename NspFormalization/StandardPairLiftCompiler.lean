import NspFormalization.StandardCertificateTime

set_option maxHeartbeats 1500000

namespace NspFormalization.StandardPairLiftCompiler
open Cslib.Complexity Cslib.Logic.PL

universe v
variable {S D : Type} {X : S → Type v} {Y : D → Type v}
variable {A : Palette.{0,v,0} S X} {B : Palette.{0,v,0} D Y}

/-- Exact, fixed-template pullback of a projected pair to its real colour.
    No computability of the infinite carriers is required: the masks are
    finite tables on the original relation alphabet. -/
structure Spec (A : Palette.{0,v,0} S X) (B : Palette.{0,v,0} D Y) where
  sort : D → S
  good : ∀ c d, X (sort c) → X (sort d) → Prop
  project : ∀ c d, X (sort c) → X (sort d) → B.Colour c d
  mask : ∀ c d, (B.Colour c d → Prop) → A.Colour (sort c) (sort d) → Prop
  mask_iff : ∀ c d L x y, mask c d L (A.colour (sort c) (sort d) x y) ↔ good c d x y ∧ L (project c d x y)

variable (Q : Spec A B)

/-- The semantics of an actual finite lift: test every pair of variables,
    including those not incident with any input binary list. -/
def FineSat (N : FiniteListNetwork B) : Prop :=
  ∃ f : Assignment N.Var (fun c => X (Q.sort c)),
    (∀ c d x y, Q.good c d (f c x) (f d y)) ∧
    ∀ c ∈ N.constraints, c.allowed (Q.project c.s c.t (f c.s c.left) (f c.t c.right))

section NativeCompiler
abbrev Input (B : Palette.{0,v,0} D Y) := CSP (StandardNetwork.Rel B) Nat
abbrev Output (A : Palette.{0,v,0} S X) := CSP (StandardNetwork.Rel A) Nat
abbrev Occurrence {D : Type} := D × Nat

/-- The mask on one source relation is a fixed finite table. -/
noncomputable def pullRel : StandardNetwork.Rel B → StandardNetwork.Rel A := by
  classical
  exact fun r => match r with
    | .inl c => .inl (Q.sort c)
    | .inr ⟨c,d,L⟩ => .inr ⟨(Q.sort c),(Q.sort d),fun p => decide
        (Q.mask c d (fun z => L z = true) p)⟩

noncomputable def pullConstraint (c : Constraint (StandardNetwork.Rel B) Nat) :
    Constraint (StandardNetwork.Rel A) Nat :=
  ⟨pullRel Q c.rel,c.scope⟩

@[simp] theorem pull_arity (r : StandardNetwork.Rel B) :
    StandardNetwork.arity A (pullRel Q r) = StandardNetwork.arity B r := by
  cases r <;> rfl

/-- On equal numerical names incompatible copied sort requirements must
    reject even when the two original real sorts coincide. -/
noncomputable def pairRel (c d : D) (ok : Bool) : StandardNetwork.Rel A := by
  classical
  exact .inr ⟨(Q.sort c),(Q.sort d),fun p => ok && decide
    (Q.mask c d (fun _ => True) p)⟩

variable [DecidableEq D] [DecidableEq S]

noncomputable def pairCheck (i j : Occurrence (D := D)) : Constraint (StandardNetwork.Rel A) Nat :=
  ⟨pairRel Q i.1 j.1 (StandardCertificateTime.compatible i j),[i.2,j.2]⟩

/-- The native compiler adds all ordered-pair constraints on occurrences,
    never allocating up to the maximum numerical name. -/
noncomputable def compile (F : Input B) : Output A :=
  F.map (pullConstraint Q) ++
    (StandardCertificateTime.tags F).flatMap (fun i => (StandardCertificateTime.tags F).map (pairCheck Q i))

omit [DecidableEq S] in
theorem compile_wellFormed (F : Input B) :
    (compile Q F).WellFormed (StandardNetwork.arity A) ↔ F.WellFormed (StandardNetwork.arity B) := by
  constructor
  · intro h c hc
    have he := h (pullConstraint Q c) (List.mem_append_left _ (List.mem_map_of_mem hc))
    simpa [pullConstraint] using he
  · intro h c hc
    rcases List.mem_append.mp hc with he|he
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
      simpa [pullConstraint] using h d hd
    · obtain ⟨i,_,he⟩ := List.mem_flatMap.mp he
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
      rfl

section Semantics

/-- The guard checks both the copied sort coherence and the actual
    pair's admissibility. -/
theorem pair_eval (i j : Occurrence (D := D)) (f : Nat → Sigma X) :
    (pairCheck Q i j).eval (StandardNetwork.sem A) f = true ↔
      ∃ (x : X (Q.sort i.1)) (y : X (Q.sort j.1)),
        f i.2 = ⟨(Q.sort i.1),x⟩ ∧ f j.2 = ⟨(Q.sort j.1),y⟩ ∧
          StandardCertificateTime.compatible i j = true ∧
          Q.good i.1 j.1 x y := by
  classical
  change StandardNetwork.sem A (.inr ⟨(Q.sort i.1),(Q.sort j.1),fun p =>
    StandardCertificateTime.compatible i j && decide (Q.mask i.1 j.1 (fun _ => True) p)⟩)
    [f i.2,f j.2] = true ↔ _
  rw [StandardNetwork.edge_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq,Q.mask_iff,and_true]

omit [DecidableEq D] in
theorem pull_guard_eval (c : D) (i : Nat) (f : Nat → Sigma X) :
    (pullConstraint Q (StandardNetwork.Atom.guard c i).toConstraint).eval (StandardNetwork.sem A) f = true ↔
      (f i).1 = (Q.sort c) := by
  exact StandardNetwork.guard_iff A _ _

omit [DecidableEq D] in
theorem pull_edge_eval (c d : D) (L : B.Colour c d → Bool) (i j : Nat)
    (f : Nat → Sigma X) :
    (pullConstraint Q (StandardNetwork.Atom.edge c d L i j).toConstraint).eval (StandardNetwork.sem A) f = true ↔
      ∃ (x : X (Q.sort c)) (y : X (Q.sort d)), f i = ⟨(Q.sort c),x⟩ ∧ f j = ⟨(Q.sort d),y⟩ ∧
        Q.good c d x y ∧
          L (Q.project c d x y) = true := by
  classical
  change StandardNetwork.sem A (.inr ⟨(Q.sort c),(Q.sort d),fun p => decide
    (Q.mask c d (fun z => L z = true) p)⟩) [f i,f j] = true ↔ _
  rw [StandardNetwork.edge_iff]
  simp only [decide_eq_true_eq,Q.mask_iff]

variable (as : List (StandardNetwork.Atom B))

omit [DecidableEq D] [DecidableEq S] in
theorem tags_atoms : StandardCertificateTime.tags (as.map StandardNetwork.Atom.toConstraint) = StandardNetwork.tags as := by
  simp [StandardCertificateTime.tags,StandardNetwork.tags,List.flatMap_map]

theorem compile_atoms (f : Nat → Sigma X) :
    (compile Q (as.map StandardNetwork.Atom.toConstraint)).eval (StandardNetwork.sem A) f = true ↔
      (∀ a ∈ as, (pullConstraint Q a.toConstraint).eval (StandardNetwork.sem A) f = true) ∧
      (∀ i ∈ StandardNetwork.tags as, ∀ j ∈ StandardNetwork.tags as,
        (pairCheck Q i j).eval (StandardNetwork.sem A) f = true) := by
  rw [StandardNetwork.eval_iff,compile,tags_atoms]
  simp only [List.mem_append,List.mem_map,List.mem_flatMap]
  constructor
  · intro h
    constructor
    · intro a ha
      exact h _ (Or.inl ⟨a.toConstraint,⟨a,ha,rfl⟩,rfl⟩)
    · intro i hi j hj
      exact h _ (Or.inr ⟨i,hi,j,hj,rfl⟩)
  · rintro ⟨h₁,h₂⟩ _ (⟨_,⟨a,ha,rfl⟩,rfl⟩|⟨i,hi,j,hj,rfl⟩)
    · exact h₁ a ha
    · exact h₂ i hi j hj

theorem compiled_coherent (f : Nat → Sigma X)
    (h : ∀ i ∈ StandardNetwork.tags as, ∀ j ∈ StandardNetwork.tags as,
      (pairCheck Q i j).eval (StandardNetwork.sem A) f = true) :
    StandardNetwork.Coherent as := by
  intro c d i hi hj
  obtain ⟨_,_,_,_,hok,_⟩ := (pair_eval Q (c,i) (d,i) f).mp (h _ hi _ hj)
  simpa [StandardCertificateTime.compatible] using hok

theorem compiled_sort (f : Nat → Sigma X)
    (h : ∀ i ∈ StandardNetwork.tags as, ∀ j ∈ StandardNetwork.tags as,
      (pairCheck Q i j).eval (StandardNetwork.sem A) f = true) (c : D) (i : Nat)
    (hi : (c,i) ∈ StandardNetwork.tags as) : (f i).1 = (Q.sort c) := by
  obtain ⟨_,_,he,_,_,_⟩ := (pair_eval Q (c,i) (c,i) f).mp (h _ hi _ hi)
  exact congrArg Sigma.fst he

def lifted (f : Nat → Sigma X)
    (h : ∀ c i, (c,i) ∈ StandardNetwork.tags as → (f i).1 = (Q.sort c)) :
    Assignment (StandardNetwork.Var as) (fun c => X (Q.sort c)) :=
  fun c x => show X (Q.sort c) from h c x.down.val x.down.property ▸ (f x.down.val).2

omit [DecidableEq D] [DecidableEq S] in
theorem lifted_tag (f : Nat → Sigma X)
    (h : ∀ c i, (c,i) ∈ StandardNetwork.tags as → (f i).1 = (Q.sort c))
    (c : D) (x : StandardNetwork.Var as c) : f x.down.val = ⟨(Q.sort c),lifted Q as f h c x⟩ :=
  StandardNetwork.tag_cast (f x.down.val) (Q.sort c) (h c x.down.val x.down.property)

theorem fine_of_compile (f : Nat → Sigma X)
    (hf : (compile Q (as.map StandardNetwork.Atom.toConstraint)).eval (StandardNetwork.sem A) f = true) :
    StandardNetwork.Coherent as ∧ FineSat Q (StandardNetwork.decodeAtoms as) := by
  obtain ⟨h₁,h₂⟩ := (compile_atoms Q as f).mp hf
  have hco := compiled_coherent Q as f h₂
  let hs := compiled_sort Q as f h₂
  let g := lifted Q as f hs
  have htag (c : D) (x : StandardNetwork.Var as c) : f x.down.val = ⟨(Q.sort c),g c x⟩ := lifted_tag Q as f hs c x
  have hp (c d : D) (x : StandardNetwork.Var as c) (y : StandardNetwork.Var as d) :
      Q.good c d (g c x) (g d y) := by
    obtain ⟨a,b,ha,hb,_,hgood⟩ := (pair_eval Q (c,x.down.val) (d,y.down.val) f).mp
      (h₂ _ x.down.property _ y.down.property)
    have he₁ : a = g c x := eq_of_heq (Sigma.mk.inj (ha.symm.trans (htag c x))).2
    have he₂ : b = g d y := eq_of_heq (Sigma.mk.inj (hb.symm.trans (htag d y))).2
    rwa [he₁,he₂] at hgood
  refine ⟨hco,⟨g,hp,?_⟩⟩
  intro con hmem
  obtain ⟨⟨a,ha⟩,_,he⟩ := List.mem_filterMap.mp hmem
  cases a with
  | guard c i => simp [StandardNetwork.binaryOf] at he
  | edge c d L i j =>
    simp only [StandardNetwork.binaryOf] at he
    have he' := Option.some.inj he
    subst con
    let x := StandardNetwork.varOf as c i (StandardNetwork.mem_tags ha (by simp [StandardNetwork.Atom.tags]))
    let y := StandardNetwork.varOf as d j (StandardNetwork.mem_tags ha (by simp [StandardNetwork.Atom.tags]))
    obtain ⟨a,b,ha',hb',_,hL⟩ := (pull_edge_eval Q c d L i j f).mp (h₁ _ ha)
    have he₁ : a = g c x := eq_of_heq (Sigma.mk.inj (ha'.symm.trans (htag c x))).2
    have he₂ : b = g d y := eq_of_heq (Sigma.mk.inj (hb'.symm.trans (htag d y))).2
    exact he₁ ▸ he₂ ▸ hL

variable [Nonempty (Sigma X)]

/-- A satisfying sorted lift extends to a total native assignment on names. -/
theorem compile_of_fine (hco : StandardNetwork.Coherent as)
    (h : FineSat Q (StandardNetwork.decodeAtoms as)) :
    (compile Q (as.map StandardNetwork.Atom.toConstraint)).Satisfiable (StandardNetwork.sem A) := by
  classical
  obtain ⟨g,hp,hg⟩ := h
  let f : Nat → Sigma X := fun k => if h : ∃ x : Sigma (StandardNetwork.Var as), StandardNetwork.nameOf as x = k then
    ⟨Q.sort (Classical.choose h).1,g (Classical.choose h).1 (Classical.choose h).2⟩ else Classical.choice inferInstance
  have hf (x : Sigma (StandardNetwork.Var as)) : f (StandardNetwork.nameOf as x) = ⟨(Q.sort x.1),g x.1 x.2⟩ := by
    unfold f
    split
    · rename_i h
      rw [StandardNetwork.nameOf_injective as hco (Classical.choose_spec h)]
    · rename_i h
      exact (h ⟨x,rfl⟩).elim
  have htag (c : D) (k : Nat) (hk : (c,k) ∈ StandardNetwork.tags as) :
      f k = ⟨(Q.sort c),g c (StandardNetwork.varOf as c k hk)⟩ := hf ⟨c,StandardNetwork.varOf as c k hk⟩
  refine ⟨f,(compile_atoms Q as f).mpr ⟨?_,?_⟩⟩
  · intro a ha
    cases a with
    | guard c i =>
      exact (pull_guard_eval Q c i f).mpr
        (congrArg Sigma.fst (htag c i (StandardNetwork.mem_tags ha (by simp [StandardNetwork.Atom.tags]))))
    | edge c d L i j =>
      let x := StandardNetwork.varOf as c i (StandardNetwork.mem_tags ha (by simp [StandardNetwork.Atom.tags]))
      let y := StandardNetwork.varOf as d j (StandardNetwork.mem_tags ha (by simp [StandardNetwork.Atom.tags]))
      refine (pull_edge_eval Q c d L i j f).mpr ⟨g c x,g d y,htag c i _,htag d j _,hp c d x y,?_⟩
      exact hg {s:=c,t:=d,left:=x,right:=y,allowed:=fun z => L z = true}
        (List.mem_filterMap.mpr ⟨⟨StandardNetwork.Atom.edge c d L i j,ha⟩,List.mem_attach _ _,rfl⟩)
  · rintro ⟨c,i⟩ hi ⟨d,j⟩ hj
    let x := StandardNetwork.varOf as c i hi
    let y := StandardNetwork.varOf as d j hj
    refine (pair_eval Q (c,i) (d,j) f).mpr ⟨g c x,g d y,htag c i hi,htag d j hj,?_,hp c d x y⟩
    simp only [StandardCertificateTime.compatible,decide_eq_true_eq]
    intro h
    subst j
    exact hco c d i hi hj

end Semantics

variable [Nonempty (Sigma X)] [Nonempty (Sigma Y)]

theorem compile_correct (ha : ∀ N : FiniteListNetwork B, N.Sat ↔ FineSat Q N)
    (F : Input B) : F ∈ StandardNetwork.problem B ↔ compile Q F ∈ StandardNetwork.problem A := by
  rw [StandardNetwork.problem,StandardNetwork.problem,ExactCSPSAT.mem_iff,ExactCSPSAT.mem_iff,compile_wellFormed]
  apply and_congr_right
  intro hw
  rw [← StandardNetwork.atoms_roundtrip F hw,StandardNetwork.atoms_correct]
  constructor
  · rintro ⟨hco,hSat⟩
    exact compile_of_fine Q _ hco ((ha _).mp hSat)
  · rintro ⟨f,hf⟩
    obtain ⟨hco,hSat⟩ := fine_of_compile Q _ f hf
    exact ⟨hco,(ha _).mpr hSat⟩

end NativeCompiler


section Time
open Cslib.Logic.PL Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
variable [DecidableEq D] [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)]
variable [Finite D] [∀ c d, Finite (B.Colour c d)]


noncomputable abbrev inEnc := StandardCertificateTime.encInC (A := B)
noncomputable abbrev outEnc := StandardCertificateTime.encInC (A := A)
noncomputable abbrev tagEnc := StandardCertificateTime.encTag (A := B)

omit [DecidableEq D] [DecidableEq S] in
theorem pull_time : ComputableInPolyTime (pullConstraint Q)
    (inEnc (B := B)) (outEnc (A := A)) := by
  unfold pullConstraint
  apply encConstraint_mk_polyTime
  · exact (of_finite (pullRel Q)).comp (encConstraint_rel_polyTime id')
  · exact encConstraint_scope_polyTime id'

omit [DecidableEq D] [DecidableEq S] in
theorem tagsC_time : ComputableInPolyTime (StandardCertificateTime.tagsC (A := B))
    (inEnc (B := B)) (encList (tagEnc (B := B))) := by
  let e := StandardCertificateTime.encSlot (A := B)
  unfold StandardCertificateTime.tagsC
  have hslots : ComputableInPolyTime (fun c : Constraint (StandardNetwork.Rel B) Nat => StandardCertificateTime.slots c.rel)
      (inEnc (B := B)) (encList e) := (of_finite StandardCertificateTime.slots).comp (encConstraint_rel_polyTime id')
  apply mapWithInput hslots
  change ComputableInPolyTime
    (fun p : Constraint (StandardNetwork.Rel B) Nat × (D × Bool) =>
      (p.2.1, if p.2.2 then p.1.scope.tail.headD 0 else p.1.scope.headD 0))
    (encProd (inEnc (B := B)) e) (tagEnc (B := B))
  have h₁ := fst (inEnc (B := B)) e
  have h₂ := snd (inEnc (B := B)) e
  have hn₀ := listHeadDWithInput (encConstraint_scope_polyTime (encRel := StandardNetwork.encRel B) (encV := encNat) id') (const 0)
  have hn₁ := listHeadDWithInput ((listTail encNat).comp (encConstraint_scope_polyTime (encRel := StandardNetwork.encRel B) (encV := encNat) id')) (const 0)
  exact h₂.fst'.prod (ite h₂.snd' (hn₁.comp h₁) (hn₀.comp h₁))

private theorem flatMap_time {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α → List β} (hf : ComputableInPolyTime f ea (encList eb)) :
    ComputableInPolyTime (List.flatMap f) (encList ea) (encList eb) := by
  simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using
    (flatten eb).comp (map hf)

omit [DecidableEq D] [DecidableEq S] in
theorem tags_time : ComputableInPolyTime (StandardCertificateTime.tags (A := B))
    (StandardNetwork.encoding B) (encList (tagEnc (B := B))) := flatMap_time (tagsC_time (B := B))

omit [DecidableEq S] in
theorem pair_time : ComputableInPolyTime (fun p : Occurrence (D := D) × Occurrence (D := D) => pairCheck Q p.1 p.2)
    (encProd (tagEnc (B := B)) (tagEnc (B := B))) (outEnc (A := A)) := by
  have h₁ := fst (tagEnc (B := B)) (tagEnc (B := B))
  have h₂ := snd (tagEnc (B := B)) (tagEnc (B := B))
  have hn := decide_eq' h₁.snd' h₂.snd'
  have hs := decide_eq' h₁.fst' h₂.fst'
  have he : (fun p : Occurrence (D := D) × Occurrence (D := D) => StandardCertificateTime.compatible p.1 p.2) =
      fun p => !(decide (p.1.2 = p.2.2)) || decide (p.1.1 = p.2.1) := by
    funext p
    by_cases h : p.1.2 = p.2.2 <;> simp [StandardCertificateTime.compatible,h]
  have hok : ComputableInPolyTime (fun p : Occurrence (D := D) × Occurrence (D := D) => StandardCertificateTime.compatible p.1 p.2)
      (encProd (tagEnc (B := B)) (tagEnc (B := B))) encBool := by
    rw [he]
    exact bool_or.comp ((bool_not.comp hn).prod hs)
  unfold pairCheck
  apply encConstraint_mk_polyTime
  · exact (of_finite (fun p : (D × D) × Bool => pairRel Q p.1.1 p.1.2 p.2)).comp
      ((h₁.fst'.prod h₂.fst').prod hok)
  · exact (cons encNat).comp (h₁.snd'.prod ((cons encNat).comp (h₂.snd'.prod (const []))))

private theorem pairs_time {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α × α → β} (hf : ComputableInPolyTime f (encProd ea ea) eb) :
    ComputableInPolyTime (fun xs : List α => xs.flatMap fun p => xs.map fun q => f (p,q))
      (encList ea) (encList eb) := by
  apply flatMapWithInput id'
  exact mapWith hf (snd (encList ea) ea) (fst (encList ea) ea)

omit [DecidableEq S] in
/-- The extra constraints use a quadratic traversal of occurrences and
    all colour masks are constant tables for the fixed finite template. -/
theorem compile_time : ComputableInPolyTime (compile Q)
    (StandardNetwork.encoding B) (StandardNetwork.encoding A) := by
  unfold compile
  exact listAppend' (map (pull_time Q))
    ((pairs_time (pair_time Q)).comp (tags_time (B := B)))

omit [DecidableEq D] [Finite D] [∀ c d, Finite (B.Colour c d)] [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem rejection_exists : ∃ R : Output A, R ∉ StandardNetwork.problem A := by
  classical
  by_cases h : Nonempty (Sigma X)
  · obtain ⟨x⟩ := h
    let R : Output A := [⟨.inl x.1,[]⟩]
    refine ⟨R,fun hr => ?_⟩
    rw [StandardNetwork.problem,ExactCSPSAT.mem_iff] at hr
    have hw := hr.1 ⟨.inl x.1,[]⟩ (by simp [R])
    simp [StandardNetwork.arity] at hw
  · exact ⟨[],by rw [StandardNetwork.empty_problem h]; simp⟩

/-- A fixed finite copied-sort template reduces to the real list problem
    under the native encoding, including the empty total-carrier cases. -/
theorem polyTimeReducible (ha : ∀ N : FiniteListNetwork B, N.Sat ↔ FineSat Q N)
    (hne : Nonempty (Sigma Y) → Nonempty (Sigma X)) :
    PolyTimeReducible (StandardNetwork.encoding B) (StandardNetwork.encoding A)
      (StandardNetwork.problem B) (StandardNetwork.problem A) := by
  classical
  by_cases hM : Nonempty (Sigma Y)
  · let : Nonempty (Sigma Y) := hM
    let : Nonempty (Sigma X) := hne hM
    exact ⟨compile Q,compile_time Q,compile_correct Q ha⟩
  · obtain ⟨R,hR⟩ := rejection_exists (A := A)
    refine ⟨fun _ => R,const _,?_⟩
    intro F
    rw [StandardNetwork.empty_problem hM]
    simp [hR]


end Time
end NspFormalization.StandardPairLiftCompiler
