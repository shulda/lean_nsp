import NspFormalization.StandardNetwork

namespace NspFormalization.StandardCertificate

open Cslib.Logic.PL Cslib.Complexity
open Cslib.Encoding (encNat)

universe v j
variable {S : Type} {X : S → Type v} (A : Palette.{0,v,0} S X)

/-- The extra unused point makes total assignments possible even for an
    empty palette. Every occurring edge variable is constrained to its tag. -/
abbrev Domain := Option (Σ s : S, Σ t : S, A.Colour s t)

def tag (s t : S) (c : A.Colour s t) : Domain A := some ⟨s,t,c⟩

@[simp] theorem tag_eq (s t : S) (a b : A.Colour s t) :
    tag A s t a = tag A s t b ↔ a = b := by simp [tag]

instance [Finite S] [∀ s t, Finite (A.Colour s t)] : Finite (Domain A) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let (s t : S) : Fintype (A.Colour s t) := Fintype.ofFinite _
  exact Finite.of_fintype _

/-- Binary masks, diagonals, converse tests, triangle tests, and a fixed
    false nullary relation. All symbols belong to one fixed finite alphabet. -/
abbrev Rel : Type := (Σ s : S, Σ t : S, A.Colour s t → Bool) ⊕
  (S ⊕ ((S × S) ⊕ ((S × S × S) ⊕ Unit)))

def allow (s t : S) (L : A.Colour s t → Bool) : Rel A := .inl ⟨s,t,L⟩
def diagonal (s : S) : Rel A := .inr (.inl s)
def converse (s t : S) : Rel A := .inr (.inr (.inl (s,t)))
def triangle (s t u : S) : Rel A := .inr (.inr (.inr (.inl (s,t,u))))
def rejectRel : Rel A := .inr (.inr (.inr (.inr ())))

instance [Finite S] [∀ s t, Finite (A.Colour s t)] : Finite (Rel A) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let (s t : S) : Fintype (A.Colour s t) := Fintype.ofFinite _
  exact Finite.of_fintype _

noncomputable def encRel [Finite S] [∀ s t, Finite (A.Colour s t)] : Rel A ↪ List Bool := by
  classical
  letI : Fintype (Rel A) := Fintype.ofFinite _
  exact (Fintype.equivFin (Rel A)).toEmbedding.trans
    ((show Fin (Fintype.card (Rel A)) ↪ Nat from ⟨Fin.val, Fin.val_injective⟩).trans encNat)

def arity : Rel A → Nat
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 3
  | .inr (.inr (.inr (.inr _))) => 0

/-- The relation interpretation uses actual joint triangles, not three
    independently realized edge colours. -/
def Holds : Rel A → List (Domain A) → Prop
  | .inl ⟨s,t,L⟩, [x] => ∃ c, x = tag A s t c ∧ L c = true
  | .inr (.inl s), [x] => x = tag A s s (A.identity s)
  | .inr (.inr (.inl (s,t))), [x,y] =>
    ∃ c, x = tag A s t c ∧ y = tag A t s (A.converse s t c)
  | .inr (.inr (.inr (.inl (s,t,u)))), [x,y,z] =>
    ∃ (a : X s) (b : X t) (c : X u),
      x = tag A s t (A.colour s t a b) ∧ y = tag A t u (A.colour t u b c) ∧
      z = tag A s u (A.colour s u a c)
  | _, _ => False

noncomputable def sem (r : Rel A) (xs : List (Domain A)) : Bool := by
  classical
  exact decide (Holds A r xs)

@[simp] theorem sem_iff (r : Rel A) (xs : List (Domain A)) :
    sem A r xs = true ↔ Holds A r xs := by classical simp [sem]

noncomputable def problem : Set (CSP (Rel A) Nat) := ExactCSPSAT (Domain A) (arity A) (sem A)

/-- Use raw pairs of original names and then the standard dense relabeling
    operation. No allocation indexed by the largest input name is needed. -/
abbrev RawVar := Nat × Nat
abbrev Raw (A : Palette.{0,v,0} S X) := CSP (Rel A) RawVar

variable {A}

def typeCheck (p q : S × Nat) : Constraint (Rel A) RawVar :=
  ⟨allow A p.1 q.1 (fun _ => true),[(p.2,q.2)]⟩

def diagonalCheck (p : S × Nat) : Constraint (Rel A) RawVar :=
  ⟨diagonal A p.1,[(p.2,p.2)]⟩

def converseCheck (p q : S × Nat) : Constraint (Rel A) RawVar :=
  ⟨converse A p.1 q.1,[(p.2,q.2),(q.2,p.2)]⟩

def triangleCheck (p q r : S × Nat) : Constraint (Rel A) RawVar :=
  ⟨triangle A p.1 q.1 r.1,[(p.2,q.2),(q.2,r.2),(p.2,r.2)]⟩

def inputCheck : StandardNetwork.Atom A → Raw A
  | .guard _ _ => []
  | .edge s t L n m => [⟨allow A s t L,[(n,m)]⟩]

/-- Cover all ordered pairs and triples, including repeated positions. -/
def raw (as : List (StandardNetwork.Atom A)) : Raw A :=
  let ts := StandardNetwork.tags as
  (ts.flatMap fun p => ts.map (typeCheck p)) ++
  (ts.map diagonalCheck) ++
  (ts.flatMap fun p => ts.map (converseCheck p)) ++
  (ts.flatMap fun p => ts.flatMap fun q => ts.map (triangleCheck p q)) ++
  as.flatMap inputCheck

variable (A)

theorem eval_iff {V : Type j} (F : CSP (Rel A) V) (f : V → Domain A) :
    F.eval (sem A) f = true ↔ ∀ c ∈ F, Holds A c.rel (c.scope.map f) := by
  simp [CSP.eval,Constraint.eval,List.all_eq_true]

variable {A}

structure Passes (as : List (StandardNetwork.Atom A)) (f : RawVar → Domain A) : Prop where
  typed : ∀ p ∈ StandardNetwork.tags as, ∀ q ∈ StandardNetwork.tags as,
    ∃ c, f (p.2,q.2) = tag A p.1 q.1 c
  diagonal : ∀ p ∈ StandardNetwork.tags as, f (p.2,p.2) = tag A p.1 p.1 (A.identity p.1)
  converse : ∀ p ∈ StandardNetwork.tags as, ∀ q ∈ StandardNetwork.tags as,
    ∃ c, f (p.2,q.2) = tag A p.1 q.1 c ∧
      f (q.2,p.2) = tag A q.1 p.1 (A.converse p.1 q.1 c)
  triangles : ∀ p ∈ StandardNetwork.tags as, ∀ q ∈ StandardNetwork.tags as,
    ∀ r ∈ StandardNetwork.tags as,
    ∃ (a : X p.1) (b : X q.1) (c : X r.1),
      f (p.2,q.2) = tag A p.1 q.1 (A.colour p.1 q.1 a b) ∧
      f (q.2,r.2) = tag A q.1 r.1 (A.colour q.1 r.1 b c) ∧
      f (p.2,r.2) = tag A p.1 r.1 (A.colour p.1 r.1 a c)
  inputs : ∀ s t L n m, StandardNetwork.Atom.edge s t L n m ∈ as →
    ∃ c, f (n,m) = tag A s t c ∧ L c = true

theorem raw_eval_iff (as : List (StandardNetwork.Atom A)) (f : RawVar → Domain A) :
    (raw as).eval (sem A) f = true ↔ Passes as f := by
  rw [eval_iff]
  constructor
  · intro h
    constructor
    · intro p hp q hq
      have he := h (typeCheck p q) (by
        simp only [raw,List.mem_append,List.mem_flatMap,List.mem_map]
        exact Or.inl (Or.inl (Or.inl (Or.inl ⟨p,hp,q,hq,rfl⟩))))
      simpa [typeCheck,allow,Holds] using he
    · intro p hp
      have he := h (diagonalCheck p) (by
        simp only [raw,List.mem_append,List.mem_flatMap,List.mem_map]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨p,hp,rfl⟩))))
      simpa [diagonalCheck,diagonal,Holds] using he
    · intro p hp q hq
      have he := h (converseCheck p q) (by
        simp only [raw,List.mem_append,List.mem_flatMap,List.mem_map]
        exact Or.inl (Or.inl (Or.inr ⟨p,hp,q,hq,rfl⟩)))
      simpa [converseCheck,converse,Holds] using he
    · intro p hp q hq r hr
      have he := h (triangleCheck p q r) (by
        simp only [raw,List.mem_append,List.mem_flatMap,List.mem_map]
        exact Or.inl (Or.inr ⟨p,hp,q,hq,r,hr,rfl⟩))
      simpa [triangleCheck,triangle,Holds] using he
    · intro s t L n m ha
      have he := h ⟨allow A s t L,[(n,m)]⟩ (by
        simp only [raw,List.mem_append,List.mem_flatMap]
        exact Or.inr ⟨_,ha,by simp [inputCheck]⟩)
      simpa [allow,Holds] using he
  · intro h c hc
    simp only [raw,List.mem_append,List.mem_flatMap,List.mem_map] at hc
    rcases hc with (((⟨p,hp,q,hq,rfl⟩|⟨p,hp,rfl⟩)|⟨p,hp,q,hq,rfl⟩)|⟨p,hp,q,hq,r,hr,rfl⟩)|⟨a,ha,hm⟩
    · obtain ⟨z,hz⟩ := h.typed p hp q hq
      exact ⟨z,hz,rfl⟩
    · exact h.diagonal p hp
    · exact h.converse p hp q hq
    · exact h.triangles p hp q hq r hr
    · cases a with
      | guard s n => simp [inputCheck] at hm
      | edge s t L n m =>
        have e : c = ⟨allow A s t L,[(n,m)]⟩ := by simpa [inputCheck] using hm
        subst c
        exact h.inputs s t L n m ha

theorem raw_wellFormed (as : List (StandardNetwork.Atom A)) :
    (raw as).WellFormed (arity A) := by
  intro c hc
  simp only [raw,List.mem_append,List.mem_flatMap,List.mem_map] at hc
  rcases hc with (((⟨p,hp,q,hq,rfl⟩|⟨p,hp,rfl⟩)|⟨p,hp,q,hq,rfl⟩)|⟨p,hp,q,hq,r,hr,rfl⟩)|⟨a,ha,hm⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · cases a with
    | guard s n => simp [inputCheck] at hm
    | edge s t L n m =>
      have e : c = ⟨allow A s t L,[(n,m)]⟩ := by simpa [inputCheck] using hm
      subst c
      rfl


open StandardNetwork (Var varOf nameOf decodeAtoms mem_tags Coherent)

/-- Read the assigned colours back as a typed diagram. -/
theorem passes_diagram (as : List (StandardNetwork.Atom A)) (f : RawVar → Domain A)
    (h : Passes as f) :
    ∃ d : Labels A (Var as), Admissible A d ∧
      ∀ c ∈ (decodeAtoms as).constraints, c.allowed (d c.s c.t c.left c.right) := by
  classical
  let d : Labels A (Var as) := fun s t x y => Classical.choose
    (h.typed (s,x.down.val) x.down.property (t,y.down.val) y.down.property)
  have hd (s t : S) (x : Var as s) (y : Var as t) :
      f (x.down.val,y.down.val) = tag A s t (d s t x y) :=
    Classical.choose_spec (h.typed (s,x.down.val) x.down.property
      (t,y.down.val) y.down.property)
  refine ⟨d,⟨?_,?_,?_⟩,?_⟩
  · intro s x
    exact (tag_eq A s s _ _).mp ((hd s s x x).symm.trans
      (h.diagonal (s,x.down.val) x.down.property))
  · intro s t x y
    obtain ⟨z,hx,hy⟩ := h.converse (s,x.down.val) x.down.property
      (t,y.down.val) y.down.property
    have hz : z = d s t x y := (tag_eq A s t _ _).mp (hx.symm.trans (hd s t x y))
    exact (tag_eq A t s _ _).mp ((hd t s y x).symm.trans (hz ▸ hy))
  · intro s t u x y z
    obtain ⟨a,b,c,hxy,hyz,hxz⟩ := h.triangles (s,x.down.val) x.down.property
      (t,y.down.val) y.down.property (u,z.down.val) z.down.property
    exact ⟨a,b,c,(tag_eq A s t _ _).mp (hxy.symm.trans (hd s t x y)),
      (tag_eq A t u _ _).mp (hyz.symm.trans (hd t u y z)),
      (tag_eq A s u _ _).mp (hxz.symm.trans (hd s u x z))⟩
  · intro c hc
    obtain ⟨⟨a,ha⟩,_,he⟩ := List.mem_filterMap.mp hc
    cases a with
    | guard s n => simp [StandardNetwork.binaryOf] at he
    | edge s t L n m =>
      simp only [StandardNetwork.binaryOf] at he
      have he' := Option.some.inj he
      subst c
      let x : Var as s := varOf as s n (mem_tags ha (by simp [StandardNetwork.Atom.tags]))
      let y : Var as t := varOf as t m (mem_tags ha (by simp [StandardNetwork.Atom.tags]))
      obtain ⟨z,hz,hL⟩ := h.inputs s t L n m ha
      have e : z = d s t x y := (tag_eq A s t _ _).mp (hz.symm.trans (hd s t x y))
      exact e ▸ hL

/-- Extend an admissible typed colour diagram to a total assignment on pairs
    of raw variable names. Coherence gives injectivity of the variable names. -/
theorem diagram_passes (as : List (StandardNetwork.Atom A)) (hc : Coherent as)
    (d : Labels A (Var as)) (hd : Admissible A d)
    (hl : ∀ c ∈ (decodeAtoms as).constraints, c.allowed (d c.s c.t c.left c.right)) :
    ∃ f : RawVar → Domain A, Passes as f := by
  classical
  let key : Sigma (Var as) × Sigma (Var as) → RawVar := fun p =>
    (nameOf as p.1,nameOf as p.2)
  have hk : Function.Injective key := by
    intro p q e
    exact Prod.ext (StandardNetwork.nameOf_injective as hc (congrArg Prod.fst e))
      (StandardNetwork.nameOf_injective as hc (congrArg Prod.snd e))
  let value : Sigma (Var as) × Sigma (Var as) → Domain A := fun p =>
    tag A p.1.1 p.2.1 (d p.1.1 p.2.1 p.1.2 p.2.2)
  let f : RawVar → Domain A := fun k => if h : ∃ p, key p = k then
    value (Classical.choose h) else none
  have hf (p : Sigma (Var as) × Sigma (Var as)) : f (key p) = value p := by
    unfold f
    split
    · rename_i h
      rw [hk (Classical.choose_spec h)]
    · rename_i h
      exact False.elim (h ⟨p,rfl⟩)
  have htag (p q : S × Nat) (hp : p ∈ StandardNetwork.tags as)
      (hq : q ∈ StandardNetwork.tags as) :
      f (p.2,q.2) = tag A p.1 q.1 (d p.1 q.1 (varOf as p.1 p.2 hp) (varOf as q.1 q.2 hq)) :=
    hf (⟨p.1,varOf as p.1 p.2 hp⟩,⟨q.1,varOf as q.1 q.2 hq⟩)
  refine ⟨f,⟨?_,?_,?_,?_,?_⟩⟩
  · intro p hp q hq
    exact ⟨_,htag p q hp hq⟩
  · intro p hp
    rw [htag p p hp hp, hd.diagonal]
  · intro p hp q hq
    refine ⟨_,htag p q hp hq,?_⟩
    rw [htag q p hq hp,hd.converse]
  · intro p hp q hq r hr
    obtain ⟨a,b,c,h1,h2,h3⟩ := hd.triangles p.1 q.1 r.1
      (varOf as p.1 p.2 hp) (varOf as q.1 q.2 hq) (varOf as r.1 r.2 hr)
    exact ⟨a,b,c,(htag p q hp hq).trans (congrArg (tag A p.1 q.1) h1.symm),
      (htag q r hq hr).trans (congrArg (tag A q.1 r.1) h2.symm),
      (htag p r hp hr).trans (congrArg (tag A p.1 r.1) h3.symm)⟩
  · intro s t L n m ha
    let hp : (s,n) ∈ StandardNetwork.tags as := mem_tags ha (by simp [StandardNetwork.Atom.tags])
    let hq : (t,m) ∈ StandardNetwork.tags as := mem_tags ha (by simp [StandardNetwork.Atom.tags])
    let c : BinaryConstraint A (Var as) :=
      { s:=s,t:=t,left:=varOf as s n hp,right:=varOf as t m hq,allowed:=fun z => L z = true }
    have he : c ∈ (decodeAtoms as).constraints :=
      List.mem_filterMap.mpr ⟨⟨.edge s t L n m,ha⟩,List.mem_attach _ _,rfl⟩
    exact ⟨_,htag (s,n) (t,m) hp hq,hl c he⟩

theorem raw_correct (as : List (StandardNetwork.Atom A)) (hc : Coherent as)
    (hn : ∀ J : S → Type v, TriangleNormal A J) :
    (raw as).Satisfiable (sem A) ↔ (decodeAtoms as).Sat := by
  rw [(decodeAtoms as).certificate hn]
  constructor
  · rintro ⟨f,hf⟩
    exact passes_diagram as f ((raw_eval_iff as f).mp hf)
  · rintro ⟨d,hd,hl⟩
    obtain ⟨f,hf⟩ := diagram_passes as hc d hd hl
    exact ⟨f,(raw_eval_iff as f).mpr hf⟩

variable [Finite S] [∀ s t, Finite (A.Colour s t)]

omit [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem dense_wellFormed (as : List (StandardNetwork.Atom A)) :
    (raw as).denseRelabel.WellFormed (arity A) := by
  intro c hc
  change c ∈ (raw as).map (Constraint.relabel (raw as).distinctVars.idxOf) at hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  simpa [Constraint.relabel] using raw_wellFormed as b hb

theorem dense_sat_iff (as : List (StandardNetwork.Atom A)) :
    (raw as).denseRelabel.Satisfiable (sem A) ↔ (raw as).Satisfiable (sem A) := by
  classical
  let : Fintype (Domain A) := Fintype.ofFinite _
  rw [← CSP.modelCount_pos_iff,CSP.modelCount_denseRelabel,CSP.modelCount_pos_iff]

theorem dense_correct (as : List (StandardNetwork.Atom A)) (hc : Coherent as)
    (hn : ∀ J : S → Type v, TriangleNormal A J) :
    (raw as).denseRelabel ∈ problem A ↔ (decodeAtoms as).Sat := by
  rw [problem,ExactCSPSAT.mem_iff,and_iff_right (dense_wellFormed as),dense_sat_iff]
  exact raw_correct as hc hn

variable (A)

def reject : CSP (Rel A) Nat := [⟨rejectRel A,[]⟩]

omit [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem reject_not_mem : reject A ∉ problem A := by
  rintro ⟨_,f,hf⟩
  have he := (eval_iff A _ f).mp hf ⟨rejectRel A,[]⟩ (by simp [reject])
  exact he

variable [DecidableEq S]

/-- Executable syntactic compiler: guard invalid inputs, otherwise use the
    standard dense relabeling of the generated pair-variable CSP. -/
def compile (F : CSP (StandardNetwork.Rel A) Nat) : CSP (Rel A) Nat :=
  if StandardNetwork.valid F then (raw (StandardNetwork.atoms F)).denseRelabel else reject A

variable {A}

theorem compile_correct [Nonempty (Sigma X)]
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (F : CSP (StandardNetwork.Rel A) Nat) :
    compile A F ∈ problem A ↔ F ∈ StandardNetwork.problem A := by
  rw [StandardNetwork.problem_iff_valid]
  by_cases h : StandardNetwork.valid F = true
  · simp only [compile,h,ite_true,true_and]
    exact dense_correct _ ((StandardNetwork.valid_iff F).mp h).2 hn
  · simp [compile,h,reject_not_mem]

/-- The nonemptiness bit is a fixed template parameter, not part of an
    input instance. It handles even the completely empty actual domain. -/
def compileTotal (hasPoint : Bool) (F : CSP (StandardNetwork.Rel A) Nat) : CSP (Rel A) Nat :=
  if hasPoint then compile A F else reject A

theorem compileTotal_correct (hasPoint : Bool)
    (hPoint : hasPoint = true ↔ Nonempty (Sigma X))
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (F : CSP (StandardNetwork.Rel A) Nat) :
    compileTotal hasPoint F ∈ problem A ↔ F ∈ StandardNetwork.problem A := by
  by_cases h : hasPoint = true
  · let : Nonempty (Sigma X) := hPoint.mp h
    simpa only [compileTotal,h,ite_true] using compile_correct hn F
  · have he : ¬ Nonempty (Sigma X) := fun h' => h (hPoint.mpr h')
    simp [compileTotal,h,reject_not_mem,StandardNetwork.empty_problem (A := A) he]

omit [Finite S] [∀ s t, Finite (A.Colour s t)] [DecidableEq S] in
/-- The raw pair-variable names become consecutive natural numbers by the
    standard library's relabeling, independently of their numerical values. -/
theorem dense_vars (as : List (StandardNetwork.Atom A)) :
    (raw as).denseRelabel.vars.toFinset = Finset.range (raw as).numVars :=
  CSP.vars_denseRelabel_toFinset _

variable (A)

omit [DecidableEq S] in
noncomputable def encoding : CSP (Rel A) Nat ↪ List Bool := encCSP (encRel A) encNat

end NspFormalization.StandardCertificate
