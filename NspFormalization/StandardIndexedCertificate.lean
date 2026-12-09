import NspFormalization.StandardIndexEncoding

namespace NspFormalization.StandardIndexedCertificate

open StandardIndexEncoding
open Cslib.Logic.PL Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {d : Nat}

abbrev Decor (d : Nat) := Pattern d × Pattern d × Pattern d
abbrev Rel (A : Palette.{0,v,0} S X) (d : Nat) := StandardCertificate.Rel A × Decor d
abbrev OutConstraint (A : Palette.{0,v,0} S X) (d : Nat) := Constraint (Rel A d) StandardCertificate.RawVar
abbrev Raw (A : Palette.{0,v,0} S X) (d : Nat) := CSP (Rel A d) StandardCertificate.RawVar

/-- The mask is a fixed table. Every occurring colour is additionally
    restricted to actually realized colours. -/
abbrev Mask (A : Palette.{0,v,0} S X) (d : Nat) := (s t : S) → Pattern d → A.Colour s t → Prop

def Allowed (M : Mask A d) (s t : S) (p : Pattern d) (c : A.Colour s t) : Prop :=
  M s t p c ∧ ∃ x : X s, ∃ y : X t, A.colour s t x y = c

abbrev RawDomain (A : Palette.{0,v,0} S X) (d : Nat) := Option (Σ s : S, Σ t : S, Pattern d × A.Colour s t)

def IsAllowed (M : Mask A d) : RawDomain A d → Prop
  | none => True
  | some ⟨s,t,p,c⟩ => Allowed M s t p c

abbrev Domain (M : Mask A d) := {z : RawDomain A d // IsAllowed M z}

def tag (s t : S) (p : Pattern d) (c : A.Colour s t) : RawDomain A d := some ⟨s,t,p,c⟩

@[simp] theorem tag_eq (s t : S) (p : Pattern d) (a b : A.Colour s t) :
    tag s t p a = tag s t p b ↔ a = b := by simp [tag]

@[simp] theorem tag_allowed (M : Mask A d) (s t : S) (p : Pattern d) (a : A.Colour s t) :
    IsAllowed M (tag s t p a) ↔ Allowed M s t p a := Iff.rfl

def dummy (M : Mask A d) : Domain M := ⟨none, trivial⟩
instance (M : Mask A d) : Inhabited (Domain M) := ⟨dummy M⟩

def eqPat (d : Nat) : Pattern d := fun _ => .eq

def pairDecor (d : Nat) (a b : List Nat) : Decor d :=
  (compareIndices d a b, eqPat d, eqPat d)

def tripleDecor (d : Nat) (a b c : List Nat) : Decor d :=
  (compareIndices d a b, compareIndices d b c, compareIndices d a c)

def Coherent (p : Decor d) : Prop := ∃ a b c : List Nat, tripleDecor d a b c = p

def arity (r : Rel A d) : Nat := StandardCertificate.arity A r.1

/-- Incoherent triples of comparison letters are interpreted as empty
    relations. All compiled triples are coherent by construction. -/
def Holds (M : Mask A d) (r : Rel A d) (xs : List (Domain M)) : Prop :=
  match r.1, xs with
  | .inl ⟨s,t,L⟩, [x] => ∃ c, x.val = tag s t r.2.1 c ∧ L c = true
  | .inr (.inl s), [x] => x.val = tag s s (eqPat d) (A.identity s)
  | .inr (.inr (.inl (s,t))), [x,y] => ∃ c, x.val = tag s t r.2.1 c ∧
      y.val = tag t s (fun k => (r.2.1 k).swap) (A.converse s t c)
  | .inr (.inr (.inr (.inl (s,t,u)))), [x,y,z] => Coherent r.2 ∧
      ∃ (a : X s) (b : X t) (c : X u),
        x.val = tag s t r.2.1 (A.colour s t a b) ∧
        y.val = tag t u r.2.2.1 (A.colour t u b c) ∧
        z.val = tag s u r.2.2.2 (A.colour s u a c)
  | _, _ => False

noncomputable def sem (M : Mask A d) (r : Rel A d) (xs : List (Domain M)) : Bool := by
  classical
  exact decide (Holds M r xs)

@[simp] theorem sem_iff (M : Mask A d) (r : Rel A d) (xs : List (Domain M)) :
    sem M r xs = true ↔ Holds M r xs := by classical simp [sem]

noncomputable def target (M : Mask A d) : Set (CSP (Rel A d) Nat) :=
  ExactCSPSAT (Domain M) arity (sem M)

/-- Keep the old fixed relation symbols and attach their comparison letters. -/
def typeCheck (d : Nat) (p q : Tag S) : OutConstraint A d :=
  ⟨(StandardCertificate.allow A p.1 q.1 (fun _ => true),pairDecor d p.2.2 q.2.2),[(p.2.1,q.2.1)]⟩

def diagonalCheck (d : Nat) (p : Tag S) : OutConstraint A d :=
  ⟨(StandardCertificate.diagonal A p.1,(eqPat d,eqPat d,eqPat d)),[(p.2.1,p.2.1)]⟩

def converseCheck (d : Nat) (p q : Tag S) : OutConstraint A d :=
  ⟨(StandardCertificate.converse A p.1 q.1,pairDecor d p.2.2 q.2.2),[(p.2.1,q.2.1),(q.2.1,p.2.1)]⟩

def triangleCheck (d : Nat) (p q r : Tag S) : OutConstraint A d :=
  ⟨(StandardCertificate.triangle A p.1 q.1 r.1,tripleDecor d p.2.2 q.2.2 r.2.2),
    [(p.2.1,q.2.1),(q.2.1,r.2.1),(p.2.1,r.2.1)]⟩

def inputC (d : Nat) (c : InConstraint A) : Raw A d :=
  (StandardCertificateTime.inputRels c.rel).map fun r =>
    ⟨(r,pairDecor d (c.scope.headD (0,[])).2 (c.scope.tail.headD (0,[])).2),
      [((c.scope.headD (0,[])).1,(c.scope.tail.headD (0,[])).1)]⟩

def checks (d : Nat) (ts : List (Tag S)) : Raw A d :=
  (ts.flatMap fun p => ts.map (typeCheck d p)) ++
  (ts.map (diagonalCheck d)) ++
  (ts.flatMap fun p => ts.map (converseCheck d p)) ++
  (ts.flatMap fun p => ts.flatMap fun q => ts.map (triangleCheck d p q))

def raw (d : Nat) (F : Input A) : Raw A d := checks d (tags F) ++ F.flatMap (inputC d)

def reject (A : Palette.{0,v,0} S X) (d : Nat) : CSP (Rel A d) Nat :=
  [⟨(StandardCertificate.rejectRel A,(eqPat d,eqPat d,eqPat d)),[]⟩]

def compile [DecidableEq S] (d : Nat) (hasPoint : Bool) (F : Input A) : CSP (Rel A d) Nat :=
  if hasPoint && valid d F then (raw d F).denseRelabel else reject A d

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

instance : Finite (Rel A d) := inferInstanceAs (Finite (StandardCertificate.Rel A × Decor d))
instance (M : Mask A d) : Finite (Domain M) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let (s t : S) : Fintype (A.Colour s t) := Fintype.ofFinite _
  let : Fintype (RawDomain A d) := inferInstance
  exact Finite.of_injective Subtype.val Subtype.val_injective

noncomputable def encDecor (d : Nat) : Decor d ↪ List Bool :=
  encProd (encPattern d) (encProd (encPattern d) (encPattern d))

variable (A)
noncomputable def encRel (d : Nat) : Rel A d ↪ List Bool :=
  encProd (StandardCertificate.encRel A) (encDecor d)
noncomputable def encOutC (d : Nat) : OutConstraint A d ↪ List Bool :=
  encConstraint (encRel A d) (encProd encNat encNat)
noncomputable def encoding (d : Nat) : CSP (Rel A d) Nat ↪ List Bool := encCSP (encRel A d) encNat
variable {A}

theorem pairDecor_time (d : Nat) : ComputableInPolyTime (fun p : List Nat × List Nat => pairDecor d p.1 p.2)
    (encProd (encList encNat) (encList encNat)) (encDecor d) :=
  (compareIndices_time d).prod (const (eqPat d,eqPat d))

theorem tripleDecor_time (d : Nat) : ComputableInPolyTime
    (fun p : (List Nat × List Nat) × List Nat => tripleDecor d p.1.1 p.1.2 p.2)
    (encProd (encProd (encList encNat) (encList encNat)) (encList encNat)) (encDecor d) := by
  let e := encList encNat
  have h₁ := fst (encProd e e) e
  have h₂ := snd (encProd e e) e
  exact ((compareIndices_time d).comp h₁).prod
    (((compareIndices_time d).comp (h₁.snd'.prod h₂)).prod
      ((compareIndices_time d).comp (h₁.fst'.prod h₂)))

theorem typeCheck_time (d : Nat) : ComputableInPolyTime
    (fun p : Tag S × Tag S => (typeCheck d p.1 p.2 : OutConstraint A d))
    (encProd (encTag A) (encTag A)) (encOutC A d) := by
  have h₁ := fst (encTag A) (encTag A)
  have h₂ := snd (encTag A) (encTag A)
  unfold typeCheck
  apply encConstraint_mk_polyTime
  · exact ((of_finite (fun p : S × S => StandardCertificate.allow A p.1 p.2 (fun _ => true))).comp
      (h₁.fst'.prod h₂.fst')).prod ((pairDecor_time d).comp (h₁.snd'.snd'.prod h₂.snd'.snd'))
  · exact (cons (encProd encNat encNat)).comp ((h₁.snd'.fst'.prod h₂.snd'.fst').prod (const []))

theorem diagonalCheck_time (d : Nat) : ComputableInPolyTime (diagonalCheck (A := A) d)
    (encTag A) (encOutC A d) := by
  have h₁ := fst (StandardCertificateTime.encSort (A := A)) encName
  have h₂ := (snd (StandardCertificateTime.encSort (A := A)) encName).fst'
  unfold diagonalCheck
  apply encConstraint_mk_polyTime
  · exact ((of_finite (StandardCertificate.diagonal A)).comp h₁).prod (const (eqPat d,eqPat d,eqPat d))
  · exact (cons (encProd encNat encNat)).comp ((h₂.prod h₂).prod (const []))

theorem converseCheck_time (d : Nat) : ComputableInPolyTime
    (fun p : Tag S × Tag S => (converseCheck d p.1 p.2 : OutConstraint A d))
    (encProd (encTag A) (encTag A)) (encOutC A d) := by
  have h₁ := fst (encTag A) (encTag A)
  have h₂ := snd (encTag A) (encTag A)
  have hn := h₁.snd'.fst'
  have hm := h₂.snd'.fst'
  unfold converseCheck
  apply encConstraint_mk_polyTime
  · exact ((of_finite (fun p : S × S => StandardCertificate.converse A p.1 p.2)).comp
      (h₁.fst'.prod h₂.fst')).prod ((pairDecor_time d).comp (h₁.snd'.snd'.prod h₂.snd'.snd'))
  · exact (cons (encProd encNat encNat)).comp ((hn.prod hm).prod
      ((cons (encProd encNat encNat)).comp ((hm.prod hn).prod (const []))))

theorem triangleCheck_time (d : Nat) : ComputableInPolyTime
    (fun p : (Tag S × Tag S) × Tag S => (triangleCheck d p.1.1 p.1.2 p.2 : OutConstraint A d))
    (encProd (encProd (encTag A) (encTag A)) (encTag A)) (encOutC A d) := by
  have h := fst (encProd (encTag A) (encTag A)) (encTag A)
  have h₁ := h.fst'
  have h₂ := h.snd'
  have h₃ := snd (encProd (encTag A) (encTag A)) (encTag A)
  have hn := h₁.snd'.fst'
  have hm := h₂.snd'.fst'
  have hk := h₃.snd'.fst'
  unfold triangleCheck
  apply encConstraint_mk_polyTime
  · exact ((of_finite (fun p : (S × S) × S => StandardCertificate.triangle A p.1.1 p.1.2 p.2)).comp
      ((h₁.fst'.prod h₂.fst').prod h₃.fst')).prod
      ((tripleDecor_time d).comp ((h₁.snd'.snd'.prod h₂.snd'.snd').prod h₃.snd'.snd'))
  · exact (cons (encProd encNat encNat)).comp ((hn.prod hm).prod
      ((cons (encProd encNat encNat)).comp ((hm.prod hk).prod
      ((cons (encProd encNat encNat)).comp ((hn.prod hk).prod (const []))))))

theorem inputC_time (d : Nat) : ComputableInPolyTime (inputC (A := A) d)
    (encInC A) (encList (encOutC A d)) := by
  unfold inputC
  have hr : ComputableInPolyTime (fun c : InConstraint A => StandardCertificateTime.inputRels c.rel)
      (encInC A) (encList (StandardCertificate.encRel A)) :=
    (of_finite StandardCertificateTime.inputRels).comp (encConstraint_rel_polyTime id')
  apply mapWithInput hr
  have h₁ := fst (encInC A) (StandardCertificate.encRel A)
  have h₂ := snd (encInC A) (StandardCertificate.encRel A)
  have hn := name0_time.comp h₁
  have hm := name1_time.comp h₁
  apply encConstraint_mk_polyTime
  · exact h₂.prod ((pairDecor_time d).comp (hn.snd'.prod hm.snd'))
  · exact (cons (encProd encNat encNat)).comp ((hn.fst'.prod hm.fst').prod (const []))

theorem checks_time (d : Nat) : ComputableInPolyTime (checks (A := A) d)
    (encList (encTag A)) (encList (encOutC A d)) := by
  unfold checks
  exact listAppend' (listAppend' (listAppend' (pairs_time (typeCheck_time d)) (map (diagonalCheck_time d)))
    (pairs_time (converseCheck_time d))) (triples_time (triangleCheck_time d))

theorem raw_time (d : Nat) : ComputableInPolyTime (raw (A := A) d)
    (encInput A) (encCSP (encRel A d) (encProd encNat encNat)) :=
  listAppend' ((checks_time d).comp tags_time) (flatMap_time (inputC_time d))

theorem compile_time [DecidableEq S] (d : Nat) (hasPoint : Bool) :
    ComputableInPolyTime (compile (A := A) d hasPoint) (encInput A) (encoding A d) := by
  unfold compile
  exact ComputableInPolyTime.ite (bool_and.comp ((const hasPoint).prod (valid_time d)))
    ((CSP.computableInPolyTime_denseRelabel (encRel A d) (encProd encNat encNat)).comp (raw_time d))
    (const (reject A d))

end Time

section Correctness
variable (M : Mask A d)

abbrev Var (F : Input A) (s : S) : Type v :=
  ULift.{v} {a : Name // (s,a) ∈ tags F}

def varOf (F : Input A) (s : S) (a : Name) (h : (s,a) ∈ tags F) : Var F s := ⟨⟨a,h⟩⟩

theorem var_finite (F : Input A) : FiniteFamily (Var F) := by
  refine ⟨(tags F).attach.map (fun p => ⟨p.val.1,varOf F p.val.1 p.val.2 p.property⟩),?_⟩
  rintro ⟨s,⟨⟨a,h⟩⟩⟩
  exact List.mem_map.mpr ⟨⟨(s,a),h⟩,List.mem_attach _ _,rfl⟩

theorem left_mem {F : Input A} {s t : S} {L : A.Colour s t → Bool} {a b : Name}
    (h : (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A) ∈ F) : (s,a) ∈ tags F := by
  exact List.mem_flatMap.mpr ⟨_,h,by simp [tagsC,StandardCertificateTime.slots]⟩

theorem right_mem {F : Input A} {s t : S} {L : A.Colour s t → Bool} {a b : Name}
    (h : (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A) ∈ F) : (t,b) ∈ tags F := by
  exact List.mem_flatMap.mpr ⟨_,h,by simp [tagsC,StandardCertificateTime.slots]⟩

/-- The semantics of a network with prescribed index annotations. The input
    lists and every prescribed pair comparison must hold simultaneously. -/
def FineSat (F : Input A) : Prop :=
  ∃ g : Assignment (Var F) X,
    (∀ s t (x : Var F s) (y : Var F t),
      M s t (compareIndices d x.down.val.2 y.down.val.2) (A.colour s t (g s x) (g t y))) ∧
    ∀ s t L a b (h : (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A) ∈ F),
      L (A.colour s t (g s (varOf F s a (left_mem h))) (g t (varOf F t b (right_mem h)))) = true

def problem [DecidableEq S] : Set (Input A) :=
  {F | Nonempty (Sigma X) ∧ valid d F = true ∧ FineSat M F}

abbrev value (f : StandardCertificate.RawVar → Domain M) (p q : Tag S) : RawDomain A d :=
  (f (p.2.1,q.2.1)).val

def tagAt (p q : Tag S) (c : A.Colour p.1 q.1) : RawDomain A d :=
  tag p.1 q.1 (compareIndices d p.2.2 q.2.2) c

structure Passes (F : Input A) (f : StandardCertificate.RawVar → Domain M) : Prop where
  typed : ∀ p ∈ tags F, ∀ q ∈ tags F, ∃ c, value M f p q = tagAt p q c
  diagonal : ∀ p ∈ tags F, value M f p p = tagAt p p (A.identity p.1)
  converse : ∀ p ∈ tags F, ∀ q ∈ tags F,
    ∃ c, value M f p q = tagAt p q c ∧ value M f q p = tagAt q p (A.converse p.1 q.1 c)
  triangles : ∀ p ∈ tags F, ∀ q ∈ tags F, ∀ r ∈ tags F,
    ∃ (a : X p.1) (b : X q.1) (c : X r.1),
      value M f p q = tagAt p q (A.colour p.1 q.1 a b) ∧
      value M f q r = tagAt q r (A.colour q.1 r.1 b c) ∧
      value M f p r = tagAt p r (A.colour p.1 r.1 a c)
  inputs : ∀ s t L a b, (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A) ∈ F →
    ∃ c, value M f (s,a) (t,b) = tagAt (s,a) (t,b) c ∧ L c = true

theorem eval_iff {V : Type} (F : CSP (Rel A d) V) (f : V → Domain M) :
    F.eval (sem M) f = true ↔ ∀ c ∈ F, Holds M c.rel (c.scope.map f) := by
  simp [CSP.eval,Constraint.eval,List.all_eq_true]

private theorem type_mem (F : Input A) {p q : Tag S} (hp : p ∈ tags F) (hq : q ∈ tags F) :
    typeCheck (A := A) d p q ∈ raw d F := by
  simp only [raw,checks,List.mem_append,List.mem_flatMap,List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨p,hp,q,hq,rfl⟩)))

private theorem diag_mem (F : Input A) {p : Tag S} (hp : p ∈ tags F) :
    diagonalCheck (A := A) d p ∈ raw d F := by
  simp only [raw,checks,List.mem_append,List.mem_flatMap,List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨p,hp,rfl⟩)))

private theorem conv_mem (F : Input A) {p q : Tag S} (hp : p ∈ tags F) (hq : q ∈ tags F) :
    converseCheck (A := A) d p q ∈ raw d F := by
  simp only [raw,checks,List.mem_append,List.mem_flatMap,List.mem_map]
  exact Or.inl (Or.inl (Or.inr ⟨p,hp,q,hq,rfl⟩))

private theorem tri_mem (F : Input A) {p q r : Tag S} (hp : p ∈ tags F) (hq : q ∈ tags F) (hr : r ∈ tags F) :
    triangleCheck (A := A) d p q r ∈ raw d F := by
  simp only [raw,checks,List.mem_append,List.mem_flatMap,List.mem_map]
  exact Or.inl (Or.inr ⟨p,hp,q,hq,r,hr,rfl⟩)

def inputCheck (d : Nat) (s t : S) (L : A.Colour s t → Bool) (a b : Name) : OutConstraint A d :=
  ⟨(StandardCertificate.allow A s t L,pairDecor d a.2 b.2),[(a.1,b.1)]⟩

@[simp] theorem inputC_guard (d : Nat) (s : S) (a : Name) :
    inputC (A := A) d ⟨.inl s,[a]⟩ = [] := rfl

@[simp] theorem inputC_edge (d : Nat) (s t : S) (L : A.Colour s t → Bool) (a b : Name) :
    inputC d ⟨.inr ⟨s,t,L⟩,[a,b]⟩ = [inputCheck d s t L a b] := rfl

private theorem input_mem (F : Input A) {s t : S} {L : A.Colour s t → Bool} {a b : Name}
    (h : (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A) ∈ F) : inputCheck d s t L a b ∈ raw d F := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨_,h,by simp⟩

theorem raw_eval_iff (F : Input A) (hw : F.WellFormed (StandardNetwork.arity A))
    (f : StandardCertificate.RawVar → Domain M) :
    (raw d F).eval (sem M) f = true ↔ Passes M F f := by
  rw [eval_iff M]
  constructor
  · intro h
    constructor
    · intro p hp q hq
      simpa [typeCheck,Holds,StandardCertificate.allow,pairDecor,tagAt,value] using h _ (type_mem F hp hq)
    · intro p hp
      have he := h _ (diag_mem F hp)
      change value M f p p = tag p.1 p.1 (eqPat d) (A.identity p.1) at he
      rw [tagAt,compareIndices_self]
      exact he
    · intro p hp q hq
      simpa [converseCheck,Holds,StandardCertificate.converse,tagAt,value,pairDecor,compareIndices_swap d p.2.2 q.2.2] using
        h _ (conv_mem F hp hq)
    · intro p hp q hq r hr
      have he := h _ (tri_mem F hp hq hr)
      change Coherent (tripleDecor d p.2.2 q.2.2 r.2.2) ∧ _ at he
      exact he.2
    · intro s t L a b ha
      exact h _ (input_mem F ha)
  · intro h c hc
    simp only [raw,checks,List.mem_append,List.mem_flatMap,List.mem_map] at hc
    rcases hc with (((⟨p,hp,q,hq,rfl⟩|⟨p,hp,rfl⟩)|⟨p,hp,q,hq,rfl⟩)|⟨p,hp,q,hq,r,hr,rfl⟩)|⟨e,he,hm⟩
    · obtain ⟨z,hz⟩ := h.typed p hp q hq
      exact ⟨z,hz,rfl⟩
    · change value M f p p = tag p.1 p.1 (eqPat d) (A.identity p.1)
      have he := h.diagonal p hp
      rw [tagAt,compareIndices_self] at he
      exact he
    · have h' := h.converse p hp q hq
      simpa [converseCheck,Holds,StandardCertificate.converse,tagAt,value,pairDecor,compareIndices_swap d p.2.2 q.2.2] using h'
    · exact ⟨⟨p.2.2,q.2.2,r.2.2,rfl⟩,h.triangles p hp q hq r hr⟩
    · have ha := hw e he
      rcases e with ⟨rel,scope⟩
      cases rel with
      | inl s => simp [inputC,StandardCertificateTime.inputRels] at hm
      | inr rel =>
        rcases rel with ⟨s,t,L⟩
        cases scope with
        | nil => simp [StandardNetwork.arity] at ha
        | cons a rest =>
          cases rest with
          | nil => simp [StandardNetwork.arity] at ha
          | cons b tail =>
            cases tail with
            | cons k tail => simp [StandardNetwork.arity] at ha
            | nil =>
              have hc : c = inputCheck d s t L a b := by simpa using hm
              subst c
              exact h.inputs s t L a b he

private theorem tagAt_eq (p q : Tag S) (a b : A.Colour p.1 q.1) :
    tagAt (d := d) p q a = tagAt p q b ↔ a = b := tag_eq _ _ _ _ _

theorem passes_fine (F : Input A) (f : StandardCertificate.RawVar → Domain M)
    (h : Passes M F f) (hn : ∀ J : S → Type v, TriangleNormal A J) : FineSat M F := by
  classical
  let ds : Labels A (Var F) := fun s t x y => Classical.choose
    (h.typed (s,x.down.val) x.down.property (t,y.down.val) y.down.property)
  have hd (s t : S) (x : Var F s) (y : Var F t) :
      value M f (s,x.down.val) (t,y.down.val) = tagAt (s,x.down.val) (t,y.down.val) (ds s t x y) :=
    Classical.choose_spec (h.typed (s,x.down.val) x.down.property (t,y.down.val) y.down.property)
  have had : Admissible A ds := by
    constructor
    · intro s x
      exact (tagAt_eq _ _ _ _).mp ((hd s s x x).symm.trans (h.diagonal _ x.down.property))
    · intro s t x y
      obtain ⟨z,hx,hy⟩ := h.converse (s,x.down.val) x.down.property (t,y.down.val) y.down.property
      have hz := (tagAt_eq _ _ _ _).mp (hx.symm.trans (hd s t x y))
      exact (tagAt_eq _ _ _ _).mp ((hd t s y x).symm.trans (hz ▸ hy))
    · intro s t u x y z
      obtain ⟨a,b,c,hxy,hyz,hxz⟩ := h.triangles (s,x.down.val) x.down.property
        (t,y.down.val) y.down.property (u,z.down.val) z.down.property
      exact ⟨a,b,c,(tagAt_eq _ _ _ _).mp (hxy.symm.trans (hd s t x y)),
        (tagAt_eq _ _ _ _).mp (hyz.symm.trans (hd t u y z)),(tagAt_eq _ _ _ _).mp (hxz.symm.trans (hd s u x z))⟩
  obtain ⟨g,hg⟩ := had.realize (var_finite F) (hn had.Collapsed)
  refine ⟨g,?_,?_⟩
  · intro s t x y
    have hp := (f (x.down.val.1,y.down.val.1)).property
    change IsAllowed M (value M f (s,x.down.val) (t,y.down.val)) at hp
    rw [hd] at hp
    have hmask : M s t (compareIndices d x.down.val.2 y.down.val.2) (ds s t x y) :=
      (tag_allowed M _ _ _ _ |>.mp hp).1
    rwa [hg]
  · intro s t L a b ha
    let x := varOf F s a (left_mem ha)
    let y := varOf F t b (right_mem ha)
    obtain ⟨z,hz,hL⟩ := h.inputs s t L a b ha
    have he : z = ds s t x y := (tagAt_eq _ _ _ _).mp (hz.symm.trans (hd s t x y))
    change L (A.colour s t (g s x) (g t y)) = true
    rw [hg,← he]
    exact hL

/-- Equality of numerical names identifies the entire occurrence, including
    its annotation, so the pair-variable assignment is well defined. -/
theorem fine_passes (F : Input A)
    (hc : ∀ p ∈ tags F, ∀ q ∈ tags F, p.2.1 = q.2.1 → p = q)
    (h : FineSat M F) : ∃ f : StandardCertificate.RawVar → Domain M, Passes M F f := by
  classical
  obtain ⟨g,hm,hl⟩ := h
  let key : Sigma (Var F) × Sigma (Var F) → StandardCertificate.RawVar := fun p =>
    (p.1.2.down.val.1,p.2.2.down.val.1)
  have hname : Function.Injective (fun p : Sigma (Var F) => p.2.down.val.1) := by
    rintro ⟨s,⟨⟨a,ha⟩⟩⟩ ⟨t,⟨⟨b,hb⟩⟩⟩ h
    have e := hc (s,a) ha (t,b) hb h
    cases e
    rfl
  have hk : Function.Injective key := by
    intro p q e
    apply Prod.ext
    · apply hname
      exact congrArg (Prod.fst : StandardCertificate.RawVar → Nat) e
    · apply hname
      exact congrArg (Prod.snd : StandardCertificate.RawVar → Nat) e
  let val : Sigma (Var F) × Sigma (Var F) → Domain M := fun p =>
    ⟨tagAt (p.1.1,p.1.2.down.val) (p.2.1,p.2.2.down.val)
      (A.colour p.1.1 p.2.1 (g p.1.1 p.1.2) (g p.2.1 p.2.2)),
      ⟨hm p.1.1 p.2.1 p.1.2 p.2.2,_,_,rfl⟩⟩
  let f : StandardCertificate.RawVar → Domain M := fun k => if h : ∃ p, key p = k then
    val (Classical.choose h) else dummy M
  have hf (p : Sigma (Var F) × Sigma (Var F)) : f (key p) = val p := by
    unfold f
    split
    · rename_i h
      rw [hk (Classical.choose_spec h)]
    · rename_i h
      exact (h ⟨p,rfl⟩).elim
  have htag (p q : Tag S) (hp : p ∈ tags F) (hq : q ∈ tags F) :
      value M f p q = tagAt p q (A.colour p.1 q.1 (g p.1 (varOf F p.1 p.2 hp)) (g q.1 (varOf F q.1 q.2 hq))) :=
    congrArg Subtype.val (hf (⟨p.1,varOf F p.1 p.2 hp⟩,⟨q.1,varOf F q.1 q.2 hq⟩))
  refine ⟨f,⟨?_,?_,?_,?_,?_⟩⟩
  · intro p hp q hq
    exact ⟨_,htag p q hp hq⟩
  · intro p hp
    rw [htag p p hp hp,(A.identity_iff _ _ _).mpr rfl]
  · intro p hp q hq
    refine ⟨_,htag p q hp hq,?_⟩
    rw [htag q p hq hp,A.colour_converse]
  · intro p hp q hq r hr
    exact ⟨_,_,_,htag p q hp hq,htag q r hq hr,htag p r hp hr⟩
  · intro s t L a b ha
    exact ⟨_,htag (s,a) (t,b) (left_mem ha) (right_mem ha),hl s t L a b ha⟩

theorem raw_wellFormed (F : Input A) : (raw d F).WellFormed arity := by
  intro c hc
  simp only [raw,checks,List.mem_append,List.mem_flatMap,List.mem_map] at hc
  rcases hc with (((⟨p,hp,q,hq,rfl⟩|⟨p,hp,rfl⟩)|⟨p,hp,q,hq,rfl⟩)|⟨p,hp,q,hq,r,hr,rfl⟩)|⟨e,he,hm⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rcases e with ⟨r,l⟩
    cases r with
    | inl s => simp [inputC,StandardCertificateTime.inputRels] at hm
    | inr e =>
      rcases e with ⟨s,t,L⟩
      have hc : c = ⟨(StandardCertificate.allow A s t L,pairDecor d (l.headD (0,[])).2 (l.tail.headD (0,[])).2),
          [((l.headD (0,[])).1,(l.tail.headD (0,[])).1)]⟩ := by
        simpa [inputC,StandardCertificateTime.inputRels] using hm
      subst c
      rfl

theorem dense_wellFormed (F : Input A) : (raw d F).denseRelabel.WellFormed arity := by
  intro c hc
  change c ∈ (raw d F).map (Constraint.relabel (raw d F).distinctVars.idxOf) at hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  simpa [Constraint.relabel] using raw_wellFormed (d := d) F b hb

theorem reject_not_mem : reject A d ∉ target M := by
  rintro ⟨_,f,hf⟩
  have he := (eval_iff M _ f).mp hf
    ⟨(StandardCertificate.rejectRel A,(eqPat d,eqPat d,eqPat d)),[]⟩ (by simp [reject])
  exact he

variable [Finite S] [∀ s t, Finite (A.Colour s t)] [DecidableEq S]

omit [DecidableEq S] in
theorem dense_sat_iff (F : Input A) :
    (raw d F).denseRelabel.Satisfiable (sem M) ↔ (raw d F).Satisfiable (sem M) := by
  classical
  let : Fintype (Domain M) := Fintype.ofFinite _
  rw [← CSP.modelCount_pos_iff,CSP.modelCount_denseRelabel,CSP.modelCount_pos_iff]

theorem compile_correct (hasPoint : Bool) (hPoint : hasPoint = true ↔ Nonempty (Sigma X))
    (hn : ∀ J : S → Type v, TriangleNormal A J) (F : Input A) :
    compile d hasPoint F ∈ target M ↔ F ∈ problem M := by
  by_cases hv : valid d F = true
  · by_cases hp : hasPoint = true
    · have h := (valid_iff d F).mp hv
      simp only [compile,hp,hv,Bool.true_and,ite_true,target,ExactCSPSAT.mem_iff,
        dense_wellFormed,true_and,dense_sat_iff,problem,Set.mem_ofPred_eq,hPoint.mp hp]
      constructor
      · rintro ⟨f,hf⟩
        exact passes_fine M F f ((raw_eval_iff M F h.1 f).mp hf) hn
      · intro hf
        obtain ⟨f,hf⟩ := fine_passes M F h.2.2 hf
        exact ⟨f,(raw_eval_iff M F h.1 f).mpr hf⟩
    · have he : ¬ Nonempty (Sigma X) := fun h => hp (hPoint.mpr h)
      simp [compile,hp,reject_not_mem,problem,he]
  · simp [compile,hv,reject_not_mem,problem]

theorem polyTimeReducible (hn : ∀ J : S → Type v, TriangleNormal A J) :
    PolyTimeReducible (encInput A) (encoding A d) (problem M) (target M) := by
  classical
  let hasPoint := decide (Nonempty (Sigma X))
  exact ⟨compile d hasPoint,compile_time d hasPoint,
    fun F => (compile_correct M hasPoint (by simp [hasPoint]) hn F).symm⟩

end Correctness

end NspFormalization.StandardIndexedCertificate
