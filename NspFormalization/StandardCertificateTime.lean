import NspFormalization.StandardCertificate
import CslibFrontier.Computability.PolyTime.CSP.DistinctVars
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

namespace NspFormalization.StandardCertificateTime

open Cslib.Logic.PL Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime
open StandardCertificate (RawVar typeCheck diagonalCheck converseCheck triangleCheck)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

abbrev Input (A : Palette.{0,v,0} S X) := CSP (StandardNetwork.Rel A) Nat
abbrev InConstraint (A : Palette.{0,v,0} S X) := Constraint (StandardNetwork.Rel A) Nat
abbrev OutConstraint (A : Palette.{0,v,0} S X) := Constraint (StandardCertificate.Rel A) RawVar

/-- The two position selectors are part of the fixed finite relation table. -/
def slots : StandardNetwork.Rel A → List (S × Bool)
  | .inl s => [(s,false)]
  | .inr ⟨s,t,_⟩ => [(s,false),(t,true)]

def inputRels : StandardNetwork.Rel A → List (StandardCertificate.Rel A)
  | .inl _ => []
  | .inr ⟨s,t,L⟩ => [StandardCertificate.allow A s t L]

def tagsC (c : InConstraint A) : List (S × Nat) :=
  (slots c.rel).map fun sb => (sb.1, if sb.2 then c.scope.tail.headD 0 else c.scope.headD 0)

def inputC (c : InConstraint A) : List (OutConstraint A) :=
  (inputRels c.rel).map fun r => ⟨r,[(c.scope.headD 0,c.scope.tail.headD 0)]⟩

@[simp] theorem tagsC_atom (a : StandardNetwork.Atom A) :
    tagsC a.toConstraint = a.tags := by cases a <;> rfl

@[simp] theorem inputC_atom (a : StandardNetwork.Atom A) :
    inputC a.toConstraint = StandardCertificate.inputCheck a := by cases a <;> rfl

def tags (F : Input A) : List (S × Nat) := F.flatMap tagsC

def checks (ts : List (S × Nat)) : StandardCertificate.Raw A :=
  (ts.flatMap fun p => ts.map (typeCheck p)) ++
  (ts.map diagonalCheck) ++
  (ts.flatMap fun p => ts.map (converseCheck p)) ++
  (ts.flatMap fun p => ts.flatMap fun q => ts.map (triangleCheck p q))

def raw (F : Input A) : StandardCertificate.Raw A := checks (tags F) ++ F.flatMap inputC

variable [DecidableEq S]

def compatible (p q : S × Nat) : Bool := decide (p.2 = q.2 → p.1 = q.1)
def agree (ts : List (S × Nat)) : Bool := ts.all fun p => ts.all (compatible p)

variable (A)

def compile (hasPoint : Bool) (F : Input A) : CSP (StandardCertificate.Rel A) Nat :=
  if hasPoint && F.validArity (StandardNetwork.arity A) && agree (tags F) then
    (raw F).denseRelabel
  else StandardCertificate.reject A

variable {A}

omit [DecidableEq S] in
theorem tags_eq (F : Input A) (h : F.WellFormed (StandardNetwork.arity A)) :
    tags F = StandardNetwork.tags (StandardNetwork.atoms F) := by
  have e := StandardNetwork.atoms_roundtrip F h
  conv_lhs => rw [← e]
  simp [tags,StandardNetwork.tags,List.flatMap_map]

omit [DecidableEq S] in
theorem raw_eq (F : Input A) (h : F.WellFormed (StandardNetwork.arity A)) :
    raw F = StandardCertificate.raw (StandardNetwork.atoms F) := by
  have e := StandardNetwork.atoms_roundtrip F h
  have hi : F.flatMap inputC = (StandardNetwork.atoms F).flatMap StandardCertificate.inputCheck := by
    conv_lhs => rw [← e]
    simp [List.flatMap_map]
  rw [raw,tags_eq F h,hi]
  rfl

variable [Finite S] [∀ s t, Finite (A.Colour s t)]

omit [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem compile_eq (hasPoint : Bool) (F : Input A) :
    compile A hasPoint F = StandardCertificate.compileTotal hasPoint F := by
  cases hasPoint with
  | false => rfl
  | true =>
    by_cases h : F.validArity (StandardNetwork.arity A) = true
    · have hw := (CSP.validArity_eq_true_iff (StandardNetwork.arity A) F).mp h
      simp only [compile,StandardCertificate.compileTotal,StandardCertificate.compile,
        StandardNetwork.valid,h,Bool.true_and,ite_true]
      rw [tags_eq F hw,raw_eq F hw]
      rfl
    · have he : F.validArity (StandardNetwork.arity A) = false := Bool.eq_false_of_not_eq_true h
      simp [compile,StandardCertificate.compileTotal,StandardCertificate.compile,StandardNetwork.valid,he]

/-- Encodings of fixed sort symbols and of variable occurrences. -/
noncomputable def encSort : S ↪ List Bool :=
  ⟨fun s => StandardNetwork.encRel A (.inl s), fun _ _ h => Sum.inl.inj ((StandardNetwork.encRel A).injective h)⟩

noncomputable def encTag : (S × Nat) ↪ List Bool := encProd (encSort (A := A)) encNat
noncomputable def encSlot : (S × Bool) ↪ List Bool := encProd (encSort (A := A)) encBool
noncomputable def encInC : InConstraint A ↪ List Bool := encConstraint (StandardNetwork.encRel A) encNat
noncomputable def encOutC : OutConstraint A ↪ List Bool := encConstraint (StandardCertificate.encRel A) (encProd encNat encNat)


omit [DecidableEq S] in
private theorem name0_time : ComputableInPolyTime (fun c : InConstraint A => c.scope.headD 0)
    (encInC (A := A)) encNat :=
  listHeadDWithInput (encConstraint_scope_polyTime id') (const 0)

omit [DecidableEq S] in
private theorem name1_time : ComputableInPolyTime (fun c : InConstraint A => c.scope.tail.headD 0)
    (encInC (A := A)) encNat :=
  listHeadDWithInput ((listTail encNat).comp (encConstraint_scope_polyTime id')) (const 0)

omit [DecidableEq S] in
private theorem slots_time : ComputableInPolyTime (fun c : InConstraint A => slots c.rel)
    (encInC (A := A)) (encList (encSlot (A := A))) :=
  (of_finite slots).comp (encConstraint_rel_polyTime id')

omit [DecidableEq S] in
private theorem tagsC_time : ComputableInPolyTime (tagsC (A := A)) (encInC (A := A)) (encList (encTag (A := A))) := by
  unfold tagsC
  apply mapWithInput slots_time
  change ComputableInPolyTime
    (fun p : InConstraint A × (S × Bool) => (p.2.1, if p.2.2 then p.1.scope.tail.headD 0 else p.1.scope.headD 0))
    (encProd (encInC (A := A)) (encSlot (A := A))) (encTag (A := A))
  have h₁ := fst (encInC (A := A)) (encSlot (A := A))
  have h₂ := snd (encInC (A := A)) (encSlot (A := A))
  exact h₂.fst'.prod (ite h₂.snd' (name1_time.comp h₁) (name0_time.comp h₁))

omit [DecidableEq S] in
private theorem inputRels_time : ComputableInPolyTime (fun c : InConstraint A => inputRels c.rel)
    (encInC (A := A)) (encList (StandardCertificate.encRel A)) :=
  (of_finite inputRels).comp (encConstraint_rel_polyTime id')

omit [DecidableEq S] in
private theorem inputC_time : ComputableInPolyTime (inputC (A := A)) (encInC (A := A)) (encList (encOutC (A := A))) := by
  unfold inputC
  apply mapWithInput inputRels_time
  change ComputableInPolyTime
    (fun p : InConstraint A × StandardCertificate.Rel A =>
      (⟨p.2,[(p.1.scope.headD 0,p.1.scope.tail.headD 0)]⟩ : OutConstraint A))
    (encProd (encInC (A := A)) (StandardCertificate.encRel A)) (encOutC (A := A))
  have h₁ := fst (encInC (A := A)) (StandardCertificate.encRel A)
  have h₂ := snd (encInC (A := A)) (StandardCertificate.encRel A)
  apply encConstraint_mk_polyTime h₂
  exact (cons (encProd encNat encNat)).comp
    (((name0_time.comp h₁).prod (name1_time.comp h₁)).prod (const []))

private theorem flatMap_time {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α → List β} (hf : ComputableInPolyTime f ea (encList eb)) :
    ComputableInPolyTime (List.flatMap f) (encList ea) (encList eb) := by
  simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using
    (flatten eb).comp (map hf)

omit [DecidableEq S] in
private theorem tags_time : ComputableInPolyTime (tags (A := A))
    (StandardNetwork.encoding A) (encList (encTag (A := A))) := flatMap_time tagsC_time

omit [DecidableEq S] in
private theorem inputs_time : ComputableInPolyTime (fun F : Input A => F.flatMap inputC)
    (StandardNetwork.encoding A) (encList (encOutC (A := A))) := flatMap_time inputC_time

private theorem pairs_time {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α × α → β} (hf : ComputableInPolyTime f (encProd ea ea) eb) :
    ComputableInPolyTime (fun xs : List α => xs.flatMap fun p => xs.map fun q => f (p,q))
      (encList ea) (encList eb) := by
  apply flatMapWithInput id'
  exact mapWith hf (snd (encList ea) ea) (fst (encList ea) ea)

private theorem triples_time {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : (α × α) × α → β} (hf : ComputableInPolyTime f (encProd (encProd ea ea) ea) eb) :
    ComputableInPolyTime (fun xs : List α => xs.flatMap fun p => xs.flatMap fun q => xs.map fun r => f ((p,q),r))
      (encList ea) (encList eb) := by
  apply flatMapWithInput id'
  apply flatMapWithInput (fst (encList ea) ea)
  have h₁ := fst (encProd (encList ea) ea) ea
  have h₂ := snd (encProd (encList ea) ea) ea
  exact mapWith hf (h₁.snd'.prod h₂) h₁.fst'

omit [DecidableEq S] in
private theorem typeCheck_time : ComputableInPolyTime
    (fun p : (S × Nat) × (S × Nat) => (typeCheck p.1 p.2 : OutConstraint A))
    (encProd (encTag (A := A)) (encTag (A := A))) (encOutC (A := A)) := by
  have h₁ := fst (encTag (A := A)) (encTag (A := A))
  have h₂ := snd (encTag (A := A)) (encTag (A := A))
  unfold typeCheck
  apply encConstraint_mk_polyTime
  · exact (of_finite (fun p : S × S => StandardCertificate.allow A p.1 p.2 (fun _ => true))).comp
      (h₁.fst'.prod h₂.fst')
  · exact (cons (encProd encNat encNat)).comp ((h₁.snd'.prod h₂.snd').prod (const []))

omit [DecidableEq S] in
private theorem diagonalCheck_time : ComputableInPolyTime (diagonalCheck (A := A)) (encTag (A := A)) (encOutC (A := A)) := by
  have h₁ := fst (encSort (A := A)) encNat
  have h₂ := snd (encSort (A := A)) encNat
  unfold diagonalCheck
  apply encConstraint_mk_polyTime
  · exact (of_finite (StandardCertificate.diagonal A)).comp h₁
  · exact (cons (encProd encNat encNat)).comp ((h₂.prod h₂).prod (const []))

omit [DecidableEq S] in
private theorem converseCheck_time : ComputableInPolyTime
    (fun p : (S × Nat) × (S × Nat) => (converseCheck p.1 p.2 : OutConstraint A))
    (encProd (encTag (A := A)) (encTag (A := A))) (encOutC (A := A)) := by
  have h₁ := fst (encTag (A := A)) (encTag (A := A))
  have h₂ := snd (encTag (A := A)) (encTag (A := A))
  unfold converseCheck
  apply encConstraint_mk_polyTime
  · exact (of_finite (fun p : S × S => StandardCertificate.converse A p.1 p.2)).comp
      (h₁.fst'.prod h₂.fst')
  · exact (cons (encProd encNat encNat)).comp ((h₁.snd'.prod h₂.snd').prod
      ((cons (encProd encNat encNat)).comp ((h₂.snd'.prod h₁.snd').prod (const []))))

omit [DecidableEq S] in
private theorem triangleCheck_time : ComputableInPolyTime
    (fun p : ((S × Nat) × (S × Nat)) × (S × Nat) => (triangleCheck p.1.1 p.1.2 p.2 : OutConstraint A))
    (encProd (encProd (encTag (A := A)) (encTag (A := A))) (encTag (A := A))) (encOutC (A := A)) := by
  have h := fst (encProd (encTag (A := A)) (encTag (A := A))) (encTag (A := A))
  have h₁ := h.fst'
  have h₂ := h.snd'
  have h₃ := snd (encProd (encTag (A := A)) (encTag (A := A))) (encTag (A := A))
  unfold triangleCheck
  apply encConstraint_mk_polyTime
  · exact (of_finite (fun p : (S × S) × S => StandardCertificate.triangle A p.1.1 p.1.2 p.2)).comp
      ((h₁.fst'.prod h₂.fst').prod h₃.fst')
  · exact (cons (encProd encNat encNat)).comp ((h₁.snd'.prod h₂.snd').prod
      ((cons (encProd encNat encNat)).comp ((h₂.snd'.prod h₃.snd').prod
      ((cons (encProd encNat encNat)).comp ((h₁.snd'.prod h₃.snd').prod (const []))))))

omit [DecidableEq S] in
private theorem checks_time : ComputableInPolyTime (checks (A := A)) (encList (encTag (A := A))) (encList (encOutC (A := A))) := by
  unfold checks
  exact listAppend' (listAppend' (listAppend' (pairs_time typeCheck_time) (map diagonalCheck_time))
    (pairs_time converseCheck_time)) (triples_time triangleCheck_time)

omit [DecidableEq S] in
private theorem raw_time : ComputableInPolyTime (raw (A := A)) (StandardNetwork.encoding A)
    (encCSP (StandardCertificate.encRel A) (encProd encNat encNat)) :=
  listAppend' (checks_time.comp tags_time) inputs_time

private theorem compatible_time : ComputableInPolyTime
    (fun p : (S × Nat) × (S × Nat) => compatible p.1 p.2)
    (encProd (encTag (A := A)) (encTag (A := A))) encBool := by
  have h₁ := fst (encTag (A := A)) (encTag (A := A))
  have h₂ := snd (encTag (A := A)) (encTag (A := A))
  have hn := decide_eq' h₁.snd' h₂.snd'
  have hs := decide_eq' h₁.fst' h₂.fst'
  have he : (fun p : (S × Nat) × (S × Nat) => compatible p.1 p.2) =
      fun p => !(decide (p.1.2 = p.2.2)) || decide (p.1.1 = p.2.1) := by
    funext p
    by_cases h : p.1.2 = p.2.2 <;> simp [compatible,h]
  rw [he]
  exact bool_or.comp ((bool_not.comp hn).prod hs)

private theorem agree_time : ComputableInPolyTime (agree (S := S)) (encList (encTag (A := A))) encBool := by
  unfold agree
  apply allWithInput id'
  exact allWith compatible_time (snd (encList (encTag (A := A))) (encTag (A := A)))
    (fst (encList (encTag (A := A))) (encTag (A := A)))

variable (A)

/-- Native binary-encoding time proof, using library finite maps, framed
    list traversal, exact arity testing and dense relabeling. -/
theorem compile_time (hasPoint : Bool) :
    ComputableInPolyTime (compile A hasPoint) (StandardNetwork.encoding A)
      (StandardCertificate.encoding A) := by
  unfold compile
  have hv := CSP.computableInPolyTime_validArity (StandardNetwork.encRel A) (StandardNetwork.arity A)
  have ha := agree_time.comp (tags_time (A := A))
  have hg := bool_and.comp ((bool_and.comp ((const hasPoint).prod hv)).prod ha)
  have hd := (CSP.computableInPolyTime_denseRelabel (StandardCertificate.encRel A) (encProd encNat encNat)).comp
    (raw_time (A := A))
  exact ite hg hd (const (StandardCertificate.reject A))

theorem compileTotal_time (hasPoint : Bool) :
    ComputableInPolyTime (StandardCertificate.compileTotal (A := A) hasPoint)
      (StandardNetwork.encoding A) (StandardCertificate.encoding A) := by
  rw [show StandardCertificate.compileTotal (A := A) hasPoint = compile A hasPoint from
    funext fun F => (compile_eq hasPoint F).symm]
  exact compile_time A hasPoint

/-- A fixed triangle-normal template reduces to a fixed finite-domain CSP
    by a native polynomial-time many-one reduction. -/
theorem polyTimeReducible (hn : ∀ J : S → Type v, TriangleNormal A J) :
    PolyTimeReducible (StandardNetwork.encoding A) (StandardCertificate.encoding A)
      (StandardNetwork.problem A) (StandardCertificate.problem A) := by
  classical
  let hasPoint := decide (Nonempty (Sigma X))
  refine ⟨StandardCertificate.compileTotal hasPoint,compileTotal_time A hasPoint,?_⟩
  intro F
  exact (StandardCertificate.compileTotal_correct hasPoint (by simp [hasPoint]) hn F).symm

/-- Native NP membership, for every fixed finite-palette triangle-normal
    template, including the empty total carrier under the native semantics. -/
theorem mem_NP (hn : ∀ J : S → Type v, TriangleNormal A J) :
    StandardNetwork.problem A ∈ NP (StandardNetwork.encoding A) :=
  (polyTimeReducible A hn).mem_NP
    (FinCSP.exactCSPSAT_mem_NP (StandardCertificate.encRel A) (StandardCertificate.arity A) (StandardCertificate.sem A))

end NspFormalization.StandardCertificateTime
