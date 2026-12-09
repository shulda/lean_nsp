import NspFormalization.StandardCertificateTime
import NspFormalization.StandardNonhard
import NspFormalization.ParityNetworks
import CslibFrontier.Computability.Complexity.Problems.CSP.Affine

namespace NspFormalization.StandardParity

open Cslib.Logic.PL Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime
open StandardNetwork (Rel Atom)
open ParityNetworks (SmallSort PointTransitive)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable (E : ∀ s, SmallSort (X s))

/-- Read a binary list from its two possible parity values. A singleton
    carrier is also allowed: both Boolean representatives denote its point. -/
def sem : Rel A → List Bool → Bool
  | .inl _, [_] => true
  | .inr ⟨s,t,L⟩, [x,y] => L (A.colour s t ((E s).rep false) ((E t).rep (x ^^ y)))
  | _, _ => false

variable [DecidableEq S]

omit [DecidableEq S] in
/-- Actual points yield exactly the Boolean readout on the declared sorts. -/
theorem edge_bit (hp : PointTransitive A) (s t : S) (L : A.Colour s t → Bool)
    (x : X s) (y : X t) :
    sem E (.inr ⟨s,t,L⟩) [(E s).bit x,(E t).bit y] = L (A.colour s t x y) := by
  change L (A.colour s t ((E s).rep false) ((E t).rep ((E s).bit x ^^ (E t).bit y))) = _
  rw [← ParityNetworks.pair_colour E hp]

omit [DecidableEq S] in
theorem edge_rep (hp : PointTransitive A) (s t : S) (L : A.Colour s t → Bool)
    (x y : Bool) :
    sem E (.inr ⟨s,t,L⟩) [x,y] = L (A.colour s t ((E s).rep x) ((E t).rep y)) := by
  change L (A.colour s t ((E s).rep false) ((E t).rep (x ^^ y))) = _
  rw [← ParityNetworks.rep_pair_colour E hp]

omit [DecidableEq S] in
theorem eval_iff (F : CSP (Rel A) Nat) (f : Nat → Bool) :
    F.eval (sem E) f = true ↔ ∀ c ∈ F, sem E c.rel (c.scope.map f) = true := by
  simp [CSP.eval, Constraint.eval, List.all_eq_true]

/-- On a coherent native instance the Boolean assignment uses the single
    sort declared by all occurrences of its name. No injectivity of the
    point representatives is required for singleton sorts. -/
theorem satisfiable_iff [Nonempty (Sigma X)] (hp : PointTransitive A)
    (as : List (Atom A)) (hc : StandardNetwork.Coherent as) :
    CSP.Satisfiable (StandardNetwork.sem A) (as.map Atom.toConstraint) ↔
      CSP.Satisfiable (sem E) (as.map Atom.toConstraint) := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    let bits (n : Nat) := (E (f n).1).bit (f n).2
    refine ⟨bits,(eval_iff E _ _).mpr ?_⟩
    intro c hmem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hmem
    have he := (StandardNetwork.eval_iff A _ f).mp hf _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
    cases a with
    | guard s n => rfl
    | edge s t L n m =>
      change StandardNetwork.sem A (.inr ⟨s,t,L⟩) [f n,f m] = true at he
      obtain ⟨x,y,hx,hy,hxy⟩ := (StandardNetwork.edge_iff A s t L (f n) (f m)).mp he
      change sem E (.inr ⟨s,t,L⟩) [bits n,bits m] = true
      dsimp only [bits]
      rw [hx,hy,edge_bit E hp]
      exact hxy
  · rintro ⟨bits,hbits⟩
    let f (n : Nat) : Sigma X := if h : ∃ s, (s,n) ∈ StandardNetwork.tags as then
      ⟨Classical.choose h,(E (Classical.choose h)).rep (bits n)⟩ else Classical.choice inferInstance
    have hf (s : S) (n : Nat) (h : (s,n) ∈ StandardNetwork.tags as) : f n = ⟨s,(E s).rep (bits n)⟩ := by
      simp only [f,dite_eq_left (show ∃ r, (r,n) ∈ StandardNetwork.tags as from ⟨s,h⟩)]
      have he := hc (Classical.choose (show ∃ r, (r,n) ∈ StandardNetwork.tags as from ⟨s,h⟩)) s n
        (Classical.choose_spec (show ∃ r, (r,n) ∈ StandardNetwork.tags as from ⟨s,h⟩)) h
      rw [he]
    refine ⟨f,(StandardNetwork.eval_iff A _ _).mpr ?_⟩
    intro c hmem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hmem
    have he := (eval_iff E _ bits).mp hbits _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
    cases a with
    | guard s n =>
      change StandardNetwork.sem A (.inl s) [f n] = true
      rw [hf s n (StandardNetwork.mem_tags ha (by simp [Atom.tags]))]
      exact (StandardNetwork.guard_iff A s _).mpr rfl
    | edge s t L n m =>
      change StandardNetwork.sem A (.inr ⟨s,t,L⟩) [f n,f m] = true
      rw [hf s n (StandardNetwork.mem_tags ha (by simp [Atom.tags])),hf t m (StandardNetwork.mem_tags ha (by simp [Atom.tags]))]
      change sem E (.inr ⟨s,t,L⟩) [bits n,bits m] = true at he
      rw [edge_rep E hp] at he
      exact (StandardNetwork.edge_iff A s t L _ _).mpr ⟨_,_,rfl,rfl,he⟩

/-- Exact reduction on the same variable names, with both syntactic guards
    retained. The Boolean problem alone would not check conflicting sorts. -/
theorem problem_iff [Nonempty (Sigma X)] (hp : PointTransitive A) (F : CSP (Rel A) Nat) :
    F ∈ StandardNetwork.problem A ↔ StandardNetwork.valid F = true ∧
      F ∈ CSPSAT (StandardNetwork.arity A) (sem E) := by
  classical
  rw [StandardNetwork.problem,ExactCSPSAT.mem_iff,StandardNetwork.valid_iff,CSPSAT.mem_iff]
  constructor
  · rintro ⟨hw,hs⟩
    have he := StandardNetwork.atoms_roundtrip F hw
    have hsa : CSP.Satisfiable (StandardNetwork.sem A) ((StandardNetwork.atoms F).map Atom.toConstraint) := by rwa [he]
    have hc := ((StandardNetwork.atoms_correct (StandardNetwork.atoms F)).mp hsa).1
    have hb := (satisfiable_iff E hp _ hc).mp hsa
    refine ⟨⟨hw,hc⟩,?_⟩
    exact ⟨hw, by simpa only [he] using hb⟩
  · rintro ⟨⟨hw,hc⟩,hb⟩
    have he := StandardNetwork.atoms_roundtrip F hw
    refine ⟨hw,?_⟩
    rw [← he]
    apply (satisfiable_iff E hp _ hc).mpr
    simpa only [he] using hb.2

omit [DecidableEq S] in
private theorem parity3 (f : Fin 3 → Bool) :
    Cslib.parity 3 f = (f 0 ^^ f 1 ^^ f 2) := by
  have h : ∀ g : Fin 3 → Bool, Cslib.parity 3 g = (g 0 ^^ g 1 ^^ g 2) := by decide
  exact h f

private theorem xor_readout (L : Bool → Bool) (a b c d e f : Bool)
    (ha : L (a ^^ b) = true) (hc : L (c ^^ d) = true) (he : L (e ^^ f) = true) :
    L ((a ^^ c ^^ e) ^^ (b ^^ d ^^ f)) = true := by
  have h : ((a ^^ c ^^ e) ^^ (b ^^ d ^^ f)) = (a ^^ b) ∨
      ((a ^^ c ^^ e) ^^ (b ^^ d ^^ f)) = (c ^^ d) ∨
      ((a ^^ c ^^ e) ^^ (b ^^ d ^^ f)) = (e ^^ f) := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  rcases h with h | h | h <;> rw [h] <;> assumption

omit [DecidableEq S] in
/-- The Boolean list template is genuinely preserved by the common ternary
    parity operation, even when one or both allowed parity values are absent. -/
theorem has_parity : CSP.HasPolymorphism (StandardNetwork.arity A) (sem E) (Cslib.parity 3) := by
  intro R a ha
  cases R with
  | inl s =>
    change Fin 3 → Fin 1 → Bool at a
    change sem E (.inl s) (List.ofFn (fun i => Cslib.parity 3 (fun j => a j i))) = true
    simp [sem,List.ofFn_succ]
  | inr r =>
    rcases r with ⟨s,t,L⟩
    change Fin 3 → Fin 2 → Bool at a
    let read (b : Bool) := L (A.colour s t ((E s).rep false) ((E t).rep b))
    have h (j : Fin 3) : read (a j 0 ^^ a j 1) = true := by
      have hj := ha j
      change sem E (.inr ⟨s,t,L⟩) (List.ofFn (a j)) = true at hj
      simpa [StandardNetwork.arity,sem,read,List.ofFn_succ] using hj
    change sem E (.inr ⟨s,t,L⟩) (List.ofFn (fun i => Cslib.parity 3 (fun j => a j i))) = true
    simp only [List.ofFn_succ,List.ofFn_zero,sem,parity3]
    exact xor_readout read _ _ _ _ _ _ (h 0) (h 1) (h 2)

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]
open StandardCertificateTime (InConstraint encInC encTag encSlot slots tagsC compatible agree)

/-- The arity and sort checks are performed in the original binary-name
    syntax, before invoking the fixed Boolean solver. -/
def guard (F : CSP (Rel A) Nat) : Bool :=
  F.validArity (StandardNetwork.arity A) && agree (StandardCertificateTime.tags F)

omit [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem guard_eq (F : CSP (Rel A) Nat) : guard F = StandardNetwork.valid F := by
  by_cases hw : F.validArity (StandardNetwork.arity A) = true
  · have h := (CSP.validArity_eq_true_iff _ _).mp hw
    simp only [guard,StandardNetwork.valid,hw,Bool.true_and]
    rw [StandardCertificateTime.tags_eq F h]
    rfl
  · have h := Bool.eq_false_of_not_eq_true hw
    simp [guard,StandardNetwork.valid,h]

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
private theorem tagsC_time : ComputableInPolyTime (tagsC (A := A))
    (encInC (A := A)) (encList (encTag (A := A))) := by
  unfold tagsC
  apply mapWithInput slots_time
  change ComputableInPolyTime
    (fun p : InConstraint A × (S × Bool) => (p.2.1,if p.2.2 then p.1.scope.tail.headD 0 else p.1.scope.headD 0))
    (encProd (encInC (A := A)) (encSlot (A := A))) (encTag (A := A))
  have h₁ := fst (encInC (A := A)) (encSlot (A := A))
  have h₂ := snd (encInC (A := A)) (encSlot (A := A))
  exact h₂.fst'.prod (ite h₂.snd' (name1_time.comp h₁) (name0_time.comp h₁))

private theorem flatMap_time {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α → List β} (hf : ComputableInPolyTime f ea (encList eb)) :
    ComputableInPolyTime (List.flatMap f) (encList ea) (encList eb) := by
  simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using
    (flatten eb).comp (map hf)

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

theorem guard_time : ComputableInPolyTime (guard (A := A)) (StandardNetwork.encoding A) encBool := by
  unfold guard
  exact bool_and.comp ((CSP.computableInPolyTime_validArity (StandardNetwork.encRel A) (StandardNetwork.arity A)).prod
    (agree_time.comp (flatMap_time tagsC_time)))

include E in
/-- Actual native P membership; no solver hypothesis is introduced. -/
theorem mem_P (hp : PointTransitive A) : StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) := by
  classical
  by_cases hne : Nonempty (Sigma X)
  · let := hne
    obtain ⟨dec,hd,hs⟩ := CSPSAT.mem_P_of_parity (StandardNetwork.encRel A) (StandardNetwork.arity A) (sem E) (has_parity E)
    refine ⟨fun F => guard F && dec F,bool_and.comp (guard_time.prod hd),fun F => ?_⟩
    rw [problem_iff E hp,← guard_eq,hs F,Bool.and_eq_true]
  · refine ⟨fun _ => false,const false,fun F => ?_⟩
    rw [StandardNetwork.empty_problem hne]
    simp

/-- On an all-finite nonhard homogeneous template, the small encodings
    exist by the checked obstruction theorem. -/
theorem native_mem_P [∀ s, Nonempty (X s)] [∀ s, Finite (X s)]
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J) :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) := by
  classical
  let E' (s : S) : SmallSort (X s) := Classical.choice (SmallSort.exists_smallSort (StandardNonhard.finite_no_three hno hh s))
  exact mem_P E' (ParityNetworks.point_transitive (BinaryExtraction.full_edge_transitive hh))

end Time

end NspFormalization.StandardParity
