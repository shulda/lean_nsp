import NspFormalization.TopSlice
import NspFormalization.StandardModuleFactors
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

namespace NspFormalization.StandardTopSlice
open TopSlice BinaryExtraction OrbitAvoidance CoordinateForest
open Cslib.Logic.PL Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {Y : Type y}
variable (C : Chart A Y) (q : Y) {s : S} (o : C.Point q s)

abbrev Input (B : Palette.{0,v,0} S X) := CSP (StandardNetwork.Rel B) Nat
abbrev InC := Constraint (StandardNetwork.Rel (C.palette q)) Nat
abbrev OutC := Constraint (StandardNetwork.Rel A) Nat

/-- The mask is a fixed table of colours realized on the actual fibre. -/
noncomputable def mask (t : S) (p : A.Colour s t) : Bool := by
  classical
  exact decide (∃ z : C.Point q t, A.colour s t o.val z.val = p)

noncomputable def anchorRel (t : S) : StandardNetwork.Rel A := .inr ⟨s,t,mask C q o t⟩

noncomputable def anchor (t : S) (n : Nat) : OutC (A := A) := ⟨anchorRel C q o t,[0,n+1]⟩

/-- The extra anchor constraints are generated for both binary positions
    and for guard-only variables. Bad arities are retained by shift. -/
noncomputable def slots : StandardNetwork.Rel (C.palette q) → List (StandardNetwork.Rel A × Bool)
  | .inl t => [(anchorRel C q o t,false)]
  | .inr ⟨t,u,_⟩ => [(anchorRel C q o t,false),(anchorRel C q o u,true)]

noncomputable def extras (c : InC C q) : List (OutC (A := A)) :=
  (slots C q o c.rel).map fun rb => ⟨rb.1,[0,(if rb.2 then c.scope.tail.headD 0 else c.scope.headD 0)+1]⟩

def shift (c : InC C q) : OutC (A := A) := ⟨c.rel,c.scope.map (·+1)⟩

noncomputable def compile (F : CSP (StandardNetwork.Rel (C.palette q)) Nat) : CSP (StandardNetwork.Rel A) Nat :=
  [⟨.inl s,[0]⟩] ++ F.map (shift C q) ++ F.flatMap (extras C q o)

@[simp] theorem extras_atom (a : StandardNetwork.Atom (C.palette q)) :
    extras C q o a.toConstraint = a.tags.map (fun p => anchor C q o p.1 p.2) := by
  cases a <;> rfl

private theorem shift_mem (F : CSP (StandardNetwork.Rel (C.palette q)) Nat) (c : InC C q) (hc : c ∈ F) :
    shift C q c ∈ compile C q o F :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hc))

private theorem anchor_mem (F : CSP (StandardNetwork.Rel (C.palette q)) Nat)
    (a : StandardNetwork.Atom (C.palette q)) (ha : a.toConstraint ∈ F)
    {t : S} {n : Nat} (h : (t,n) ∈ a.tags) : anchor C q o t n ∈ compile C q o F := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨a.toConstraint,ha,?_⟩
  rw [extras_atom]
  exact List.mem_map_of_mem h

private theorem arity_agree (r : StandardNetwork.Rel (C.palette q)) :
    StandardNetwork.arity A r = StandardNetwork.arity (C.palette q) r := by
  cases r <;> rfl

theorem wellFormed (F : CSP (StandardNetwork.Rel (C.palette q)) Nat) :
    (compile C q o F).WellFormed (StandardNetwork.arity A) ↔ F.WellFormed (StandardNetwork.arity (C.palette q)) := by
  constructor
  · intro h c hc
    have he := h (shift C q c) (shift_mem C q o F c hc)
    change (c.scope.map (·+1)).length = StandardNetwork.arity A c.rel at he
    rw [List.length_map] at he
    exact he.trans (arity_agree C q c.rel)
  · intro h c hc
    rcases List.mem_append.mp hc with hc|hc
    · rcases List.mem_append.mp hc with hc|hc
      · have he := List.mem_singleton.mp hc
        subst c; rfl
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
        change (d.scope.map (·+1)).length = StandardNetwork.arity A d.rel
        rw [List.length_map]
        exact (h d hd).trans (arity_agree C q d.rel).symm
    · obtain ⟨d,hd,hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨a,_,he⟩ := StandardNetwork.Atom.parse_of_arity d (h d hd)
      rw [← he,extras_atom] at hc
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hc
      rfl

section Semantics
variable [DecidableEq S]

def forget (x : Sigma (C.Point q)) : Sigma X := ⟨x.1,x.2.val⟩
def act (a : Relabelling A) (x : Sigma X) : Sigma X := ⟨x.1,a.forward x.1 x.2⟩

/-- Induced palette semantics agrees on all arities, even malformed ones. -/
theorem forget_sem (r : StandardNetwork.Rel (C.palette q)) (xs : List (Sigma (C.Point q))) :
    StandardNetwork.sem A r (xs.map (forget C q)) = StandardNetwork.sem (C.palette q) r xs := by
  rcases r with t|⟨t,u,L⟩
  · rcases xs with _|⟨⟨a,x⟩,_|⟨z,zs⟩⟩ <;> simp [StandardNetwork.sem,forget]
  · rcases xs with _|⟨x,_|⟨z,_|⟨w,ws⟩⟩⟩ <;> simp [StandardNetwork.sem,forget]
    rcases x with ⟨a,x⟩; rcases z with ⟨b,z⟩
    by_cases ha : a = t
    · subst a
      by_cases hb : b = u
      · subst b; rfl
      · simp [hb]
    · simp [ha]

omit C q o in
theorem act_sem (a : Relabelling A) (r : StandardNetwork.Rel A) (xs : List (Sigma X)) :
    StandardNetwork.sem A r (xs.map (act a)) = StandardNetwork.sem A r xs := by
  rcases r with t|⟨t,u,L⟩
  · rcases xs with _|⟨⟨b,x⟩,_|⟨z,zs⟩⟩ <;> simp [StandardNetwork.sem,act]
  · rcases xs with _|⟨x,_|⟨z,_|⟨w,ws⟩⟩⟩ <;> simp [StandardNetwork.sem,act]
    rcases x with ⟨b,x⟩; rcases z with ⟨d,z⟩
    by_cases hb : b = t
    · subst b
      by_cases hd : d = u
      · subst d; simp [a.preserves]
      · simp [hd]
    · simp [hb]

private theorem anchor_forward (t : S) (z : C.Point q t) :
    StandardNetwork.sem A (anchorRel C q o t) [⟨s,o.val⟩,⟨t,z.val⟩] = true := by
  classical
  simp [anchorRel,StandardNetwork.sem,mask]

private theorem anchor_backward (hh : (full A).EdgeTransitive) {t : S} (x : Sigma X)
    (h : StandardNetwork.sem A (anchorRel C q o t) [⟨s,o.val⟩,x] = true) :
    C.value x.1 x.2 = some q := by
  obtain ⟨a,b,ha,hb,hc⟩ := (StandardNetwork.edge_iff A s t (mask C q o t) _ _).mp h
  have he : a = o.val := by simpa using ha.symm
  subst a
  subst x
  classical
  obtain ⟨z,hz⟩ := of_decide_eq_true hc
  obtain ⟨r,hr,hb'⟩ := C.pair_same_value hh o z o.val b hz
  exact hb'.trans (congrArg some (Option.some.inj (hr.symm.trans o.property)))

/-- Exact anchor compilation. The original constraints are copied with a
    fresh anchor at zero and binary successor renaming. Unused names are
    filled by the selected actual point, including on empty input. -/
theorem correct (hh : (full A).EdgeTransitive) (F : CSP (StandardNetwork.Rel (C.palette q)) Nat) :
    F ∈ StandardNetwork.problem (C.palette q) ↔ compile C q o F ∈ StandardNetwork.problem A := by
  classical
  rw [StandardNetwork.problem,StandardNetwork.problem,ExactCSPSAT.mem_iff,ExactCSPSAT.mem_iff,wellFormed]
  apply and_congr_right
  intro hw
  constructor
  · rintro ⟨f,hf⟩
    let g : Nat → Sigma X := fun n => if n=0 then ⟨s,o.val⟩ else forget C q (f (n-1))
    have hg0 : g 0 = ⟨s,o.val⟩ := by simp [g]
    have hg (n : Nat) : g (n+1) = forget C q (f n) := by simp [g]
    refine ⟨g,(StandardNetwork.eval_iff A _ _).mpr ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc|hc
    · rcases List.mem_append.mp hc with hc|hc
      · have he := List.mem_singleton.mp hc
        subst c; simp [hg0,StandardNetwork.sem]
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
        change StandardNetwork.sem A d.rel ((d.scope.map (·+1)).map g) = true
        simp only [List.map_map,Function.comp_def,hg]
        have he := forget_sem C q d.rel (d.scope.map f)
        simp only [List.map_map,Function.comp_def] at he
        exact he.trans ((StandardNetwork.eval_iff _ _ f).mp hf d hd)
    · obtain ⟨d,hd,hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨a,_,he⟩ := StandardNetwork.Atom.parse_of_arity d (hw d hd)
      rw [← he,extras_atom] at hc
      obtain ⟨⟨t,n⟩,hp,rfl⟩ := List.mem_map.mp hc
      have hs := a.tags_of_eval f ((StandardNetwork.eval_iff _ _ f).mp hf _ (he ▸ hd)) t n hp
      have htag := StandardNetwork.tag_cast (f n) t hs
      change StandardNetwork.sem A (anchorRel C q o t) [g 0,g (n+1)] = true
      rw [hg0,hg,htag]
      exact anchor_forward C q o t _
  · rintro ⟨f,hf⟩
    have hsat := (StandardNetwork.eval_iff A _ f).mp hf
    have h0 : (f 0).1 = s := by
      apply (StandardNetwork.guard_iff A s _).mp
      apply hsat ⟨.inl s,[0]⟩
      simp [compile]
    let a : X s := h0 ▸ (f 0).2
    have ha : f 0 = ⟨s,a⟩ := StandardNetwork.tag_cast (f 0) s h0
    obtain ⟨e,he⟩ := sort_transitive hh s a o.val
    let m : Nat → Sigma X := fun n => act e (f n)
    have hm0 : m 0 = ⟨s,o.val⟩ := by
      change act e (f 0) = _
      rw [ha]
      exact congrArg (fun x : X s => (⟨s,x⟩ : Sigma X)) he
    have hs (c : OutC (A := A)) (hc : c ∈ compile C q o F) : StandardNetwork.sem A c.rel (c.scope.map m) = true := by
      change StandardNetwork.sem A c.rel (c.scope.map (act e ∘ f)) = true
      rw [← List.map_map,act_sem]
      exact hsat c hc
    let g : Nat → Sigma (C.Point q) := fun n => if h : C.value (m (n+1)).1 (m (n+1)).2 = some q then
      ⟨(m (n+1)).1,⟨(m (n+1)).2,h⟩⟩ else ⟨s,o⟩
    have hg (n : Nat) (h : C.value (m (n+1)).1 (m (n+1)).2 = some q) : forget C q (g n) = m (n+1) := by
      unfold g
      split
      · rfl
      · contradiction
    refine ⟨g,(StandardNetwork.eval_iff _ _ _).mpr ?_⟩
    intro c hc
    obtain ⟨a,_,heq⟩ := StandardNetwork.Atom.parse_of_arity c (hw c hc)
    have hav (n : Nat) (hn : n ∈ c.scope) : C.value (m (n+1)).1 (m (n+1)).2 = some q := by
      have hex : ∃ t, (t,n) ∈ a.tags := by
        rw [← heq] at hn
        cases a <;> simp_all [StandardNetwork.Atom.tags,StandardNetwork.Atom.toConstraint] <;> aesop
      obtain ⟨t,ht⟩ := hex
      have h := hs _ (anchor_mem C q o F a (heq ▸ hc) ht)
      change StandardNetwork.sem A (anchorRel C q o t) [m 0,m (n+1)] = true at h
      rw [hm0] at h
      exact anchor_backward C q o hh _ h
    have hcopy := hs _ (shift_mem C q o F c hc)
    change StandardNetwork.sem A c.rel ((c.scope.map (·+1)).map m) = true at hcopy
    have he := forget_sem C q c.rel (c.scope.map g)
    have heq : (c.scope.map g).map (forget C q) = (c.scope.map (·+1)).map m := by
      simp only [List.map_map,Function.comp_def]
      exact List.map_congr_left (fun n hn => hg n (hav n hn))
    exact he.symm.trans ((congrArg (StandardNetwork.sem A c.rel) heq).trans hcopy)

end Semantics
section Time
variable [Finite S] [∀ t u, Finite (A.Colour t u)]

private noncomputable def encInC := encConstraint (StandardNetwork.encRel (C.palette q)) encNat
private noncomputable def encOutC := encConstraint (StandardNetwork.encRel A) encNat
private noncomputable def encSlot := encProd (StandardNetwork.encRel A) encBool

private theorem succ_time : ComputableInPolyTime (fun n : Nat => n+1) encNat encNat := by fun_prop

private theorem shift_time : ComputableInPolyTime (shift C q) (encInC C q) (encOutC (A := A)) := by
  unfold shift
  apply encConstraint_mk_polyTime
  · exact (of_finite (id : StandardNetwork.Rel (C.palette q) → StandardNetwork.Rel A)).comp (encConstraint_rel_polyTime id')
  · exact (map succ_time).comp (encConstraint_scope_polyTime id')

private theorem slots_time : ComputableInPolyTime (fun c : InC C q => slots C q o c.rel)
    (encInC C q) (encList (encSlot (A := A))) :=
  (of_finite (slots C q o)).comp (encConstraint_rel_polyTime id')

private theorem name0_time : ComputableInPolyTime (fun c : InC C q => c.scope.headD 0)
    (encInC C q) encNat :=
  listHeadDWithInput (encConstraint_scope_polyTime id') (const 0)

private theorem name1_time : ComputableInPolyTime (fun c : InC C q => c.scope.tail.headD 0)
    (encInC C q) encNat :=
  listHeadDWithInput ((listTail encNat).comp (encConstraint_scope_polyTime id')) (const 0)

private theorem extras_time : ComputableInPolyTime (extras C q o) (encInC C q) (encList (encOutC (A := A))) := by
  unfold extras
  apply mapWithInput (slots_time C q o)
  change ComputableInPolyTime
    (fun p : InC C q × (StandardNetwork.Rel A × Bool) =>
      (⟨p.2.1,[0,(if p.2.2 then p.1.scope.tail.headD 0 else p.1.scope.headD 0)+1]⟩ : OutC (A := A)))
    (encProd (encInC C q) (encSlot (A := A))) (encOutC (A := A))
  have h₁ := fst (encInC C q) (encSlot (A := A))
  have h₂ := snd (encInC C q) (encSlot (A := A))
  apply encConstraint_mk_polyTime h₂.fst'
  exact (cons encNat).comp ((const 0).prod ((cons encNat).comp
    ((succ_time.comp (ite h₂.snd' ((name1_time C q).comp h₁) ((name0_time C q).comp h₁))).prod (const []))))

private theorem flatMap_time {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α → List β} (hf : ComputableInPolyTime f ea (encList eb)) :
    ComputableInPolyTime (List.flatMap f) (encList ea) (encList eb) := by
  simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using
    (flatten eb).comp (map hf)

/-- Actual native machine time, using fixed alphabet tables and binary
    successor rather than allocating up to a numerical variable name. -/
theorem compile_time : ComputableInPolyTime (compile C q o)
    (StandardNetwork.encoding (C.palette q)) (StandardNetwork.encoding A) := by
  unfold compile
  exact listAppend' (listAppend' (const ([⟨.inl s,[0]⟩] : List (OutC (A := A)))) (map (shift_time C q)))
    (flatMap_time (extras_time C q o))

variable [DecidableEq S]

include o in
theorem reducible (hh : (full A).EdgeTransitive) :
    PolyTimeReducible (StandardNetwork.encoding (C.palette q)) (StandardNetwork.encoding A)
      (StandardNetwork.problem (C.palette q)) (StandardNetwork.problem A) :=
  ⟨compile C q o,compile_time C q o,correct C q o hh⟩

include o in
theorem nonhard (hh : (full A).EdgeTransitive)
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    ¬ NPHard (StandardNetwork.encoding (C.palette q)) (StandardNetwork.problem (C.palette q)) :=
  fun hs => h (hs.trans (reducible C q o hh))

end Time

end NspFormalization.StandardTopSlice
