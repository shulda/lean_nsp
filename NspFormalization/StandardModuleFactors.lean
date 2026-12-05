import NspFormalization.ModuleFactors
import NspFormalization.StandardNonhard

namespace NspFormalization.StandardModuleFactors

open Cslib.Logic.PL Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime ModuleFactors

universe v w
variable {α : Type v} {β : Type w}
variable {A : Palette.{0,v,0} Unit (fun _ => α)}
variable {B : Palette.{0,w,0} Unit (fun _ => β)}

abbrev Input (A : Palette.{0,v,0} Unit (fun _ => α)) := CSP (StandardNetwork.Rel A) Nat

def pullRel (read : A.Colour () () → B.Colour () ()) : StandardNetwork.Rel B → StandardNetwork.Rel A
  | .inl _ => .inl ()
  | .inr ⟨(),(),L⟩ => .inr ⟨(),(),fun c => L (read c)⟩

def translate (read : A.Colour () () → B.Colour () ()) (name : Nat → Nat) (F : Input B) : Input A :=
  F.map fun c => ⟨pullRel read c.rel, c.scope.map name⟩

@[simp] theorem pullRel_arity (read : A.Colour () () → B.Colour () ()) (r : StandardNetwork.Rel B) :
    StandardNetwork.arity A (pullRel read r) = StandardNetwork.arity B r := by
  rcases r with r|⟨s,t,L⟩
  · rfl
  · cases s; cases t; rfl

theorem translate_wellFormed (read : A.Colour () () → B.Colour () ()) (name : Nat → Nat) (F : Input B) :
    (translate read name F).WellFormed (StandardNetwork.arity A) ↔ F.WellFormed (StandardNetwork.arity B) := by
  constructor
  · intro h c hc
    have he := h _ (List.mem_map_of_mem hc)
    simpa [translate] using he
  · intro h c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    simpa using h d hd

def tag (x : α) : Sigma (fun _ : Unit => α) := ⟨(),x⟩

@[simp] theorem tag_eta (x : Sigma (fun _ : Unit => α)) : tag x.2 = x := by
  rcases x with ⟨⟨⟩,x⟩
  rfl

theorem pull_sem (read : A.Colour () () → B.Colour () ()) (k : α → β)
    (hk : ∀ x y, B.colour () () (k x) (k y) = read (A.colour () () x y))
    (r : StandardNetwork.Rel B) (xs : List α) :
    StandardNetwork.sem A (pullRel read r) (xs.map tag) =
      StandardNetwork.sem B r (xs.map fun x => tag (k x)) := by
  rcases r with s|⟨s,t,L⟩
  · cases s
    rcases xs with _|⟨x,_|⟨y,ys⟩⟩ <;> rfl
  · cases s; cases t
    rcases xs with _|⟨x,_|⟨y,_|⟨z,zs⟩⟩⟩ <;> simp [pullRel,StandardNetwork.sem,tag,hk]

theorem translate_eval (read : A.Colour () () → B.Colour () ()) (k : α → β)
    (hk : ∀ x y, B.colour () () (k x) (k y) = read (A.colour () () x y))
    (name : Nat → Nat) (F : Input B) (f : Nat → α) :
    (translate read name F).eval (StandardNetwork.sem A) (tag ∘ f) =
      F.eval (StandardNetwork.sem B) (fun n => tag (k (f (name n)))) := by
  unfold translate CSP.eval Constraint.eval
  simp only [List.all_map,Function.comp_def,List.map_map]
  apply congrArg (fun test => F.all test)
  funext c
  simpa only [List.map_map,Function.comp_def] using pull_sem read k hk c.rel (c.scope.map (f ∘ name))

/-- The pullback of a surjective colour-reading map is an exact native reduction. -/
theorem translate_correct (read : A.Colour () () → B.Colour () ()) (k : α → β)
    (hk : ∀ x y, B.colour () () (k x) (k y) = read (A.colour () () x y))
    (onto : Function.Surjective k) (F : Input B) :
    F ∈ StandardNetwork.problem B ↔ translate read id F ∈ StandardNetwork.problem A := by
  rw [StandardNetwork.problem,StandardNetwork.problem,ExactCSPSAT.mem_iff,ExactCSPSAT.mem_iff,
    translate_wellFormed]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨f,hf⟩
    let g : Nat → α := fun n => Classical.choose (onto (f n).2)
    refine ⟨tag ∘ g,?_⟩
    rw [translate_eval read k hk]
    have he : (fun n => tag (k (g (id n)))) = f := by
      funext n
      rw [show k (g (id n)) = (f n).2 from Classical.choose_spec (onto (f n).2),tag_eta]
    rwa [he]
  · rintro ⟨f,hf⟩
    let g : Nat → α := fun n => (f n).2
    have he : tag ∘ g = f := funext fun n => tag_eta (f n)
    rw [← he,translate_eval read k hk] at hf
    exact ⟨_,hf⟩

section Class
variable (M : Factor A)

noncomputable def classMask : A.Colour () () → Bool := fun c => by classical exact decide (M.Inside c)

noncomputable def anchor (n : Nat) : Constraint (StandardNetwork.Rel A) Nat :=
  ⟨.inr ⟨(),(),classMask M⟩,[0,n+1]⟩

-- Class colours are the original colours; no dynamic table extraction.
def classRead (o : α) : A.Colour () () → (M.classP o).Colour () () := id

noncomputable def classCompile (o : α) (F : Input (M.classP o)) : Input A :=
  translate (classRead M o) (fun n => n+1) F ++ F.vars.map (anchor M)

theorem class_wellFormed (o : α) (F : Input (M.classP o)) :
    (classCompile M o F).WellFormed (StandardNetwork.arity A) ↔ F.WellFormed (StandardNetwork.arity (M.classP o)) := by
  constructor
  · intro h
    apply (translate_wellFormed (classRead M o) (fun n => n+1) F).mp
    intro c hc
    exact h c (List.mem_append_left _ hc)
  · intro h c hc
    rcases List.mem_append.mp hc with hc|hc
    · exact (translate_wellFormed (classRead M o) (fun n => n+1) F).mpr h c hc
    · obtain ⟨n,_,rfl⟩ := List.mem_map.mp hc
      rfl

theorem anchor_eval (f : Nat → α) (n : Nat) :
    (anchor M n).eval (StandardNetwork.sem A) (tag ∘ f) = true ↔ M.E.r (f 0) (f (n+1)) := by
  classical
  simp [anchor,Constraint.eval,tag,StandardNetwork.sem,classMask,M.inside_iff,Function.comp_def]

/-- The class anchor is an ordinary new variable, and can be aligned to
    the chosen real point by actual point transitivity. -/
theorem class_correct (o : α) (ha : CutGeometry.PointAlign (A.colour () ()))
    (F : Input (M.classP o)) : F ∈ StandardNetwork.problem (M.classP o) ↔
      classCompile M o F ∈ StandardNetwork.problem A := by
  classical
  rw [StandardNetwork.problem,StandardNetwork.problem,ExactCSPSAT.mem_iff,ExactCSPSAT.mem_iff,class_wellFormed]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨f,hf⟩
    let g : Nat → α := fun n => if n=0 then o else (f (n-1)).2.val
    have hg (n : Nat) : g (n+1) = (f n).2.val := by simp [g]
    have hg0 : g 0 = o := by simp [g]
    have he (c : Constraint (StandardNetwork.Rel (M.classP o)) Nat) :
        (⟨pullRel (classRead M o) c.rel,c.scope.map (fun n => n+1)⟩ : Constraint (StandardNetwork.Rel A) Nat).eval
          (StandardNetwork.sem A) (tag ∘ g) = c.eval (StandardNetwork.sem (M.classP o)) f := by
      -- The actual class palette is the induced palette.
      rcases c with ⟨r,vs⟩
      rcases r with s|⟨s,t,L⟩
      · cases s
        simp [Constraint.eval,pullRel,List.map_map,Function.comp_def,hg,StandardNetwork.sem]
        rcases vs with _|⟨a,_|⟨b,bs⟩⟩ <;> simp [tag]
      · cases s; cases t
        rcases vs with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩ <;> simp [Constraint.eval,pullRel,List.map_map,Function.comp_def,hg,StandardNetwork.sem,tag,classRead]
        rfl
    refine ⟨tag ∘ g,?_⟩
    apply (StandardNetwork.eval_iff A _ _).mpr
    intro c hc
    rcases List.mem_append.mp hc with hc|hc
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      have h' : d.eval (StandardNetwork.sem (M.classP o)) f = true := by
        simpa only [Constraint.eval] using (StandardNetwork.eval_iff _ _ _).mp hf d hd
      simpa only [Constraint.eval] using (he d).trans h'
    · obtain ⟨n,_,rfl⟩ := List.mem_map.mp hc
      have h' : (anchor M n).eval (StandardNetwork.sem A) (tag ∘ g) = true := by
        rw [anchor_eval, hg0, hg]
        exact (f n).2.property
      simpa only [Constraint.eval] using h'
  · rintro ⟨f,hf⟩
    let a : Nat → α := fun n => (f n).2
    have htag : tag ∘ a = f := funext fun n => tag_eta (f n)
    rw [← htag] at hf
    obtain ⟨e,he,hcol⟩ := ha (a 0) o
    have hmem (n : Nat) (hn : n ∈ F.vars) : M.E.r o (e (a (n+1))) := by
      have hm := (StandardNetwork.eval_iff A _ _).mp hf (anchor M n)
        (List.mem_append_right _ (List.mem_map_of_mem hn))
      have h := (anchor_eval M a n).mp (by simpa only [Constraint.eval] using hm)
      rw [← he]
      exact (M.invariant _ _ _ _ (hcol _ _)).mpr h
    let g : Nat → M.Cl o := fun n => if hn : n ∈ F.vars then ⟨e (a (n+1)),hmem n hn⟩ else ⟨o,M.E.iseqv.refl _⟩
    have hg (n : Nat) (hn : n ∈ F.vars) : (g n).val = e (a (n+1)) := by simp [g,hn]
    refine ⟨tag ∘ g,?_⟩
    apply (StandardNetwork.eval_iff _ _ _).mpr
    intro c hc
    have h := (StandardNetwork.eval_iff A _ _).mp hf
      ⟨pullRel (classRead M o) c.rel,c.scope.map (fun n => n+1)⟩
      (List.mem_append_left _ (List.mem_map_of_mem hc))
    have hm (n : Nat) (hn : n ∈ c.scope) : (g n).val = e (a (n+1)) :=
      hg n (List.mem_flatMap.mpr ⟨c,hc,hn⟩)
    rcases c with ⟨r,vs⟩
    rcases r with s|⟨s,t,L⟩
    · cases s
      rcases vs with _|⟨x,_|⟨y,ys⟩⟩ <;> simp [StandardNetwork.sem,tag,Function.comp_def,pullRel] at h ⊢
    · cases s; cases t
      rcases vs with _|⟨x,_|⟨y,_|⟨z,zs⟩⟩⟩ <;> simp [StandardNetwork.sem,tag,Function.comp_def,pullRel,classRead] at h ⊢
      change L (A.colour () () (g x).val (g y).val) = true
      rw [hm x (by simp),hm y (by simp),hcol]
      exact h

end Class
section Time
variable [∀ s t, Finite (A.Colour s t)] [∀ s t, Finite (B.Colour s t)]

/-- The mask map is a fixed finite table, so its native machine time is
    constant for the fixed template; variable renaming is proved separately. -/
theorem translate_time (read : A.Colour () () → B.Colour () ()) (name : Nat → Nat)
    (hn : ComputableInPolyTime name encNat encNat) :
    ComputableInPolyTime (translate read name) (StandardNetwork.encoding B) (StandardNetwork.encoding A) := by
  unfold translate
  apply ComputableInPolyTime.map
  apply encConstraint_mk_polyTime
  · exact (of_finite (pullRel read)).comp (encConstraint_rel_polyTime id')
  · exact (ComputableInPolyTime.map hn).comp (encConstraint_scope_polyTime id')

end Time

section FactorTime
variable (M : Factor A) [Nonempty α] [Finite (A.Colour () ())]

local instance finiteA (s t : Unit) : Finite (A.Colour s t) := by cases s; cases t; infer_instance
local instance finiteQ (s t : Unit) : Finite (M.palette.Colour s t) := by cases s; cases t; exact inferInstanceAs (Finite M.Colour)

local instance finiteC (o : α) (s t : Unit) : Finite ((M.classP o).Colour s t) := by
  change Finite (A.Colour s t)
  infer_instance

noncomputable def quotientCompile : Input M.palette → Input A := translate M.read id

omit [Nonempty α] [Finite (A.Colour () ())] in
theorem quotient_correct (F : Input M.palette) : F ∈ StandardNetwork.problem M.palette ↔
    quotientCompile M F ∈ StandardNetwork.problem A :=
  translate_correct M.read M.owner M.qcolour_owner M.onto F

theorem quotient_reducible : PolyTimeReducible (StandardNetwork.encoding M.palette) (StandardNetwork.encoding A)
    (StandardNetwork.problem M.palette) (StandardNetwork.problem A) :=
  ⟨quotientCompile M,translate_time (A := A) (B := M.palette) M.read id id',quotient_correct M⟩

private theorem succ_time : ComputableInPolyTime (fun n : Nat => n+1) encNat encNat := by fun_prop

omit [Nonempty α] in
private theorem anchor_time : ComputableInPolyTime (anchor M) encNat
    (encConstraint (StandardNetwork.encRel A) encNat) := by
  unfold anchor
  apply encConstraint_mk_polyTime (r := fun _ : Nat => (.inr ⟨(),(),classMask M⟩ : StandardNetwork.Rel A)) (const _)
  exact (cons encNat).comp ((const 0).prod ((cons encNat).comp (succ_time.prod (const []))))

omit [Nonempty α] in
theorem classCompile_time (o : α) : ComputableInPolyTime (classCompile M o)
    (StandardNetwork.encoding (M.classP o)) (StandardNetwork.encoding A) := by
  unfold classCompile
  exact listAppend' (translate_time (A := A) (B := M.classP o) (classRead M o) _ succ_time)
    ((ComputableInPolyTime.map (anchor_time M)).comp (CSP.computableInPolyTime_vars (StandardNetwork.encRel (M.classP o)) encNat))

omit [Nonempty α] in
theorem class_reducible (o : α) (ha : CutGeometry.PointAlign (A.colour () ())) :
    PolyTimeReducible (StandardNetwork.encoding (M.classP o)) (StandardNetwork.encoding A)
      (StandardNetwork.problem (M.classP o)) (StandardNetwork.problem A) :=
  ⟨classCompile M o,classCompile_time M o,class_correct M o ha⟩

theorem quotient_nonhard (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    ¬ NPHard (StandardNetwork.encoding M.palette) (StandardNetwork.problem M.palette) :=
  fun hq => h (hq.trans (quotient_reducible M))

omit [Nonempty α] in
theorem class_nonhard (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (o : α) (ha : CutGeometry.PointAlign (A.colour () ())) :
    ¬ NPHard (StandardNetwork.encoding (M.classP o)) (StandardNetwork.problem (M.classP o)) :=
  fun hc => h (hc.trans (class_reducible M o ha))

theorem quotient_obstructionFree (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I) : CutChain.ObstructionFree M.palette :=
  StandardNonhard.obstructionFree (quotient_nonhard M h) (M.quotient_homogeneous hh)

omit [Nonempty α] in
theorem class_obstructionFree (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I) (o : α) : CutChain.ObstructionFree (M.classP o) :=
  StandardNonhard.obstructionFree (class_nonhard M h o (ModuleFactors.Factor.point_align (BinaryExtraction.full_edge_transitive hh)))
    (M.class_homogeneous o hh)

end FactorTime
end NspFormalization.StandardModuleFactors
