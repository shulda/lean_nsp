import NspFormalization.TransversalAge
import NspFormalization.StandardCertificateTime

namespace NspFormalization.StandardTransversal
open AgeExtensionSchedule CutGeometry TransversalAge
open Cslib.Logic.PL Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}
variable {M : Model.{0,v,0} (language A s)} {E : Setoid (X s)}
abbrev Input (M : Model.{0,v,0} (language A s)) := CSP (StandardNetwork.Rel M.palette) Nat
abbrev Output (A : Palette.{0,v,0} S X) := CSP (StandardNetwork.Rel A) Nat

def pullRel (M : Model.{0,v,0} (language A s)) : StandardNetwork.Rel M.palette → StandardNetwork.Rel A
  | .inl _ => .inl s
  | .inr ⟨(),(),L⟩ => .inr ⟨s,s,L⟩

def translate (F : Input M) : Output A := F.map fun c => ⟨pullRel M c.rel,c.scope⟩

noncomputable def mask (E : Setoid (X s)) (p : A.Colour s s) : Bool := by
  classical
  exact decide (p = A.identity s ∨ ∃ x y, A.colour s s x y = p ∧ ¬ E.r x y)

theorem mask_iff (hE : ColourInvariant (A.colour s s) E) (x y : X s) :
    mask E (A.colour s s x y) = true ↔ x = y ∨ ¬ E.r x y := by
  classical
  rw [mask,decide_eq_true_eq]
  constructor
  · rintro (h|⟨a,b,h,hne⟩)
    · exact Or.inl ((A.identity_iff s x y).mp h)
    · exact Or.inr fun he => hne ((hE _ _ _ _ h).mpr he)
  · rintro (h|h)
    · exact Or.inl ((A.identity_iff s x y).mpr h)
    · exact Or.inr ⟨x,y,rfl,h⟩

noncomputable def pairConstraint (E : Setoid (X s)) (n m : Nat) : Constraint (StandardNetwork.Rel A) Nat :=
  ⟨.inr ⟨s,s,mask E⟩,[n,m]⟩

noncomputable def pairs (E : Setoid (X s)) (ns : List Nat) : Output A :=
  ns.flatMap fun n => ns.map (pairConstraint E n)

/-- Use only the occurrence list, never a range up to the largest variable name. -/
noncomputable def compile (E : Setoid (X s)) (F : Input M) : Output A :=
  translate F ++ pairs E F.vars

private theorem pair_mem (F : Input M) {n m : Nat} (hn : n ∈ F.vars) (hm : m ∈ F.vars) :
    pairConstraint E n m ∈ compile E F :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨n,hn,List.mem_map_of_mem hm⟩)

private theorem arity_pull (r : StandardNetwork.Rel M.palette) :
    StandardNetwork.arity A (pullRel M r) = StandardNetwork.arity M.palette r := by
  rcases r with t|⟨t,u,L⟩
  · rfl
  · cases t; cases u; rfl

theorem wellFormed (F : Input M) :
    (compile E F).WellFormed (StandardNetwork.arity A) ↔ F.WellFormed (StandardNetwork.arity M.palette) := by
  constructor
  · intro h c hc
    have he := h _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun d =>
      (⟨pullRel M d.rel,d.scope⟩ : Constraint (StandardNetwork.Rel A) Nat)) hc))
    exact he.trans (arity_pull c.rel)
  · intro h c hc
    rcases List.mem_append.mp hc with hc|hc
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      exact (h d hd).trans (arity_pull d.rel).symm
    · obtain ⟨n,_,hm⟩ := List.mem_flatMap.mp hc
      obtain ⟨m,_,rfl⟩ := List.mem_map.mp hm
      rfl

section Semantics
variable [DecidableEq S]

def pointOf (x : Sigma M.Point) : M.Point () := by
  rcases x with ⟨t,z⟩; cases t; exact z

omit [DecidableEq S] in
private theorem pointOf_eta (x : Sigma M.Point) : (⟨(),pointOf x⟩ : Sigma M.Point) = x := by
  rcases x with ⟨t,z⟩; cases t; rfl

private theorem sem_agree (c : Constraint (StandardNetwork.Rel M.palette) Nat)
    (g : Nat → X s) (f : Nat → M.Point ())
    (hc : ∀ n ∈ c.scope, ∀ m ∈ c.scope, A.colour s s (g n) (g m) = M.colour () () (f n) (f m)) :
    StandardNetwork.sem A (pullRel M c.rel) (c.scope.map fun n => ⟨s,g n⟩) =
      StandardNetwork.sem M.palette c.rel (c.scope.map fun n => ⟨(),f n⟩) := by
  rcases c with ⟨r,vs⟩
  rcases r with t|⟨t,u,L⟩
  · cases t
    rcases vs with _|⟨n,_|⟨m,ms⟩⟩ <;> simp [pullRel,StandardNetwork.sem]
  · cases t; cases u
    rcases vs with _|⟨n,_|⟨m,_|⟨k,ks⟩⟩⟩ <;> simp [pullRel,StandardNetwork.sem]
    exact congrArg L (hc n (by simp) m (by simp))

/-- Finite assignments are transported by the exact separated age, in both
    directions. Equality of variables is allowed, but different realized
    points must have different cut owners. -/
theorem correct (hAge : ExactAge E M) (hE : ColourInvariant (A.colour s s) E)
    (o : X s) (u : M.Point ()) (F : Input M) :
    F ∈ StandardNetwork.problem M.palette ↔ compile E F ∈ StandardNetwork.problem A := by
  classical
  rw [StandardNetwork.problem,StandardNetwork.problem,ExactCSPSAT.mem_iff,ExactCSPSAT.mem_iff,wellFormed]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨f,hf⟩
    let p : Nat → M.Point () := pointOf ∘ f
    let T := F.vars.toFinset.image p
    have hp (n : Nat) (hn : n ∈ F.vars) : p n ∈ T := Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hn)
    obtain ⟨k,hk,hsep⟩ := lift_finite hAge T
    let g (n : Nat) : X s := if hn : n ∈ F.vars then k ⟨p n,hp n hn⟩ else o
    have hg (n : Nat) (hn : n ∈ F.vars) : g n = k ⟨p n,hp n hn⟩ := by simp [g,hn]
    have hcol (n m : Nat) (hn : n ∈ F.vars) (hm : m ∈ F.vars) :
        A.colour s s (g n) (g m) = M.colour () () (p n) (p m) := by
      rw [hg n hn,hg m hm]; exact hk _ _
    have htag (n : Nat) : (⟨(),p n⟩ : Sigma M.Point) = f n := pointOf_eta _
    refine ⟨fun n => ⟨s,g n⟩,(StandardNetwork.eval_iff A _ _).mpr ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc|hc
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      have he := sem_agree d g p (fun n hn m hm => hcol n m
        (List.mem_flatMap.mpr ⟨d,hd,hn⟩) (List.mem_flatMap.mpr ⟨d,hd,hm⟩))
      change StandardNetwork.sem A (pullRel M d.rel) (d.scope.map fun n => ⟨s,g n⟩) = true
      rw [he,List.map_congr_left (fun n _ => htag n)]
      exact (StandardNetwork.eval_iff M.palette _ _).mp hf d hd
    · obtain ⟨n,hn,hmapped⟩ := List.mem_flatMap.mp hc
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hmapped
      change StandardNetwork.sem A (.inr ⟨s,s,mask E⟩) [⟨s,g n⟩,⟨s,g m⟩] = true
      simp only [StandardNetwork.sem]
      apply (mask_iff hE _ _).mpr
      by_cases he : E.r (g n) (g m)
      · left
        rw [hg n hn,hg m hm] at he ⊢
        exact congrArg k (hsep _ _ he)
      · exact Or.inr he
  · rintro ⟨f,hf⟩
    have hp (n m : Nat) (hn : n ∈ F.vars) (hm : m ∈ F.vars) :=
      (StandardNetwork.edge_iff A s s (mask E) (f n) (f m)).mp
        ((StandardNetwork.eval_iff A _ _).mp hf _ (pair_mem F hn hm))
    have ht (n : Nat) (hn : n ∈ F.vars) : (f n).1 = s := by
      obtain ⟨a,b,ha,hb,_⟩ := hp n n hn hn
      exact congrArg Sigma.fst ha
    let g (n : Nat) : X s := if hn : n ∈ F.vars then ht n hn ▸ (f n).2 else o
    have hg (n : Nat) (hn : n ∈ F.vars) : f n = ⟨s,g n⟩ := by
      rw [show g n = (ht n hn ▸ (f n).2) by simp [g,hn]]
      exact StandardNetwork.tag_cast (f n) s (ht n hn)
    have hsep (n m : Nat) (hn : n ∈ F.vars) (hm : m ∈ F.vars) (he : E.r (g n) (g m)) : g n = g m := by
      have hh := (StandardNetwork.eval_iff A _ _).mp hf _ (pair_mem F hn hm)
      change StandardNetwork.sem A (.inr ⟨s,s,mask E⟩) [f n,f m] = true at hh
      rw [hg n hn,hg m hm] at hh
      simp only [StandardNetwork.sem] at hh
      exact ((mask_iff hE _ _).mp hh).resolve_right (fun h => h he)
    let T := F.vars.toFinset.image g
    have hT (x : X s) (hx : x ∈ T) (y : X s) (hy : y ∈ T) (he : E.r x y) : x = y := by
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hy
      exact hsep n m (List.mem_toFinset.mp hn) (List.mem_toFinset.mp hm) he
    let U : Index E := ⟨T,hT⟩
    obtain ⟨k⟩ := (hAge (model A s U) (model_finite U)).mpr
      ⟨toAmbient U,fun x y he => Subtype.ext (hT x.val x.property y.val y.property he)⟩
    have hmem (n : Nat) (hn : n ∈ F.vars) : g n ∈ T := Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hn)
    let p (n : Nat) : M.Point () := if hn : n ∈ F.vars then k.map () ⟨g n,hmem n hn⟩ else u
    have hcol (n m : Nat) (hn : n ∈ F.vars) (hm : m ∈ F.vars) :
        A.colour s s (g n) (g m) = M.colour () () (p n) (p m) := by
      simp only [p, dite_eq_left hn,dite_eq_left hm]
      exact (k.preserves () () ⟨g n,hmem n hn⟩ ⟨g m,hmem m hm⟩).symm
    refine ⟨fun n => ⟨(),p n⟩,(StandardNetwork.eval_iff M.palette _ _).mpr ?_⟩
    intro c hc
    have h := (StandardNetwork.eval_iff A _ _).mp hf
      ⟨pullRel M c.rel,c.scope⟩ (List.mem_append_left _ (List.mem_map_of_mem hc))
    have hv (n : Nat) (hn : n ∈ c.scope) : n ∈ F.vars := List.mem_flatMap.mpr ⟨c,hc,hn⟩
    have hm : c.scope.map f = c.scope.map (fun n => (⟨s,g n⟩ : Sigma X)) :=
      List.map_congr_left (fun n hn => hg n (hv n hn))
    change StandardNetwork.sem A (pullRel M c.rel) (c.scope.map f) = true at h
    rw [hm,sem_agree c g p (fun n hn m hm => hcol n m (hv n hn) (hv m hm))] at h
    exact h

end Semantics

section Time
variable [Finite S] [∀ t u, Finite (A.Colour t u)]
local instance finiteM (t u : Unit) : Finite (M.palette.Colour t u) :=
  inferInstanceAs (Finite (A.Colour s s))

private theorem translate_time : ComputableInPolyTime (translate (M := M))
    (StandardNetwork.encoding M.palette) (StandardNetwork.encoding A) := by
  unfold translate
  apply ComputableInPolyTime.map
  apply encConstraint_mk_polyTime
  · exact (of_finite (pullRel M)).comp (encConstraint_rel_polyTime id')
  · exact encConstraint_scope_polyTime id'

private theorem pair_time : ComputableInPolyTime (fun p : Nat × Nat => pairConstraint E p.1 p.2)
    (encProd encNat encNat) (encConstraint (StandardNetwork.encRel A) encNat) := by
  unfold pairConstraint
  apply encConstraint_mk_polyTime (const _)
  have h₁ := fst encNat encNat
  have h₂ := snd encNat encNat
  exact (cons encNat).comp (h₁.prod ((cons encNat).comp (h₂.prod (const []))))

private theorem pairs_time : ComputableInPolyTime (pairs (A := A) E)
    (encList encNat) (StandardNetwork.encoding A) := by
  unfold pairs
  apply flatMapWithInput id'
  exact mapWith (pair_time (A := A) (E := E)) (snd (encList encNat) encNat) (fst (encList encNat) encNat)

theorem compile_time : ComputableInPolyTime (compile (M := M) E)
    (StandardNetwork.encoding M.palette) (StandardNetwork.encoding A) := by
  unfold compile
  exact listAppend' translate_time (pairs_time.comp (CSP.computableInPolyTime_vars (StandardNetwork.encRel M.palette) encNat))

variable [DecidableEq S]

theorem reducible (hAge : ExactAge E M) (hE : ColourInvariant (A.colour s s) E)
    (o : X s) (u : M.Point ()) :
    PolyTimeReducible (StandardNetwork.encoding M.palette) (StandardNetwork.encoding A)
      (StandardNetwork.problem M.palette) (StandardNetwork.problem A) :=
  ⟨compile E,compile_time,correct hAge hE o u⟩

theorem nonhard (hAge : ExactAge E M) (hE : ColourInvariant (A.colour s s) E)
    (o : X s) (u : M.Point ())
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    ¬ NPHard (StandardNetwork.encoding M.palette) (StandardNetwork.problem M.palette) :=
  fun hm => h (hm.trans (reducible hAge hE o u))
end Time
end NspFormalization.StandardTransversal
