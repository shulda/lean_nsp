import NspFormalization.OneSortInjection
import NspFormalization.OwnerQuotient

namespace NspFormalization.StandardSortFactors

open Cslib.Logic.PL Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime BinaryExtraction CutGeometry OwnerQuotient
open PacketSwaps CoordinateCharts.Coordinate
universe v w
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {β : Type w} {B : Palette.{0,w,0} Unit (fun _ => β)}

abbrev Input (A : Palette.{0,v,0} S X) := CSP (StandardNetwork.Rel A) Nat

/-- Pull a one-sort relation symbol back to a chosen real sort. -/
def pullRel (s : S) (read : A.Colour s s → B.Colour () ()) :
    StandardNetwork.Rel B → StandardNetwork.Rel A
  | .inl _ => .inl s
  | .inr ⟨(),(),L⟩ => .inr ⟨s,s,fun c => L (read c)⟩

def translate (s : S) (read : A.Colour s s → B.Colour () ()) (F : Input B) : Input A :=
  F.map fun c => ⟨pullRel s read c.rel,c.scope⟩

@[simp] theorem pullRel_arity (read : A.Colour s s → B.Colour () ()) (r : StandardNetwork.Rel B) :
    StandardNetwork.arity A (pullRel s read r) = StandardNetwork.arity B r := by
  rcases r with r|⟨t,u,L⟩
  · rfl
  · cases t; cases u; rfl

theorem translate_wellFormed (read : A.Colour s s → B.Colour () ()) (F : Input B) :
    (translate s read F).WellFormed (StandardNetwork.arity A) ↔ F.WellFormed (StandardNetwork.arity B) := by
  constructor
  · intro h c hc
    have he := h _ (List.mem_map_of_mem hc)
    simpa [translate] using he
  · intro h c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    simpa using h d hd

section Semantics
variable [DecidableEq S]
variable (read : A.Colour s s → B.Colour () ()) (k : X s → β)
variable (hk : ∀ x y, B.colour () () (k x) (k y) = read (A.colour s s x y))
include hk

private theorem pull_sem (r : StandardNetwork.Rel B) (xs : List (X s)) :
    StandardNetwork.sem A (pullRel s read r) (xs.map fun x => ⟨s,x⟩) =
      StandardNetwork.sem B r (xs.map fun x => ⟨(),k x⟩) := by
  rcases r with t|⟨t,u,L⟩
  · cases t
    rcases xs with _|⟨x,_|⟨y,ys⟩⟩ <;> simp [pullRel,StandardNetwork.sem]
  · cases t; cases u
    rcases xs with _|⟨x,_|⟨y,_|⟨z,zs⟩⟩⟩ <;> simp [pullRel,StandardNetwork.sem,hk]

/-- Read an arbitrary tagged point, using a fixed real point for unused names
    or points outside the selected sort. Every satisfied constraint forces
    the correct tags on all its arguments. -/
def project (k : X s → β) (o : X s) (x : Sigma X) : Sigma (fun _ : Unit => β) :=
  ⟨(),k (if h : x.1 = s then h ▸ x.2 else o)⟩

omit hk in
@[simp] theorem project_tag (o x : X s) : project k o ⟨s,x⟩ = ⟨(),k x⟩ := by
  simp [project]

private theorem sem_project (o : X s) (r : StandardNetwork.Rel B) (xs : List (Sigma X))
    (h : StandardNetwork.sem A (pullRel s read r) xs = true) :
    StandardNetwork.sem B r (xs.map (project k o)) = true := by
  rcases r with t|⟨t,u,L⟩
  · cases t
    rcases xs with _|⟨x,_|⟨y,ys⟩⟩
    · simp [pullRel,StandardNetwork.sem] at h
    · simp [StandardNetwork.sem]
    · simp [pullRel,StandardNetwork.sem] at h
  · cases t; cases u
    rcases xs with _|⟨x,_|⟨y,_|⟨z,zs⟩⟩⟩
    · simp [pullRel,StandardNetwork.sem] at h
    · simp [pullRel,StandardNetwork.sem] at h
    · change StandardNetwork.sem A (.inr ⟨s,s,fun c => L (read c)⟩) [x,y] = true at h
      obtain ⟨a,b,rfl,rfl,hab⟩ := (StandardNetwork.edge_iff A s s _ _ _).mp h
      simpa [StandardNetwork.sem,project,hk] using hab
    · simp [pullRel,StandardNetwork.sem] at h

/-- Exact native decision reduction, including malformed arities and empty
    inputs, not merely a reduction on well-formed instances with all names used. -/
theorem translate_correct (onto : Function.Surjective k) (o : X s) (F : Input B) :
    F ∈ StandardNetwork.problem B ↔ translate s read F ∈ StandardNetwork.problem A := by
  rw [StandardNetwork.problem,StandardNetwork.problem,ExactCSPSAT.mem_iff,ExactCSPSAT.mem_iff,
    translate_wellFormed]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨f,hf⟩
    let g : Nat → X s := fun n => Classical.choose (onto (f n).2)
    have he (n : Nat) : (⟨(),k (g n)⟩ : Sigma (fun _ : Unit => β)) = f n := by
      rw [show k (g n) = (f n).2 from Classical.choose_spec (onto (f n).2)]
    refine ⟨fun n => ⟨s,g n⟩,(StandardNetwork.eval_iff A _ _).mpr ?_⟩
    intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    change StandardNetwork.sem A (pullRel s read d.rel) (d.scope.map fun n => ⟨s,g n⟩) = true
    have h := pull_sem read k hk d.rel (d.scope.map g)
    simp only [List.map_map,Function.comp_def,he] at h
    exact h.trans ((StandardNetwork.eval_iff B _ _).mp hf d hd)
  · rintro ⟨f,hf⟩
    refine ⟨project k o ∘ f,(StandardNetwork.eval_iff B _ _).mpr ?_⟩
    intro c hc
    have h := (StandardNetwork.eval_iff A _ _).mp hf ⟨pullRel s read c.rel,c.scope⟩ (List.mem_map_of_mem hc)
    simpa only [List.map_map] using sem_project read k hk o c.rel (c.scope.map f) h

end Semantics

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s t, Finite (B.Colour s t)]

/-- Fixed-alphabet symbol substitution is polynomial in the actual native
    binary encoding, with no numerical-size allocation. -/
theorem translate_time (read : A.Colour s s → B.Colour () ()) :
    ComputableInPolyTime (translate s read) (StandardNetwork.encoding B) (StandardNetwork.encoding A) := by
  unfold translate
  apply ComputableInPolyTime.map
  apply encConstraint_mk_polyTime
  · exact (of_finite (pullRel s read)).comp (encConstraint_rel_polyTime id')
  · exact encConstraint_scope_polyTime id'

variable [DecidableEq S]

theorem reducible (read : A.Colour s s → B.Colour () ()) (k : X s → β)
    (hk : ∀ x y, B.colour () () (k x) (k y) = read (A.colour s s x y))
    (onto : Function.Surjective k) (o : X s) :
    PolyTimeReducible (StandardNetwork.encoding B) (StandardNetwork.encoding A)
      (StandardNetwork.problem B) (StandardNetwork.problem A) :=
  ⟨translate s read,translate_time read,translate_correct read k hk onto o⟩

theorem nonhard (read : A.Colour s s → B.Colour () ()) (k : X s → β)
    (hk : ∀ x y, B.colour () () (k x) (k y) = read (A.colour s s x y))
    (onto : Function.Surjective k) (o : X s)
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    ¬ NPHard (StandardNetwork.encoding B) (StandardNetwork.problem B) :=
  fun hb => h (hb.trans (reducible read k hk onto o))

end Time

/-- The actual induced one-sort palette, retaining every original self colour. -/
def selfPalette (A : Palette S X) (s : S) : Palette Unit (fun _ => X s) where
  Colour _ _ := A.Colour s s
  colour _ _ := A.colour s s
  identity _ := A.identity s
  identity_iff _ := A.identity_iff s
  converse _ _ := A.converse s s
  colour_converse _ _ := A.colour_converse s s

instance selfFinite [Finite (A.Colour s s)] (t u : Unit) : Finite ((selfPalette A s).Colour t u) :=
  inferInstanceAs (Finite (A.Colour s s))

theorem self_normal (hn : ∀ I : S → Type v, TriangleNormal A I) (I : Unit → Type v) :
    TriangleNormal (selfPalette A s) I := by
  intro d hf hd hs
  have ha : Admissible A (onlyLabels (fun x y : I () => d () () x y)) := by
    constructor
    · rintro t ⟨x,⟨⟨e⟩⟩⟩; subst t; exact hd.diagonal () x
    · rintro t u ⟨x,⟨⟨e⟩⟩⟩ ⟨y,⟨⟨e'⟩⟩⟩; subst t; subst u; exact hd.converse () () x y
    · rintro t u r ⟨x,⟨⟨e⟩⟩⟩ ⟨y,⟨⟨e'⟩⟩⟩ ⟨z,⟨⟨e''⟩⟩⟩
      subst t; subst u; subst r; exact hd.triangles () () () x y z
  have hsep : Separates A (onlyLabels (fun x y : I () => d () () x y)) := by
    rintro t ⟨x,⟨⟨e⟩⟩⟩ ⟨y,⟨⟨e'⟩⟩⟩
    subst t
    exact (hs () x y).trans ⟨fun h => congrArg (slot _) h,fun h => congrArg Prod.fst h⟩
  obtain ⟨f,hf'⟩ := hn (Only s (I ())) _ (only_finite hf) ha hsep
  refine ⟨fun t x => by cases t; exact f s (slot _ x),?_⟩
  intro t u x y; cases t; cases u
  exact hf' s s (slot _ x) (slot _ y)

theorem self_homogeneous (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (I : Unit → Type v) : ExtendsFiniteIsomorphisms (selfPalette A s) I := by
  intro hf f g hi hj hcol
  obtain ⟨a,ha⟩ := hh (Only s (I ())) (only_finite hf) (onlyAssignment (f ())) (onlyAssignment (g ()))
    (only_injective _ (hi ())) (only_injective _ (hj ())) (only_preserves _ _ (hcol () ()))
  refine ⟨⟨fun _ => a.forward s,fun _ => a.backward s,fun _ => a.backward_forward s,
    fun _ => a.forward_backward s,fun _ _ => a.preserves s s⟩,?_⟩
  intro t x; cases t; exact ha s (slot _ x)

section Application
variable [Finite S] [∀ s t, Finite (A.Colour s t)] [DecidableEq S]

/-- Nonhardness is inherited by every nonempty real sort. -/
theorem self_nonhard (o : X s) (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    ¬ NPHard (StandardNetwork.encoding (selfPalette A s)) (StandardNetwork.problem (selfPalette A s)) :=
  nonhard (A := A) (s := s) (B := selfPalette A s) id id (fun _ _ => rfl) Function.surjective_id o h

omit [Finite S] [∀ s t, Finite (A.Colour s t)] [DecidableEq S] in
/-- A packet owner quotient is infinite whenever the real sort is. -/
theorem owner_infinite (P : Packet A s) [Infinite (X s)] : Infinite P.Owner := by
  classical
  apply not_finite_iff_infinite.mp
  intro hf
  let : Finite P.Owner := hf
  let f (z : P.Owner × Bool) : X s := if z.2 then P.mate (P.representative z.1) else P.representative z.1
  have hf' : Function.Surjective f := by
    intro x
    let a := P.owner x
    have he : P.owner (P.representative a) = P.owner x := P.owner_representative a
    rcases (P.owner_eq_iff _ _).mp he with he | he
    · exact ⟨(a,false),by simp [f,he]⟩
    · exact ⟨(a,true),by simp [f,he]⟩
  exact Infinite.not_finite (Finite.of_surjective f hf')

variable (P : Packet A s) (he : (full A).EdgeTransitive) (hno : ¬ HasNAEObstruction A)
local instance ownerFinite (t u : Unit) : Finite ((P.ownerPalette he hno).Colour t u) := P.finite_colours

/-- The owner reduction uses the actual real colour readout, not normality
    of the simultaneous quotient of all sorts. -/
theorem owner_nonhard (o : X s) (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    ¬ NPHard (StandardNetwork.encoding (P.ownerPalette he hno)) (StandardNetwork.problem (P.ownerPalette he hno)) :=
  nonhard P.read P.owner (P.qcolour_owner he hno) P.owner_onto o h

/-- Actual local canonical injection for the matching-free case. -/
theorem self_injection [Countable (X s)] [Infinite (X s)]
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hm : ∀ E : Setoid (X s), ColourInvariant (A.colour s s) E → ¬ TwoPointClasses (s := s) E)
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    ModuleFreeInjection.GoodInjection (selfPalette A s) := by
  exact OneSortInjection.injection_of_nonhard_no_matching _ (self_homogeneous hh) (self_normal hn) hm
    (self_nonhard (Infinite.natEmbedding (X s) 0) h)

/-- Actual canonical injection on a bottom packet quotient, with all the
    hypotheses of the matching-free theorem discharged by fine nonhardness. -/
theorem owner_injection [Countable (X s)] [Infinite (X s)]
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    ModuleFreeInjection.GoodInjection (P.ownerPalette he hno) := by
  let : Countable P.Owner := P.countable_owners
  let : Infinite P.Owner := owner_infinite P
  exact OneSortInjection.injection_of_nonhard _ (homogeneous P he hno hh) (triangleNormal P he hno hn)
    (noFiniteSections P he hno (StandardNonhard.obstructionFree h hh) (BinarySections.pointAlign_of_homogeneous hh s))
    (owner_nonhard P he hno (Infinite.natEmbedding (X s) 0) h)

end Application
end NspFormalization.StandardSortFactors
