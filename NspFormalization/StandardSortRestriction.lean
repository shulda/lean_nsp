import NspFormalization.StandardCertificateTime

namespace NspFormalization.StandardSortRestriction

open Cslib.Logic.PL Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

abbrev KeptSort (P : S → Prop) := {s : S // P s}
abbrev Point (X : S → Type v) (P : S → Prop) (s : KeptSort P) := X s.val

def palette (A : Palette S X) (P : S → Prop) : Palette (KeptSort P) (Point X P) where
  Colour s t := A.Colour s.val t.val
  colour s t := A.colour s.val t.val
  identity s := A.identity s.val
  identity_iff s := A.identity_iff s.val
  converse s t := A.converse s.val t.val
  colour_converse s t := A.colour_converse s.val t.val

instance [∀ s t, Finite (A.Colour s t)] (P : S → Prop) (s t : KeptSort P) :
    Finite ((palette A P).Colour s t) := inferInstanceAs (Finite (A.Colour s.val t.val))

variable {P : S → Prop}

/-- The extension has no indices on the omitted sorts. -/
abbrev Extend (I : KeptSort P → Type v) (s : S) := Σ h : PLift (P s), I ⟨s,h.down⟩

def slot {I : KeptSort P → Type v} (s : KeptSort P) (x : I s) : Extend I s.val := ⟨⟨s.property⟩,x⟩

theorem extend_finite {I : KeptSort P → Type v} (hf : FiniteFamily I) : FiniteFamily (Extend I) := by
  obtain ⟨L,hL⟩ := hf
  refine ⟨L.map (fun x => ⟨x.1.val,slot x.1 x.2⟩),?_⟩
  rintro ⟨s,⟨⟨h⟩,x⟩⟩
  exact List.mem_map.mpr ⟨⟨⟨s,h⟩,x⟩,hL _,rfl⟩

def extendLabels {I : KeptSort P → Type v} (d : Labels (palette A P) I) : Labels A (Extend I) :=
  fun s t x y => d ⟨s,x.1.down⟩ ⟨t,y.1.down⟩ x.2 y.2

theorem extend_admissible {I : KeptSort P → Type v} {d : Labels (palette A P) I} (hd : Admissible _ d) :
    Admissible A (extendLabels d) := by
  constructor
  · rintro s ⟨⟨hs⟩,x⟩
    exact hd.diagonal ⟨s,hs⟩ x
  · rintro s t ⟨⟨hs⟩,x⟩ ⟨⟨ht⟩,y⟩
    exact hd.converse ⟨s,hs⟩ ⟨t,ht⟩ x y
  · rintro s t u ⟨⟨hs⟩,x⟩ ⟨⟨ht⟩,y⟩ ⟨⟨hu⟩,z⟩
    exact hd.triangles ⟨s,hs⟩ ⟨t,ht⟩ ⟨u,hu⟩ x y z

theorem extend_separates {I : KeptSort P → Type v} {d : Labels (palette A P) I} (hd : Separates _ d) :
    Separates A (extendLabels d) := by
  rintro s ⟨⟨hs⟩,x⟩ ⟨⟨ht⟩,y⟩
  change d ⟨s,hs⟩ ⟨s,hs⟩ x y = (palette A P).identity ⟨s,hs⟩ ↔
    (⟨⟨hs⟩,x⟩ : Extend I s) = ⟨⟨ht⟩,y⟩
  rw [hd ⟨s,hs⟩ x y]
  constructor
  · rintro rfl; rfl
  · intro h
    exact congrArg (fun z : Extend I s => (show I ⟨s,hs⟩ from z.2)) h

theorem normal (hn : ∀ I : S → Type v, TriangleNormal A I) (I : KeptSort P → Type v) :
    TriangleNormal (palette A P) I := by
  intro d hf hd hs
  obtain ⟨f,h⟩ := hn (Extend I) (extendLabels d) (extend_finite hf) (extend_admissible hd) (extend_separates hs)
  exact ⟨fun s x => f s.val (slot s x),fun s t x y => h s.val t.val (slot s x) (slot t y)⟩

def extendAssignment {I : KeptSort P → Type v} (f : Assignment I (Point X P)) : Assignment (Extend I) X :=
  fun s x => f ⟨s,x.1.down⟩ x.2

theorem extend_injective {I : KeptSort P → Type v} {f : Assignment I (Point X P)}
    (hf : ∀ s x y, f s x = f s y → x = y) :
    ∀ s x y, extendAssignment f s x = extendAssignment f s y → x = y := by
  rintro s ⟨⟨hs⟩,x⟩ ⟨⟨ht⟩,y⟩ h
  have he := hf ⟨s,hs⟩ x y h
  cases he
  rfl

def restrictRelabelling (a : Relabelling A) : Relabelling (palette A P) where
  forward s := a.forward s.val
  backward s := a.backward s.val
  forward_backward s := a.forward_backward s.val
  backward_forward s := a.backward_forward s.val
  preserves s t := a.preserves s.val t.val

theorem homogeneous (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) (I : KeptSort P → Type v) :
    ExtendsFiniteIsomorphisms (palette A P) I := by
  intro hf f g hi hj hcol
  have hcol' : ∀ s t x y, A.colour s t (extendAssignment f s x) (extendAssignment f t y) =
      A.colour s t (extendAssignment g s x) (extendAssignment g t y) := by
    rintro s t ⟨⟨hs⟩,x⟩ ⟨⟨ht⟩,y⟩
    exact hcol ⟨s,hs⟩ ⟨t,ht⟩ x y
  obtain ⟨a,ha⟩ := hh (Extend I) (extend_finite hf) (extendAssignment f) (extendAssignment g)
    (extend_injective hi) (extend_injective hj) hcol'
  exact ⟨restrictRelabelling a,fun s x => ha s.val (slot s x)⟩

/-- The native alphabet is included unchanged on the retained sorts. -/
def liftRel (P : S → Prop) : StandardNetwork.Rel (palette A P) → StandardNetwork.Rel A
  | .inl s => .inl s.val
  | .inr ⟨s,t,L⟩ => .inr ⟨s.val,t.val,L⟩

def translate (P : S → Prop) (F : CSP (StandardNetwork.Rel (palette A P)) Nat) :
    CSP (StandardNetwork.Rel A) Nat :=
  F.map fun c => ⟨liftRel P c.rel,c.scope⟩

@[simp] theorem liftRel_arity (r : StandardNetwork.Rel (palette A P)) :
    StandardNetwork.arity A (liftRel P r) = StandardNetwork.arity (palette A P) r := by
  cases r <;> rfl

theorem translate_wellFormed (F : CSP (StandardNetwork.Rel (palette A P)) Nat) :
    (translate P F).WellFormed (StandardNetwork.arity A) ↔ F.WellFormed (StandardNetwork.arity (palette A P)) := by
  constructor
  · intro h c hc
    have he := h _ (List.mem_map_of_mem hc)
    simpa [translate] using he
  · intro h c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    simpa using h d hd

def embed (x : Sigma (Point X P)) : Sigma X := ⟨x.1.val,x.2⟩

noncomputable def project (o : Sigma (Point X P)) (x : Sigma X) : Sigma (Point X P) := by
  classical
  exact if h : P x.1 then ⟨⟨x.1,h⟩,x.2⟩ else o

@[simp] theorem project_tag (o : Sigma (Point X P)) (s : KeptSort P) (x : X s.val) :
    project o ⟨s.val,x⟩ = ⟨s,x⟩ := by
  classical
  simp [project,s.property]

@[simp] theorem project_embed (o x : Sigma (Point X P)) : project o (embed x) = x := by
  rcases x with ⟨s,x⟩
  exact project_tag o s x

section Semantics
variable [DecidableEq S]

/-- Any satisfied restricted atom remains true in the ambient template. -/
theorem sem_embed (r : StandardNetwork.Rel (palette A P)) (xs : List (Sigma (Point X P)))
    (h : StandardNetwork.sem (palette A P) r xs = true) :
    StandardNetwork.sem A (liftRel P r) (xs.map embed) = true := by
  rcases r with s | ⟨s,t,L⟩
  · rcases xs with _ | ⟨x,_ | ⟨y,ys⟩⟩
    · simp [StandardNetwork.sem] at h
    · have he := (StandardNetwork.guard_iff (palette A P) s x).mp h
      exact (StandardNetwork.guard_iff A s.val (embed x)).mpr (congrArg Subtype.val he)
    · simp [StandardNetwork.sem] at h
  · rcases xs with _ | ⟨x,_ | ⟨y,_ | ⟨z,zs⟩⟩⟩
    · simp [StandardNetwork.sem] at h
    · simp [StandardNetwork.sem] at h
    · obtain ⟨a,b,rfl,rfl,hab⟩ := (StandardNetwork.edge_iff (palette A P) s t L x y).mp h
      exact (StandardNetwork.edge_iff A s.val t.val L _ _).mpr ⟨a,b,rfl,rfl,hab⟩
    · simp [StandardNetwork.sem] at h

/-- A satisfied translated atom uses only retained sorts; the default point
    is used solely outside its constrained occurrences. -/
theorem sem_project (o : Sigma (Point X P)) (r : StandardNetwork.Rel (palette A P))
    (xs : List (Sigma X)) (h : StandardNetwork.sem A (liftRel P r) xs = true) :
    StandardNetwork.sem (palette A P) r (xs.map (project o)) = true := by
  rcases r with s | ⟨s,t,L⟩
  · rcases xs with _ | ⟨x,_ | ⟨y,ys⟩⟩
    · simp [liftRel,StandardNetwork.sem] at h
    · have hs := (StandardNetwork.guard_iff A s.val x).mp h
      rw [StandardNetwork.tag_cast x s.val hs]
      simp
    · simp [liftRel,StandardNetwork.sem] at h
  · rcases xs with _ | ⟨x,_ | ⟨y,_ | ⟨z,zs⟩⟩⟩
    · simp [liftRel,StandardNetwork.sem] at h
    · simp [liftRel,StandardNetwork.sem] at h
    · obtain ⟨a,b,rfl,rfl,hab⟩ := (StandardNetwork.edge_iff A s.val t.val L x y).mp h
      simp only [List.map_cons,List.map_nil,project_tag]
      exact (StandardNetwork.edge_iff (palette A P) s t L _ _).mpr ⟨a,b,rfl,rfl,hab⟩
    · simp [liftRel,StandardNetwork.sem] at h

/-- Exact reduction on every native input, including malformed arities,
    conflicting tags, repeated names and empty instances. -/
theorem translate_correct (o : Sigma (Point X P)) (F : CSP (StandardNetwork.Rel (palette A P)) Nat) :
    F ∈ StandardNetwork.problem (palette A P) ↔ translate P F ∈ StandardNetwork.problem A := by
  rw [StandardNetwork.problem,StandardNetwork.problem,ExactCSPSAT.mem_iff,ExactCSPSAT.mem_iff,
    translate_wellFormed]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨embed ∘ f,(StandardNetwork.eval_iff A _ _).mpr ?_⟩
    intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    simpa only [List.map_map] using sem_embed d.rel (d.scope.map f)
      ((StandardNetwork.eval_iff (palette A P) _ _).mp hf d hd)
  · rintro ⟨f,hf⟩
    refine ⟨project o ∘ f,(StandardNetwork.eval_iff (palette A P) _ _).mpr ?_⟩
    intro c hc
    have he := (StandardNetwork.eval_iff A _ _).mp hf ⟨liftRel P c.rel,c.scope⟩ (List.mem_map_of_mem hc)
    simpa only [List.map_map] using sem_project o c.rel (c.scope.map f) he

end Semantics

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

/-- No renumbering or allocation proportional to numerical labels is needed. -/
theorem translate_time (P : S → Prop) :
    ComputableInPolyTime (translate (A := A) P) (StandardNetwork.encoding (palette A P)) (StandardNetwork.encoding A) := by
  unfold translate
  apply ComputableInPolyTime.map
  apply encConstraint_mk_polyTime
  · exact (of_finite (liftRel (A := A) P)).comp (encConstraint_rel_polyTime id')
  · exact encConstraint_scope_polyTime id'

variable [DecidableEq S]

theorem reducible (o : Sigma (Point X P)) :
    PolyTimeReducible (StandardNetwork.encoding (palette A P)) (StandardNetwork.encoding A)
      (StandardNetwork.problem (palette A P)) (StandardNetwork.problem A) :=
  ⟨translate P,translate_time P,translate_correct o⟩

theorem nonhard (o : Sigma (Point X P)) (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    ¬ NPHard (StandardNetwork.encoding (palette A P)) (StandardNetwork.problem (palette A P)) :=
  fun h' => h (h'.trans (reducible o))

end Time
end NspFormalization.StandardSortRestriction
