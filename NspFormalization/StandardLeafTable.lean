import NspFormalization.PairTerms
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Basic
import Mathlib.Data.Fintype.Sigma
import CslibFrontier.Logics.Polymorphism

namespace NspFormalization.StandardLeafTable

open PairTerms Cslib.Logic Cslib.Logic.PL Cslib.Complexity

universe u v w z i j

variable {S : Type u} {D : S → Type v}

abbrev Tagged (D : S → Type v) := Sigma D
abbrev Rel (T : Table.{u,v,w,z} S D) := T.Relation ⊕ S

/-- The order on the positions is fixed with the table, not with the instance. -/
noncomputable def arity (T : Table.{u,v,w,z} S D) [∀ r, Fintype (T.Position r)] : Rel T → Nat
  | .inl r => Fintype.card (T.Position r)
  | .inr _ => 1

noncomputable def pack (T : Table.{u,v,w,z} S D) [∀ r, Fintype (T.Position r)]
    {V : S → Type i} (r : T.Relation) (x : ∀ p : T.Position r, V (T.sort r p)) :
    Fin (arity T (.inl r)) → Tagged V :=
  fun k => ⟨T.sort r ((Fintype.equivFin (T.Position r)).symm k),
    x ((Fintype.equivFin (T.Position r)).symm k)⟩

theorem pack_injective (T : Table.{u,v,w,z} S D) [∀ r, Fintype (T.Position r)]
    {V : S → Type i} (r : T.Relation) : Function.Injective (pack T (V := V) r) := by
  intro x y h
  funext p
  obtain ⟨k, rfl⟩ := (Fintype.equivFin (T.Position r)).symm.surjective p
  have h' := congrFun h k
  simp only [pack, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h'
  exact h'

/-- Original relations with their prescribed tags, plus unary tag predicates. -/
noncomputable def relSet (T : Table.{u,v,w,z} S D) [∀ r, Fintype (T.Position r)] :
    (r : Rel T) → Set (Fin (arity T r) → Tagged D)
  | .inl r => {a | ∃ x, T.holds r x ∧ pack T r x = a}
  | .inr s => {a | ∃ x : D s, (fun _ : Fin 1 => (⟨s, x⟩ : Tagged D)) = a}

/-- Boolean semantics of the fixed table, rejecting arguments of the wrong length. -/
noncomputable def sem (T : Table.{u,v,w,z} S D) [∀ r, Fintype (T.Position r)]
    (r : Rel T) (xs : List (Tagged D)) : Bool := by
  classical
  exact decide (∃ a ∈ relSet T r, List.ofFn a = xs)

theorem sem_iff (T : Table.{u,v,w,z} S D) [∀ r, Fintype (T.Position r)]
    (r : Rel T) (xs : List (Tagged D)) :
    sem T r xs = true ↔ ∃ a ∈ relSet T r, List.ofFn a = xs := by
  classical
  simp [sem]

/-- Incorrect arity is always rejected, including nullary relations. -/
theorem sem_length (T : Table.{u,v,w,z} S D) [∀ r, Fintype (T.Position r)]
    (r : Rel T) (xs : List (Tagged D)) (h : sem T r xs = true) : xs.length = arity T r := by
  obtain ⟨a, _, rfl⟩ := (sem_iff T r xs).mp h
  exact List.length_ofFn

theorem relation_eq (T : Table.{u,v,w,z} S D) [∀ r, Fintype (T.Position r)] (r : Rel T) :
    CSP.relation (arity T) (sem T) r = relSet T r := by
  ext a
  change sem T r (List.ofFn a) = true ↔ a ∈ relSet T r
  rw [sem_iff]
  simp only [List.ofFn_inj, exists_eq_right]

theorem relSet_original_iff (T : Table.{u,v,w,z} S D) [∀ r, Fintype (T.Position r)]
    (r : T.Relation) (a : ∀ p, D (T.sort r p)) :
    pack T r a ∈ relSet T (.inl r) ↔ T.holds r a := by
  change (∃ x, T.holds r x ∧ pack T r x = pack T r a) ↔ _
  constructor
  · rintro ⟨x, hx, he⟩
    have := pack_injective T r he
    simpa only [this] using hx
  · intro h
    exact ⟨a, h, rfl⟩

theorem sem_guard_iff (T : Table.{u,v,w,z} S D) [∀ r, Fintype (T.Position r)]
    (s : S) (a : Tagged D) : sem T (.inr s) [a] = true ↔ a.1 = s := by
  classical
  rw [sem_iff]
  constructor
  · rintro ⟨x, hx, he⟩
    change ∃ d : D s, (fun _ : Fin 1 => (⟨s,d⟩ : Tagged D)) = x at hx
    obtain ⟨d, rfl⟩ := hx
    change List.ofFn (fun _ : Fin 1 => (⟨s,d⟩ : Tagged D)) = [a] at he
    have h : (⟨s,d⟩ : Tagged D) = a := by simpa using he
    exact (congrArg Sigma.fst h).symm
  · intro h
    cases a with
    | mk t d =>
      change t = s at h
      subst t
      refine ⟨fun _ => ⟨s,d⟩, ⟨d,rfl⟩, ?_⟩
      simp [arity]

/-- Conservative extension, selecting an input on mixed sorts. -/
noncomputable def extend (f : Op3 D) (a b c : Tagged D) : Tagged D := by
  classical
  exact if hab : b.1 = a.1 then
    if hac : c.1 = a.1 then ⟨a.1, f a.1 a.2 (hab ▸ b.2) (hac ▸ c.2)⟩ else a
  else if c.1 = b.1 then b else a

@[simp] theorem extend_same (f : Op3 D) (s : S) (a b c : D s) :
    extend f ⟨s,a⟩ ⟨s,b⟩ ⟨s,c⟩ = ⟨s,f s a b c⟩ := by
  simp [extend]

theorem extend_conservative {f : Op3 D} (hf : Conservative f) (a b c : Tagged D) :
    extend f a b c = a ∨ extend f a b c = b ∨ extend f a b c = c := by
  classical
  rcases a with ⟨s,a⟩; rcases b with ⟨t,b⟩; rcases c with ⟨u,c⟩
  by_cases h : t = s
  · subst t
    by_cases h' : u = s
    · subst u
      simp only [extend_same, Sigma.mk.inj_iff, heq_eq_eq, true_and]
      exact hf s a b c
    · simp [extend, h']
  · by_cases h' : u = t <;> simp [extend, h, h']

/-- Ternary WNU in the one-sorted domain. -/
def WNU3 {A : Type i} (f : A → A → A → A) : Prop :=
  ∀ a b, f a a a = a ∧ f a a b = f a b a ∧ f a b a = f b a a

theorem extend_wnu {f : Op3 D} (hf : WNU f) : WNU3 (extend f) := by
  classical
  rintro ⟨s,a⟩ ⟨t,b⟩
  by_cases h : t = s
  · subst t
    obtain ⟨h0,h1,h2⟩ := hf s a b
    simp only [extend_same, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    exact ⟨h0,h1,h2⟩
  · have h' : s ≠ t := Ne.symm h
    simp [extend, h, h', (hf s a a).1]

/-- Convert a curried ternary operation to Frontier's indexed operation. -/
def indexed {A : Type i} (f : A → A → A → A) (a : Fin 3 → A) : A := f (a 0) (a 1) (a 2)

theorem extend_polymorphism (T : Table.{u,v,w,z} S D) [∀ r, Fintype (T.Position r)]
    {f : Op3 D} (hf : Preserves T f) :
    CSP.HasPolymorphism (arity T) (sem T) (indexed (extend f)) := by
  intro R
  rw [relation_eq]
  intro a ha
  cases R with
  | inl r =>
    have hx : ∀ k, ∃ x, T.holds r x ∧ pack T r x = a k := ha
    choose x hx he using hx
    refine ⟨fun p => f (T.sort r p) (x 0 p) (x 1 p) (x 2 p), hf r _ _ _ (hx 0) (hx 1) (hx 2), ?_⟩
    funext k
    change pack T r (fun p => f (T.sort r p) (x 0 p) (x 1 p) (x 2 p)) k =
      extend f (a 0 k) (a 1 k) (a 2 k)
    rw [← he 0, ← he 1, ← he 2]
    simp [pack]
  | inr s =>
    have hx : ∀ k, ∃ x : D s, (fun _ : Fin 1 => (⟨s,x⟩ : Tagged D)) = a k := ha
    choose x he using hx
    refine ⟨f s (x 0) (x 1) (x 2), ?_⟩
    funext k
    change (⟨s,f s (x 0) (x 1) (x 2)⟩ : Tagged D) = extend f (a 0 k) (a 1 k) (a 2 k)
    rw [← he 0, ← he 1, ← he 2]
    simp

/-- Forget a tag only after checking that it is the requested sort. -/
def untag (a : Tagged D) {s : S} (h : a.1 = s) : D s := h ▸ a.2

@[simp] theorem tag_untag (a : Tagged D) {s : S} (h : a.1 = s) :
    (⟨s, untag a h⟩ : Tagged D) = a := by
  cases a
  cases h
  rfl

/-- Preservation of unary tags is an actual consequence of the standard polymorphism
condition, for arbitrary operation arity. -/
def TagPreserving {J : Type i} (g : (J → Tagged D) → Tagged D) : Prop :=
  ∀ s (x : J → D s), (g (fun k => ⟨s,x k⟩)).1 = s

theorem tag_preserving (T : Table.{u,v,w,z} S D) [∀ r, Fintype (T.Position r)]
    {J : Type i} {g : (J → Tagged D) → Tagged D}
    (hg : CSP.HasPolymorphism (arity T) (sem T) g) : TagPreserving g := by
  intro s x
  have h := hg (.inr s)
  rw [relation_eq] at h
  let a : J → Fin 1 → Tagged D := fun k _ => ⟨s,x k⟩
  have ha : ∀ k, a k ∈ relSet T (.inr s) := fun k => ⟨x k,rfl⟩
  obtain ⟨d,hd⟩ := h a ha
  have he := congrFun hd 0
  change (⟨s,d⟩ : Tagged D) = g (fun k => ⟨s,x k⟩) at he
  exact (congrArg Sigma.fst he).symm

def restrictOp {J : Type i} (g : (J → Tagged D) → Tagged D) (h : TagPreserving g)
    (s : S) (x : J → D s) : D s := untag (g (fun k => ⟨s,x k⟩)) (h s x)

@[simp] theorem tag_restrictOp {J : Type i} (g : (J → Tagged D) → Tagged D)
    (h : TagPreserving g) (s : S) (x : J → D s) :
    (⟨s, restrictOp g h s x⟩ : Tagged D) = g (fun k => ⟨s,x k⟩) :=
  tag_untag _ _

/-- Restrict any standard polymorphism, including term operations, to its actual sorts. -/
theorem restrict_preserves (T : Table.{u,v,w,z} S D) [∀ r, Fintype (T.Position r)]
    {J : Type i} {g : (J → Tagged D) → Tagged D}
    (hg : CSP.HasPolymorphism (arity T) (sem T) g)
    (r : T.Relation) (a : J → ∀ p : T.Position r, D (T.sort r p))
    (ha : ∀ k, T.holds r (a k)) :
    T.holds r (fun p => restrictOp g (tag_preserving T hg) (T.sort r p) (fun k => a k p)) := by
  have h := hg (.inl r)
  rw [relation_eq] at h
  have hm := h (fun k => pack T r (a k)) (fun k => ⟨a k, ha k, rfl⟩)
  apply (relSet_original_iff T r _).mp
  convert hm using 1
  funext k
  simp [pack]

/-- Explicit three arguments, including repeated arguments. -/
def triple {A : Type i} (a b c : A) (k : Fin 3) : A :=
  if k = 0 then a else if k = 1 then b else c

@[simp] theorem triple_zero {A : Type i} (a b c : A) : triple a b c 0 = a := by simp [triple]
@[simp] theorem triple_one {A : Type i} (a b c : A) : triple a b c 1 = b := by simp [triple]
@[simp] theorem triple_two {A : Type i} (a b c : A) : triple a b c 2 = c := by simp [triple]

def restrict3 (g : Tagged D → Tagged D → Tagged D → Tagged D) (h : TagPreserving (indexed g)) : Op3 D :=
  fun s a b c => restrictOp (indexed g) h s (triple a b c)

@[simp] theorem tag_restrict3 (g : Tagged D → Tagged D → Tagged D → Tagged D)
    (h : TagPreserving (indexed g)) (s : S) (a b c : D s) :
    (⟨s,restrict3 g h s a b c⟩ : Tagged D) = g ⟨s,a⟩ ⟨s,b⟩ ⟨s,c⟩ := by
  simp [restrict3,indexed]

theorem restrict3_conservative {g : Tagged D → Tagged D → Tagged D → Tagged D}
    (h : TagPreserving (indexed g))
    (hc : ∀ a b c, g a b c = a ∨ g a b c = b ∨ g a b c = c) : Conservative (restrict3 g h) := by
  intro s a b c
  have he := hc ⟨s,a⟩ ⟨s,b⟩ ⟨s,c⟩
  rw [← tag_restrict3 g h] at he
  simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using he

theorem restrict3_wnu {g : Tagged D → Tagged D → Tagged D → Tagged D}
    (h : TagPreserving (indexed g)) (hw : WNU3 g) : WNU (restrict3 g h) := by
  intro s a b
  have ⟨h0,h1,h2⟩ := hw (⟨s,a⟩ : Tagged D) ⟨s,b⟩
  rw [← tag_restrict3 g h] at h0 h1 h2
  rw [← tag_restrict3 g h] at h1 h2
  simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using And.intro h0 (And.intro h1 h2)

theorem restrict3_preserves (T : Table.{u,v,w,z} S D) [∀ r, Fintype (T.Position r)]
    {g : Tagged D → Tagged D → Tagged D → Tagged D}
    (hg : CSP.HasPolymorphism (arity T) (sem T) (indexed g)) :
    Preserves T (restrict3 g (tag_preserving T hg)) := by
  intro r x y z hx hy hz
  have h := hg (.inl r)
  rw [relation_eq] at h
  let a : Fin 3 → Fin (arity T (.inl r)) → Tagged D :=
    triple (pack T r x) (pack T r y) (pack T r z)
  have ha : ∀ k, a k ∈ relSet T (.inl r) := by
    intro k
    unfold a triple
    split
    · exact ⟨x,hx,rfl⟩
    · split
      · exact ⟨y,hy,rfl⟩
      · exact ⟨z,hz,rfl⟩
  have hm := h a ha
  apply (relSet_original_iff T r _).mp
  convert hm using 1
  funext k
  simp [pack,a,indexed]

/-- Exact correspondence for the conservative WNU property of the table. -/
theorem conservative_wnu_iff (T : Table.{u,v,w,z} S D) [∀ r, Fintype (T.Position r)] :
    (∃ p : Poly T, WNU p.op) ↔
      ∃ g : Tagged D → Tagged D → Tagged D → Tagged D,
        (∀ a b c, g a b c = a ∨ g a b c = b ∨ g a b c = c) ∧
        WNU3 g ∧ CSP.HasPolymorphism (arity T) (sem T) (indexed g) := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨extend p.op, extend_conservative p.conservative, extend_wnu hp,
      extend_polymorphism T p.preserves⟩
  · rintro ⟨g,hc,hw,hg⟩
    let h := tag_preserving T hg
    exact ⟨⟨restrict3 g h, restrict3_conservative h hc, restrict3_preserves T hg⟩,
      restrict3_wnu h hw⟩


section Instances

variable (T : Table.{u,v,w,z} S D) [∀ r, Fintype (T.Position r)]
variable {V : S → Type i} {A : Type j}

abbrev TypedConstraint (V : S → Type i) := Σ r : T.Relation, ∀ p : T.Position r, V (T.sort r p)

/-- Satisfaction in the original sorted table. All declared variables must be assigned. -/
def TypedSat (cs : List (TypedConstraint T V)) : Prop :=
  ∃ σ : ∀ s, V s → D s, ∀ c ∈ cs, T.holds c.1 (fun p => σ (T.sort c.1 p) (c.2 p))

noncomputable def originalConstraint (code : Tagged V → A) (c : TypedConstraint T V) :
    Constraint (Rel T) A := ⟨.inl c.1, List.ofFn (code ∘ pack T c.1 c.2)⟩

def guard (code : Tagged V → A) (a : Tagged V) : Constraint (Rel T) A := ⟨.inr a.1, [code a]⟩

/-- Each declared variable gets its sort guard, even when it occurs in no relation. -/
noncomputable def translate (code : Tagged V → A) (vs : List (Tagged V)) (cs : List (TypedConstraint T V)) :
    CSP (Rel T) A := vs.map (guard T code) ++ cs.map (originalConstraint T code)

theorem translate_wellFormed (code : Tagged V → A) (vs : List (Tagged V)) (cs : List (TypedConstraint T V)) :
    (translate T code vs cs).WellFormed (arity T) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    simp [guard,arity]
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    simp [originalConstraint]

theorem translate_length (code : Tagged V → A) (vs : List (Tagged V)) (cs : List (TypedConstraint T V)) :
    (translate T code vs cs).length = vs.length + cs.length := by
  simp [translate]

theorem translate_scope_length (code : Tagged V → A) (vs : List (Tagged V)) (cs : List (TypedConstraint T V)) :
    ∀ c ∈ translate T code vs cs, c.scope.length = arity T c.rel :=
  translate_wellFormed T code vs cs

/-- A translated constraint evaluates exactly as the original typed relation. -/
theorem original_eval (code : Tagged V → A) (τ : A → Tagged D) (σ : ∀ s, V s → D s)
    (hσ : ∀ s a, τ (code ⟨s,a⟩) = ⟨s,σ s a⟩) (c : TypedConstraint T V) :
    (originalConstraint T code c).eval (sem T) τ = true ↔
      T.holds c.1 (fun p => σ (T.sort c.1 p) (c.2 p)) := by
  change sem T (.inl c.1) (List.map τ (List.ofFn (code ∘ pack T c.1 c.2))) = true ↔ _
  rw [List.map_ofFn]
  have he : τ ∘ (code ∘ pack T c.1 c.2) = pack T c.1 (fun p => σ (T.sort c.1 p) (c.2 p)) := by
    funext k
    exact hσ _ _
  rw [he]
  change pack T c.1 (fun p => σ (T.sort c.1 p) (c.2 p)) ∈ CSP.relation (arity T) (sem T) (.inl c.1) ↔ _
  rw [relation_eq, relSet_original_iff]

theorem guard_eval (code : Tagged V → A) (τ : A → Tagged D) (a : Tagged V) :
    (guard T code a).eval (sem T) τ = true ↔ (τ (code a)).1 = a.1 :=
  sem_guard_iff T a.1 (τ (code a))

/-- Read a satisfying standard assignment as a genuine sorted assignment. -/
theorem translate_sound (code : Tagged V → A) (vs : List (Tagged V))
    (cover : ∀ a, a ∈ vs) (cs : List (TypedConstraint T V)) :
    (translate T code vs cs).Satisfiable (sem T) → TypedSat T cs := by
  rintro ⟨τ,hτ⟩
  have h := List.all_eq_true.mp hτ
  have htag (a : Tagged V) : (τ (code a)).1 = a.1 := by
    apply (guard_eval T code τ a).mp
    apply h
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨a,cover a,rfl⟩
  let σ : ∀ s, V s → D s := fun s a => untag (τ (code ⟨s,a⟩)) (htag ⟨s,a⟩)
  have hσ (s : S) (a : V s) : τ (code ⟨s,a⟩) = ⟨s,σ s a⟩ := (tag_untag _ _).symm
  refine ⟨σ, ?_⟩
  intro c hc
  apply (original_eval T code τ σ hσ c).mp
  apply h
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨c,hc,rfl⟩

/-- Forward direction for injective codes. Values outside the declared variables may be
filled with any element of the tagged domain. -/
theorem translate_complete [Nonempty (Tagged D)] (code : Tagged V ↪ A) (vs : List (Tagged V))
    (cs : List (TypedConstraint T V)) :
    TypedSat T cs → (translate T code vs cs).Satisfiable (sem T) := by
  classical
  rintro ⟨σ,hσ⟩
  let τ : A → Tagged D := Function.extend code (fun a => ⟨a.1,σ a.1 a.2⟩)
    (fun _ => Classical.choice (inferInstance : Nonempty (Tagged D)))
  have hτ (s : S) (a : V s) : τ (code ⟨s,a⟩) = ⟨s,σ s a⟩ :=
    code.injective.extend_apply _ _ _
  refine ⟨τ, List.all_eq_true.mpr ?_⟩
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨⟨s,a⟩,_,rfl⟩ := List.mem_map.mp hc
    exact (guard_eval T code τ ⟨s,a⟩).mpr (congrArg Sigma.fst (hτ s a))
  · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
    exact (original_eval T code τ σ hτ c).mpr (hσ c hc')

theorem translate_sat_iff [Nonempty (Tagged D)] (code : Tagged V ↪ A) (vs : List (Tagged V))
    (cover : ∀ a, a ∈ vs) (cs : List (TypedConstraint T V)) :
    ((translate T code vs cs).WellFormed (arity T) ∧ (translate T code vs cs).Satisfiable (sem T)) ↔
      TypedSat T cs := by
  constructor
  · exact fun h => translate_sound T code vs cover cs h.2
  · exact fun h => ⟨translate_wellFormed T code vs cs, translate_complete T code vs cs h⟩

/-- In particular, standard CSP instances on natural-number labels suffice. -/
noncomputable def natCode [Fintype (Tagged V)] : Tagged V ↪ Nat :=
  (Fintype.equivFin (Tagged V)).toEmbedding.trans Fin.valEmbedding

noncomputable def allVars [Fintype (Tagged V)] : List (Tagged V) :=
  (Finset.univ : Finset (Tagged V)).toList

theorem allVars_cover [Fintype (Tagged V)] (a : Tagged V) : a ∈ (allVars : List (Tagged V)) := by
  classical
  simp [allVars]

noncomputable def compile [Fintype (Tagged V)] (cs : List (TypedConstraint T V)) : CSP (Rel T) Nat :=
  translate T natCode allVars cs

theorem compile_correct [Fintype (Tagged V)] [Nonempty (Tagged D)] (cs : List (TypedConstraint T V)) :
    ((compile T cs).WellFormed (arity T) ∧ (compile T cs).Satisfiable (sem T)) ↔ TypedSat T cs :=
  translate_sat_iff T natCode allVars allVars_cover cs

theorem compile_length [Fintype (Tagged V)] (cs : List (TypedConstraint T V)) :
    (compile T cs).length = (allVars : List (Tagged V)).length + cs.length :=
  translate_length T natCode allVars cs

end Instances

section Native

open Cslib.Encoding

variable {S : Type} {D : S → Type v}
variable (T : Table.{0,v,0,z} S D) [∀ r, Fintype (T.Position r)]

/-- The decision problem is Frontier's exact-arity CSP, not a second notion of complexity. -/
noncomputable abbrev problem : Set (CSP (Rel T) Nat) := ExactCSPSAT (Tagged D) (arity T) (sem T)

noncomputable def relationEncoding [Fintype (Rel T)] : Rel T ↪ List Bool :=
  ((Fintype.equivFin (Rel T)).toEmbedding.trans Fin.valEmbedding).trans encNat

theorem compile_mem_problem {V : S → Type i} [Fintype (Tagged V)] [Nonempty (Tagged D)]
    (cs : List (TypedConstraint T V)) : compile T cs ∈ problem T ↔ TypedSat T cs :=
  compile_correct T cs

/-- Native NP membership for the standard finite leaf-table problem. No WNU or tractability
assumption is needed. The fixed relation alphabet may contain nullary and empty relations. -/
theorem problem_mem_NP [Finite (Tagged D)] [Finite (Rel T)] (encRel : Rel T ↪ List Bool) :
    problem T ∈ NP (encCSP encRel encNat) := FinCSP.exactCSPSAT_mem_NP encRel (arity T) (sem T)

theorem finite_problem_mem_NP [Fintype S] [∀ s, Fintype (D s)] [Fintype T.Relation] :
    problem T ∈ NP (encCSP (relationEncoding T) encNat) :=
  problem_mem_NP T (relationEncoding T)

/-- The previous typed pair-combination theorem produces a native conservative WNU
polymorphism of the finite tagged template. This is the exact premise for a finite-domain
tractability theorem, not itself a complexity-class assertion. -/
theorem standard_wnu_of_pairs [Fintype S] [∀ s, Fintype (D s)]
    (h : ∀ s (a b : D s), a ≠ b → ∃ p : Poly T, CyclicOn p.op s a b) :
    ∃ g : Tagged D → Tagged D → Tagged D → Tagged D,
      (∀ a b c, g a b c = a ∨ g a b c = b ∨ g a b c = c) ∧
      WNU3 g ∧ CSP.HasPolymorphism (arity T) (sem T) (indexed g) :=
  (conservative_wnu_iff T).mp (common_wnu h)

end Native

end NspFormalization.StandardLeafTable
