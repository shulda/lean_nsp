import NspFormalization.StandardIndexedCertificate
import NspFormalization.HierarchicalIndexTable

namespace NspFormalization.StandardIndexedTableReadout

open StandardIndexEncoding
open StandardIndexedCertificate (Decor Rel Mask RawDomain tag eqPat tripleDecor Coherent)
open Cslib.Logic.PL Cslib.Complexity

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X} {d : Nat}

section Coherence

/-- All weak orders of three positions can be checked using at most three labels. -/
def coherentAt (left middle right : Ordering) : Bool :=
  decide (∃ x y z : Fin 3, StandardIndexEncoding.cmp x.val y.val = left ∧
    StandardIndexEncoding.cmp y.val z.val = middle ∧ StandardIndexEncoding.cmp x.val z.val = right)

/-- Coherence of the three patterns is independent at each coordinate. -/
def coherent (p : Decor d) : Bool :=
  (List.finRange d).all fun k => coherentAt (p.1 k) (p.2.1 k) (p.2.2 k)

private theorem level_cmp (x y z : Nat) :
    StandardIndexEncoding.cmp (HierarchicalIndexTable.level x y z).val (HierarchicalIndexTable.level y x z).val =
      StandardIndexEncoding.cmp x y :=
  HierarchicalIndexTable.level_cmp x y z

private theorem finite_cmp (a b c : Nat) :
    coherentAt (StandardIndexEncoding.cmp a b) (StandardIndexEncoding.cmp b c) (StandardIndexEncoding.cmp a c) = true := by
  let lev := HierarchicalIndexTable.level
  have swap := HierarchicalIndexTable.level_swap
  apply decide_eq_true
  refine ⟨lev a b c,lev b a c,lev c a b,level_cmp a b c,?_,?_⟩
  · rw [show lev b a c = lev b c a from swap b a c,
      show lev c a b = lev c b a from swap c a b]
    exact level_cmp b c a
  · rw [show lev a b c = lev a c b from swap a b c]
    exact level_cmp a c b

theorem coherent_iff (p : Decor d) : coherent p = true ↔ Coherent p := by
  simp only [coherent,List.all_eq_true,List.mem_finRange,true_implies]
  constructor
  · intro h
    have choices (k : Fin d) : ∃ x y z : Fin 3,
        StandardIndexEncoding.cmp x.val y.val = p.1 k ∧ StandardIndexEncoding.cmp y.val z.val = p.2.1 k ∧ StandardIndexEncoding.cmp x.val z.val = p.2.2 k :=
      of_decide_eq_true (h k)
    choose x y z hx hy hz using choices
    refine ⟨List.ofFn (fun k => (x k).val), List.ofFn (fun k => (y k).val),
      List.ofFn (fun k => (z k).val),?_⟩
    apply Prod.ext
    · funext k
      simpa [tripleDecor,compareIndices,k.isLt] using hx k
    · apply Prod.ext
      · funext k
        simpa [tripleDecor,compareIndices,k.isLt] using hy k
      · funext k
        simpa [tripleDecor,compareIndices,k.isLt] using hz k
  · rintro ⟨a,b,c,rfl⟩ k
    exact finite_cmp (a.getD k.val 0) (b.getD k.val 0) (c.getD k.val 0)

end Coherence

/-- All geometric tests made by the decorated finite leaf. -/
structure Data (A : Palette.{0, v, 0} S X) (d : Nat) where
  realized : (s t : S) → A.Colour s t → Bool
  mask : (s t : S) → Pattern d → A.Colour s t → Bool
  triangle : (s t u : S) → A.Colour s t → A.Colour t u → A.Colour s u → Bool

/-- Describe when a readout agrees with the actual template and mask. -/
structure Exact (B : Data A d) (M : Mask A d) : Prop where
  realized : ∀ s t c, B.realized s t c = true ↔ ∃ x : X s, ∃ y : X t, A.colour s t x y = c
  mask : ∀ s t p c, B.mask s t p c = true ↔ M s t p c
  triangle : ∀ s t u p q r, B.triangle s t u p q r = true ↔ Triangle A s t u p q r

/-- The diagonal triangle lookup also gives all realized-colour flags. -/
def fromTriangles
    (mask : (s t : S) → Pattern d → A.Colour s t → Bool)
    (triangle : (s t u : S) → A.Colour s t → A.Colour t u → A.Colour s u → Bool) : Data A d :=
  ⟨fun s t c => triangle s t t c (A.identity t) c, mask, triangle⟩

theorem fromTriangles_exact (M : Mask A d)
    (mask : (s t : S) → Pattern d → A.Colour s t → Bool)
    (triangle : (s t u : S) → A.Colour s t → A.Colour t u → A.Colour s u → Bool)
    (hMask : ∀ s t p c, mask s t p c = true ↔ M s t p c)
    (hTriangle : ∀ s t u p q r, triangle s t u p q r = true ↔ Triangle A s t u p q r) :
    Exact (fromTriangles mask triangle) M := by
  refine ⟨?_,hMask,hTriangle⟩
  intro s t c
  change triangle s t t c (A.identity t) c = true ↔
    ∃ x : X s, ∃ y : X t, A.colour s t x y = c
  rw [hTriangle]
  constructor
  · rintro ⟨x,y,z,hxy,_,_⟩
    exact ⟨x,y,hxy⟩
  · rintro ⟨x,y,hxy⟩
    exact ⟨x,y,y,hxy,(A.identity_iff t y y).mpr rfl,hxy⟩

/-- Dummy and all admitted decorated colours are the finite leaf's domain. -/
def admits (B : Data A d) : RawDomain A d → Bool
  | none => true
  | some ⟨s,t,p,c⟩ => B.mask s t p c && B.realized s t c

theorem admits_iff (B : Data A d) (M : Mask A d) (h : Exact B M) (z : RawDomain A d) :
    admits B z = true ↔ StandardIndexedCertificate.IsAllowed M z := by
  cases z with
  | none => simp [admits,StandardIndexedCertificate.IsAllowed]
  | some tuple =>
    obtain ⟨s,t,p,c⟩ := tuple
    simp only [admits,Bool.and_eq_true,h.mask,h.realized,
      StandardIndexedCertificate.IsAllowed,StandardIndexedCertificate.Allowed]

abbrev Domain (B : Data A d) := {z : RawDomain A d // admits B z = true}

/-- Enumerate every vector of comparison letters, including the empty vector. -/
def patterns : (d : Nat) → List (Pattern d)
  | 0 => [Fin.elim0]
  | d + 1 => ([.lt,.eq,.gt] : List Ordering).flatMap fun c =>
    (patterns d).map fun p => Fin.cases c p

theorem mem_patterns : ∀ {d : Nat} (p : Pattern d), p ∈ patterns d := by
  intro d
  induction d with
  | zero =>
    intro p
    have h : p = Fin.elim0 := funext (fun k => Fin.elim0 k)
    simp [patterns,h]
  | succ d ih =>
    intro p
    have hhead : p 0 ∈ ([.lt,.eq,.gt] : List Ordering) := by cases p 0 <;> simp
    have htail := ih (fun i : Fin d => p i.succ)
    have h : Fin.cases (p 0) (fun i : Fin d => p i.succ) = p := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    exact List.mem_flatMap.mpr ⟨p 0,hhead,List.mem_map.mpr ⟨_,htail,h⟩⟩

/-- List all possible decorated colours before applying the readout mask. -/
def rawValues (sorts : List S) (C : PaletteEnumeration A) (d : Nat) : List (RawDomain A d) :=
  none :: (sorts.flatMap fun s => sorts.flatMap fun t =>
    (patterns d).flatMap fun p => (C.colours s t).map fun c => tag s t p c)

theorem mem_rawValues (sorts : List S) (C : PaletteEnumeration A)
    (hs : ∀ s, s ∈ sorts) (z : RawDomain A d) : z ∈ rawValues sorts C d := by
  cases z with
  | none => exact List.mem_cons_self
  | some z =>
    obtain ⟨s,t,p,c⟩ := z
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨s,hs s,List.mem_flatMap.mpr
      ⟨t,hs t,List.mem_flatMap.mpr ⟨p,mem_patterns p,List.mem_map.mpr ⟨c,C.covers s t c,rfl⟩⟩⟩⟩)

def values (B : Data A d) (sorts : List S) (C : PaletteEnumeration A) : List (Domain B) :=
  (rawValues sorts C d).filterMap fun z =>
    if h : admits B z = true then some ⟨z,h⟩ else none

theorem mem_values (B : Data A d) (sorts : List S) (C : PaletteEnumeration A)
    (hs : ∀ s, s ∈ sorts) (z : Domain B) : z ∈ values B sorts C := by
  exact List.mem_filterMap.mpr ⟨z.val,mem_rawValues sorts C hs z.val,by simp [z.property]⟩

private def rawDecidableEq [DecidableEq S] [∀ s t, DecidableEq (A.Colour s t)] :
    DecidableEq (RawDomain A d) := by
  letI : DecidableEq (Pattern d) := fun p q =>
    decidable_of_iff (∀ k, p k = q k) ⟨funext,fun h k => congrFun h k⟩
  infer_instance

@[instance_reducible]
def domainFintype [DecidableEq S] [∀ s t, DecidableEq (A.Colour s t)] (B : Data A d)
    (sorts : List S) (C : PaletteEnumeration A) (hs : ∀ s, s ∈ sorts) : Fintype (Domain B) := by
  letI : DecidableEq (RawDomain A d) := rawDecidableEq
  exact Fintype.ofList (values B sorts C) (mem_values B sorts C hs)

/-- All relation symbols are finite tables decorated by three patterns. -/
@[instance_reducible]
def relationFintype [Fintype S] [∀ s t, Fintype (A.Colour s t)]
    [∀ s t, DecidableEq (A.Colour s t)] : Fintype (Rel A d) :=
  inferInstanceAs (Fintype (StandardCertificate.Rel A × Decor d))

/-- The two domain presentations carry exactly the same decorated colours. -/
def domainEquiv (B : Data A d) (M : Mask A d) (h : Exact B M) :
    Domain B ≃ StandardIndexedCertificate.Domain M where
  toFun z := ⟨z.val,(admits_iff B M h z.val).mp z.property⟩
  invFun z := ⟨z.val,(admits_iff B M h z.val).mpr z.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

section Semantics

variable [DecidableEq S] [∀ s t, Fintype (A.Colour s t)] [∀ s t, DecidableEq (A.Colour s t)]

/-- Evaluate leaf relations using the finite signature and the Boolean readout. -/
def rawSem (B : Data A d) (r : Rel A d) (xs : List (RawDomain A d)) : Bool := by
  letI : DecidableEq (RawDomain A d) := rawDecidableEq
  exact match r.1, xs with
  | .inl ⟨s,t,L⟩, [x] => decide (∃ c : A.Colour s t, x = tag s t r.2.1 c ∧ L c = true)
  | .inr (.inl s), [x] => decide (x = tag s s (eqPat d) (A.identity s))
  | .inr (.inr (.inl (s,t))), [x,y] => decide (∃ c : A.Colour s t, x = tag s t r.2.1 c ∧
      y = tag t s (fun k => (r.2.1 k).swap) (A.converse s t c))
  | .inr (.inr (.inr (.inl (s,t,u)))), [x,y,z] => coherent r.2 &&
      decide (∃ (p : A.Colour s t) (q : A.Colour t u) (c : A.Colour s u),
        x = tag s t r.2.1 p ∧ y = tag t u r.2.2.1 q ∧ z = tag s u r.2.2.2 c ∧
        B.triangle s t u p q c = true)
  | _, _ => false

def sem (B : Data A d) (r : Rel A d) (xs : List (Domain B)) : Bool :=
  rawSem B r (xs.map Subtype.val)

theorem rawSem_iff (B : Data A d) (M : Mask A d) (h : Exact B M) (r : Rel A d)
    (xs : List (StandardIndexedCertificate.Domain M)) :
    rawSem B r (xs.map Subtype.val) = true ↔ StandardIndexedCertificate.Holds M r xs := by
  obtain ⟨r,p⟩ := r
  rcases r with ⟨s,t,L⟩ | (s | (⟨s,t⟩ | (⟨s,t,u⟩ | r))) <;>
    rcases xs with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,ws⟩⟩⟩⟩ <;>
    simp only [rawSem,StandardIndexedCertificate.Holds,List.map_cons,List.map_nil,
      decide_eq_true_eq,Bool.false_eq_true,Bool.and_eq_true,coherent_iff,iff_self]
  constructor
  · rintro ⟨hc,p,q,r,hp,hq,hr,ht⟩
    obtain ⟨a,b,c,ha,hb,hd⟩ := (h.triangle s t u p q r).mp ht
    exact ⟨hc,a,b,c,hp.trans (congrArg _ ha.symm),hq.trans (congrArg _ hb.symm),
      hr.trans (congrArg _ hd.symm)⟩
  · rintro ⟨hc,a,b,c,ha,hb,hd⟩
    exact ⟨hc,_,_,_,ha,hb,hd,(h.triangle _ _ _ _ _ _).mpr ⟨a,b,c,rfl,rfl,rfl⟩⟩

theorem sem_toNative (B : Data A d) (M : Mask A d) (h : Exact B M) (r : Rel A d)
    (xs : List (Domain B)) :
    sem B r xs = StandardIndexedCertificate.sem M r (xs.map (domainEquiv B M h)) := by
  apply Bool.eq_iff_iff.mpr
  rw [StandardIndexedCertificate.sem_iff]
  simpa only [sem,List.map_map,Function.comp_def,domainEquiv,Equiv.coe_fn_mk] using
    (rawSem_iff B M h r (xs.map (domainEquiv B M h)))

theorem eval_toNative (B : Data A d) (M : Mask A d) (h : Exact B M)
    {V : Type} (F : CSP (Rel A d) V) (f : V → Domain B) :
    F.eval (sem B) f =
      F.eval (StandardIndexedCertificate.sem M) (fun v => domainEquiv B M h (f v)) := by
  have he (c : Constraint (Rel A d) V) :
      c.eval (sem B) f =
        c.eval (StandardIndexedCertificate.sem M) (fun v => domainEquiv B M h (f v)) := by
    simpa only [Constraint.eval,List.map_map,Function.comp_def] using
      sem_toNative B M h c.rel (c.scope.map f)
  exact congrArg (fun test => F.all test) (funext he)

/-- A conservative WNU on the actual finite leaf also acts on the effective domain. -/
theorem wnu_of_native (B : Data A d) (M : Mask A d) (h : Exact B M)
    (f : StandardIndexedCertificate.Domain M → StandardIndexedCertificate.Domain M →
      StandardIndexedCertificate.Domain M → StandardIndexedCertificate.Domain M)
    (hf : ∀ a b c, f a b c = a ∨ f a b c = b ∨ f a b c = c)
    (hw : StandardLeafTable.WNU3 f)
    (hp : CSP.HasPolymorphism StandardIndexedCertificate.arity (StandardIndexedCertificate.sem M)
      (StandardLeafTable.indexed f)) :
    ∃ g : Domain B → Domain B → Domain B → Domain B,
      (∀ a b c, g a b c = a ∨ g a b c = b ∨ g a b c = c) ∧
      StandardLeafTable.WNU3 g ∧
      CSP.HasPolymorphism StandardIndexedCertificate.arity (sem B) (StandardLeafTable.indexed g) := by
  let e := domainEquiv B M h
  let g (a b c : Domain B) := e.symm (f (e a) (e b) (e c))
  refine ⟨g,?_,?_,?_⟩
  · intro a b c
    rcases hf (e a) (e b) (e c) with h₁ | h₂ | h₃
    · exact Or.inl (by simp [g,h₁])
    · exact Or.inr (Or.inl (by simp [g,h₂]))
    · exact Or.inr (Or.inr (by simp [g,h₃]))
  · intro a b
    obtain ⟨h₁,h₂,h₃⟩ := hw (e a) (e b)
    simp [g,h₁,h₂,h₃]
  · intro r a ha
    have hr (i : Fin 3) :
        StandardIndexedCertificate.sem M r (List.ofFn (fun j => e (a i j))) = true := by
      simpa only [e,List.map_ofFn,Function.comp_def] using
        (sem_toNative B M h r (List.ofFn (a i))).symm.trans (ha i)
    have ht := sem_toNative B M h r (List.ofFn (fun j => StandardLeafTable.indexed g (fun i => a i j)))
    rw [List.map_ofFn] at ht
    refine ht.trans ?_
    simpa [e,g,StandardLeafTable.indexed,Function.comp_def] using hp r (fun i j => e (a i j)) hr

theorem target_eq (B : Data A d) (M : Mask A d) (h : Exact B M) :
    ExactCSPSAT (Domain B) StandardIndexedCertificate.arity (sem B) =
      StandardIndexedCertificate.target M := by
  ext F
  simp only [StandardIndexedCertificate.target,ExactCSPSAT.mem_iff]
  constructor
  · rintro ⟨hw,f,hf⟩
    exact ⟨hw,fun v => domainEquiv B M h (f v),(eval_toNative B M h F f).symm.trans hf⟩
  · rintro ⟨hw,g,hg⟩
    let f := fun v => (domainEquiv B M h).symm (g v)
    refine ⟨hw,f,?_⟩
    rw [eval_toNative B M h]
    simpa [f] using hg

/-- An exact readout can replace the geometric target without changing the compiler. -/
theorem compile_correct [Finite S] (B : Data A d) (M : Mask A d) (h : Exact B M)
    (hasPoint : Bool) (hPoint : hasPoint = true ↔ Nonempty (Sigma X))
    (hn : ∀ J : S → Type v, TriangleNormal A J) (F : Input A) :
    StandardIndexedCertificate.compile d hasPoint F ∈
      ExactCSPSAT (Domain B) StandardIndexedCertificate.arity (sem B) ↔
      F ∈ StandardIndexedCertificate.problem M := by
  rw [target_eq B M h]
  exact StandardIndexedCertificate.compile_correct M hasPoint hPoint hn F


/-- The same polynomial-time compiler targets the finite readout CSP. -/
theorem polyTimeReducible [Finite S] (B : Data A d) (M : Mask A d) (h : Exact B M)
    (hasPoint : Bool) (hPoint : hasPoint = true ↔ Nonempty (Sigma X))
    (hn : ∀ J : S → Type v, TriangleNormal A J) :
    PolyTimeReducible (encInput A) (StandardIndexedCertificate.encoding A d)
      (StandardIndexedCertificate.problem M)
      (ExactCSPSAT (Domain B) StandardIndexedCertificate.arity (sem B)) :=
  ⟨StandardIndexedCertificate.compile d hasPoint,StandardIndexedCertificate.compile_time d hasPoint,
    fun F => (compile_correct B M h hasPoint hPoint hn F).symm⟩

end Semantics

end NspFormalization.StandardIndexedTableReadout
