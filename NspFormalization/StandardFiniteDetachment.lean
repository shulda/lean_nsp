import NspFormalization.StandardCertificateTime
import NspFormalization.StandardNonhard

namespace NspFormalization.StandardFiniteDetachment

open Cslib.Logic.PL Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime
open StandardNetwork (Atom Rel)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

abbrev Side (side : S → Bool) (b : Bool) := {s : S // side s = b}

def palette (A : Palette S X) (side : S → Bool) (b : Bool) :
    Palette (Side side b) (fun s => X s.val) where
  Colour s t := A.Colour s.val t.val
  colour s t := A.colour s.val t.val
  identity s := A.identity s.val
  identity_iff s := A.identity_iff s.val
  converse s t := A.converse s.val t.val
  colour_converse s t := A.colour_converse s.val t.val

abbrev Input (A : Palette S X) := CSP (Rel A) Nat
abbrev InC (A : Palette S X) := Constraint (Rel A) Nat

/-- Independent assignments to typed names; consistency of sort tags is
    tested separately, including names shared between the two sides. -/
def LocalHolds (g : ∀ s, Nat → X s) : Atom A → Prop
  | .guard _ _ => True
  | .edge s t L n m => L (A.colour s t (g s n) (g t m)) = true

def LocalSat (as : List (Atom A)) : Prop :=
  ∃ g : ∀ s, Nat → X s, ∀ a ∈ as, LocalHolds g a

variable [DecidableEq S]

omit [DecidableEq S] in
theorem localSat_iff [∀ s, Nonempty (X s)] (as : List (Atom A)) :
    LocalSat as ↔ (StandardNetwork.decodeAtoms as).Sat := by
  classical
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨fun s x => g s x.down.val,?_⟩
    intro c hc
    change c ∈ as.attach.filterMap (StandardNetwork.binaryOf as) at hc
    obtain ⟨⟨a,ha⟩,_,he⟩ := List.mem_filterMap.mp hc
    cases a with
    | guard s n => simp [StandardNetwork.binaryOf] at he
    | edge s t L n m =>
      have h := Option.some.inj he
      subst c
      exact hg _ ha
  · rintro ⟨g,hg⟩
    let f (s : S) (n : Nat) : X s := if h : (s,n) ∈ StandardNetwork.tags as then
      g s (StandardNetwork.varOf as s n h) else Classical.choice inferInstance
    refine ⟨f,?_⟩
    intro a ha
    cases a with
    | guard s n => trivial
    | edge s t L n m =>
      have hl := StandardNetwork.mem_tags ha (p := (s,n)) (by simp [Atom.tags])
      have hr := StandardNetwork.mem_tags ha (p := (t,m)) (by simp [Atom.tags])
      let c : BinaryConstraint A (StandardNetwork.Var as) :=
        ⟨s,t,StandardNetwork.varOf as s n hl,StandardNetwork.varOf as t m hr,fun z => L z = true⟩
      have hc : c ∈ (StandardNetwork.decodeAtoms as).constraints := by
        exact List.mem_filterMap.mpr ⟨⟨.edge s t L n m,ha⟩,List.mem_attach _ _,rfl⟩
      simpa [LocalHolds,f,hl,hr,BinaryConstraint.Holds,c] using hg c hc

/-- Fixed finite recipes select either the full scope or one of its
    endpoints. Cross constraints keep both declarations, but no list. -/
inductive Selector where
  | all | left | right
  deriving DecidableEq

def select : Selector → List Nat → List Nat
  | .all, l => l
  | .left, l => [l.headD 0]
  | .right, l => [l.tail.headD 0]

def recipe (side : S → Bool) (b : Bool) : Rel A → List (Rel (palette A side b) × Selector)
  | .inl s => if hs : side s = b then [(.inl ⟨s,hs⟩,.all)] else []
  | .inr ⟨s,t,L⟩ =>
    if hs : side s = b then
      if ht : side t = b then [(.inr ⟨⟨s,hs⟩,⟨t,ht⟩,L⟩,.all)]
      else [(.inl ⟨s,hs⟩,.left)]
    else if ht : side t = b then [(.inl ⟨t,ht⟩,.right)] else []

def projectC (side : S → Bool) (b : Bool) (c : InC A) :
    List (InC (palette A side b)) :=
  (recipe side b c.rel).map fun p => ⟨p.1,select p.2 c.scope⟩

def project (side : S → Bool) (b : Bool) (F : Input A) : Input (palette A side b) :=
  F.flatMap (projectC side b)

/-- Atom-level readout used only in the semantic proof. -/
def projectAtom (side : S → Bool) (b : Bool) : Atom A → List (Atom (palette A side b))
  | .guard s n => if hs : side s = b then [.guard ⟨s,hs⟩ n] else []
  | .edge s t L n m =>
    if hs : side s = b then
      if ht : side t = b then [.edge ⟨s,hs⟩ ⟨t,ht⟩ L n m]
      else [.guard ⟨s,hs⟩ n]
    else if ht : side t = b then [.guard ⟨t,ht⟩ m] else []

omit [DecidableEq S] in
@[simp] theorem projectC_atom (side : S → Bool) (b : Bool) (a : Atom A) :
    projectC side b a.toConstraint = (projectAtom side b a).map Atom.toConstraint := by
  cases a with
  | guard s n => by_cases hs : side s = b <;>
      simp [projectC,recipe,projectAtom,Atom.toConstraint,select,hs]
  | edge s t L n m => by_cases hs : side s = b <;> by_cases ht : side t = b <;>
      simp [projectC,recipe,projectAtom,Atom.toConstraint,select,hs,ht]

omit [DecidableEq S] in
theorem project_eq (side : S → Bool) (b : Bool) (F : Input A)
    (hw : F.WellFormed (StandardNetwork.arity A)) :
    project side b F = ((StandardNetwork.atoms F).flatMap (projectAtom side b)).map Atom.toConstraint := by
  conv_lhs => rw [← StandardNetwork.atoms_roundtrip F hw]
  simp [project,List.flatMap_map,List.map_flatMap]

omit [DecidableEq S] in
theorem atoms_map (as : List (Atom A)) : StandardNetwork.atoms (as.map Atom.toConstraint) = as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [StandardNetwork.atoms,show (as.map Atom.toConstraint).filterMap Atom.parse = as from ih]

omit [DecidableEq S] in
theorem projected_tags (side : S → Bool) (b : Bool) (a : Atom A)
    (q : Atom (palette A side b)) (hq : q ∈ projectAtom side b a)
    (s : Side side b) (n : Nat) (hs : (s,n) ∈ q.tags) : (s.val,n) ∈ a.tags := by
  cases a with
  | guard t m =>
    by_cases h : side t = b
    · have he : q = Atom.guard ⟨t,h⟩ m := by simpa [projectAtom,h] using hq
      subst q
      simpa [Atom.tags] using congrArg (fun p : Side side b × Nat => (p.1.val,p.2)) (by simpa [Atom.tags] using hs : (s,n) = (⟨t,h⟩,m))
    · simp [projectAtom,h] at hq
  | edge t u L m k =>
    by_cases ht : side t = b <;> by_cases hu : side u = b <;>
      simp [projectAtom,ht,hu] at hq
    · subst q
      simp only [Atom.tags,List.mem_cons,List.mem_nil_iff,or_false] at hs ⊢
      rcases hs with he | he
      · exact Or.inl (congrArg (fun p : Side side b × Nat => (p.1.val,p.2)) he)
      · exact Or.inr (congrArg (fun p : Side side b × Nat => (p.1.val,p.2)) he)
    · subst q
      simp only [Atom.tags,List.mem_cons,List.mem_nil_iff,or_false]
      exact Or.inl (congrArg (fun p : Side side b × Nat => (p.1.val,p.2)) (show (s,n) = (⟨t,ht⟩,m) from by simpa [Atom.tags] using hs))
    · subst q
      simp only [Atom.tags,List.mem_cons,List.mem_nil_iff,or_false]
      exact Or.inr (congrArg (fun p : Side side b × Nat => (p.1.val,p.2)) (show (s,n) = (⟨u,hu⟩,k) from by simpa [Atom.tags] using hs))

omit [DecidableEq S] in
theorem projected_coherent (side : S → Bool) (b : Bool) (as : List (Atom A))
    (hc : StandardNetwork.Coherent as) :
    StandardNetwork.Coherent (as.flatMap (projectAtom side b)) := by
  intro s t n hs ht
  obtain ⟨q,hq,hqs⟩ := List.mem_flatMap.mp hs
  obtain ⟨r,hr,hrt⟩ := List.mem_flatMap.mp ht
  obtain ⟨a,ha,haq⟩ := List.mem_flatMap.mp hq
  obtain ⟨c,hc',hcr⟩ := List.mem_flatMap.mp hr
  exact Subtype.ext (hc _ _ _ (StandardNetwork.mem_tags ha (projected_tags side b a q haq s n hqs))
    (StandardNetwork.mem_tags hc' (projected_tags side b c r hcr t n hrt)))


omit [DecidableEq S] in
theorem projected_local (side : S → Bool) (b : Bool) (as : List (Atom A))
    (h : LocalSat as) : LocalSat (as.flatMap (projectAtom side b)) := by
  obtain ⟨g,hg⟩ := h
  refine ⟨fun s => g s.val,?_⟩
  intro q hq
  obtain ⟨a,ha,hq⟩ := List.mem_flatMap.mp hq
  cases a with
  | guard s n =>
    by_cases hs : side s = b <;> simp [projectAtom,hs] at hq
    subst q
    trivial
  | edge s t L n m =>
    by_cases hs : side s = b <;> by_cases ht : side t = b <;> simp [projectAtom,hs,ht] at hq
    · subst q; exact hg _ ha
    · subst q; trivial
    · subst q; trivial

/-- The cross-sort check is a fixed finite lookup table. Only realized
    colours are used, even if the palette has unused letters. -/
def mixedTest (side : S → Bool) (pt : ∀ s, X s) : Rel A → Bool
  | .inl _ => true
  | .inr ⟨s,t,L⟩ => if side s = side t then true else L (A.colour s t (pt s) (pt t))

def mixedOK (side : S → Bool) (pt : ∀ s, X s) (F : Input A) : Bool :=
  F.all fun c => mixedTest side pt c.rel

omit [DecidableEq S] in
theorem local_split (side : S → Bool) (pt : ∀ s, X s)
    (hm : FiniteSortDetachment.MixedConstant A side) (as : List (Atom A)) :
    LocalSat as ↔
      LocalSat (as.flatMap (projectAtom side false)) ∧
      LocalSat (as.flatMap (projectAtom side true)) ∧
      mixedOK side pt (as.map Atom.toConstraint) = true := by
  constructor
  · intro h
    refine ⟨projected_local side false as h,projected_local side true as h,?_⟩
    obtain ⟨g,hg⟩ := h
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    cases a with
    | guard s n => rfl
    | edge s t L n m =>
      by_cases hs : side s = side t
      · simp [mixedTest,Atom.toConstraint,hs]
      · simpa [mixedTest,Atom.toConstraint,hs,← hm s t hs (g s n) (pt s) (g t m) (pt t),LocalHolds]
          using hg _ ha
  · rintro ⟨⟨f,hf⟩,⟨g,hg⟩,hc⟩
    let a (s : S) (n : Nat) : X s := if hs : side s = false then f ⟨s,hs⟩ n
      else g ⟨s,Bool.eq_true_of_not_eq_false hs⟩ n
    refine ⟨a,?_⟩
    intro c hmem
    cases c with
    | guard s n => trivial
    | edge s t L n m =>
      by_cases he : side s = side t
      · cases hs : side s
        · have ht : side t = false := he.symm.trans hs
          let d : Atom (palette A side false) := .edge ⟨s,hs⟩ ⟨t,ht⟩ L n m
          have hd : d ∈ as.flatMap (projectAtom side false) :=
            List.mem_flatMap.mpr ⟨_,hmem,by simp [projectAtom,hs,ht,d]⟩
          simpa [LocalHolds,a,hs,ht,d,palette] using hf d hd
        · have ht : side t = true := he.symm.trans hs
          let d : Atom (palette A side true) := .edge ⟨s,hs⟩ ⟨t,ht⟩ L n m
          have hd : d ∈ as.flatMap (projectAtom side true) :=
            List.mem_flatMap.mpr ⟨_,hmem,by simp [projectAtom,hs,ht,d]⟩
          simpa [LocalHolds,a,hs,ht,d,palette] using hg d hd
      · have h := List.all_eq_true.mp hc _ (List.mem_map.mpr ⟨_,hmem,rfl⟩)
        change L (A.colour s t (a s n) (a t m)) = true
        rw [hm s t he (a s n) (pt s) (a t m) (pt t)]
        simpa [mixedTest,Atom.toConstraint,he] using h

/-- The empty side is harmless: the projected list is empty, with no
    variables. Native total assignments on Nat are used on nonempty sides. -/
def SideSat (side : S → Bool) (b : Bool) (F : Input (palette A side b)) : Prop :=
  IsEmpty (Side side b) ∨ F ∈ StandardNetwork.problem (palette A side b)

omit [DecidableEq S] in
theorem atoms_empty_side (side : S → Bool) (b : Bool) [IsEmpty (Side side b)]
    (as : List (Atom (palette A side b))) : LocalSat as := by
  refine ⟨fun s => isEmptyElim s,?_⟩
  intro a _
  cases a <;> exact isEmptyElim ‹Side side b›

variable [∀ s, Nonempty (X s)]

theorem projected_sat_iff (side : S → Bool) (b : Bool) (as : List (Atom A))
    (hc : StandardNetwork.Coherent as) :
    SideSat side b ((as.flatMap (projectAtom side b)).map Atom.toConstraint) ↔
      LocalSat (as.flatMap (projectAtom side b)) := by
  let (s : Side side b) : Nonempty (X s.val) := inferInstance
  by_cases h : Nonempty (Side side b)
  · let : Nonempty (Sigma (fun s : Side side b => X s.val)) :=
      ⟨⟨Classical.choice h,Classical.choice inferInstance⟩⟩
    have he : ¬ IsEmpty (Side side b) := fun e => e.false (Classical.choice h)
    have hw : CSP.WellFormed (StandardNetwork.arity (palette A side b))
        ((as.flatMap (projectAtom side b)).map Atom.toConstraint) := by
      intro c hc'
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc'
      cases a <;> rfl
    rw [SideSat,or_iff_right he,StandardNetwork.problem_iff,and_iff_right hw,atoms_map,
      and_iff_right (projected_coherent side b as hc),localSat_iff]
  · let : IsEmpty (Side side b) := ⟨fun s => h ⟨s⟩⟩
    exact ⟨fun _ => atoms_empty_side side b _,fun _ => Or.inl inferInstance⟩

/-- Read the native arity and sort checks without building proof-dependent
    parser terms in the machine compiler. -/
def valid (F : Input A) : Bool :=
  F.validArity (StandardNetwork.arity A) && StandardCertificateTime.agree (StandardCertificateTime.tags F)

omit [∀ s, Nonempty (X s)] in
theorem valid_eq (F : Input A) : valid F = StandardNetwork.valid F := by
  by_cases hw : F.WellFormed (StandardNetwork.arity A)
  · rw [valid,StandardNetwork.valid,StandardCertificateTime.tags_eq F hw]
    rfl
  · have hf : F.validArity (StandardNetwork.arity A) = false :=
      Bool.eq_false_of_not_eq_true (fun h => hw ((CSP.validArity_eq_true_iff _ _).mp h))
    simp [valid,StandardNetwork.valid,hf]

/-- All syntactic checks and independent mixed lists are decided before
    the two restricted instances are solved. -/
def guard (side : S → Bool) (pt : ∀ s, X s) (F : Input A) : Bool :=
  valid F && mixedOK side pt F

theorem split_correct [Nonempty (Sigma X)] (side : S → Bool) (pt : ∀ s, X s)
    (hm : FiniteSortDetachment.MixedConstant A side) (F : Input A) :
    F ∈ StandardNetwork.problem A ↔ guard side pt F = true ∧
      SideSat side false (project side false F) ∧ SideSat side true (project side true F) := by
  rw [StandardNetwork.problem_iff,guard,Bool.and_eq_true,valid_eq,StandardNetwork.valid_iff]
  constructor
  · rintro ⟨hw,hc,hs⟩
    have hs' := (local_split side pt hm _).mp ((localSat_iff _).mpr hs)
    refine ⟨⟨⟨hw,hc⟩,?_⟩,?_,?_⟩
    · rw [← StandardNetwork.atoms_roundtrip F hw]
      exact hs'.2.2
    · rw [project_eq side false F hw]
      exact (projected_sat_iff side false _ hc).mpr hs'.1
    · rw [project_eq side true F hw]
      exact (projected_sat_iff side true _ hc).mpr hs'.2.1
  · rintro ⟨⟨⟨hw,hc⟩,hmix⟩,hf,ht⟩
    rw [project_eq side false F hw] at hf
    rw [project_eq side true F hw] at ht
    refine ⟨hw,hc,(localSat_iff _).mp ((local_split side pt hm _).mpr ⟨
      (projected_sat_iff side false _ hc).mp hf,(projected_sat_iff side true _ hc).mp ht,?_⟩)⟩
    rwa [StandardNetwork.atoms_roundtrip F hw]


section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

instance : Finite Selector := Finite.of_injective
  (fun s : Selector => (match s with | .all => 0 | .left => 1 | .right => 2 : Fin 3))
  (by intro a b h; cases a <;> cases b <;> first | rfl | contradiction)

def encSelector : Selector ↪ List Bool :=
  ⟨fun s => match s with | .all => [] | .left => [false] | .right => [true],
    by intro a b h; cases a <;> cases b <;> first | rfl | contradiction⟩

omit [DecidableEq S] [∀ s, Nonempty (X s)] [Finite S] [∀ s t, Finite (A.Colour s t)] in
private theorem select_time : ComputableInPolyTime (fun p : Selector × List Nat => select p.1 p.2)
    (encProd encSelector (encList encNat)) (encList encNat) := by
  have h₁ := fst encSelector (encList encNat)
  have h₂ := snd encSelector (encList encNat)
  have hl := listHeadDWithInput h₂ (const 0)
  have hr := listHeadDWithInput ((listTail encNat).comp h₂) (const 0)
  have hnil := const (encIn := encProd encSelector (encList encNat)) (encOut := encList encNat) ([] : List Nat)
  have hall := (of_finite (encOut := encBool) (fun s : Selector => decide (s = .all))).comp h₁
  have hleft := (of_finite (encOut := encBool) (fun s : Selector => decide (s = .left))).comp h₁
  have h := ite hall h₂ (ite hleft ((cons encNat).comp (hl.prod hnil)) ((cons encNat).comp (hr.prod hnil)))
  apply h.of_enc_eq
  rintro ⟨s,l⟩
  cases s <;> rfl

variable (side : S → Bool) (b : Bool)

instance sideFinite (s t : Side side b) : Finite ((palette A side b).Colour s t) :=
  inferInstanceAs (Finite (A.Colour s.val t.val))

noncomputable def encRecipe : (Rel (palette A side b) × Selector) ↪ List Bool :=
  encProd (StandardNetwork.encRel (palette A side b)) encSelector

noncomputable def encOutC : InC (palette A side b) ↪ List Bool :=
  encConstraint (StandardNetwork.encRel (palette A side b)) encNat

omit [DecidableEq S] [∀ s, Nonempty (X s)] in
private theorem recipe_time : ComputableInPolyTime (fun c : InC A => recipe side b c.rel)
    (StandardCertificateTime.encInC (A := A)) (encList (encRecipe (A := A) side b)) :=
  (of_finite (recipe side b)).comp (encConstraint_rel_polyTime id')

omit [DecidableEq S] [∀ s, Nonempty (X s)] in
private theorem projectC_time : ComputableInPolyTime (projectC (A := A) side b)
    (StandardCertificateTime.encInC (A := A)) (encList (encOutC (A := A) side b)) := by
  unfold projectC
  apply mapWithInput (recipe_time side b)
  change ComputableInPolyTime (fun p : InC A × (Rel (palette A side b) × Selector) =>
    (⟨p.2.1,select p.2.2 p.1.scope⟩ : InC (palette A side b)))
    (encProd (StandardCertificateTime.encInC (A := A)) (encRecipe (A := A) side b))
    (encOutC (A := A) side b)
  have h₁ := fst (StandardCertificateTime.encInC (A := A)) (encRecipe (A := A) side b)
  have h₂ := snd (StandardCertificateTime.encInC (A := A)) (encRecipe (A := A) side b)
  exact encConstraint_mk_polyTime h₂.fst'
    (select_time.comp (h₂.snd'.prod (encConstraint_scope_polyTime h₁)))

omit [DecidableEq S] [∀ s, Nonempty (X s)] in
private theorem flatMap_time {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α → List β} (hf : ComputableInPolyTime f ea (encList eb)) :
    ComputableInPolyTime (List.flatMap f) (encList ea) (encList eb) := by
  simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using
    (flatten eb).comp (map hf)

omit [DecidableEq S] [∀ s, Nonempty (X s)] in
theorem project_time : ComputableInPolyTime (project (A := A) side b) (StandardNetwork.encoding A)
    (StandardNetwork.encoding (palette A side b)) :=
  flatMap_time (projectC_time side b)

omit [DecidableEq S] [∀ s, Nonempty (X s)] in
theorem mixedOK_time (pt : ∀ s, X s) : ComputableInPolyTime (mixedOK (A := A) side pt)
    (StandardNetwork.encoding A) encBool := by
  unfold mixedOK
  apply allWithInput id'
  exact ((of_finite (encOut := encBool) (mixedTest side pt)).comp (encConstraint_rel_polyTime id')).comp
    (snd (StandardNetwork.encoding A) (StandardCertificateTime.encInC (A := A)))

open StandardCertificateTime (encInC encTag encSlot)

omit [DecidableEq S] [∀ s, Nonempty (X s)] in
private theorem name0_time : ComputableInPolyTime (fun c : InC A => c.scope.headD 0)
    (encInC (A := A)) encNat :=
  listHeadDWithInput (encConstraint_scope_polyTime id') (const 0)

omit [DecidableEq S] [∀ s, Nonempty (X s)] in
private theorem name1_time : ComputableInPolyTime (fun c : InC A => c.scope.tail.headD 0)
    (encInC (A := A)) encNat :=
  listHeadDWithInput ((listTail encNat).comp (encConstraint_scope_polyTime id')) (const 0)

omit [DecidableEq S] [∀ s, Nonempty (X s)] in
private theorem slots_time : ComputableInPolyTime (fun c : InC A => StandardCertificateTime.slots c.rel)
    (encInC (A := A)) (encList (encSlot (A := A))) :=
  (of_finite StandardCertificateTime.slots).comp (encConstraint_rel_polyTime id')

omit [DecidableEq S] [∀ s, Nonempty (X s)] in
private theorem tagsC_time : ComputableInPolyTime (StandardCertificateTime.tagsC (A := A))
    (encInC (A := A)) (encList (encTag (A := A))) := by
  unfold StandardCertificateTime.tagsC
  apply mapWithInput slots_time
  change ComputableInPolyTime
    (fun p : InC A × (S × Bool) => (p.2.1,if p.2.2 then p.1.scope.tail.headD 0 else p.1.scope.headD 0))
    (encProd (encInC (A := A)) (encSlot (A := A))) (encTag (A := A))
  have h₁ := fst (encInC (A := A)) (encSlot (A := A))
  have h₂ := snd (encInC (A := A)) (encSlot (A := A))
  exact h₂.fst'.prod (ite h₂.snd' (name1_time.comp h₁) (name0_time.comp h₁))

omit [∀ s, Nonempty (X s)] in
private theorem compatible_time : ComputableInPolyTime
    (fun p : (S × Nat) × (S × Nat) => StandardCertificateTime.compatible p.1 p.2)
    (encProd (encTag (A := A)) (encTag (A := A))) encBool := by
  have h₁ := fst (encTag (A := A)) (encTag (A := A))
  have h₂ := snd (encTag (A := A)) (encTag (A := A))
  have hn := decide_eq' h₁.snd' h₂.snd'
  have hs := decide_eq' h₁.fst' h₂.fst'
  have he : (fun p : (S × Nat) × (S × Nat) => StandardCertificateTime.compatible p.1 p.2) =
      fun p => !(decide (p.1.2 = p.2.2)) || decide (p.1.1 = p.2.1) := by
    funext p
    by_cases h : p.1.2 = p.2.2 <;> simp [StandardCertificateTime.compatible,h]
  rw [he]
  exact bool_or.comp ((bool_not.comp hn).prod hs)

omit [∀ s, Nonempty (X s)] in
private theorem agree_time : ComputableInPolyTime (StandardCertificateTime.agree (S := S))
    (encList (encTag (A := A))) encBool := by
  unfold StandardCertificateTime.agree
  apply allWithInput id'
  exact allWith compatible_time (snd (encList (encTag (A := A))) (encTag (A := A)))
    (fst (encList (encTag (A := A))) (encTag (A := A)))

omit [∀ s, Nonempty (X s)] in
theorem valid_time : ComputableInPolyTime (valid (A := A)) (StandardNetwork.encoding A) encBool := by
  unfold valid
  exact bool_and.comp ((CSP.computableInPolyTime_validArity (StandardNetwork.encRel A) (StandardNetwork.arity A)).prod
    (agree_time.comp (flatMap_time tagsC_time)))

omit [∀ s, Nonempty (X s)] in
theorem guard_time (pt : ∀ s, X s) : ComputableInPolyTime (guard (A := A) side pt)
    (StandardNetwork.encoding A) encBool :=
  bool_and.comp (valid_time.prod (mixedOK_time side pt))

omit [∀ s, Nonempty (X s)] in
/-- Combine actual native P algorithms. The empty sort family is decided
    directly, not via a fictitious element of an empty total carrier. -/
theorem side_decider (h : Nonempty (Side side b) →
      StandardNetwork.problem (palette A side b) ∈ P (StandardNetwork.encoding (palette A side b))) :
    ∃ f : Input (palette A side b) → Bool,
      ComputableInPolyTime f (StandardNetwork.encoding (palette A side b)) encBool ∧
      ∀ F, SideSat side b F ↔ f F = true := by
  by_cases hn : Nonempty (Side side b)
  · obtain ⟨f,hf,hc⟩ := h hn
    exact ⟨f,hf,fun F => (or_iff_right (fun e => e.false (Classical.choice hn))).trans (hc F)⟩
  · exact ⟨fun _ => true,const true,fun F => ⟨fun _ => rfl,fun _ => Or.inl ⟨fun s => hn ⟨s⟩⟩⟩⟩

theorem mem_P (pt : ∀ s, X s) (hm : FiniteSortDetachment.MixedConstant A side)
    (h : ∀ b, Nonempty (Side side b) →
      StandardNetwork.problem (palette A side b) ∈ P (StandardNetwork.encoding (palette A side b))) :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) := by
  by_cases hn : Nonempty (Sigma X)
  · obtain ⟨f,hf,hfc⟩ := side_decider side false (h false)
    obtain ⟨g,hg,hgc⟩ := side_decider side true (h true)
    let dec (F : Input A) := guard side pt F && (f (project side false F) && g (project side true F))
    have hd : ComputableInPolyTime dec (StandardNetwork.encoding A) encBool :=
      bool_and.comp ((guard_time side pt).prod (bool_and.comp
        ((hf.comp (project_time side false)).prod (hg.comp (project_time side true)))))
    refine ⟨dec,hd,fun F => ?_⟩
    rw [split_correct side pt hm F,hfc,hgc]
    simp [dec,Bool.and_eq_true]
  · refine ⟨fun _ => false,const false,fun F => ?_⟩
    rw [StandardNetwork.empty_problem (A := A) hn]
    simp

/-- Use the checked geometric detachment theorem on the actual original
    nonhard homogeneous template, without assuming constant unused letters. -/
theorem native_mixedConstant
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hi : ∀ s, side s = false → Infinite (X s))
    (hf : ∀ s, side s = true → Finite (X s)) :
    FiniteSortDetachment.MixedConstant A side := by
  intro s t hst x x' y y'
  cases hs : side s <;> cases ht : side t
  · exact (hst (hs.trans ht.symm)).elim
  · let : Infinite (X s) := hi s hs
    let : Finite (X t) := hf t ht
    exact StandardNonhard.mixed_constant hno hh s t x x' y y'
  · let : Finite (X s) := hf s hs
    let : Infinite (X t) := hi t ht
    exact FiniteSortDetachment.mixed_constant_converse (StandardNonhard.detachmentFree hno hh)
      (BinaryExtraction.full_edge_transitive hh) s t x x' y y'
  · exact (hst (hs.trans ht.symm)).elim

/-- The nonhard finite/infinite split is a genuine native polynomial-time
    algorithm once the two nonempty restricted languages are in P. -/
theorem native_mem_P
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hi : ∀ s, side s = false → Infinite (X s))
    (hf : ∀ s, side s = true → Finite (X s))
    (h : ∀ b, Nonempty (Side side b) →
      StandardNetwork.problem (palette A side b) ∈ P (StandardNetwork.encoding (palette A side b))) :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) :=
  mem_P side (fun _ => Classical.choice inferInstance) (native_mixedConstant side hno hh hi hf) h

end Time

end NspFormalization.StandardFiniteDetachment
