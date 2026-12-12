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
  decide (∃ x y z : Fin 3, cmp x.val y.val = left ∧
    cmp y.val z.val = middle ∧ cmp x.val z.val = right)

/-- Coherence of the three patterns is independent at each coordinate. -/
def coherent (p : Decor d) : Bool :=
  (List.finRange d).all fun k => coherentAt (p.1 k) (p.2.1 k) (p.2.2 k)

private theorem level_cmp (x y z : Nat) :
    cmp (HierarchicalIndexTable.level x y z).val (HierarchicalIndexTable.level y x z).val =
      cmp x y :=
  HierarchicalIndexTable.level_cmp x y z

private theorem finite_cmp (a b c : Nat) :
    coherentAt (cmp a b) (cmp b c) (cmp a c) = true := by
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
        cmp x.val y.val = p.1 k ∧ cmp y.val z.val = p.2.1 k ∧ cmp x.val z.val = p.2.2 k :=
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
def rawSem (B : Data A d) (r : Rel A d) (xs : List (RawDomain A d)) : Bool :=
  match r.1, xs with
  | .inl ⟨s,t,L⟩, [x] => decide (∃ c, x = tag s t r.2.1 c ∧ L c = true)
  | .inr (.inl s), [x] => decide (x = tag s s (eqPat d) (A.identity s))
  | .inr (.inr (.inl (s,t))), [x,y] => decide (∃ c, x = tag s t r.2.1 c ∧
      y = tag t s (fun k => (r.2.1 k).swap) (A.converse s t c))
  | .inr (.inr (.inr (.inl (s,t,u)))), [x,y,z] => coherent r.2 && decide (∃ p q c,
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
  simpa only [sem,List.map_map,Function.comp_def] using
    (rawSem_iff B M h r (xs.map (domainEquiv B M h)))

theorem eval_toNative (B : Data A d) (M : Mask A d) (h : Exact B M)
    {V : Type} (F : CSP (Rel A d) V) (f : V → Domain B) :
    F.eval (sem B) f =
      F.eval (StandardIndexedCertificate.sem M) (fun v => domainEquiv B M h (f v)) := by
  unfold CSP.eval Constraint.eval
  apply List.all_congr
  intro c _
  rw [sem_toNative B M h,List.map_map]
  rfl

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

end Semantics

end NspFormalization.StandardIndexedTableReadout
