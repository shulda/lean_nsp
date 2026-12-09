import NspFormalization.StandardCertificateTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

namespace NspFormalization.StandardIndexEncoding

open Cslib.Logic.PL Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime

/-- The number of index coordinates is fixed with the template. Numerical
    labels may be arbitrarily large; all numerical labels use binary encoding. -/
abbrev Name := Nat × List Nat
abbrev Pattern (d : Nat) := Fin d → Ordering

def encName : Name ↪ List Bool := encProd encNat (encList encNat)

noncomputable def encFinite (B : Type) [Finite B] : B ↪ List Bool := by
  classical
  let : Fintype B := Fintype.ofFinite B
  exact (Fintype.equivFin B).toEmbedding.trans (encFin (Fintype.card B))

noncomputable def encPattern (d : Nat) : Pattern d ↪ List Bool :=
  ⟨fun p => encList (encFinite Ordering) (List.ofFn p),
    fun _ _ h => List.ofFn_inj.mp ((encList (encFinite Ordering)).injective h)⟩

def cmp (x y : Nat) : Ordering := if x < y then .lt else if y < x then .gt else .eq

def compareIndices (d : Nat) (a b : List Nat) : Pattern d :=
  fun k => cmp (a.getD k.val 0) (b.getD k.val 0)

@[simp] theorem cmp_self (a : Nat) : cmp a a = .eq := by simp [cmp]

theorem cmp_swap (a b : Nat) : cmp b a = (cmp a b).swap := by
  unfold cmp
  by_cases h : a < b
  · simp [h,not_lt_of_ge h.le,Ordering.swap]
  · by_cases h' : b < a <;> simp [h,h',Ordering.swap]

theorem compareIndices_swap (d : Nat) (a b : List Nat) :
    compareIndices d b a = fun k => (compareIndices d a b k).swap := by
  funext k
  exact cmp_swap _ _

@[simp] theorem compareIndices_self (d : Nat) (a : List Nat) :
    compareIndices d a a = fun _ => .eq := by
  funext k
  exact cmp_self _

theorem cmp_time : ComputableInPolyTime (fun p : Nat × Nat => cmp p.1 p.2)
    (encProd encNat encNat) (encFinite Ordering) := by
  have h₁ := binary_lt
  have h₂ := binary_lt' (snd encNat encNat) (fst encNat encNat)
  simpa only [cmp, decide_eq_true_eq] using
    (ComputableInPolyTime.ite h₁ (const (encOut := encFinite Ordering) Ordering.lt)
      (ComputableInPolyTime.ite h₂ (const Ordering.gt) (const Ordering.eq)))

theorem compareIndices_time (d : Nat) :
    ComputableInPolyTime (fun p : List Nat × List Nat => compareIndices d p.1 p.2)
      (encProd (encList encNat) (encList encNat)) (encPattern d) := by
  let e := encList encNat
  have h : ComputableInPolyTime
      (fun p : (List Nat × List Nat) × Fin d =>
        cmp (p.1.1.getD p.2.val 0) (p.1.2.getD p.2.val 0))
      (encProd (encProd e e) (encFin d)) (encFinite Ordering) := by
    have hl := fst (encProd e e) (encFin d)
    have hk := (of_finite (fun k : Fin d => k.val) :
      ComputableInPolyTime (fun k : Fin d => k.val) (encFin d) encUnary).comp
        (snd (encProd e e) (encFin d))
    exact cmp_time.comp ((listGetDWithInput hl.fst' hk 0).prod
      (listGetDWithInput hl.snd' hk 0))
  have hm := mapWithInput (encA := encFin d) (encIn := encProd e e)
    (f := fun p k => cmp (p.1.getD k.val 0) (p.2.getD k.val 0))
    (const (List.finRange d)) h
  apply hm.of_enc_eq
  intro p
  simp only [encPattern,Function.Embedding.coeFn_mk,List.ofFn_eq_map]
  rfl

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

abbrev Input (A : Palette.{0,v,0} S X) := CSP (StandardNetwork.Rel A) Name
abbrev InConstraint (A : Palette.{0,v,0} S X) := Constraint (StandardNetwork.Rel A) Name
abbrev Tag (S : Type) := S × Name

/-- Parsing is total; malformed lengths and arities are rejected by valid. -/
def tagsC (c : InConstraint A) : List (Tag S) :=
  (StandardCertificateTime.slots c.rel).map fun sb =>
    (sb.1, if sb.2 then c.scope.tail.headD (0,[]) else c.scope.headD (0,[]))

def tags (F : Input A) : List (Tag S) := F.flatMap tagsC

def forget (F : Input A) : CSP (StandardNetwork.Rel A) Nat :=
  F.map (Constraint.relabel Prod.fst)

def compatible [DecidableEq S] (p q : Tag S) : Bool :=
  !(decide (p.2.1 = q.2.1)) || (decide (p.1 = q.1) && decide (p.2.2 = q.2.2))

def agree [DecidableEq S] (ts : List (Tag S)) : Bool :=
  ts.all fun p => ts.all (compatible p)

def valid [DecidableEq S] (d : Nat) (F : Input A) : Bool :=
  (F.all fun c => decide (c.scope.length = StandardNetwork.arity A c.rel)) &&
    ((tags F).all fun p => decide (p.2.2.length = d)) && agree (tags F)

theorem compatible_iff [DecidableEq S] (p q : Tag S) :
    compatible p q = true ↔ (p.2.1 = q.2.1 → p = q) := by
  rcases p with ⟨s,n,a⟩
  rcases q with ⟨t,m,b⟩
  by_cases h : n = m <;> simp [compatible,h,Prod.mk.injEq]

theorem valid_iff [DecidableEq S] (d : Nat) (F : Input A) : valid d F = true ↔
    F.WellFormed (StandardNetwork.arity A) ∧
      (∀ p ∈ tags F, p.2.2.length = d) ∧
      (∀ p ∈ tags F, ∀ q ∈ tags F, p.2.1 = q.2.1 → p = q) := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,agree,compatible_iff]
  tauto

/-- Forgetting indices leaves precisely the usual sort/name occurrences. -/
theorem tags_forget (F : Input A) : StandardCertificateTime.tags (forget F) =
    (tags F).map (fun p => (p.1,p.2.1)) := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    have hc : StandardCertificateTime.tagsC (c.relabel Prod.fst) =
        (tagsC c).map (fun p => (p.1,p.2.1)) := by
      rcases c with ⟨r,l⟩
      cases r with
      | inl s => cases l <;> rfl
      | inr e => cases l with
        | nil => rfl
        | cons p rest => cases rest <;> rfl
    simpa [forget,StandardCertificateTime.tags,tags,List.flatMap_cons,List.map_append,hc] using
      congrArg (List.append (StandardCertificateTime.tagsC (c.relabel Prod.fst))) ih

theorem forget_wellFormed (F : Input A) (h : F.WellFormed (StandardNetwork.arity A)) :
    (forget F).WellFormed (StandardNetwork.arity A) := by
  intro c hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  simpa [Constraint.relabel] using h b hb

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

variable (A)

noncomputable def encInput : Input A ↪ List Bool :=
  encCSP (StandardNetwork.encRel A) encName
noncomputable def encInC : InConstraint A ↪ List Bool :=
  encConstraint (StandardNetwork.encRel A) encName
noncomputable def encTag : Tag S ↪ List Bool :=
  encProd (StandardCertificateTime.encSort (A := A)) encName

variable {A}

theorem flatMap_time {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α → List β} (hf : ComputableInPolyTime f ea (encList eb)) :
    ComputableInPolyTime (List.flatMap f) (encList ea) (encList eb) := by
  simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using
    (flatten eb).comp (map hf)

theorem pairs_time {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α × α → β} (hf : ComputableInPolyTime f (encProd ea ea) eb) :
    ComputableInPolyTime (fun xs : List α => xs.flatMap fun p => xs.map fun q => f (p,q))
      (encList ea) (encList eb) := by
  apply flatMapWithInput id'
  exact mapWith hf (snd (encList ea) ea) (fst (encList ea) ea)

theorem triples_time {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : (α × α) × α → β} (hf : ComputableInPolyTime f (encProd (encProd ea ea) ea) eb) :
    ComputableInPolyTime (fun xs : List α => xs.flatMap fun p => xs.flatMap fun q => xs.map fun r => f ((p,q),r))
      (encList ea) (encList eb) := by
  apply flatMapWithInput id'
  apply flatMapWithInput (fst (encList ea) ea)
  have h₁ := fst (encProd (encList ea) ea) ea
  have h₂ := snd (encProd (encList ea) ea) ea
  exact mapWith hf (h₁.snd'.prod h₂) h₁.fst'

theorem name0_time : ComputableInPolyTime (fun c : InConstraint A => c.scope.headD (0,[]))
    (encInC A) encName := listHeadDWithInput (encConstraint_scope_polyTime id') (const (0,[]))

theorem name1_time : ComputableInPolyTime (fun c : InConstraint A => c.scope.tail.headD (0,[]))
    (encInC A) encName :=
  listHeadDWithInput ((listTail encName).comp (encConstraint_scope_polyTime id')) (const (0,[]))

theorem tagsC_time : ComputableInPolyTime (tagsC (A := A)) (encInC A) (encList (encTag A)) := by
  unfold tagsC
  have hs : ComputableInPolyTime (fun c : InConstraint A => StandardCertificateTime.slots c.rel)
      (encInC A) (encList (StandardCertificateTime.encSlot (A := A))) :=
    (of_finite StandardCertificateTime.slots).comp (encConstraint_rel_polyTime id')
  apply mapWithInput hs
  change ComputableInPolyTime (fun p : InConstraint A × (S × Bool) =>
    (p.2.1, if p.2.2 then p.1.scope.tail.headD (0,[]) else p.1.scope.headD (0,[])))
    (encProd (encInC A) (StandardCertificateTime.encSlot (A := A))) (encTag A)
  have h₁ := fst (encInC A) (StandardCertificateTime.encSlot (A := A))
  have h₂ := snd (encInC A) (StandardCertificateTime.encSlot (A := A))
  exact h₂.fst'.prod (ite h₂.snd' (name1_time.comp h₁) (name0_time.comp h₁))

theorem tags_time : ComputableInPolyTime (tags (A := A)) (encInput A) (encList (encTag A)) :=
  flatMap_time tagsC_time

theorem arityC_time : ComputableInPolyTime
    (fun c : InConstraint A => decide (c.scope.length = StandardNetwork.arity A c.rel))
    (encInC A) encBool :=
  decide_eq' (length_list' (encConstraint_scope_polyTime id'))
    ((of_finite (StandardNetwork.arity A)).comp (encConstraint_rel_polyTime id'))

variable [DecidableEq S]

theorem compatible_time : ComputableInPolyTime
    (fun p : Tag S × Tag S => compatible p.1 p.2)
    (encProd (encTag A) (encTag A)) encBool := by
  have h₁ := fst (encTag A) (encTag A)
  have h₂ := snd (encTag A) (encTag A)
  unfold compatible
  exact bool_or.comp ((bool_not.comp (decide_eq' h₁.snd'.fst' h₂.snd'.fst')).prod
    (bool_and.comp ((decide_eq' h₁.fst' h₂.fst').prod (decide_eq' h₁.snd'.snd' h₂.snd'.snd'))))

theorem agree_time : ComputableInPolyTime (agree (S := S)) (encList (encTag A)) encBool := by
  unfold agree
  apply allWithInput id'
  exact allWith compatible_time (snd (encList (encTag A)) (encTag A))
    (fst (encList (encTag A)) (encTag A))

theorem valid_time (d : Nat) : ComputableInPolyTime (valid (A := A) d) (encInput A) encBool := by
  unfold valid
  have ha : ComputableInPolyTime (fun F : Input A => F.all fun c =>
      decide (c.scope.length = StandardNetwork.arity A c.rel)) (encInput A) encBool := by
    change ComputableInPolyTime (fun F : List (InConstraint A) => F.all fun c =>
      decide (c.scope.length = StandardNetwork.arity A c.rel)) (encList (encInC A)) encBool
    exact allWithInput (encA := encInC A) (test := fun _ c =>
      decide (c.scope.length = StandardNetwork.arity A c.rel)) id'
      (arityC_time.comp (snd (encList (encInC A)) (encInC A)))
  have hb : ComputableInPolyTime (fun ts : List (Tag S) => ts.all fun p => decide (p.2.2.length = d))
      (encList (encTag A)) encBool := by
    apply allWithInput id'
    have hs := snd (encList (encTag A)) (encTag A)
    exact decide_eq' (length_list' hs.snd'.snd') (const d)
  exact bool_and.comp ((bool_and.comp (ha.prod (hb.comp tags_time))).prod (agree_time.comp tags_time))

end Time
end NspFormalization.StandardIndexEncoding
