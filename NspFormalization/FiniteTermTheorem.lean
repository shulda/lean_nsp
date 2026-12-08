import NspFormalization.StandardLeafTable

namespace NspFormalization.FiniteTermTheorem

open StandardLeafTable Cslib.Logic Cslib.Logic.PL
universe u v
variable {A : Type u}

inductive Term (n : Nat)
  | var (i : Fin n)
  | app (a b c : Term n)

namespace Term
variable {n m : Nat}

def eval (f : A → A → A → A) (t : Term n) (x : Fin n → A) : A :=
  match t with
  | .var i => x i
  | .app a b c => f (a.eval f x) (b.eval f x) (c.eval f x)

def subst (t : Term n) (g : Fin n → Term m) : Term m :=
  match t with
  | .var i => g i
  | .app a b c => .app (a.subst g) (b.subst g) (c.subst g)

theorem eval_subst (f : A → A → A → A) (t : Term n) (g : Fin n → Term m) (x : Fin m → A) :
    (t.subst g).eval f x = t.eval f (fun i => (g i).eval f x) := by
  induction t with
  | var i => rfl
  | app a b c ha hb hc => simp only [subst, eval, ha, hb, hc]

def Conservative (f : A → A → A → A) : Prop :=
  ∀ a b c, f a b c = a ∨ f a b c = b ∨ f a b c = c

theorem eval_mem (f : A → A → A → A) (hf : Conservative f) (t : Term n) (x : Fin n → A) :
    ∃ i, t.eval f x = x i := by
  induction t with
  | var i => exact ⟨i,rfl⟩
  | app a b c ha hb hc =>
    rcases hf (a.eval f x) (b.eval f x) (c.eval f x) with h|h|h
    · simpa only [eval, h] using ha
    · simpa only [eval, h] using hb
    · simpa only [eval, h] using hc

theorem eval_const (f : A → A → A → A) (hf : ∀ a, f a a a = a) (t : Term n) (a : A) :
    t.eval f (fun _ => a) = a := by
  induction t with
  | var i => rfl
  | app p q r hp hq hr => simp only [eval, hp, hq, hr, hf]

theorem eval_map {B : Type v} (f : A → A → A → A) (g : B → B → B → B)
    (e : A → B) (he : ∀ a b c, e (f a b c) = g (e a) (e b) (e c))
    (t : Term n) (x : Fin n → A) : e (t.eval f x) = t.eval g (fun i => e (x i)) := by
  induction t with
  | var i => rfl
  | app p q r hp hq hr => simp only [eval, he, hp, hq, hr]

theorem preserves {Rel : Type v} (arity : Rel → Nat) (sem : Rel → List A → Bool)
    (f : A → A → A → A) (hf : CSP.HasPolymorphism arity sem (indexed f)) (t : Term n) :
    CSP.HasPolymorphism arity sem (t.eval f) := by
  intro r a ha
  induction t with
  | var i => exact ha i
  | app p q s hp hq hs =>
    let b : Fin 3 → Fin (arity r) → A := ![fun i => p.eval f (fun j => a j i),
      fun i => q.eval f (fun j => a j i), fun i => s.eval f (fun j => a j i)]
    have hb : ∀ k, b k ∈ CSP.relation arity sem r := by
      intro k; fin_cases k
      · exact hp
      · exact hq
      · exact hs
    exact hf r b hb
end Term

abbrev Word (A : Type u) := Fin 5 → A

def rot (x : Word A) (k : Fin 5) : Word A := fun i => x (i+k)

theorem add_assoc5 : ∀ i j k : Fin 5, (i+j)+k = i+(j+k) := by decide

theorem add_zero5 : ∀ i : Fin 5, i+0 = i := by decide


theorem zero_add5 : ∀ i : Fin 5, 0+i = i := by decide

theorem add_comm5 : ∀ i j : Fin 5, i+j=j+i := by decide

theorem add_inv5 : ∀ k : Fin 5, ∃ j : Fin 5, k+j=0 := by decide

theorem rot_zero (x : Word A) : rot x 0 = x := by
  funext i; exact congrArg x (add_zero5 i)

theorem rot_rot (x : Word A) (k l : Fin 5) : rot (rot x k) l = rot x (l+k) := by
  funext i; exact congrArg x (add_assoc5 i l k)

def act (f : A → A → A → A) (t : Term 5) (x : Word A) : Word A := fun k => t.eval f (rot x k)

def Constant (x : Word A) : Prop := ∀ i, x i = x 0

def Small (x : Word A) : Prop := ∃ a b c, ∀ i, x i = a ∨ x i = b ∨ x i = c

def Two (x : Word A) : Prop := ∃ a b, ∀ i, x i = a ∨ x i = b

theorem act_rot (f : A → A → A → A) (t : Term 5) (x : Word A) (k : Fin 5) :
    act f t (rot x k) = rot (act f t x) k := by
  funext i; exact congrArg (t.eval f) (rot_rot x k i)

theorem Constant.unrotate {x : Word A} {k : Fin 5} (h : Constant (rot x k)) : Constant x := by
  obtain ⟨j,hj⟩ := add_inv5 k
  have hh : rot (rot x k) j = x := by rw [rot_rot, add_comm5 j k, hj, rot_zero]
  intro i
  rw [← hh]
  exact (h (i+j)).trans (h (0+j)).symm

theorem Two.unrotate {x : Word A} {k : Fin 5} (h : Two (rot x k)) : Two x := by
  obtain ⟨j,hj⟩ := add_inv5 k
  have hh : rot (rot x k) j = x := by rw [rot_rot, add_comm5 j k, hj, rot_zero]
  obtain ⟨a,b,hab⟩ := h
  refine ⟨a,b,?_⟩
  intro i; rw [← hh]; exact hab (i+j)

theorem act_small (f : A → A → A → A) (hf : Term.Conservative f) (t : Term 5)
    {x : Word A} (h : Small x) : Small (act f t x) := by
  obtain ⟨a,b,c,h⟩ := h
  refine ⟨a,b,c,?_⟩
  intro i; obtain ⟨j,hj⟩ := t.eval_mem f hf (rot x i)
  change t.eval f (rot x i) = a ∨ t.eval f (rot x i) = b ∨ t.eval f (rot x i) = c
  rw [hj]; exact h (j+i)

def combine (outer inner : Term 5) : Term 5 :=
  outer.subst (fun i => inner.subst (fun j => .var (j+i)))

theorem act_combine (f : A → A → A → A) (outer inner : Term 5) (x : Word A) :
    act f (combine outer inner) x = act f outer (act f inner x) := by
  funext k
  simp only [act, combine, Term.eval_subst, Term.eval]
  apply congrArg (outer.eval f)
  funext i
  exact congrArg (inner.eval f) (by funext j; exact congrArg x (add_assoc5 j i k))

theorem act_const (f : A → A → A → A) (hf : ∀ a, f a a a = a) (t : Term 5)
    {x : Word A} (h : Constant x) : Constant (act f t x) := by
  have he : ∀ k, rot x k = fun _ => x 0 := fun k => funext (fun i => h (i+k))
  intro i
  simp only [act, he, Term.eval_const f hf]

theorem combine_all (f : A → A → A → A) (hf : Term.Conservative f)
    (hi : ∀ a, f a a a = a) (localTerm : ∀ x : Word A, Small x → ∃ t, Constant (act f t x))
    (xs : List (Word A)) : ∃ t, ∀ x ∈ xs, Small x → Constant (act f t x) := by
  induction xs with
  | nil => exact ⟨.var 0, by simp⟩
  | cons x xs ih =>
    obtain ⟨p,hp⟩ := ih
    by_cases hx : Small x
    · obtain ⟨q,hq⟩ := localTerm (act f p x) (act_small f hf p hx)
      refine ⟨combine q p,?_⟩
      intro y hy hsmall
      rw [act_combine]
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hq
      · exact act_const f hi q (hp y hy hsmall)
    · refine ⟨p,?_⟩
      intro y hy hsmall
      rcases List.mem_cons.mp hy with rfl|hy
      · exact (hx hsmall).elim
      · exact hp y hy hsmall

theorem global_small [Finite A] (f : A → A → A → A) (hf : Term.Conservative f)
    (hi : ∀ a, f a a a = a) (localTerm : ∀ x : Word A, Small x → ∃ t, Constant (act f t x)) :
    ∃ t, ∀ x : Word A, Small x → Constant (act f t x) := by
  classical
  let : Fintype A := Fintype.ofFinite A
  obtain ⟨t,ht⟩ := combine_all f hf hi localTerm (Finset.univ.toList : List (Word A))
  exact ⟨t, fun x hx => ht x (by simp) hx⟩

def sigTerm (t : Term 5) : Term 4 := t.subst (fun i => .var (![0,1,2,0,3] i))

def Siggers (s : (Fin 4 → A) → A) : Prop :=
  (∀ a, s (fun _ => a) = a) ∧ ∀ x y z, s ![x,y,z,y] = s ![y,z,x,x]

theorem sig_of_small (f : A → A → A → A) (hi : ∀ a, f a a a = a) (t : Term 5)
    (ht : ∀ x : Word A, Small x → Constant (act f t x)) : Siggers ((sigTerm t).eval f) := by
  refine ⟨Term.eval_const f hi _,?_⟩
  intro x y z
  let w : Word A := ![x,y,z,x,y]
  have hs : Small w := by
    refine ⟨x,y,z,?_⟩; intro i; fin_cases i <;> simp [w]
  have h := (ht w hs 1).symm
  change t.eval f (rot w 0) = t.eval f (rot w 1) at h
  rw [rot_zero] at h
  simp only [sigTerm, Term.eval_subst, Term.eval]
  have h0 : (fun i : Fin 5 => (![x,y,z,y] : Fin 4 → A) (![0,1,2,0,3] i)) = w := by
    funext i; fin_cases i <;> rfl
  have h1 : (fun i : Fin 5 => (![y,z,x,x] : Fin 4 → A) (![0,1,2,0,3] i)) = rot w 1 := by
    funext i; fin_cases i <;> rfl
  rw [h0,h1]; exact h


namespace SmallModel

abbrev C := Fin 3
abbrev Rep := Fin 6 → Bool
abbrev Dist := Fin 6 → C

def first : Fin 6 → C := ![0,0,1,1,2,2]
def second : Fin 6 → C := ![1,2,0,2,0,1]
def third : Fin 6 → C := ![2,1,2,0,1,0]

def idx (a b : C) : Fin 6 :=
  if a = 0 then (if b = 1 then 0 else 1)
  else if a = 1 then (if b = 0 then 2 else 3)
  else (if b = 0 then 4 else 5)

def rep (r : Rep) (a b : C) : C := if r (idx a b) then b else a

def op (r : Rep) (d : Dist) (a b c : C) : C :=
  if a = b then (if a = c then a else rep r a c)
  else if a = c then rep r a b
  else if b = c then rep r b a
  else d (idx a b)

def w0 : Word C := ![0,0,0,0,0]
def w1 : Word C := ![0,0,0,0,1]
def w2 : Word C := ![0,0,0,1,1]
def w3 : Word C := ![0,0,1,0,1]
def w4 : Word C := ![0,0,0,1,2]
def w5 : Word C := ![0,0,1,0,2]
def w6 : Word C := ![0,0,1,1,2]
def w7 : Word C := ![0,0,1,2,1]
def w8 : Word C := ![0,1,0,1,2]

def word : Fin 9 → Word C := ![w0,w1,w2,w3,w4,w5,w6,w7,w8]

def missing (x : Word C) : Bool :=
  (List.finRange 3).any (fun c => (List.finRange 5).all (fun i => decide (x i ≠ c)))

def constant (x : Word C) : Bool :=
  (List.finRange 5).all (fun i => decide (x i = x 0))

def cert0 : List (Term 5) := [
  (.var 0)]

def cert1 : List (Term 5) := [
  (.app (.var 0) (.var 4) (.app (.var 1) (.var 2) (.var 3)))]

def cert2 : List (Term 5) := [
  (.app (.var 0) (.var 3) (.app (.var 1) (.var 2) (.var 4)))]

def cert3 : List (Term 5) := [
  (.app (.var 0) (.var 4) (.app (.var 1) (.var 2) (.var 3)))]

def cert4 : List (Term 5) := [
  (.app (.var 0) (.var 1) (.var 3)),
  (.app (.var 0) (.var 2) (.var 3)),
  (.app (.var 0) (.var 2) (.var 4)),
  (.app (.var 0) (.var 3) (.var 1)),
  (.app (.var 0) (.var 3) (.var 2)),
  (.app (.var 0) (.var 4) (.var 2)),
  (.app (.var 0) (.var 0) (.app (.var 1) (.var 3) (.var 3))),
  (.app (.var 0) (.var 0) (.app (.var 2) (.var 2) (.var 4))),
  (.app (.var 0) (.var 4) (.app (.var 1) (.var 2) (.var 3))),
  (.app (.var 0) (.var 4) (.app (.var 0) (.var 2) (.var 2))),
  (.app (.var 0) (.var 1) (.app (.var 0) (.var 2) (.var 3))),
  (.app (.var 0) (.app (.var 0) (.var 1) (.var 3)) (.app (.var 0) (.var 2) (.var 4)))]

def cert5 : List (Term 5) := [
  (.app (.var 0) (.var 1) (.var 2)),
  (.app (.var 0) (.var 1) (.var 4)),
  (.app (.var 0) (.var 2) (.var 1)),
  (.app (.var 0) (.var 3) (.var 4)),
  (.app (.var 0) (.var 4) (.var 1)),
  (.app (.var 0) (.var 4) (.var 3)),
  (.app (.var 0) (.var 0) (.app (.var 1) (.var 1) (.var 2))),
  (.app (.var 0) (.var 0) (.app (.var 1) (.var 3) (.var 4))),
  (.app (.var 0) (.var 4) (.app (.var 1) (.var 2) (.var 3))),
  (.app (.var 0) (.var 2) (.app (.var 0) (.var 1) (.var 1))),
  (.app (.var 0) (.var 3) (.app (.var 0) (.var 1) (.var 4))),
  (.app (.var 0) (.app (.var 0) (.var 1) (.var 2)) (.app (.var 0) (.var 3) (.var 4)))]

def cert6 : List (Term 5) := [
  (.app (.var 0) (.var 0) (.app (.var 1) (.var 1) (.var 2))),
  (.app (.var 0) (.var 0) (.app (.var 3) (.var 4) (.var 4))),
  (.app (.app (.var 1) (.var 3) (.var 4)) (.var 0) (.var 2)),
  (.app (.var 0) (.var 3) (.app (.var 1) (.var 4) (.var 2))),
  (.app (.app (.var 0) (.var 2) (.var 1)) (.var 0) (.var 2)),
  (.app (.var 0) (.app (.var 0) (.var 3) (.var 1)) (.var 1)),
  (.app (.app (.var 1) (.var 4) (.var 2)) (.var 0) (.var 3)),
  (.app (.var 0) (.var 2) (.app (.var 1) (.var 4) (.var 0))),
  (.app (.var 0) (.app (.var 4) (.var 0) (.var 1)) (.var 3)),
  (.app (.var 0) (.app (.var 1) (.var 1) (.var 3)) (.var 2)),
  (.app (.app (.var 2) (.var 4) (.var 4)) (.var 0) (.var 3)),
  (.app (.var 0) (.var 3) (.app (.var 0) (.var 3) (.var 1))),
  (.app (.app (.var 4) (.var 1) (.var 3)) (.var 0) (.var 3)),
  (.app (.app (.var 0) (.var 1) (.var 3)) (.var 0) (.var 3)),
  (.app (.app (.var 1) (.var 0) (.var 3)) (.var 0) (.var 1))]

def cert7 : List (Term 5) := [
  (.app (.var 0) (.app (.var 0) (.var 1) (.var 2)) (.var 1)),
  (.app (.app (.var 1) (.var 2) (.var 0)) (.var 0) (.var 2)),
  (.app (.var 0) (.var 4) (.app (.var 2) (.var 1) (.var 3))),
  (.app (.var 0) (.var 3) (.app (.var 0) (.var 1) (.var 3))),
  (.app (.app (.var 2) (.var 4) (.var 0)) (.var 0) (.var 4)),
  (.app (.var 0) (.var 1) (.app (.var 2) (.var 1) (.var 0))),
  (.app (.app (.var 1) (.var 2) (.var 4)) (.var 0) (.var 3)),
  (.app (.var 0) (.var 4) (.app (.var 0) (.var 1) (.var 4))),
  (.app (.var 0) (.app (.var 1) (.var 0) (.var 4)) (.var 3))]

def cert8 : List (Term 5) := [
  (.app (.var 0) (.var 0) (.app (.var 1) (.var 3) (.var 3))),
  (.app (.var 0) (.var 0) (.app (.var 2) (.var 2) (.var 4))),
  (.app (.var 0) (.app (.var 1) (.var 2) (.var 3)) (.var 4)),
  (.app (.app (.var 1) (.var 3) (.var 2)) (.var 0) (.var 4)),
  (.app (.app (.var 1) (.var 3) (.var 0)) (.var 0) (.var 1)),
  (.app (.var 0) (.var 2) (.app (.var 0) (.var 2) (.var 1))),
  (.app (.var 0) (.app (.var 2) (.var 4) (.var 3)) (.var 1)),
  (.app (.app (.var 0) (.var 3) (.var 2)) (.var 0) (.var 1)),
  (.app (.var 0) (.var 1) (.app (.var 4) (.var 3) (.var 1))),
  (.app (.var 0) (.var 4) (.app (.var 2) (.var 2) (.var 3))),
  (.app (.var 0) (.app (.var 2) (.var 3) (.var 3)) (.var 1)),
  (.app (.app (.var 1) (.var 0) (.var 2)) (.var 0) (.var 2)),
  (.app (.var 0) (.app (.var 0) (.var 3) (.var 4)) (.var 1)),
  (.app (.var 0) (.app (.var 0) (.var 1) (.var 2)) (.var 1)),
  (.app (.var 0) (.var 0) (.app (.var 0) (.var 1) (.var 2)))]

def cert : Fin 9 → List (Term 5) := ![cert0,cert1,cert2,cert3,cert4,cert5,cert6,cert7,cert8]

def check (r : Rep) (d : Dist) (j : Fin 9) : Bool :=
  (cert j).any (fun t => if j.val < 4 then constant (act (op r d) t (word j))
    else missing (act (op r d) t (word j)))

def checkAll (r : Rep) (d : Dist) : Bool := (List.finRange 9).all (check r d)


structure Partial where
  r : Fin 6 → Option Bool
  d : Fin 6 → Option C

def blank : Partial := ⟨fun _ => none, fun _ => none⟩
def Partial.setR (p : Partial) (i : Fin 6) (b : Bool) : Partial :=
  ⟨fun k => if k = i then some b else p.r k, p.d⟩
def Partial.setD (p : Partial) (i : Fin 6) (a : C) : Partial :=
  ⟨p.r, fun k => if k = i then some a else p.d k⟩

def Extends (p : Partial) (r : Rep) (d : Dist) : Prop :=
  (∀ i b, p.r i = some b → r i = b) ∧ (∀ i a, p.d i = some a → d i = a)

theorem extends_blank (r : Rep) (d : Dist) : Extends blank r d := by
  constructor <;> intro i b h <;> contradiction

theorem Extends.setR {p : Partial} {r : Rep} {d : Dist} (h : Extends p r d) (i : Fin 6) :
    Extends (p.setR i (r i)) r d := by
  refine ⟨?_,h.2⟩
  intro j b hb
  by_cases he : j = i
  · subst j; simpa [Partial.setR] using hb
  · exact h.1 _ _ (by simpa [Partial.setR, he] using hb)

theorem Extends.setD {p : Partial} {r : Rep} {d : Dist} (h : Extends p r d) (i : Fin 6) :
    Extends (p.setD i (d i)) r d := by
  refine ⟨h.1,?_⟩
  intro j a ha
  by_cases he : j = i
  · subst j; simpa [Partial.setD] using ha
  · exact h.2 _ _ (by simpa [Partial.setD, he] using ha)

def prep (p : Partial) (a b : C) : Option C := (p.r (idx a b)).map (fun h => if h then b else a)

def pop (p : Partial) (a b c : C) : Option C :=
  if a = b then (if a = c then some a else prep p a c)
  else if a = c then prep p a b
  else if b = c then prep p b a
  else p.d (idx a b)

theorem prep_sound {p : Partial} {r : Rep} {d : Dist} (h : Extends p r d) (a b c : C)
    (hc : prep p a b = some c) : rep r a b = c := by
  cases he : p.r (idx a b) with
  | none => simp [prep, he] at hc
  | some z =>
    have hr := h.1 _ _ he
    simpa [prep, he, rep, hr] using hc

theorem pop_sound {p : Partial} {r : Rep} {d : Dist} (h : Extends p r d) (a b c v : C)
    (hv : pop p a b c = some v) : op r d a b c = v := by
  by_cases hab : a = b
  · by_cases hac : a = c
    · simpa only [pop, op, ite_eq_left hab, ite_eq_left hac, Option.some.injEq] using hv
    · simpa only [op, ite_eq_left hab, ite_eq_right hac] using prep_sound h a c v (by simpa only [pop, ite_eq_left hab, ite_eq_right hac] using hv)
  · by_cases hac : a = c
    · simpa only [op, ite_eq_right hab, ite_eq_left hac] using prep_sound h a b v (by simpa only [pop, ite_eq_right hab, ite_eq_left hac] using hv)
    · by_cases hbc : b = c
      · simpa only [op, ite_eq_right hab, ite_eq_right hac, ite_eq_left hbc] using prep_sound h b a v (by simpa only [pop, ite_eq_right hab, ite_eq_right hac, ite_eq_left hbc] using hv)
      · simpa only [op, ite_eq_right hab, ite_eq_right hac, ite_eq_right hbc] using h.2 (idx a b) v (by simpa only [pop, ite_eq_right hab, ite_eq_right hac, ite_eq_right hbc] using hv)

def peval (p : Partial) (t : Term 5) (x : Word C) : Option C :=
  match t with
  | .var i => some (x i)
  | .app a b c => do
    let va ← peval p a x
    let vb ← peval p b x
    let vc ← peval p c x
    pop p va vb vc

theorem peval_sound {p : Partial} {r : Rep} {d : Dist} (h : Extends p r d) (t : Term 5)
    (x : Word C) (v : C) (hv : peval p t x = some v) : t.eval (op r d) x = v := by
  induction t generalizing v with
  | var i => simpa [peval, Term.eval] using hv
  | app a b c ha hb hc =>
    cases ea : peval p a x with
    | none => simp [peval, ea] at hv
    | some va =>
      cases eb : peval p b x with
      | none => simp [peval, ea, eb] at hv
      | some vb =>
        cases ec : peval p c x with
        | none => simp [peval, ea, eb, ec] at hv
        | some vc =>
          have hv' : pop p va vb vc = some v := by simpa [peval, ea, eb, ec] using hv
          simpa only [Term.eval, ha va ea, hb vb eb, hc vc ec] using pop_sound h va vb vc v hv'

def leafTerm (j : Fin 9) (k : Nat) : Term 5 := (cert j)[k]?.getD (.var 0)
def testWord (j : Fin 9) (x : Word C) : Bool := if j.val < 4 then constant x else missing x

def verifyLeaf (j : Fin 9) (p : Partial) (k : Nat) : Bool :=
  let out := fun i => peval p (leafTerm j k) (rot (word j) i)
  (List.finRange 5).all (fun i => (out i).isSome) && testWord j (fun i => (out i).getD 0)

theorem verifyLeaf_sound {j : Fin 9} {p : Partial} {r : Rep} {d : Dist}
    (h : Extends p r d) (k : Nat) (hv : verifyLeaf j p k = true) :
    testWord j (act (op r d) (leafTerm j k) (word j)) = true := by
  have hh := Bool.and_eq_true_iff.mp hv
  have he : (fun i => (peval p (leafTerm j k) (rot (word j) i)).getD 0) =
      act (op r d) (leafTerm j k) (word j) := by
    funext i
    have hi := (List.all_eq_true.mp hh.1) i (List.mem_finRange i)
    cases e : peval p (leafTerm j k) (rot (word j) i) with
    | none => simp [e] at hi
    | some v =>
      simp only [Option.getD_some, act]
      exact (peval_sound h _ _ v e).symm
  exact he ▸ hh.2

inductive Tree
  | leaf (k : Nat)
  | splitR (i : Fin 6) (no yes : Tree)
  | splitD (i : Fin 6) (a b c : Tree)

def verify (j : Fin 9) (p : Partial) (t : Tree) : Bool :=
  match t with
  | .leaf k => verifyLeaf j p k
  | .splitR i a b => verify j (p.setR i false) a && verify j (p.setR i true) b
  | .splitD i a b c => verify j (p.setD i 0) a && (verify j (p.setD i 1) b && verify j (p.setD i 2) c)

theorem verify_sound (j : Fin 9) (t : Tree) (p : Partial) (r : Rep) (d : Dist)
    (h : Extends p r d) (hv : verify j p t = true) :
    ∃ t : Term 5, testWord j (act (op r d) t (word j)) = true := by
  induction t generalizing p with
  | leaf k => exact ⟨leafTerm j k,verifyLeaf_sound h k hv⟩
  | splitR i a b ha hb =>
    have hh := Bool.and_eq_true_iff.mp hv
    cases e : r i
    · exact ha _ (e ▸ h.setR i) hh.1
    · exact hb _ (e ▸ h.setR i) hh.2
  | splitD i a b c ha hb hc =>
    have hh := Bool.and_eq_true_iff.mp hv
    have hh' := Bool.and_eq_true_iff.mp hh.2
    have hd : d i = 0 ∨ d i = 1 ∨ d i = 2 := (by decide : ∀ a : C, a = 0 ∨ a = 1 ∨ a = 2) (d i)
    rcases hd with hd|hd|hd
    · exact ha _ (hd ▸ h.setD i) hh.1
    · exact hb _ (hd ▸ h.setD i) hh'.1
    · exact hc _ (hd ▸ h.setD i) hh'.2

private def certTree0_1 : Tree :=
  (.leaf 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK0_1 : verify 0 (blank) certTree0_1 = true := by rfl

theorem checked0 (r : Rep) (d : Dist) :
    ∃ t : Term 5, testWord 0 (act (op r d) t (word 0)) = true :=
  verify_sound 0 certTree0_1 blank r d (extends_blank r d) certOK0_1

private def certTree1_2 : Tree :=
  (.splitR 0 (.leaf 0) (.leaf 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK1_2 : verify 1 (blank) certTree1_2 = true := by rfl

theorem checked1 (r : Rep) (d : Dist) :
    ∃ t : Term 5, testWord 1 (act (op r d) t (word 1)) = true :=
  verify_sound 1 certTree1_2 blank r d (extends_blank r d) certOK1_2

private def certTree2_3 : Tree :=
  (.splitR 0 (.splitR 2 (.leaf 0) (.leaf 0)) (.splitR 2 (.leaf 0) (.leaf 0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK2_3 : verify 2 (blank) certTree2_3 = true := by rfl

theorem checked2 (r : Rep) (d : Dist) :
    ∃ t : Term 5, testWord 2 (act (op r d) t (word 2)) = true :=
  verify_sound 2 certTree2_3 blank r d (extends_blank r d) certOK2_3

private def certTree3_4 : Tree :=
  (.splitR 0 (.splitR 2 (.leaf 0) (.leaf 0)) (.splitR 2 (.leaf 0) (.leaf 0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK3_4 : verify 3 (blank) certTree3_4 = true := by rfl

theorem checked3 (r : Rep) (d : Dist) :
    ∃ t : Term 5, testWord 3 (act (op r d) t (word 3)) = true :=
  verify_sound 3 certTree3_4 blank r d (extends_blank r d) certOK3_4

private def certTree4_5 : Tree :=
  (.splitR 1 (.splitR 2 (.splitR 4 (.splitD 3 (.leaf 0) (.leaf 0) (.leaf 0)) (.leaf 6)) (.splitR 4 (.leaf
  6) (.leaf 6))) (.splitR 4 (.splitR 2 (.splitD 3 (.leaf 0) (.splitR 3 (.splitR 5 (.leaf 9) (.splitD 0
  (.leaf 1) (.splitD 2 (.leaf 3) (.splitD 4 (.leaf 2) (.leaf 11) (.leaf 2)) (.leaf 3)) (.leaf 1))) (.leaf
  6)) (.leaf 0)) (.leaf 7)) (.splitR 2 (.splitD 3 (.leaf 0) (.splitD 0 (.leaf 1) (.leaf 10) (.leaf 1))
  (.leaf 0)) (.leaf 7))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK4_5 : verify 4 ((blank).setR 0 false) certTree4_5 = true := by rfl

private def certTree4_6 : Tree :=
  (.splitR 2 (.splitR 4 (.splitD 0 (.leaf 1) (.leaf 1) (.splitD 3 (.leaf 0) (.leaf 0) (.splitR 3 (.leaf 10)
  (.splitD 5 (.leaf 5) (.leaf 5) (.splitR 5 (.splitD 4 (.leaf 2) (.leaf 2) (.leaf 11)) (.leaf 7))))))
  (.leaf 6)) (.splitR 4 (.splitD 0 (.leaf 1) (.leaf 1) (.splitD 3 (.leaf 0) (.leaf 0) (.splitR 3 (.leaf 10)
  (.splitD 5 (.leaf 5) (.leaf 5) (.leaf 9))))) (.leaf 6)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK4_6 : verify 4 (((blank).setR 0 true).setR 1 false) certTree4_6 = true := by rfl

private def certTree4_7 : Tree :=
  (.splitR 2 (.splitR 3 (.leaf 6) (.leaf 6)) (.splitR 5 (.leaf 7) (.splitD 0 (.splitD 1 (.splitD 3 (.splitD
  2 (.splitD 4 (.leaf 11) (.leaf 2) (.leaf 2)) (.leaf 3) (.leaf 3)) (.leaf 0) (.leaf 0)) (.leaf 4) (.leaf
  4)) (.leaf 1) (.leaf 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK4_7 : verify 4 ((((blank).setR 0 true).setR 1 true).setR 4 false) certTree4_7 = true := by rfl

private def certTree4_8 : Tree :=
  (.splitR 3 (.leaf 6) (.splitD 0 (.splitD 1 (.splitD 3 (.splitD 2 (.splitD 4 (.leaf 11) (.leaf 2) (.leaf
  2)) (.leaf 3) (.leaf 3)) (.leaf 0) (.leaf 0)) (.leaf 4) (.leaf 4)) (.leaf 1) (.leaf 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK4_8 : verify 4 (((((blank).setR 0 true).setR 1 true).setR 4 true).setR 2 false) certTree4_8 = true := by rfl

private def certTree4_9 : Tree :=
  (.splitR 3 (.leaf 6) (.splitR 5 (.leaf 7) (.splitD 0 (.splitD 1 (.splitD 3 (.splitD 2 (.splitD 4 (.leaf
  11) (.leaf 2) (.leaf 2)) (.leaf 3) (.leaf 3)) (.leaf 0) (.leaf 0)) (.leaf 4) (.leaf 4)) (.leaf 1) (.leaf
  1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK4_9 : verify 4 (((((blank).setR 0 true).setR 1 true).setR 4 true).setR 2 true) certTree4_9 = true := by rfl

private def certTree4_10 : Tree := .splitR 2 certTree4_8 certTree4_9

private theorem certOK4_10 : verify 4 ((((blank).setR 0 true).setR 1 true).setR 4 true) certTree4_10 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK4_8, certOK4_9⟩

private def certTree4_11 : Tree := .splitR 4 certTree4_7 certTree4_10

private theorem certOK4_11 : verify 4 (((blank).setR 0 true).setR 1 true) certTree4_11 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK4_7, certOK4_10⟩

private def certTree4_12 : Tree := .splitR 1 certTree4_6 certTree4_11

private theorem certOK4_12 : verify 4 ((blank).setR 0 true) certTree4_12 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK4_6, certOK4_11⟩

private def certTree4_13 : Tree := .splitR 0 certTree4_5 certTree4_12

private theorem certOK4_13 : verify 4 (blank) certTree4_13 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK4_5, certOK4_12⟩

theorem checked4 (r : Rep) (d : Dist) :
    ∃ t : Term 5, testWord 4 (act (op r d) t (word 4)) = true :=
  verify_sound 4 certTree4_13 blank r d (extends_blank r d) certOK4_13

private def certTree5_14 : Tree :=
  (.splitR 2 (.splitR 4 (.splitD 2 (.leaf 0) (.leaf 0) (.leaf 0)) (.leaf 6)) (.splitR 4 (.leaf 6) (.leaf
  6)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK5_14 : verify 5 (((blank).setR 0 false).setR 1 false) certTree5_14 = true := by rfl

private def certTree5_15 : Tree :=
  (.splitR 4 (.splitD 2 (.leaf 0) (.splitD 3 (.leaf 2) (.splitR 3 (.splitR 5 (.splitD 1 (.leaf 1) (.leaf
  10) (.leaf 1)) (.splitD 5 (.leaf 3) (.leaf 11) (.leaf 3))) (.leaf 6)) (.leaf 2)) (.leaf 0)) (.splitD 2
  (.leaf 0) (.splitR 3 (.leaf 6) (.leaf 6)) (.leaf 0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK5_15 : verify 5 ((((blank).setR 0 false).setR 1 true).setR 2 false) certTree5_15 = true := by rfl

private def certTree5_16 : Tree :=
  (.splitR 4 (.splitD 2 (.leaf 0) (.splitD 3 (.leaf 2) (.splitR 3 (.splitR 5 (.splitD 1 (.leaf 1) (.leaf
  10) (.leaf 1)) (.splitD 4 (.leaf 5) (.leaf 7) (.leaf 5))) (.leaf 6)) (.leaf 2)) (.leaf 0)) (.splitD 2
  (.leaf 0) (.splitD 3 (.leaf 2) (.leaf 9) (.leaf 2)) (.leaf 0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK5_16 : verify 5 ((((blank).setR 0 false).setR 1 true).setR 2 true) certTree5_16 = true := by rfl

private def certTree5_17 : Tree := .splitR 2 certTree5_15 certTree5_16

private theorem certOK5_17 : verify 5 (((blank).setR 0 false).setR 1 true) certTree5_17 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK5_15, certOK5_16⟩

private def certTree5_18 : Tree := .splitR 1 certTree5_14 certTree5_17

private theorem certOK5_18 : verify 5 ((blank).setR 0 false) certTree5_18 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK5_14, certOK5_17⟩

private def certTree5_19 : Tree :=
  (.splitR 2 (.splitR 4 (.splitD 1 (.leaf 1) (.leaf 1) (.splitD 2 (.leaf 0) (.leaf 0) (.splitR 3 (.leaf 9)
  (.splitR 5 (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 11)) (.splitD 3 (.leaf 2) (.leaf 2) (.splitD 4 (.leaf 5)
  (.leaf 5) (.leaf 7))))))) (.leaf 6)) (.splitR 4 (.splitD 1 (.leaf 1) (.leaf 1) (.splitD 2 (.leaf 0)
  (.leaf 0) (.splitR 3 (.leaf 9) (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 10))))) (.leaf 6)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK5_19 : verify 5 (((blank).setR 0 true).setR 1 false) certTree5_19 = true := by rfl

private def certTree5_20 : Tree :=
  (.splitR 3 (.splitR 4 (.leaf 6) (.leaf 6)) (.splitR 4 (.leaf 6) (.splitR 5 (.splitD 1 (.splitD 0 (.splitD
  2 (.splitD 4 (.leaf 8) (.leaf 5) (.leaf 5)) (.leaf 0) (.leaf 0)) (.leaf 4) (.leaf 4)) (.leaf 1) (.leaf
  1)) (.splitD 1 (.splitD 0 (.splitD 2 (.splitD 4 (.leaf 8) (.leaf 5) (.leaf 5)) (.leaf 0) (.leaf 0))
  (.leaf 4) (.leaf 4)) (.leaf 1) (.leaf 1)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK5_20 : verify 5 ((((blank).setR 0 true).setR 1 true).setR 2 false) certTree5_20 = true := by rfl

private def certTree5_21 : Tree :=
  (.splitR 4 (.splitR 5 (.splitD 1 (.leaf 10) (.leaf 1) (.leaf 1)) (.splitD 0 (.splitD 1 (.splitD 2
  (.splitD 4 (.leaf 8) (.leaf 5) (.leaf 5)) (.leaf 0) (.leaf 0)) (.leaf 1) (.leaf 1)) (.leaf 4) (.leaf 4)))
  (.leaf 6))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK5_21 : verify 5 (((((blank).setR 0 true).setR 1 true).setR 2 true).setR 3 false) certTree5_21 = true := by rfl

private def certTree5_22 : Tree :=
  (.splitR 5 (.splitD 1 (.leaf 10) (.leaf 1) (.leaf 1)) (.splitD 0 (.splitD 1 (.splitD 2 (.splitD 4 (.leaf
  8) (.leaf 5) (.leaf 5)) (.leaf 0) (.leaf 0)) (.leaf 1) (.leaf 1)) (.leaf 4) (.leaf 4)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK5_22 : verify 5 (((((blank).setR 0 true).setR 1 true).setR 2 true).setR 3 true) certTree5_22 = true := by rfl

private def certTree5_23 : Tree := .splitR 3 certTree5_21 certTree5_22

private theorem certOK5_23 : verify 5 ((((blank).setR 0 true).setR 1 true).setR 2 true) certTree5_23 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK5_21, certOK5_22⟩

private def certTree5_24 : Tree := .splitR 2 certTree5_20 certTree5_23

private theorem certOK5_24 : verify 5 (((blank).setR 0 true).setR 1 true) certTree5_24 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK5_20, certOK5_23⟩

private def certTree5_25 : Tree := .splitR 1 certTree5_19 certTree5_24

private theorem certOK5_25 : verify 5 ((blank).setR 0 true) certTree5_25 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK5_19, certOK5_24⟩

private def certTree5_26 : Tree := .splitR 0 certTree5_18 certTree5_25

private theorem certOK5_26 : verify 5 (blank) certTree5_26 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK5_18, certOK5_25⟩

theorem checked5 (r : Rep) (d : Dist) :
    ∃ t : Term 5, testWord 5 (act (op r d) t (word 5)) = true :=
  verify_sound 5 certTree5_26 blank r d (extends_blank r d) certOK5_26

private def certTree6_27 : Tree :=
  (.splitD 2 (.leaf 4) (.leaf 4) (.splitR 5 (.splitD 4 (.leaf 10) (.leaf 10) (.splitR 4 (.splitD 5 (.leaf
  4) (.leaf 4) (.splitD 3 (.leaf 9) (.leaf 8) (.splitD 0 (.leaf 2) (.leaf 2) (.leaf 2)))) (.leaf 0)))
  (.leaf 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_27 : verify 6 (((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 false) certTree6_27 = true := by rfl

private def certTree6_28 : Tree :=
  (.splitR 5 (.leaf 1) (.splitD 0 (.splitD 5 (.splitD 2 (.leaf 3) (.leaf 3) (.leaf 3)) (.leaf 10) (.leaf
  10)) (.splitD 2 (.splitD 4 (.leaf 7) (.leaf 7) (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3))) (.splitD 4
  (.leaf 7) (.leaf 7) (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 10))) (.splitD 5 (.leaf 3) (.leaf 5) (.leaf
  3))) (.splitD 5 (.splitD 2 (.leaf 3) (.leaf 3) (.leaf 3)) (.leaf 10) (.leaf 10))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_28 : verify 6 (((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 0).setR 4 false) certTree6_28 = true := by rfl

private def certTree6_29 : Tree :=
  (.leaf 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_29 : verify 6 (((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 0).setR 4 true) certTree6_29 = true := by rfl

private def certTree6_30 : Tree := .splitR 4 certTree6_28 certTree6_29

private theorem certOK6_30 : verify 6 ((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 0) certTree6_30 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_28, certOK6_29⟩

private def certTree6_31 : Tree :=
  (.splitD 5 (.leaf 3) (.leaf 3) (.splitR 5 (.leaf 1) (.leaf 10)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_31 : verify 6 (((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 1).setD 2 0) certTree6_31 = true := by rfl

private def certTree6_32 : Tree :=
  (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_32 : verify 6 (((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 1).setD 2 1) certTree6_32 = true := by rfl

private def certTree6_33 : Tree :=
  (.splitR 5 (.leaf 1) (.splitD 5 (.splitD 0 (.splitR 4 (.splitD 3 (.splitD 4 (.leaf 2) (.leaf 2) (.leaf
  2)) (.leaf 8) (.leaf 8)) (.leaf 0)) (.splitR 4 (.splitD 3 (.splitD 4 (.leaf 2) (.leaf 2) (.leaf 2))
  (.leaf 8) (.leaf 8)) (.leaf 0)) (.splitR 4 (.splitD 3 (.splitD 4 (.leaf 2) (.leaf 8) (.leaf 2)) (.leaf 8)
  (.leaf 8)) (.leaf 0))) (.leaf 3) (.leaf 3)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_33 : verify 6 (((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 1).setD 2 2) certTree6_33 = true := by rfl

private def certTree6_34 : Tree := .splitD 2 certTree6_31 certTree6_32 certTree6_33

private theorem certOK6_34 : verify 6 ((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 1) certTree6_34 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_31, Bool.and_eq_true_iff.mpr ⟨certOK6_32, certOK6_33⟩⟩

private def certTree6_35 : Tree :=
  (.splitR 5 (.leaf 1) (.splitD 5 (.splitD 2 (.leaf 3) (.splitD 3 (.splitD 4 (.leaf 2) (.leaf 2) (.leaf 2))
  (.leaf 8) (.leaf 8)) (.leaf 3)) (.leaf 10) (.leaf 10)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_35 : verify 6 ((((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 2).setR 4 false).setD 0 0) certTree6_35 = true := by rfl

private def certTree6_36 : Tree :=
  (.splitD 4 (.leaf 7) (.leaf 7) (.splitR 5 (.leaf 1) (.splitD 5 (.splitD 3 (.leaf 2) (.leaf 2) (.leaf 8))
  (.leaf 10) (.leaf 10))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_36 : verify 6 ((((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 2).setR 4 false).setD 0 1) certTree6_36 = true := by rfl

private def certTree6_37 : Tree :=
  (.splitR 5 (.leaf 1) (.splitD 5 (.splitD 2 (.leaf 3) (.splitD 3 (.splitD 4 (.leaf 2) (.leaf 8) (.leaf 2))
  (.leaf 8) (.leaf 8)) (.leaf 3)) (.leaf 10) (.leaf 10)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_37 : verify 6 ((((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 2).setR 4 false).setD 0 2) certTree6_37 = true := by rfl

private def certTree6_38 : Tree := .splitD 0 certTree6_35 certTree6_36 certTree6_37

private theorem certOK6_38 : verify 6 (((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 2).setR 4 false) certTree6_38 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_35, Bool.and_eq_true_iff.mpr ⟨certOK6_36, certOK6_37⟩⟩

private def certTree6_39 : Tree :=
  (.leaf 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_39 : verify 6 (((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 2).setR 4 true) certTree6_39 = true := by rfl

private def certTree6_40 : Tree := .splitR 4 certTree6_38 certTree6_39

private theorem certOK6_40 : verify 6 ((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 2) certTree6_40 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_38, certOK6_39⟩

private def certTree6_41 : Tree := .splitD 1 certTree6_30 certTree6_34 certTree6_40

private theorem certOK6_41 : verify 6 (((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true) certTree6_41 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_30, Bool.and_eq_true_iff.mpr ⟨certOK6_34, certOK6_40⟩⟩

private def certTree6_42 : Tree := .splitR 1 certTree6_27 certTree6_41

private theorem certOK6_42 : verify 6 ((((blank).setR 0 false).setR 2 false).setR 3 false) certTree6_42 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_27, certOK6_41⟩

private def certTree6_43 : Tree :=
  (.splitD 1 (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3)) (.splitD 3 (.splitD 5 (.leaf 3) (.leaf 3) (.splitR 5
  (.splitR 4 (.leaf 0) (.leaf 5)) (.leaf 1))) (.splitD 5 (.leaf 3) (.leaf 3) (.splitR 5 (.splitR 4 (.leaf
  0) (.leaf 5)) (.leaf 1))) (.splitD 5 (.leaf 3) (.leaf 3) (.splitR 5 (.splitR 4 (.leaf 0) (.leaf 5))
  (.leaf 1)))) (.splitR 4 (.leaf 0) (.leaf 9)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_43 : verify 6 ((((((blank).setR 0 false).setR 2 false).setR 3 true).setR 1 false).setD 2 0) certTree6_43 = true := by rfl

private def certTree6_44 : Tree :=
  (.splitD 1 (.splitR 4 (.leaf 0) (.leaf 9)) (.splitD 3 (.splitR 5 (.splitD 4 (.leaf 8) (.leaf 8) (.splitD
  5 (.leaf 3) (.leaf 3) (.leaf 3))) (.leaf 1)) (.splitR 5 (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3)) (.leaf
  1)) (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3))) (.splitR 4 (.leaf 0) (.leaf 9)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_44 : verify 6 ((((((blank).setR 0 false).setR 2 false).setR 3 true).setR 1 false).setD 2 1) certTree6_44 = true := by rfl

private def certTree6_45 : Tree :=
  (.splitR 5 (.splitR 4 (.leaf 0) (.splitD 0 (.leaf 7) (.splitD 1 (.leaf 9) (.splitD 3 (.splitD 4 (.leaf 2)
  (.leaf 2) (.leaf 7)) (.splitD 4 (.leaf 2) (.leaf 2) (.leaf 7)) (.splitD 4 (.leaf 7) (.leaf 2) (.leaf 7)))
  (.leaf 9)) (.leaf 7))) (.leaf 1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_45 : verify 6 ((((((blank).setR 0 false).setR 2 false).setR 3 true).setR 1 false).setD 2 2) certTree6_45 = true := by rfl

private def certTree6_46 : Tree := .splitD 2 certTree6_43 certTree6_44 certTree6_45

private theorem certOK6_46 : verify 6 (((((blank).setR 0 false).setR 2 false).setR 3 true).setR 1 false) certTree6_46 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_43, Bool.and_eq_true_iff.mpr ⟨certOK6_44, certOK6_45⟩⟩

private def certTree6_47 : Tree :=
  (.splitD 1 (.splitR 4 (.leaf 0) (.leaf 9)) (.splitD 2 (.splitR 5 (.leaf 1) (.splitD 5 (.leaf 3) (.leaf 3)
  (.leaf 10))) (.splitR 5 (.leaf 1) (.splitD 3 (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3)) (.leaf 8) (.leaf
  8))) (.splitR 5 (.leaf 1) (.splitD 5 (.splitD 0 (.leaf 7) (.splitR 4 (.leaf 0) (.leaf 4)) (.splitR 4
  (.leaf 0) (.leaf 4))) (.leaf 3) (.leaf 3)))) (.splitR 4 (.leaf 0) (.leaf 9)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_47 : verify 6 (((((blank).setR 0 false).setR 2 false).setR 3 true).setR 1 true) certTree6_47 = true := by rfl

private def certTree6_48 : Tree := .splitR 1 certTree6_46 certTree6_47

private theorem certOK6_48 : verify 6 ((((blank).setR 0 false).setR 2 false).setR 3 true) certTree6_48 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_46, certOK6_47⟩

private def certTree6_49 : Tree := .splitR 3 certTree6_42 certTree6_48

private theorem certOK6_49 : verify 6 (((blank).setR 0 false).setR 2 false) certTree6_49 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_42, certOK6_48⟩

private def certTree6_50 : Tree :=
  (.splitD 1 (.splitD 2 (.leaf 4) (.leaf 4) (.splitR 5 (.leaf 1) (.leaf 1))) (.splitD 2 (.leaf 4) (.leaf 4)
  (.splitR 5 (.leaf 1) (.leaf 1))) (.splitR 4 (.splitD 2 (.leaf 4) (.leaf 4) (.splitR 5 (.leaf 1) (.leaf
  1))) (.leaf 0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_50 : verify 6 (((((blank).setR 0 false).setR 2 true).setR 1 false).setR 3 false) certTree6_50 = true := by rfl

private def certTree6_51 : Tree :=
  (.splitD 1 (.splitD 2 (.splitR 5 (.leaf 1) (.leaf 1)) (.splitR 5 (.leaf 1) (.leaf 1)) (.splitR 5 (.leaf
  1) (.leaf 1))) (.splitD 2 (.splitR 5 (.leaf 1) (.leaf 1)) (.splitR 5 (.leaf 1) (.leaf 1)) (.splitR 5
  (.leaf 1) (.leaf 1))) (.splitR 4 (.leaf 0) (.leaf 0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_51 : verify 6 (((((blank).setR 0 false).setR 2 true).setR 1 false).setR 3 true) certTree6_51 = true := by rfl

private def certTree6_52 : Tree := .splitR 3 certTree6_50 certTree6_51

private theorem certOK6_52 : verify 6 ((((blank).setR 0 false).setR 2 true).setR 1 false) certTree6_52 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_50, certOK6_51⟩

private def certTree6_53 : Tree :=
  (.splitD 2 (.splitR 4 (.splitD 3 (.leaf 9) (.splitD 5 (.leaf 3) (.leaf 5) (.leaf 3)) (.leaf 9)) (.leaf
  0)) (.splitD 5 (.leaf 3) (.leaf 5) (.leaf 6)) (.splitD 5 (.leaf 3) (.splitR 4 (.splitD 3 (.leaf 9)
  (.splitR 5 (.leaf 1) (.leaf 5)) (.leaf 9)) (.leaf 0)) (.leaf 3)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_53 : verify 6 ((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 1 0) certTree6_53 = true := by rfl

private def certTree6_54 : Tree :=
  (.splitD 2 (.leaf 9) (.splitD 0 (.leaf 7) (.splitD 5 (.leaf 3) (.leaf 5) (.splitR 5 (.leaf 1) (.leaf
  11))) (.leaf 7)) (.leaf 9))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_54 : verify 6 ((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 1 1).setR 4 false).setD 3 0) certTree6_54 = true := by rfl

private def certTree6_55 : Tree :=
  (.splitD 2 (.splitD 5 (.leaf 3) (.leaf 5) (.leaf 3)) (.splitD 5 (.leaf 3) (.leaf 5) (.splitR 5 (.leaf 1)
  (.leaf 11))) (.splitR 5 (.leaf 1) (.splitD 4 (.leaf 2) (.leaf 2) (.splitD 5 (.leaf 2) (.leaf 5) (.leaf
  2)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_55 : verify 6 (((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 1 1).setR 4 false).setD 3 1).setD 0 0) certTree6_55 = true := by rfl

private def certTree6_56 : Tree :=
  (.splitD 2 (.splitD 5 (.leaf 3) (.leaf 5) (.leaf 3)) (.splitD 5 (.leaf 3) (.leaf 5) (.splitR 5 (.leaf 1)
  (.leaf 11))) (.splitR 5 (.leaf 1) (.splitD 4 (.leaf 7) (.leaf 7) (.splitD 5 (.leaf 3) (.leaf 5) (.leaf
  3)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_56 : verify 6 (((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 1 1).setR 4 false).setD 3 1).setD 0 1) certTree6_56 = true := by rfl

private def certTree6_57 : Tree :=
  (.splitD 2 (.splitD 5 (.leaf 3) (.leaf 5) (.leaf 3)) (.splitD 5 (.leaf 3) (.leaf 5) (.splitR 5 (.leaf 1)
  (.leaf 11))) (.splitR 5 (.leaf 1) (.splitD 4 (.leaf 2) (.splitD 5 (.leaf 3) (.leaf 5) (.leaf 3)) (.splitD
  5 (.leaf 2) (.leaf 5) (.leaf 2)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_57 : verify 6 (((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 1 1).setR 4 false).setD 3 1).setD 0 2) certTree6_57 = true := by rfl

private def certTree6_58 : Tree := .splitD 0 certTree6_55 certTree6_56 certTree6_57

private theorem certOK6_58 : verify 6 ((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 1 1).setR 4 false).setD 3 1) certTree6_58 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_55, Bool.and_eq_true_iff.mpr ⟨certOK6_56, certOK6_57⟩⟩

private def certTree6_59 : Tree :=
  (.splitD 5 (.splitD 0 (.leaf 7) (.splitD 2 (.leaf 3) (.leaf 3) (.leaf 3)) (.leaf 7)) (.splitD 0 (.leaf 7)
  (.splitD 2 (.leaf 5) (.leaf 5) (.leaf 9)) (.leaf 7)) (.splitR 5 (.leaf 1) (.splitD 2 (.leaf 3) (.leaf 11)
  (.leaf 3))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_59 : verify 6 ((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 1 1).setR 4 false).setD 3 2) certTree6_59 = true := by rfl

private def certTree6_60 : Tree := .splitD 3 certTree6_54 certTree6_58 certTree6_59

private theorem certOK6_60 : verify 6 (((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 1 1).setR 4 false) certTree6_60 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_54, Bool.and_eq_true_iff.mpr ⟨certOK6_58, certOK6_59⟩⟩

private def certTree6_61 : Tree :=
  (.leaf 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_61 : verify 6 (((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 1 1).setR 4 true) certTree6_61 = true := by rfl

private def certTree6_62 : Tree := .splitR 4 certTree6_60 certTree6_61

private theorem certOK6_62 : verify 6 ((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 1 1) certTree6_62 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_60, certOK6_61⟩

private def certTree6_63 : Tree :=
  (.splitD 3 (.leaf 9) (.splitD 5 (.leaf 5) (.splitD 0 (.splitD 4 (.leaf 2) (.leaf 2) (.leaf 6)) (.splitD 4
  (.leaf 6) (.leaf 7) (.leaf 6)) (.splitD 4 (.leaf 2) (.leaf 12) (.leaf 6))) (.leaf 5)) (.leaf 9))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_63 : verify 6 ((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 1 2).setR 4 false).setD 2 0) certTree6_63 = true := by rfl

private def certTree6_64 : Tree :=
  (.splitD 3 (.leaf 7) (.splitD 5 (.leaf 3) (.splitD 4 (.leaf 2) (.leaf 2) (.leaf 6)) (.splitR 5 (.leaf 1)
  (.leaf 10))) (.leaf 7))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_64 : verify 6 (((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 1 2).setR 4 false).setD 2 1).setD 0 0) certTree6_64 = true := by rfl

private def certTree6_65 : Tree :=
  (.splitR 5 (.leaf 1) (.splitD 5 (.leaf 10) (.splitD 3 (.splitD 4 (.leaf 6) (.leaf 7) (.leaf 6)) (.splitD
  4 (.leaf 6) (.leaf 7) (.leaf 6)) (.splitD 4 (.leaf 6) (.leaf 13) (.leaf 6))) (.leaf 10)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_65 : verify 6 (((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 1 2).setR 4 false).setD 2 1).setD 0 1) certTree6_65 = true := by rfl

private def certTree6_66 : Tree :=
  (.splitD 3 (.leaf 7) (.splitD 5 (.leaf 3) (.splitD 4 (.leaf 2) (.leaf 12) (.leaf 6)) (.splitR 5 (.leaf 1)
  (.leaf 10))) (.leaf 7))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_66 : verify 6 (((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 1 2).setR 4 false).setD 2 1).setD 0 2) certTree6_66 = true := by rfl

private def certTree6_67 : Tree := .splitD 0 certTree6_64 certTree6_65 certTree6_66

private theorem certOK6_67 : verify 6 ((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 1 2).setR 4 false).setD 2 1) certTree6_67 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_64, Bool.and_eq_true_iff.mpr ⟨certOK6_65, certOK6_66⟩⟩

private def certTree6_68 : Tree :=
  (.splitR 5 (.leaf 1) (.splitD 3 (.leaf 9) (.splitD 0 (.splitD 4 (.leaf 2) (.leaf 2) (.leaf 12)) (.splitD
  4 (.leaf 7) (.leaf 7) (.leaf 12)) (.splitD 4 (.leaf 2) (.leaf 12) (.leaf 12))) (.leaf 9)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_68 : verify 6 ((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 1 2).setR 4 false).setD 2 2) certTree6_68 = true := by rfl

private def certTree6_69 : Tree := .splitD 2 certTree6_63 certTree6_67 certTree6_68

private theorem certOK6_69 : verify 6 (((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 1 2).setR 4 false) certTree6_69 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_63, Bool.and_eq_true_iff.mpr ⟨certOK6_67, certOK6_68⟩⟩

private def certTree6_70 : Tree :=
  (.leaf 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_70 : verify 6 (((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 1 2).setR 4 true) certTree6_70 = true := by rfl

private def certTree6_71 : Tree := .splitR 4 certTree6_69 certTree6_70

private theorem certOK6_71 : verify 6 ((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 1 2) certTree6_71 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_69, certOK6_70⟩

private def certTree6_72 : Tree := .splitD 1 certTree6_53 certTree6_62 certTree6_71

private theorem certOK6_72 : verify 6 (((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false) certTree6_72 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_53, Bool.and_eq_true_iff.mpr ⟨certOK6_62, certOK6_71⟩⟩

private def certTree6_73 : Tree :=
  (.splitD 2 (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR 5 (.leaf 1) (.splitD 5 (.leaf 3) (.leaf 6) (.leaf
  6))) (.splitR 5 (.leaf 1) (.splitD 5 (.leaf 3) (.leaf 5) (.leaf 3))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_73 : verify 6 ((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 true).setD 1 0) certTree6_73 = true := by rfl

private def certTree6_74 : Tree :=
  (.splitD 2 (.splitD 3 (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR 4 (.leaf 0) (.leaf 0)) (.splitD 5 (.leaf
  3) (.leaf 5) (.leaf 3))) (.splitD 3 (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR 4 (.leaf 0) (.leaf 0))
  (.splitD 5 (.leaf 3) (.leaf 14) (.splitR 5 (.leaf 1) (.leaf 11)))) (.splitR 5 (.leaf 1) (.splitD 3
  (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR 4 (.leaf 0) (.leaf 0)) (.splitD 5 (.leaf 3) (.leaf 5) (.leaf
  3)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_74 : verify 6 ((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 true).setD 1 1) certTree6_74 = true := by rfl

private def certTree6_75 : Tree :=
  (.splitR 4 (.leaf 0) (.leaf 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_75 : verify 6 ((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 true).setD 1 2) certTree6_75 = true := by rfl

private def certTree6_76 : Tree := .splitD 1 certTree6_73 certTree6_74 certTree6_75

private theorem certOK6_76 : verify 6 (((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 true) certTree6_76 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_73, Bool.and_eq_true_iff.mpr ⟨certOK6_74, certOK6_75⟩⟩

private def certTree6_77 : Tree := .splitR 3 certTree6_72 certTree6_76

private theorem certOK6_77 : verify 6 ((((blank).setR 0 false).setR 2 true).setR 1 true) certTree6_77 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_72, certOK6_76⟩

private def certTree6_78 : Tree := .splitR 1 certTree6_52 certTree6_77

private theorem certOK6_78 : verify 6 (((blank).setR 0 false).setR 2 true) certTree6_78 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_52, certOK6_77⟩

private def certTree6_79 : Tree := .splitR 2 certTree6_49 certTree6_78

private theorem certOK6_79 : verify 6 ((blank).setR 0 false) certTree6_79 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_49, certOK6_78⟩

private def certTree6_80 : Tree :=
  (.splitD 2 (.leaf 4) (.leaf 4) (.splitD 5 (.leaf 4) (.leaf 4) (.splitR 5 (.splitR 4 (.leaf 0) (.leaf 0))
  (.leaf 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_80 : verify 6 (((((blank).setR 0 true).setR 2 false).setR 3 false).setR 1 false) certTree6_80 = true := by rfl

private def certTree6_81 : Tree :=
  (.splitD 2 (.splitD 5 (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR 4 (.leaf
  0) (.leaf 0))) (.splitD 5 (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR 4
  (.leaf 0) (.leaf 0))) (.splitD 5 (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR
  5 (.leaf 1) (.leaf 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_81 : verify 6 (((((blank).setR 0 true).setR 2 false).setR 3 false).setR 1 true) certTree6_81 = true := by rfl

private def certTree6_82 : Tree := .splitR 1 certTree6_80 certTree6_81

private theorem certOK6_82 : verify 6 ((((blank).setR 0 true).setR 2 false).setR 3 false) certTree6_82 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_80, certOK6_81⟩

private def certTree6_83 : Tree :=
  (.splitD 0 (.splitD 3 (.splitD 5 (.leaf 5) (.leaf 5) (.splitR 4 (.leaf 0) (.leaf 5))) (.splitD 5 (.leaf
  5) (.leaf 5) (.splitR 4 (.leaf 0) (.leaf 5))) (.splitD 5 (.leaf 5) (.leaf 5) (.splitR 4 (.leaf 0) (.leaf
  5)))) (.splitD 3 (.splitD 5 (.leaf 5) (.leaf 5) (.splitR 4 (.leaf 0) (.leaf 5))) (.leaf 8) (.leaf 8))
  (.splitR 4 (.leaf 0) (.splitD 3 (.splitD 5 (.leaf 5) (.leaf 5) (.leaf 5)) (.leaf 8) (.leaf 8))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_83 : verify 6 ((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setD 2 0).setD 1 0).setR 5 false) certTree6_83 = true := by rfl

private def certTree6_84 : Tree :=
  (.leaf 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_84 : verify 6 ((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setD 2 0).setD 1 0).setR 5 true) certTree6_84 = true := by rfl

private def certTree6_85 : Tree := .splitR 5 certTree6_83 certTree6_84

private theorem certOK6_85 : verify 6 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setD 2 0).setD 1 0) certTree6_85 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_83, certOK6_84⟩

private def certTree6_86 : Tree :=
  (.splitD 3 (.splitD 5 (.leaf 3) (.leaf 3) (.splitR 5 (.leaf 11) (.leaf 1))) (.splitD 5 (.leaf 3) (.leaf
  3) (.splitR 5 (.leaf 11) (.leaf 1))) (.splitD 5 (.leaf 3) (.leaf 3) (.splitR 5 (.leaf 11) (.leaf 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_86 : verify 6 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setD 2 0).setD 1 1) certTree6_86 = true := by rfl

private def certTree6_87 : Tree :=
  (.splitR 4 (.leaf 0) (.splitD 0 (.splitR 5 (.splitD 3 (.splitD 5 (.leaf 11) (.leaf 9) (.leaf 9)) (.splitD
  5 (.leaf 11) (.leaf 9) (.leaf 9)) (.splitD 5 (.leaf 11) (.leaf 9) (.leaf 9))) (.leaf 1)) (.splitR 5
  (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 9)) (.leaf 1)) (.splitR 5 (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 9))
  (.leaf 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_87 : verify 6 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setD 2 0).setD 1 2) certTree6_87 = true := by rfl

private def certTree6_88 : Tree := .splitD 1 certTree6_85 certTree6_86 certTree6_87

private theorem certOK6_88 : verify 6 ((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setD 2 0) certTree6_88 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_85, Bool.and_eq_true_iff.mpr ⟨certOK6_86, certOK6_87⟩⟩

private def certTree6_89 : Tree :=
  (.splitD 0 (.splitD 5 (.leaf 6) (.leaf 5) (.leaf 6)) (.splitD 4 (.splitD 3 (.leaf 8) (.leaf 2) (.leaf 8))
  (.leaf 7) (.leaf 7)) (.splitR 4 (.leaf 0) (.splitD 5 (.leaf 6) (.leaf 5) (.leaf 6))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_89 : verify 6 ((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setD 2 1).setR 5 false).setD 1 0) certTree6_89 = true := by rfl

private def certTree6_90 : Tree :=
  (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_90 : verify 6 ((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setD 2 1).setR 5 false).setD 1 1) certTree6_90 = true := by rfl

private def certTree6_91 : Tree :=
  (.splitR 4 (.leaf 0) (.splitD 0 (.splitD 5 (.leaf 11) (.leaf 5) (.leaf 9)) (.splitD 4 (.splitD 5 (.leaf
  3) (.leaf 3) (.leaf 3)) (.leaf 7) (.leaf 7)) (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_91 : verify 6 ((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setD 2 1).setR 5 false).setD 1 2) certTree6_91 = true := by rfl

private def certTree6_92 : Tree := .splitD 1 certTree6_89 certTree6_90 certTree6_91

private theorem certOK6_92 : verify 6 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setD 2 1).setR 5 false) certTree6_92 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_89, Bool.and_eq_true_iff.mpr ⟨certOK6_90, certOK6_91⟩⟩

private def certTree6_93 : Tree :=
  (.leaf 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_93 : verify 6 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setD 2 1).setR 5 true) certTree6_93 = true := by rfl

private def certTree6_94 : Tree := .splitR 5 certTree6_92 certTree6_93

private theorem certOK6_94 : verify 6 ((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setD 2 1) certTree6_94 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_92, certOK6_93⟩

private def certTree6_95 : Tree :=
  (.splitD 0 (.splitD 4 (.splitD 3 (.leaf 8) (.leaf 2) (.splitD 5 (.leaf 13) (.leaf 5) (.leaf 6))) (.leaf
  10) (.leaf 10)) (.splitD 4 (.splitD 3 (.leaf 8) (.leaf 2) (.leaf 8)) (.leaf 7) (.leaf 7)) (.splitR 4
  (.leaf 0) (.splitD 4 (.splitD 5 (.splitD 3 (.leaf 13) (.leaf 8) (.leaf 8)) (.leaf 5) (.leaf 6)) (.leaf
  10) (.leaf 10))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_95 : verify 6 ((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setD 2 2).setR 5 false).setD 1 0) certTree6_95 = true := by rfl

private def certTree6_96 : Tree :=
  (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_96 : verify 6 ((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setD 2 2).setR 5 false).setD 1 1) certTree6_96 = true := by rfl

private def certTree6_97 : Tree :=
  (.splitR 4 (.leaf 0) (.splitD 0 (.splitD 4 (.splitD 5 (.leaf 14) (.leaf 5) (.leaf 3)) (.leaf 10) (.leaf
  10)) (.splitD 4 (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3)) (.leaf 7) (.leaf 7)) (.splitD 4 (.splitD 5
  (.leaf 3) (.leaf 3) (.leaf 3)) (.leaf 10) (.leaf 10))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_97 : verify 6 ((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setD 2 2).setR 5 false).setD 1 2) certTree6_97 = true := by rfl

private def certTree6_98 : Tree := .splitD 1 certTree6_95 certTree6_96 certTree6_97

private theorem certOK6_98 : verify 6 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setD 2 2).setR 5 false) certTree6_98 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_95, Bool.and_eq_true_iff.mpr ⟨certOK6_96, certOK6_97⟩⟩

private def certTree6_99 : Tree :=
  (.leaf 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_99 : verify 6 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setD 2 2).setR 5 true) certTree6_99 = true := by rfl

private def certTree6_100 : Tree := .splitR 5 certTree6_98 certTree6_99

private theorem certOK6_100 : verify 6 ((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setD 2 2) certTree6_100 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_98, certOK6_99⟩

private def certTree6_101 : Tree := .splitD 2 certTree6_88 certTree6_94 certTree6_100

private theorem certOK6_101 : verify 6 (((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false) certTree6_101 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_88, Bool.and_eq_true_iff.mpr ⟨certOK6_94, certOK6_100⟩⟩

private def certTree6_102 : Tree :=
  (.splitR 4 (.leaf 0) (.splitD 1 (.splitR 5 (.leaf 1) (.leaf 1)) (.splitD 3 (.splitD 5 (.leaf 3) (.leaf 3)
  (.leaf 5)) (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 5)) (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 5))) (.splitD
  0 (.splitR 5 (.leaf 1) (.leaf 1)) (.splitR 5 (.leaf 1) (.leaf 1)) (.splitR 5 (.leaf 1) (.leaf 1)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_102 : verify 6 ((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 true).setD 2 0) certTree6_102 = true := by rfl

private def certTree6_103 : Tree :=
  (.splitD 1 (.splitR 5 (.leaf 1) (.leaf 1)) (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3)) (.splitR 4 (.leaf 0)
  (.splitD 5 (.leaf 5) (.leaf 5) (.leaf 9))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_103 : verify 6 ((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 true).setD 2 1) certTree6_103 = true := by rfl

private def certTree6_104 : Tree :=
  (.splitR 5 (.leaf 1) (.leaf 1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_104 : verify 6 ((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 true).setD 2 2) certTree6_104 = true := by rfl

private def certTree6_105 : Tree := .splitD 2 certTree6_102 certTree6_103 certTree6_104

private theorem certOK6_105 : verify 6 (((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 true) certTree6_105 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_102, Bool.and_eq_true_iff.mpr ⟨certOK6_103, certOK6_104⟩⟩

private def certTree6_106 : Tree := .splitR 1 certTree6_101 certTree6_105

private theorem certOK6_106 : verify 6 ((((blank).setR 0 true).setR 2 false).setR 3 true) certTree6_106 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_101, certOK6_105⟩

private def certTree6_107 : Tree := .splitR 3 certTree6_82 certTree6_106

private theorem certOK6_107 : verify 6 (((blank).setR 0 true).setR 2 false) certTree6_107 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_82, certOK6_106⟩

private def certTree6_108 : Tree :=
  (.splitR 3 (.splitD 2 (.leaf 4) (.leaf 4) (.splitR 5 (.leaf 1) (.leaf 1))) (.splitD 2 (.splitR 5 (.leaf
  1) (.leaf 1)) (.splitD 1 (.splitR 5 (.leaf 1) (.leaf 1)) (.splitR 5 (.leaf 1) (.leaf 1)) (.splitR 4
  (.leaf 0) (.splitR 5 (.leaf 1) (.leaf 1)))) (.splitR 5 (.leaf 1) (.leaf 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_108 : verify 6 ((((blank).setR 0 true).setR 2 true).setR 1 false) certTree6_108 = true := by rfl

private def certTree6_109 : Tree :=
  (.splitD 1 (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR 4 (.leaf 0) (.leaf
  0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_109 : verify 6 (((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 false) certTree6_109 = true := by rfl

private def certTree6_110 : Tree :=
  (.splitD 2 (.splitR 4 (.leaf 0) (.splitR 5 (.leaf 1) (.leaf 4))) (.splitR 4 (.leaf 0) (.splitR 5 (.leaf
  1) (.leaf 4))) (.splitR 4 (.leaf 0) (.splitR 5 (.leaf 1) (.splitD 0 (.splitD 3 (.leaf 7) (.splitD 5
  (.leaf 3) (.leaf 4) (.leaf 3)) (.leaf 7)) (.splitD 5 (.leaf 3) (.leaf 4) (.leaf 3)) (.splitD 3 (.leaf 7)
  (.splitD 5 (.leaf 3) (.leaf 4) (.leaf 3)) (.leaf 7))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_110 : verify 6 ((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 1 0) certTree6_110 = true := by rfl

private def certTree6_111 : Tree :=
  (.splitR 4 (.leaf 0) (.splitR 5 (.leaf 1) (.leaf 4)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_111 : verify 6 (((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 1 1).setD 2 0) certTree6_111 = true := by rfl

private def certTree6_112 : Tree :=
  (.splitR 4 (.leaf 0) (.splitR 5 (.leaf 1) (.leaf 4)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_112 : verify 6 (((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 1 1).setD 2 1) certTree6_112 = true := by rfl

private def certTree6_113 : Tree :=
  (.splitR 5 (.leaf 1) (.splitD 3 (.splitD 0 (.leaf 7) (.splitD 5 (.splitR 4 (.leaf 0) (.leaf 4)) (.leaf 3)
  (.leaf 3)) (.splitR 4 (.leaf 0) (.leaf 7))) (.splitD 5 (.splitD 0 (.splitR 4 (.leaf 0) (.leaf 4)) (.leaf
  8) (.leaf 8)) (.leaf 3) (.leaf 3)) (.splitD 5 (.splitD 0 (.leaf 7) (.leaf 8) (.leaf 8)) (.leaf 3) (.leaf
  3))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_113 : verify 6 (((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 1 1).setD 2 2) certTree6_113 = true := by rfl

private def certTree6_114 : Tree := .splitD 2 certTree6_111 certTree6_112 certTree6_113

private theorem certOK6_114 : verify 6 ((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 1 1) certTree6_114 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_111, Bool.and_eq_true_iff.mpr ⟨certOK6_112, certOK6_113⟩⟩

private def certTree6_115 : Tree :=
  (.leaf 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_115 : verify 6 (((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 1 2).setR 4 false) certTree6_115 = true := by rfl

private def certTree6_116 : Tree :=
  (.splitD 0 (.splitR 5 (.leaf 1) (.leaf 4)) (.splitD 3 (.splitR 5 (.leaf 1) (.leaf 4)) (.leaf 8) (.splitR
  5 (.leaf 1) (.leaf 4))) (.splitD 3 (.leaf 7) (.leaf 8) (.leaf 7)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_116 : verify 6 ((((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 1 2).setR 4 true).setD 2 0) certTree6_116 = true := by rfl

private def certTree6_117 : Tree :=
  (.splitR 5 (.leaf 1) (.leaf 4))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_117 : verify 6 ((((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 1 2).setR 4 true).setD 2 1) certTree6_117 = true := by rfl

private def certTree6_118 : Tree :=
  (.splitR 5 (.leaf 1) (.splitD 0 (.splitD 4 (.splitD 5 (.leaf 4) (.leaf 3) (.leaf 3)) (.splitD 5 (.leaf 4)
  (.leaf 3) (.leaf 3)) (.splitD 5 (.leaf 4) (.leaf 3) (.leaf 3))) (.splitD 4 (.splitD 5 (.leaf 3) (.leaf 4)
  (.leaf 3)) (.splitD 5 (.leaf 3) (.leaf 4) (.leaf 3)) (.splitD 5 (.leaf 3) (.leaf 4) (.leaf 3))) (.splitD
  3 (.leaf 7) (.leaf 8) (.leaf 7))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK6_118 : verify 6 ((((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 1 2).setR 4 true).setD 2 2) certTree6_118 = true := by rfl

private def certTree6_119 : Tree := .splitD 2 certTree6_116 certTree6_117 certTree6_118

private theorem certOK6_119 : verify 6 (((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 1 2).setR 4 true) certTree6_119 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_116, Bool.and_eq_true_iff.mpr ⟨certOK6_117, certOK6_118⟩⟩

private def certTree6_120 : Tree := .splitR 4 certTree6_115 certTree6_119

private theorem certOK6_120 : verify 6 ((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 1 2) certTree6_120 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_115, certOK6_119⟩

private def certTree6_121 : Tree := .splitD 1 certTree6_110 certTree6_114 certTree6_120

private theorem certOK6_121 : verify 6 (((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true) certTree6_121 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_110, Bool.and_eq_true_iff.mpr ⟨certOK6_114, certOK6_120⟩⟩

private def certTree6_122 : Tree := .splitR 3 certTree6_109 certTree6_121

private theorem certOK6_122 : verify 6 ((((blank).setR 0 true).setR 2 true).setR 1 true) certTree6_122 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_109, certOK6_121⟩

private def certTree6_123 : Tree := .splitR 1 certTree6_108 certTree6_122

private theorem certOK6_123 : verify 6 (((blank).setR 0 true).setR 2 true) certTree6_123 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_108, certOK6_122⟩

private def certTree6_124 : Tree := .splitR 2 certTree6_107 certTree6_123

private theorem certOK6_124 : verify 6 ((blank).setR 0 true) certTree6_124 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_107, certOK6_123⟩

private def certTree6_125 : Tree := .splitR 0 certTree6_79 certTree6_124

private theorem certOK6_125 : verify 6 (blank) certTree6_125 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK6_79, certOK6_124⟩

theorem checked6 (r : Rep) (d : Dist) :
    ∃ t : Term 5, testWord 6 (act (op r d) t (word 6)) = true :=
  verify_sound 6 certTree6_125 blank r d (extends_blank r d) certOK6_125

private def certTree7_126 : Tree :=
  (.splitD 3 (.leaf 3) (.leaf 3) (.splitD 0 (.leaf 5) (.leaf 5) (.leaf 8)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_126 : verify 7 ((((((blank).setR 0 false).setR 3 false).setR 1 false).setR 2 false).setD 5 0) certTree7_126 = true := by rfl

private def certTree7_127 : Tree :=
  (.splitD 3 (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 8)) (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 8)) (.splitD 0
  (.leaf 0) (.leaf 0) (.leaf 8)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_127 : verify 7 ((((((blank).setR 0 false).setR 3 false).setR 1 false).setR 2 false).setD 5 1) certTree7_127 = true := by rfl

private def certTree7_128 : Tree :=
  (.splitD 0 (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 2)) (.leaf 5) (.splitR 5 (.splitD 2 (.leaf 1) (.leaf 1)
  (.leaf 2)) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 2))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_128 : verify 7 (((((((blank).setR 0 false).setR 3 false).setR 1 false).setR 2 false).setD 5 2).setD 3 0) certTree7_128 = true := by rfl

private def certTree7_129 : Tree :=
  (.splitD 0 (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 6)) (.leaf 5) (.splitR 5 (.splitD 2 (.leaf 1) (.leaf 1)
  (.leaf 6)) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 6))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_129 : verify 7 (((((((blank).setR 0 false).setR 3 false).setR 1 false).setR 2 false).setD 5 2).setD 3 1) certTree7_129 = true := by rfl

private def certTree7_130 : Tree :=
  (.splitD 2 (.leaf 2) (.leaf 7) (.splitD 0 (.leaf 2) (.leaf 5) (.leaf 2)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_130 : verify 7 (((((((blank).setR 0 false).setR 3 false).setR 1 false).setR 2 false).setD 5 2).setD 3 2) certTree7_130 = true := by rfl

private def certTree7_131 : Tree := .splitD 3 certTree7_128 certTree7_129 certTree7_130

private theorem certOK7_131 : verify 7 ((((((blank).setR 0 false).setR 3 false).setR 1 false).setR 2 false).setD 5 2) certTree7_131 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_128, Bool.and_eq_true_iff.mpr ⟨certOK7_129, certOK7_130⟩⟩

private def certTree7_132 : Tree := .splitD 5 certTree7_126 certTree7_127 certTree7_131

private theorem certOK7_132 : verify 7 (((((blank).setR 0 false).setR 3 false).setR 1 false).setR 2 false) certTree7_132 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_126, Bool.and_eq_true_iff.mpr ⟨certOK7_127, certOK7_131⟩⟩

private def certTree7_133 : Tree :=
  (.splitD 3 (.leaf 3) (.leaf 3) (.splitD 0 (.leaf 5) (.leaf 5) (.leaf 8)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_133 : verify 7 ((((((blank).setR 0 false).setR 3 false).setR 1 false).setR 2 true).setD 5 0) certTree7_133 = true := by rfl

private def certTree7_134 : Tree :=
  (.splitD 3 (.leaf 6) (.leaf 6) (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 8)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_134 : verify 7 ((((((blank).setR 0 false).setR 3 false).setR 1 false).setR 2 true).setD 5 1) certTree7_134 = true := by rfl

private def certTree7_135 : Tree :=
  (.splitD 3 (.leaf 6) (.leaf 6) (.splitR 4 (.splitD 0 (.leaf 8) (.leaf 5) (.splitR 5 (.splitD 2 (.leaf 2)
  (.leaf 7) (.leaf 2)) (.splitD 2 (.leaf 2) (.leaf 7) (.leaf 2)))) (.splitD 0 (.leaf 8) (.leaf 5) (.splitR
  5 (.splitD 2 (.leaf 1) (.leaf 3) (.leaf 1)) (.splitD 2 (.leaf 1) (.leaf 3) (.leaf 1))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_135 : verify 7 ((((((blank).setR 0 false).setR 3 false).setR 1 false).setR 2 true).setD 5 2) certTree7_135 = true := by rfl

private def certTree7_136 : Tree := .splitD 5 certTree7_133 certTree7_134 certTree7_135

private theorem certOK7_136 : verify 7 (((((blank).setR 0 false).setR 3 false).setR 1 false).setR 2 true) certTree7_136 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_133, Bool.and_eq_true_iff.mpr ⟨certOK7_134, certOK7_135⟩⟩

private def certTree7_137 : Tree := .splitR 2 certTree7_132 certTree7_136

private theorem certOK7_137 : verify 7 ((((blank).setR 0 false).setR 3 false).setR 1 false) certTree7_137 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_132, certOK7_136⟩

private def certTree7_138 : Tree :=
  (.splitD 0 (.leaf 5) (.leaf 5) (.splitR 5 (.splitD 2 (.leaf 2) (.leaf 2) (.leaf 2)) (.leaf 5)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_138 : verify 7 (((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 false).setD 5 0).setD 3 0) certTree7_138 = true := by rfl

private def certTree7_139 : Tree :=
  (.splitD 0 (.leaf 5) (.leaf 5) (.splitR 5 (.splitD 2 (.leaf 2) (.leaf 1) (.splitR 4 (.leaf 3) (.splitD 1
  (.leaf 4) (.leaf 4) (.leaf 4)))) (.leaf 5)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_139 : verify 7 (((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 false).setD 5 0).setD 3 1) certTree7_139 = true := by rfl

private def certTree7_140 : Tree :=
  (.splitR 4 (.splitD 0 (.leaf 5) (.leaf 5) (.splitR 5 (.splitD 2 (.leaf 2) (.leaf 3) (.leaf 2)) (.leaf
  5))) (.splitD 0 (.leaf 5) (.leaf 5) (.splitR 5 (.splitD 2 (.leaf 2) (.leaf 7) (.leaf 1)) (.leaf 5))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_140 : verify 7 (((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 false).setD 5 0).setD 3 2) certTree7_140 = true := by rfl

private def certTree7_141 : Tree := .splitD 3 certTree7_138 certTree7_139 certTree7_140

private theorem certOK7_141 : verify 7 ((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 false).setD 5 0) certTree7_141 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_138, Bool.and_eq_true_iff.mpr ⟨certOK7_139, certOK7_140⟩⟩

private def certTree7_142 : Tree :=
  (.splitD 0 (.leaf 0) (.leaf 0) (.splitR 5 (.splitD 2 (.leaf 2) (.leaf 2) (.splitR 4 (.splitD 1 (.leaf 0)
  (.leaf 0) (.leaf 4)) (.splitD 1 (.leaf 0) (.leaf 0) (.leaf 4)))) (.leaf 5)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_142 : verify 7 (((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 false).setD 5 1).setD 3 0) certTree7_142 = true := by rfl

private def certTree7_143 : Tree :=
  (.splitD 2 (.leaf 2) (.leaf 1) (.leaf 6))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_143 : verify 7 (((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 false).setD 5 1).setD 3 1) certTree7_143 = true := by rfl

private def certTree7_144 : Tree :=
  (.splitR 4 (.splitD 0 (.leaf 0) (.leaf 0) (.splitR 5 (.splitD 2 (.splitD 1 (.leaf 0) (.leaf 0) (.leaf 4))
  (.leaf 7) (.splitD 1 (.leaf 0) (.leaf 0) (.leaf 4))) (.leaf 5))) (.splitD 2 (.splitD 0 (.leaf 0) (.leaf
  0) (.splitR 5 (.splitD 1 (.leaf 0) (.leaf 0) (.leaf 4)) (.leaf 5))) (.leaf 7) (.leaf 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_144 : verify 7 (((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 false).setD 5 1).setD 3 2) certTree7_144 = true := by rfl

private def certTree7_145 : Tree := .splitD 3 certTree7_142 certTree7_143 certTree7_144

private theorem certOK7_145 : verify 7 ((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 false).setD 5 1) certTree7_145 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_142, Bool.and_eq_true_iff.mpr ⟨certOK7_143, certOK7_144⟩⟩

private def certTree7_146 : Tree :=
  (.splitD 0 (.splitR 4 (.splitR 5 (.splitD 2 (.leaf 2) (.leaf 7) (.leaf 2)) (.leaf 0)) (.leaf 3)) (.leaf
  5) (.splitR 5 (.splitR 4 (.splitD 2 (.leaf 2) (.leaf 7) (.leaf 2)) (.leaf 3)) (.splitR 4 (.splitD 1
  (.leaf 0) (.leaf 0) (.leaf 4)) (.leaf 3))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_146 : verify 7 (((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 false).setD 5 2).setD 3 0) certTree7_146 = true := by rfl

private def certTree7_147 : Tree :=
  (.splitD 0 (.splitD 2 (.leaf 7) (.leaf 1) (.leaf 6)) (.leaf 5) (.splitR 5 (.splitD 2 (.leaf 7) (.leaf 1)
  (.leaf 6)) (.splitD 2 (.leaf 7) (.leaf 1) (.leaf 6))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_147 : verify 7 (((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 false).setD 5 2).setD 3 1) certTree7_147 = true := by rfl

private def certTree7_148 : Tree :=
  (.splitD 2 (.leaf 2) (.leaf 7) (.splitD 0 (.leaf 2) (.leaf 5) (.leaf 2)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_148 : verify 7 (((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 false).setD 5 2).setD 3 2) certTree7_148 = true := by rfl

private def certTree7_149 : Tree := .splitD 3 certTree7_146 certTree7_147 certTree7_148

private theorem certOK7_149 : verify 7 ((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 false).setD 5 2) certTree7_149 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_146, Bool.and_eq_true_iff.mpr ⟨certOK7_147, certOK7_148⟩⟩

private def certTree7_150 : Tree := .splitD 5 certTree7_141 certTree7_145 certTree7_149

private theorem certOK7_150 : verify 7 (((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 false) certTree7_150 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_141, Bool.and_eq_true_iff.mpr ⟨certOK7_145, certOK7_149⟩⟩

private def certTree7_151 : Tree :=
  (.splitD 0 (.leaf 5) (.leaf 5) (.splitR 5 (.splitD 3 (.splitR 4 (.leaf 3) (.leaf 3)) (.splitD 2 (.leaf 2)
  (.leaf 1) (.splitR 4 (.leaf 3) (.leaf 3))) (.splitR 4 (.splitD 2 (.leaf 2) (.leaf 7) (.leaf 2)) (.splitD
  2 (.leaf 2) (.leaf 7) (.leaf 1)))) (.leaf 5)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_151 : verify 7 ((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 true).setD 5 0) certTree7_151 = true := by rfl

private def certTree7_152 : Tree :=
  (.splitD 0 (.leaf 0) (.leaf 0) (.splitR 5 (.splitR 4 (.splitD 1 (.leaf 0) (.leaf 0) (.leaf 4)) (.splitD 1
  (.leaf 0) (.leaf 0) (.leaf 4))) (.leaf 5)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_152 : verify 7 (((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 true).setD 5 1).setD 3 0) certTree7_152 = true := by rfl

private def certTree7_153 : Tree :=
  (.splitD 0 (.leaf 0) (.leaf 0) (.splitR 5 (.splitD 2 (.leaf 2) (.leaf 1) (.splitR 4 (.splitD 1 (.leaf 0)
  (.leaf 0) (.leaf 4)) (.splitD 1 (.leaf 0) (.leaf 0) (.leaf 4)))) (.leaf 5)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_153 : verify 7 (((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 true).setD 5 1).setD 3 1) certTree7_153 = true := by rfl

private def certTree7_154 : Tree :=
  (.splitR 4 (.splitD 0 (.leaf 0) (.leaf 0) (.splitR 5 (.splitD 1 (.leaf 0) (.leaf 0) (.leaf 4)) (.leaf
  5))) (.splitD 0 (.leaf 0) (.leaf 0) (.splitR 5 (.splitD 2 (.splitD 1 (.leaf 0) (.leaf 0) (.leaf 4))
  (.leaf 7) (.leaf 1)) (.leaf 5))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_154 : verify 7 (((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 true).setD 5 1).setD 3 2) certTree7_154 = true := by rfl

private def certTree7_155 : Tree := .splitD 3 certTree7_152 certTree7_153 certTree7_154

private theorem certOK7_155 : verify 7 ((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 true).setD 5 1) certTree7_155 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_152, Bool.and_eq_true_iff.mpr ⟨certOK7_153, certOK7_154⟩⟩

private def certTree7_156 : Tree :=
  (.splitD 0 (.leaf 8) (.leaf 5) (.splitR 5 (.splitR 4 (.leaf 3) (.leaf 3)) (.splitR 4 (.leaf 3) (.leaf
  3))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_156 : verify 7 (((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 true).setD 5 2).setD 3 0) certTree7_156 = true := by rfl

private def certTree7_157 : Tree :=
  (.splitD 0 (.splitR 4 (.leaf 3) (.leaf 3)) (.leaf 5) (.splitR 5 (.splitR 4 (.leaf 3) (.leaf 3)) (.splitR
  4 (.leaf 3) (.leaf 3))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_157 : verify 7 (((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 true).setD 5 2).setD 3 1) certTree7_157 = true := by rfl

private def certTree7_158 : Tree :=
  (.splitR 4 (.splitD 0 (.leaf 8) (.leaf 5) (.splitR 5 (.splitD 2 (.leaf 2) (.leaf 7) (.leaf 2)) (.splitD 2
  (.leaf 2) (.leaf 7) (.leaf 2)))) (.splitD 0 (.leaf 8) (.leaf 5) (.splitR 5 (.splitD 2 (.leaf 2) (.leaf 3)
  (.leaf 1)) (.splitD 2 (.leaf 2) (.leaf 3) (.leaf 1)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_158 : verify 7 (((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 true).setD 5 2).setD 3 2) certTree7_158 = true := by rfl

private def certTree7_159 : Tree := .splitD 3 certTree7_156 certTree7_157 certTree7_158

private theorem certOK7_159 : verify 7 ((((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 true).setD 5 2) certTree7_159 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_156, Bool.and_eq_true_iff.mpr ⟨certOK7_157, certOK7_158⟩⟩

private def certTree7_160 : Tree := .splitD 5 certTree7_151 certTree7_155 certTree7_159

private theorem certOK7_160 : verify 7 (((((blank).setR 0 false).setR 3 false).setR 1 true).setR 2 true) certTree7_160 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_151, Bool.and_eq_true_iff.mpr ⟨certOK7_155, certOK7_159⟩⟩

private def certTree7_161 : Tree := .splitR 2 certTree7_150 certTree7_160

private theorem certOK7_161 : verify 7 ((((blank).setR 0 false).setR 3 false).setR 1 true) certTree7_161 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_150, certOK7_160⟩

private def certTree7_162 : Tree := .splitR 1 certTree7_137 certTree7_161

private theorem certOK7_162 : verify 7 (((blank).setR 0 false).setR 3 false) certTree7_162 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_137, certOK7_161⟩

private def certTree7_163 : Tree :=
  (.splitD 3 (.leaf 3) (.leaf 3) (.splitR 4 (.splitD 0 (.leaf 5) (.leaf 5) (.leaf 5)) (.splitD 0 (.leaf 5)
  (.leaf 5) (.leaf 5))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_163 : verify 7 (((((((blank).setR 0 false).setR 3 true).setR 1 false).setR 2 false).setR 5 false).setD 5 0) certTree7_163 = true := by rfl

private def certTree7_164 : Tree :=
  (.splitD 3 (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 7)) (.splitD 0 (.leaf 0) (.splitD 2 (.leaf 1) (.leaf 2)
  (.leaf 2)) (.splitD 2 (.leaf 1) (.leaf 2) (.leaf 6))) (.splitR 4 (.splitD 2 (.leaf 1) (.leaf 1) (.leaf
  1)) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_164 : verify 7 (((((((blank).setR 0 false).setR 3 true).setR 1 false).setR 2 false).setR 5 false).setD 5 1) certTree7_164 = true := by rfl

private def certTree7_165 : Tree :=
  (.splitD 3 (.splitR 4 (.splitD 0 (.leaf 0) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.leaf 5)) (.leaf
  3)) (.splitR 4 (.splitD 0 (.leaf 0) (.splitD 2 (.leaf 1) (.leaf 6) (.leaf 1)) (.leaf 5)) (.leaf 3))
  (.splitR 4 (.splitD 0 (.leaf 0) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.leaf 5)) (.splitD 2 (.leaf 1)
  (.leaf 1) (.leaf 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_165 : verify 7 (((((((blank).setR 0 false).setR 3 true).setR 1 false).setR 2 false).setR 5 false).setD 5 2) certTree7_165 = true := by rfl

private def certTree7_166 : Tree := .splitD 5 certTree7_163 certTree7_164 certTree7_165

private theorem certOK7_166 : verify 7 ((((((blank).setR 0 false).setR 3 true).setR 1 false).setR 2 false).setR 5 false) certTree7_166 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_163, Bool.and_eq_true_iff.mpr ⟨certOK7_164, certOK7_165⟩⟩

private def certTree7_167 : Tree :=
  (.splitD 3 (.leaf 3) (.leaf 3) (.splitR 4 (.splitD 0 (.leaf 5) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1))
  (.leaf 5)) (.splitD 0 (.leaf 5) (.leaf 8) (.leaf 5))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_167 : verify 7 (((((((blank).setR 0 false).setR 3 true).setR 1 false).setR 2 false).setR 5 true).setD 5 0) certTree7_167 = true := by rfl

private def certTree7_168 : Tree :=
  (.splitD 3 (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 7)) (.splitD 2 (.leaf 1) (.leaf 2) (.leaf 6)) (.splitR 4
  (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_168 : verify 7 (((((((blank).setR 0 false).setR 3 true).setR 1 false).setR 2 false).setR 5 true).setD 5 1) certTree7_168 = true := by rfl

private def certTree7_169 : Tree :=
  (.splitD 3 (.splitR 4 (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 8)) (.leaf 3)) (.splitR 4 (.splitD 0 (.leaf
  0) (.leaf 0) (.splitD 2 (.leaf 1) (.leaf 6) (.leaf 1))) (.leaf 3)) (.splitR 4 (.splitD 0 (.leaf 0) (.leaf
  0) (.leaf 8)) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_169 : verify 7 (((((((blank).setR 0 false).setR 3 true).setR 1 false).setR 2 false).setR 5 true).setD 5 2) certTree7_169 = true := by rfl

private def certTree7_170 : Tree := .splitD 5 certTree7_167 certTree7_168 certTree7_169

private theorem certOK7_170 : verify 7 ((((((blank).setR 0 false).setR 3 true).setR 1 false).setR 2 false).setR 5 true) certTree7_170 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_167, Bool.and_eq_true_iff.mpr ⟨certOK7_168, certOK7_169⟩⟩

private def certTree7_171 : Tree := .splitR 5 certTree7_166 certTree7_170

private theorem certOK7_171 : verify 7 (((((blank).setR 0 false).setR 3 true).setR 1 false).setR 2 false) certTree7_171 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_166, certOK7_170⟩

private def certTree7_172 : Tree :=
  (.splitD 5 (.splitD 3 (.leaf 3) (.leaf 3) (.splitR 4 (.splitD 0 (.leaf 5) (.leaf 5) (.leaf 5)) (.splitD 0
  (.leaf 5) (.leaf 5) (.leaf 5)))) (.splitD 3 (.leaf 6) (.leaf 6) (.splitR 4 (.splitD 0 (.leaf 0) (.leaf 0)
  (.leaf 5)) (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 5)))) (.splitD 3 (.leaf 6) (.leaf 6) (.splitR 4 (.splitD
  0 (.leaf 0) (.leaf 0) (.leaf 5)) (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 5)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_172 : verify 7 ((((((blank).setR 0 false).setR 3 true).setR 1 false).setR 2 true).setR 5 false) certTree7_172 = true := by rfl

private def certTree7_173 : Tree :=
  (.splitD 3 (.leaf 3) (.leaf 3) (.splitR 4 (.splitD 0 (.leaf 5) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1))
  (.leaf 5)) (.splitD 0 (.leaf 5) (.leaf 8) (.leaf 5))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_173 : verify 7 (((((((blank).setR 0 false).setR 3 true).setR 1 false).setR 2 true).setR 5 true).setD 5 0) certTree7_173 = true := by rfl

private def certTree7_174 : Tree :=
  (.splitD 3 (.leaf 6) (.leaf 6) (.splitR 4 (.splitD 0 (.leaf 5) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1))
  (.leaf 5)) (.splitD 0 (.leaf 5) (.leaf 8) (.leaf 5))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_174 : verify 7 (((((((blank).setR 0 false).setR 3 true).setR 1 false).setR 2 true).setR 5 true).setD 5 1) certTree7_174 = true := by rfl

private def certTree7_175 : Tree :=
  (.splitD 3 (.leaf 6) (.leaf 6) (.splitR 4 (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 8)) (.splitD 0 (.leaf 0)
  (.leaf 0) (.leaf 8))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_175 : verify 7 (((((((blank).setR 0 false).setR 3 true).setR 1 false).setR 2 true).setR 5 true).setD 5 2) certTree7_175 = true := by rfl

private def certTree7_176 : Tree := .splitD 5 certTree7_173 certTree7_174 certTree7_175

private theorem certOK7_176 : verify 7 ((((((blank).setR 0 false).setR 3 true).setR 1 false).setR 2 true).setR 5 true) certTree7_176 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_173, Bool.and_eq_true_iff.mpr ⟨certOK7_174, certOK7_175⟩⟩

private def certTree7_177 : Tree := .splitR 5 certTree7_172 certTree7_176

private theorem certOK7_177 : verify 7 (((((blank).setR 0 false).setR 3 true).setR 1 false).setR 2 true) certTree7_177 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_172, certOK7_176⟩

private def certTree7_178 : Tree := .splitR 2 certTree7_171 certTree7_177

private theorem certOK7_178 : verify 7 ((((blank).setR 0 false).setR 3 true).setR 1 false) certTree7_178 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_171, certOK7_177⟩

private def certTree7_179 : Tree :=
  (.splitD 3 (.splitD 0 (.leaf 5) (.leaf 5) (.leaf 5)) (.splitR 4 (.leaf 3) (.splitD 0 (.leaf 5) (.leaf 5)
  (.leaf 5))) (.splitR 4 (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.splitD 0 (.leaf 5) (.leaf 5) (.leaf
  5))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_179 : verify 7 (((((((blank).setR 0 false).setR 3 true).setR 1 true).setR 2 false).setR 5 false).setD 5 0) certTree7_179 = true := by rfl

private def certTree7_180 : Tree :=
  (.splitD 3 (.splitR 4 (.splitD 0 (.leaf 0) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.splitD 1 (.leaf 0)
  (.leaf 4) (.leaf 0))) (.splitD 0 (.leaf 0) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.splitD 1 (.leaf 0)
  (.leaf 4) (.leaf 0)))) (.splitD 2 (.leaf 1) (.leaf 2) (.leaf 6)) (.splitD 2 (.leaf 7) (.leaf 2) (.leaf
  7)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_180 : verify 7 (((((((blank).setR 0 false).setR 3 true).setR 1 true).setR 2 false).setR 5 false).setD 5 1) certTree7_180 = true := by rfl

private def certTree7_181 : Tree :=
  (.splitD 3 (.splitR 4 (.splitD 0 (.leaf 0) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.leaf 5)) (.leaf
  3)) (.splitD 0 (.leaf 0) (.splitD 2 (.leaf 1) (.leaf 2) (.leaf 2)) (.leaf 5)) (.splitR 4 (.splitD 2
  (.leaf 1) (.leaf 1) (.leaf 1)) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_181 : verify 7 (((((((blank).setR 0 false).setR 3 true).setR 1 true).setR 2 false).setR 5 false).setD 5 2) certTree7_181 = true := by rfl

private def certTree7_182 : Tree := .splitD 5 certTree7_179 certTree7_180 certTree7_181

private theorem certOK7_182 : verify 7 ((((((blank).setR 0 false).setR 3 true).setR 1 true).setR 2 false).setR 5 false) certTree7_182 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_179, Bool.and_eq_true_iff.mpr ⟨certOK7_180, certOK7_181⟩⟩

private def certTree7_183 : Tree :=
  (.splitD 3 (.splitD 0 (.leaf 5) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 6)) (.leaf 5)) (.splitR 4 (.leaf 3)
  (.splitD 0 (.leaf 5) (.splitD 2 (.leaf 1) (.splitD 1 (.leaf 4) (.leaf 4) (.leaf 4)) (.leaf 1)) (.leaf
  5))) (.splitR 4 (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.splitD 0 (.leaf 5) (.splitD 2 (.leaf 1)
  (.leaf 1) (.leaf 1)) (.leaf 5))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_183 : verify 7 (((((((blank).setR 0 false).setR 3 true).setR 1 true).setR 2 false).setR 5 true).setD 5 0) certTree7_183 = true := by rfl

private def certTree7_184 : Tree :=
  (.splitD 3 (.splitR 4 (.splitD 0 (.leaf 5) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.leaf 5)) (.splitD
  0 (.leaf 5) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.leaf 5))) (.splitD 2 (.leaf 1) (.leaf 2) (.leaf
  6)) (.splitD 2 (.splitR 4 (.leaf 1) (.leaf 1)) (.leaf 2) (.splitR 4 (.leaf 1) (.leaf 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_184 : verify 7 (((((((blank).setR 0 false).setR 3 true).setR 1 true).setR 2 false).setR 5 true).setD 5 1) certTree7_184 = true := by rfl

private def certTree7_185 : Tree :=
  (.splitD 3 (.splitR 4 (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 8)) (.leaf 3)) (.splitD 2 (.leaf 1) (.leaf 2)
  (.leaf 6)) (.splitR 4 (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf
  1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_185 : verify 7 (((((((blank).setR 0 false).setR 3 true).setR 1 true).setR 2 false).setR 5 true).setD 5 2) certTree7_185 = true := by rfl

private def certTree7_186 : Tree := .splitD 5 certTree7_183 certTree7_184 certTree7_185

private theorem certOK7_186 : verify 7 ((((((blank).setR 0 false).setR 3 true).setR 1 true).setR 2 false).setR 5 true) certTree7_186 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_183, Bool.and_eq_true_iff.mpr ⟨certOK7_184, certOK7_185⟩⟩

private def certTree7_187 : Tree := .splitR 5 certTree7_182 certTree7_186

private theorem certOK7_187 : verify 7 (((((blank).setR 0 false).setR 3 true).setR 1 true).setR 2 false) certTree7_187 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_182, certOK7_186⟩

private def certTree7_188 : Tree :=
  (.splitD 5 (.splitD 3 (.leaf 6) (.leaf 6) (.splitR 4 (.splitD 0 (.leaf 5) (.leaf 5) (.leaf 5)) (.splitD 0
  (.leaf 5) (.leaf 5) (.leaf 5)))) (.splitD 3 (.leaf 6) (.leaf 6) (.splitR 4 (.splitD 0 (.leaf 0) (.leaf 0)
  (.leaf 5)) (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 5)))) (.splitD 3 (.leaf 6) (.leaf 6) (.splitR 4 (.splitD
  0 (.leaf 0) (.leaf 0) (.leaf 5)) (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 5)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_188 : verify 7 ((((((blank).setR 0 false).setR 3 true).setR 1 true).setR 2 true).setR 5 false) certTree7_188 = true := by rfl

private def certTree7_189 : Tree :=
  (.splitD 3 (.leaf 6) (.leaf 6) (.splitR 4 (.splitD 0 (.leaf 5) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1))
  (.leaf 5)) (.splitD 0 (.leaf 5) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.leaf 5))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_189 : verify 7 (((((((blank).setR 0 false).setR 3 true).setR 1 true).setR 2 true).setR 5 true).setD 5 0) certTree7_189 = true := by rfl

private def certTree7_190 : Tree :=
  (.splitD 3 (.leaf 6) (.leaf 6) (.splitR 4 (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.splitD 2 (.leaf 1)
  (.leaf 1) (.leaf 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_190 : verify 7 (((((((blank).setR 0 false).setR 3 true).setR 1 true).setR 2 true).setR 5 true).setD 5 1) certTree7_190 = true := by rfl

private def certTree7_191 : Tree :=
  (.splitD 3 (.leaf 6) (.leaf 6) (.splitR 4 (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 8)) (.splitD 0 (.leaf 0)
  (.leaf 0) (.leaf 8))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_191 : verify 7 (((((((blank).setR 0 false).setR 3 true).setR 1 true).setR 2 true).setR 5 true).setD 5 2) certTree7_191 = true := by rfl

private def certTree7_192 : Tree := .splitD 5 certTree7_189 certTree7_190 certTree7_191

private theorem certOK7_192 : verify 7 ((((((blank).setR 0 false).setR 3 true).setR 1 true).setR 2 true).setR 5 true) certTree7_192 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_189, Bool.and_eq_true_iff.mpr ⟨certOK7_190, certOK7_191⟩⟩

private def certTree7_193 : Tree := .splitR 5 certTree7_188 certTree7_192

private theorem certOK7_193 : verify 7 (((((blank).setR 0 false).setR 3 true).setR 1 true).setR 2 true) certTree7_193 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_188, certOK7_192⟩

private def certTree7_194 : Tree := .splitR 2 certTree7_187 certTree7_193

private theorem certOK7_194 : verify 7 ((((blank).setR 0 false).setR 3 true).setR 1 true) certTree7_194 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_187, certOK7_193⟩

private def certTree7_195 : Tree := .splitR 1 certTree7_178 certTree7_194

private theorem certOK7_195 : verify 7 (((blank).setR 0 false).setR 3 true) certTree7_195 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_178, certOK7_194⟩

private def certTree7_196 : Tree := .splitR 3 certTree7_162 certTree7_195

private theorem certOK7_196 : verify 7 ((blank).setR 0 false) certTree7_196 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_162, certOK7_195⟩

private def certTree7_197 : Tree :=
  (.splitD 5 (.leaf 3) (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 8)) (.splitD 0 (.splitD 2 (.leaf 1) (.leaf 1)
  (.leaf 2)) (.leaf 5) (.splitR 5 (.leaf 5) (.leaf 5))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_197 : verify 7 ((((((blank).setR 0 true).setR 2 false).setR 3 false).setR 1 false).setD 3 0) certTree7_197 = true := by rfl

private def certTree7_198 : Tree :=
  (.splitD 5 (.leaf 3) (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 8)) (.splitD 0 (.splitD 2 (.leaf 1) (.leaf 1)
  (.leaf 2)) (.leaf 5) (.leaf 8)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_198 : verify 7 ((((((blank).setR 0 true).setR 2 false).setR 3 false).setR 1 false).setD 3 1) certTree7_198 = true := by rfl

private def certTree7_199 : Tree :=
  (.splitD 2 (.leaf 2) (.leaf 2) (.splitD 0 (.splitD 5 (.leaf 5) (.leaf 0) (.splitR 5 (.leaf 0) (.leaf 0)))
  (.leaf 2) (.leaf 2)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_199 : verify 7 ((((((blank).setR 0 true).setR 2 false).setR 3 false).setR 1 false).setD 3 2) certTree7_199 = true := by rfl

private def certTree7_200 : Tree := .splitD 3 certTree7_197 certTree7_198 certTree7_199

private theorem certOK7_200 : verify 7 (((((blank).setR 0 true).setR 2 false).setR 3 false).setR 1 false) certTree7_200 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_197, Bool.and_eq_true_iff.mpr ⟨certOK7_198, certOK7_199⟩⟩

private def certTree7_201 : Tree :=
  (.splitD 5 (.splitD 0 (.leaf 5) (.leaf 5) (.splitR 5 (.leaf 5) (.leaf 5))) (.splitD 0 (.leaf 0) (.leaf 0)
  (.leaf 8)) (.splitD 0 (.splitD 2 (.leaf 1) (.leaf 2) (.leaf 2)) (.leaf 5) (.splitR 5 (.leaf 5) (.leaf
  5))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_201 : verify 7 ((((((blank).setR 0 true).setR 2 false).setR 3 false).setR 1 true).setD 3 0) certTree7_201 = true := by rfl

private def certTree7_202 : Tree :=
  (.splitD 5 (.splitD 0 (.leaf 5) (.leaf 5) (.splitR 5 (.leaf 5) (.leaf 5))) (.splitD 0 (.leaf 0) (.leaf 0)
  (.leaf 8)) (.splitD 0 (.splitD 2 (.leaf 2) (.leaf 1) (.leaf 2)) (.leaf 5) (.leaf 8)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_202 : verify 7 ((((((blank).setR 0 true).setR 2 false).setR 3 false).setR 1 true).setD 3 1) certTree7_202 = true := by rfl

private def certTree7_203 : Tree :=
  (.splitD 2 (.leaf 2) (.leaf 2) (.splitD 0 (.splitD 5 (.leaf 5) (.leaf 0) (.splitR 4 (.leaf 1) (.leaf 1)))
  (.leaf 2) (.leaf 2)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_203 : verify 7 ((((((blank).setR 0 true).setR 2 false).setR 3 false).setR 1 true).setD 3 2) certTree7_203 = true := by rfl

private def certTree7_204 : Tree := .splitD 3 certTree7_201 certTree7_202 certTree7_203

private theorem certOK7_204 : verify 7 (((((blank).setR 0 true).setR 2 false).setR 3 false).setR 1 true) certTree7_204 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_201, Bool.and_eq_true_iff.mpr ⟨certOK7_202, certOK7_203⟩⟩

private def certTree7_205 : Tree := .splitR 1 certTree7_200 certTree7_204

private theorem certOK7_205 : verify 7 ((((blank).setR 0 true).setR 2 false).setR 3 false) certTree7_205 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_200, certOK7_204⟩

private def certTree7_206 : Tree :=
  (.splitD 5 (.leaf 3) (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 5)) (.splitR 4 (.splitD 0 (.leaf 0) (.leaf 0)
  (.leaf 5)) (.leaf 3)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_206 : verify 7 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 3 0) certTree7_206 = true := by rfl

private def certTree7_207 : Tree :=
  (.splitD 5 (.leaf 3) (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 5)) (.splitR 4 (.splitD 0 (.leaf 0) (.leaf 0)
  (.leaf 5)) (.leaf 3)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_207 : verify 7 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 3 1) certTree7_207 = true := by rfl

private def certTree7_208 : Tree :=
  (.splitD 2 (.splitD 0 (.splitD 5 (.leaf 3) (.leaf 0) (.leaf 0)) (.splitD 5 (.leaf 3) (.leaf 0) (.leaf 0))
  (.splitD 5 (.leaf 3) (.leaf 5) (.leaf 5))) (.leaf 7) (.leaf 7))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_208 : verify 7 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 3 2) certTree7_208 = true := by rfl

private def certTree7_209 : Tree := .splitD 3 certTree7_206 certTree7_207 certTree7_208

private theorem certOK7_209 : verify 7 ((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false) certTree7_209 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_206, Bool.and_eq_true_iff.mpr ⟨certOK7_207, certOK7_208⟩⟩

private def certTree7_210 : Tree :=
  (.splitD 5 (.leaf 3) (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 5)) (.splitR 4 (.splitD 0 (.leaf 0) (.leaf 0)
  (.leaf 5)) (.leaf 3)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_210 : verify 7 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 true).setD 3 0) certTree7_210 = true := by rfl

private def certTree7_211 : Tree :=
  (.splitD 5 (.leaf 3) (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 5)) (.splitR 4 (.splitD 0 (.leaf 0) (.leaf 0)
  (.leaf 5)) (.leaf 3)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_211 : verify 7 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 true).setD 3 1) certTree7_211 = true := by rfl

private def certTree7_212 : Tree :=
  (.splitD 2 (.splitD 0 (.splitD 5 (.leaf 3) (.leaf 0) (.leaf 0)) (.splitD 5 (.leaf 3) (.leaf 0) (.leaf 0))
  (.splitD 5 (.leaf 3) (.leaf 5) (.leaf 5))) (.leaf 7) (.leaf 7))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_212 : verify 7 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 true).setD 3 2) certTree7_212 = true := by rfl

private def certTree7_213 : Tree := .splitD 3 certTree7_210 certTree7_211 certTree7_212

private theorem certOK7_213 : verify 7 ((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 true) certTree7_213 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_210, Bool.and_eq_true_iff.mpr ⟨certOK7_211, certOK7_212⟩⟩

private def certTree7_214 : Tree := .splitR 5 certTree7_209 certTree7_213

private theorem certOK7_214 : verify 7 (((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false) certTree7_214 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_209, certOK7_213⟩

private def certTree7_215 : Tree :=
  (.splitR 4 (.splitD 0 (.splitD 2 (.leaf 1) (.leaf 2) (.leaf 1)) (.splitD 5 (.leaf 3) (.leaf 0) (.leaf 0))
  (.splitD 5 (.leaf 3) (.leaf 5) (.leaf 3))) (.splitD 0 (.splitD 5 (.leaf 8) (.leaf 0) (.leaf 0)) (.splitD
  5 (.leaf 5) (.leaf 0) (.leaf 0)) (.splitD 2 (.leaf 1) (.leaf 2) (.leaf 2))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_215 : verify 7 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 true).setR 5 false).setD 3 0) certTree7_215 = true := by rfl

private def certTree7_216 : Tree :=
  (.splitD 5 (.splitR 4 (.leaf 3) (.splitD 0 (.leaf 8) (.leaf 5) (.leaf 5))) (.splitR 4 (.splitD 0 (.leaf
  0) (.leaf 0) (.leaf 5)) (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 5))) (.splitR 4 (.leaf 3) (.leaf 3)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_216 : verify 7 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 true).setR 5 false).setD 3 1) certTree7_216 = true := by rfl

private def certTree7_217 : Tree :=
  (.splitR 4 (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.splitD 5 (.splitD 0 (.leaf 8) (.leaf 5) (.leaf 5))
  (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 5)) (.splitD 2 (.leaf 3) (.leaf 2) (.leaf 7))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_217 : verify 7 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 true).setR 5 false).setD 3 2) certTree7_217 = true := by rfl

private def certTree7_218 : Tree := .splitD 3 certTree7_215 certTree7_216 certTree7_217

private theorem certOK7_218 : verify 7 ((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 true).setR 5 false) certTree7_218 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_215, Bool.and_eq_true_iff.mpr ⟨certOK7_216, certOK7_217⟩⟩

private def certTree7_219 : Tree :=
  (.splitR 4 (.splitD 0 (.splitD 2 (.leaf 1) (.leaf 2) (.leaf 1)) (.splitD 5 (.leaf 3) (.leaf 0) (.leaf 0))
  (.splitD 5 (.leaf 3) (.leaf 5) (.leaf 3))) (.splitD 0 (.splitD 5 (.leaf 5) (.leaf 0) (.leaf 0)) (.splitD
  5 (.leaf 5) (.leaf 0) (.leaf 0)) (.splitD 2 (.leaf 1) (.leaf 2) (.leaf 2))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_219 : verify 7 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 true).setR 5 true).setD 3 0) certTree7_219 = true := by rfl

private def certTree7_220 : Tree :=
  (.splitD 5 (.splitR 4 (.leaf 3) (.splitD 0 (.leaf 5) (.leaf 5) (.leaf 5))) (.splitR 4 (.splitD 0 (.leaf
  0) (.leaf 0) (.leaf 5)) (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 5))) (.splitR 4 (.leaf 3) (.leaf 3)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_220 : verify 7 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 true).setR 5 true).setD 3 1) certTree7_220 = true := by rfl

private def certTree7_221 : Tree :=
  (.splitR 4 (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.splitD 5 (.splitD 0 (.leaf 5) (.leaf 5) (.leaf 5))
  (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 5)) (.splitD 2 (.leaf 3) (.leaf 2) (.leaf 7))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_221 : verify 7 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 true).setR 5 true).setD 3 2) certTree7_221 = true := by rfl

private def certTree7_222 : Tree := .splitD 3 certTree7_219 certTree7_220 certTree7_221

private theorem certOK7_222 : verify 7 ((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 true).setR 5 true) certTree7_222 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_219, Bool.and_eq_true_iff.mpr ⟨certOK7_220, certOK7_221⟩⟩

private def certTree7_223 : Tree := .splitR 5 certTree7_218 certTree7_222

private theorem certOK7_223 : verify 7 (((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 true) certTree7_223 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_218, certOK7_222⟩

private def certTree7_224 : Tree := .splitR 1 certTree7_214 certTree7_223

private theorem certOK7_224 : verify 7 ((((blank).setR 0 true).setR 2 false).setR 3 true) certTree7_224 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_214, certOK7_223⟩

private def certTree7_225 : Tree := .splitR 3 certTree7_205 certTree7_224

private theorem certOK7_225 : verify 7 (((blank).setR 0 true).setR 2 false) certTree7_225 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_205, certOK7_224⟩

private def certTree7_226 : Tree :=
  (.splitD 5 (.leaf 3) (.leaf 6) (.splitD 0 (.leaf 8) (.leaf 5) (.splitR 5 (.splitD 2 (.leaf 1) (.leaf 1)
  (.leaf 2)) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 2)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_226 : verify 7 ((((((blank).setR 0 true).setR 2 true).setR 3 false).setR 1 false).setD 3 0) certTree7_226 = true := by rfl

private def certTree7_227 : Tree :=
  (.splitD 5 (.leaf 3) (.leaf 6) (.leaf 6))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_227 : verify 7 ((((((blank).setR 0 true).setR 2 true).setR 3 false).setR 1 false).setD 3 1) certTree7_227 = true := by rfl

private def certTree7_228 : Tree :=
  (.splitD 0 (.leaf 5) (.leaf 5) (.splitR 5 (.splitD 2 (.leaf 2) (.leaf 2) (.leaf 2)) (.leaf 5)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_228 : verify 7 (((((((blank).setR 0 true).setR 2 true).setR 3 false).setR 1 false).setD 3 2).setD 5 0) certTree7_228 = true := by rfl

private def certTree7_229 : Tree :=
  (.splitD 0 (.leaf 0) (.leaf 0) (.splitR 5 (.splitD 2 (.leaf 2) (.leaf 2) (.leaf 2)) (.leaf 5)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_229 : verify 7 (((((((blank).setR 0 true).setR 2 true).setR 3 false).setR 1 false).setD 3 2).setD 5 1) certTree7_229 = true := by rfl

private def certTree7_230 : Tree :=
  (.splitR 4 (.splitD 0 (.leaf 8) (.leaf 5) (.splitR 5 (.splitD 2 (.leaf 2) (.leaf 2) (.leaf 2)) (.splitD 1
  (.leaf 0) (.leaf 0) (.leaf 4)))) (.splitD 0 (.leaf 8) (.leaf 5) (.splitR 5 (.splitD 2 (.leaf 1) (.leaf 2)
  (.leaf 1)) (.splitD 2 (.leaf 1) (.leaf 2) (.leaf 1)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_230 : verify 7 (((((((blank).setR 0 true).setR 2 true).setR 3 false).setR 1 false).setD 3 2).setD 5 2) certTree7_230 = true := by rfl

private def certTree7_231 : Tree := .splitD 5 certTree7_228 certTree7_229 certTree7_230

private theorem certOK7_231 : verify 7 ((((((blank).setR 0 true).setR 2 true).setR 3 false).setR 1 false).setD 3 2) certTree7_231 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_228, Bool.and_eq_true_iff.mpr ⟨certOK7_229, certOK7_230⟩⟩

private def certTree7_232 : Tree := .splitD 3 certTree7_226 certTree7_227 certTree7_231

private theorem certOK7_232 : verify 7 (((((blank).setR 0 true).setR 2 true).setR 3 false).setR 1 false) certTree7_232 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_226, Bool.and_eq_true_iff.mpr ⟨certOK7_227, certOK7_231⟩⟩

private def certTree7_233 : Tree :=
  (.splitD 5 (.leaf 6) (.splitD 0 (.leaf 0) (.leaf 0) (.splitR 5 (.splitR 4 (.splitD 1 (.leaf 0) (.leaf 0)
  (.leaf 4)) (.splitD 1 (.leaf 0) (.leaf 0) (.leaf 4))) (.leaf 5))) (.leaf 6))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_233 : verify 7 ((((((blank).setR 0 true).setR 2 true).setR 3 false).setR 1 true).setD 3 0) certTree7_233 = true := by rfl

private def certTree7_234 : Tree :=
  (.splitD 0 (.splitD 5 (.leaf 5) (.leaf 0) (.splitD 2 (.leaf 2) (.leaf 1) (.leaf 2))) (.splitD 5 (.leaf 5)
  (.leaf 0) (.leaf 5)) (.splitR 5 (.splitD 2 (.leaf 2) (.leaf 1) (.splitR 4 (.splitD 1 (.leaf 4) (.leaf 4)
  (.leaf 4)) (.splitD 1 (.leaf 4) (.leaf 4) (.leaf 4)))) (.splitD 2 (.leaf 2) (.leaf 1) (.leaf 7))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_234 : verify 7 ((((((blank).setR 0 true).setR 2 true).setR 3 false).setR 1 true).setD 3 1) certTree7_234 = true := by rfl

private def certTree7_235 : Tree :=
  (.splitD 0 (.leaf 5) (.leaf 5) (.splitR 5 (.splitD 2 (.leaf 2) (.leaf 2) (.leaf 2)) (.leaf 5)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_235 : verify 7 (((((((blank).setR 0 true).setR 2 true).setR 3 false).setR 1 true).setD 3 2).setD 5 0) certTree7_235 = true := by rfl

private def certTree7_236 : Tree :=
  (.splitR 4 (.splitD 0 (.leaf 0) (.leaf 0) (.splitR 5 (.splitD 1 (.leaf 0) (.leaf 0) (.leaf 4)) (.leaf
  5))) (.splitD 0 (.leaf 0) (.leaf 0) (.splitR 5 (.splitD 2 (.leaf 2) (.leaf 2) (.leaf 1)) (.leaf 5))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_236 : verify 7 (((((((blank).setR 0 true).setR 2 true).setR 3 false).setR 1 true).setD 3 2).setD 5 1) certTree7_236 = true := by rfl

private def certTree7_237 : Tree :=
  (.splitR 4 (.splitD 0 (.leaf 8) (.leaf 5) (.splitR 5 (.splitD 2 (.leaf 2) (.leaf 2) (.leaf 2)) (.splitD 1
  (.leaf 0) (.leaf 0) (.leaf 4)))) (.splitD 0 (.leaf 8) (.leaf 5) (.splitR 5 (.splitD 2 (.leaf 2) (.leaf 2)
  (.leaf 1)) (.splitD 2 (.leaf 2) (.leaf 2) (.leaf 1)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_237 : verify 7 (((((((blank).setR 0 true).setR 2 true).setR 3 false).setR 1 true).setD 3 2).setD 5 2) certTree7_237 = true := by rfl

private def certTree7_238 : Tree := .splitD 5 certTree7_235 certTree7_236 certTree7_237

private theorem certOK7_238 : verify 7 ((((((blank).setR 0 true).setR 2 true).setR 3 false).setR 1 true).setD 3 2) certTree7_238 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_235, Bool.and_eq_true_iff.mpr ⟨certOK7_236, certOK7_237⟩⟩

private def certTree7_239 : Tree := .splitD 3 certTree7_233 certTree7_234 certTree7_238

private theorem certOK7_239 : verify 7 (((((blank).setR 0 true).setR 2 true).setR 3 false).setR 1 true) certTree7_239 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_233, Bool.and_eq_true_iff.mpr ⟨certOK7_234, certOK7_238⟩⟩

private def certTree7_240 : Tree := .splitR 1 certTree7_232 certTree7_239

private theorem certOK7_240 : verify 7 ((((blank).setR 0 true).setR 2 true).setR 3 false) certTree7_240 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_232, certOK7_239⟩

private def certTree7_241 : Tree :=
  (.splitD 3 (.splitD 5 (.leaf 3) (.leaf 6) (.splitR 4 (.splitD 0 (.leaf 8) (.splitD 2 (.leaf 1) (.leaf 1)
  (.leaf 1)) (.leaf 8)) (.leaf 3))) (.splitD 5 (.leaf 3) (.leaf 6) (.leaf 6)) (.splitR 4 (.splitD 2 (.leaf
  1) (.leaf 1) (.leaf 1)) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_241 : verify 7 ((((((blank).setR 0 true).setR 2 true).setR 3 true).setR 1 false).setR 5 false) certTree7_241 = true := by rfl

private def certTree7_242 : Tree :=
  (.splitD 5 (.leaf 3) (.leaf 6) (.splitR 4 (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 8)) (.leaf 3)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_242 : verify 7 (((((((blank).setR 0 true).setR 2 true).setR 3 true).setR 1 false).setR 5 true).setD 3 0) certTree7_242 = true := by rfl

private def certTree7_243 : Tree :=
  (.splitD 5 (.leaf 3) (.leaf 6) (.leaf 6))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_243 : verify 7 (((((((blank).setR 0 true).setR 2 true).setR 3 true).setR 1 false).setR 5 true).setD 3 1) certTree7_243 = true := by rfl

private def certTree7_244 : Tree :=
  (.splitD 5 (.splitR 4 (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.splitD 0 (.leaf 5) (.leaf 8) (.leaf
  5))) (.splitR 4 (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)))
  (.splitR 4 (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 8)) (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 8))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_244 : verify 7 (((((((blank).setR 0 true).setR 2 true).setR 3 true).setR 1 false).setR 5 true).setD 3 2) certTree7_244 = true := by rfl

private def certTree7_245 : Tree := .splitD 3 certTree7_242 certTree7_243 certTree7_244

private theorem certOK7_245 : verify 7 ((((((blank).setR 0 true).setR 2 true).setR 3 true).setR 1 false).setR 5 true) certTree7_245 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_242, Bool.and_eq_true_iff.mpr ⟨certOK7_243, certOK7_244⟩⟩

private def certTree7_246 : Tree := .splitR 5 certTree7_241 certTree7_245

private theorem certOK7_246 : verify 7 (((((blank).setR 0 true).setR 2 true).setR 3 true).setR 1 false) certTree7_246 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_241, certOK7_245⟩

private def certTree7_247 : Tree :=
  (.splitD 0 (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.splitD 2
  (.leaf 1) (.leaf 1) (.leaf 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_247 : verify 7 ((((((((blank).setR 0 true).setR 2 true).setR 3 true).setR 1 true).setR 5 false).setR 4 false).setD 3 0) certTree7_247 = true := by rfl

private def certTree7_248 : Tree :=
  (.splitD 0 (.splitD 2 (.leaf 1) (.leaf 2) (.leaf 1)) (.splitD 2 (.leaf 1) (.leaf 2) (.leaf 1)) (.splitD 2
  (.leaf 1) (.leaf 2) (.leaf 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_248 : verify 7 ((((((((blank).setR 0 true).setR 2 true).setR 3 true).setR 1 true).setR 5 false).setR 4 false).setD 3 1) certTree7_248 = true := by rfl

private def certTree7_249 : Tree :=
  (.splitD 0 (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.splitD 2
  (.leaf 1) (.leaf 1) (.leaf 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_249 : verify 7 ((((((((blank).setR 0 true).setR 2 true).setR 3 true).setR 1 true).setR 5 false).setR 4 false).setD 3 2) certTree7_249 = true := by rfl

private def certTree7_250 : Tree := .splitD 3 certTree7_247 certTree7_248 certTree7_249

private theorem certOK7_250 : verify 7 (((((((blank).setR 0 true).setR 2 true).setR 3 true).setR 1 true).setR 5 false).setR 4 false) certTree7_250 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_247, Bool.and_eq_true_iff.mpr ⟨certOK7_248, certOK7_249⟩⟩

private def certTree7_251 : Tree :=
  (.splitD 3 (.splitD 5 (.leaf 6) (.splitD 0 (.leaf 8) (.leaf 8) (.leaf 8)) (.leaf 3)) (.splitD 5 (.splitD
  0 (.leaf 8) (.leaf 8) (.splitD 2 (.leaf 1) (.leaf 2) (.leaf 1))) (.leaf 6) (.leaf 3)) (.splitD 2 (.leaf
  1) (.leaf 1) (.leaf 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_251 : verify 7 (((((((blank).setR 0 true).setR 2 true).setR 3 true).setR 1 true).setR 5 false).setR 4 true) certTree7_251 = true := by rfl

private def certTree7_252 : Tree := .splitR 4 certTree7_250 certTree7_251

private theorem certOK7_252 : verify 7 ((((((blank).setR 0 true).setR 2 true).setR 3 true).setR 1 true).setR 5 false) certTree7_252 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_250, certOK7_251⟩

private def certTree7_253 : Tree :=
  (.splitD 5 (.leaf 6) (.splitR 4 (.splitD 0 (.leaf 5) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1)) (.leaf 5))
  (.splitD 0 (.leaf 5) (.leaf 8) (.leaf 5))) (.leaf 6))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_253 : verify 7 (((((((blank).setR 0 true).setR 2 true).setR 3 true).setR 1 true).setR 5 true).setD 3 0) certTree7_253 = true := by rfl

private def certTree7_254 : Tree :=
  (.splitD 5 (.splitD 0 (.leaf 5) (.splitD 2 (.leaf 1) (.leaf 2) (.leaf 7)) (.leaf 5)) (.leaf 6) (.leaf 6))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_254 : verify 7 (((((((blank).setR 0 true).setR 2 true).setR 3 true).setR 1 true).setR 5 true).setD 3 1) certTree7_254 = true := by rfl

private def certTree7_255 : Tree :=
  (.splitR 4 (.splitD 0 (.splitD 5 (.leaf 5) (.leaf 5) (.leaf 0)) (.splitD 2 (.leaf 1) (.leaf 1) (.leaf 1))
  (.splitD 5 (.leaf 5) (.leaf 5) (.leaf 8))) (.splitD 5 (.splitD 0 (.leaf 5) (.leaf 8) (.leaf 5)) (.splitD
  2 (.leaf 1) (.leaf 1) (.leaf 1)) (.splitD 0 (.leaf 0) (.leaf 0) (.leaf 8))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK7_255 : verify 7 (((((((blank).setR 0 true).setR 2 true).setR 3 true).setR 1 true).setR 5 true).setD 3 2) certTree7_255 = true := by rfl

private def certTree7_256 : Tree := .splitD 3 certTree7_253 certTree7_254 certTree7_255

private theorem certOK7_256 : verify 7 ((((((blank).setR 0 true).setR 2 true).setR 3 true).setR 1 true).setR 5 true) certTree7_256 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_253, Bool.and_eq_true_iff.mpr ⟨certOK7_254, certOK7_255⟩⟩

private def certTree7_257 : Tree := .splitR 5 certTree7_252 certTree7_256

private theorem certOK7_257 : verify 7 (((((blank).setR 0 true).setR 2 true).setR 3 true).setR 1 true) certTree7_257 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_252, certOK7_256⟩

private def certTree7_258 : Tree := .splitR 1 certTree7_246 certTree7_257

private theorem certOK7_258 : verify 7 ((((blank).setR 0 true).setR 2 true).setR 3 true) certTree7_258 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_246, certOK7_257⟩

private def certTree7_259 : Tree := .splitR 3 certTree7_240 certTree7_258

private theorem certOK7_259 : verify 7 (((blank).setR 0 true).setR 2 true) certTree7_259 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_240, certOK7_258⟩

private def certTree7_260 : Tree := .splitR 2 certTree7_225 certTree7_259

private theorem certOK7_260 : verify 7 ((blank).setR 0 true) certTree7_260 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_225, certOK7_259⟩

private def certTree7_261 : Tree := .splitR 0 certTree7_196 certTree7_260

private theorem certOK7_261 : verify 7 (blank) certTree7_261 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK7_196, certOK7_260⟩

theorem checked7 (r : Rep) (d : Dist) :
    ∃ t : Term 5, testWord 7 (act (op r d) t (word 7)) = true :=
  verify_sound 7 certTree7_261 blank r d (extends_blank r d) certOK7_261

private def certTree8_262 : Tree :=
  (.splitD 0 (.splitD 1 (.leaf 4) (.leaf 4) (.splitR 4 (.leaf 9) (.leaf 0))) (.leaf 8) (.splitD 1 (.leaf 4)
  (.leaf 4) (.splitR 5 (.splitR 4 (.splitD 3 (.leaf 10) (.leaf 10) (.splitD 4 (.leaf 2) (.leaf 2) (.leaf
  2))) (.leaf 0)) (.leaf 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_262 : verify 8 (((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 false) certTree8_262 = true := by rfl

private def certTree8_263 : Tree :=
  (.splitD 3 (.splitD 4 (.leaf 2) (.leaf 2) (.leaf 2)) (.splitD 4 (.leaf 2) (.leaf 2) (.splitR 4 (.splitD 2
  (.splitR 5 (.leaf 1) (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3))) (.leaf 8) (.leaf 8)) (.leaf 0))) (.splitR
  4 (.splitR 5 (.leaf 1) (.splitD 2 (.splitD 4 (.leaf 2) (.leaf 2) (.leaf 2)) (.leaf 8) (.leaf 8))) (.leaf
  0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_263 : verify 8 (((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 0).setD 0 0) certTree8_263 = true := by rfl

private def certTree8_264 : Tree :=
  (.splitD 4 (.splitR 4 (.splitD 2 (.splitR 5 (.leaf 1) (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3))) (.leaf
  8) (.leaf 8)) (.leaf 0)) (.splitD 3 (.leaf 2) (.leaf 2) (.leaf 2)) (.splitR 4 (.splitD 2 (.splitR 5
  (.leaf 1) (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3))) (.leaf 8) (.leaf 8)) (.leaf 0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_264 : verify 8 (((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 0).setD 0 1) certTree8_264 = true := by rfl

private def certTree8_265 : Tree :=
  (.splitR 4 (.splitR 5 (.leaf 1) (.splitD 2 (.splitD 4 (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3)) (.splitD
  3 (.leaf 7) (.leaf 2) (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3))) (.splitD 5 (.leaf 3) (.leaf 3) (.leaf
  3))) (.leaf 8) (.leaf 8))) (.leaf 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_265 : verify 8 (((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 0).setD 0 2) certTree8_265 = true := by rfl

private def certTree8_266 : Tree := .splitD 0 certTree8_263 certTree8_264 certTree8_265

private theorem certOK8_266 : verify 8 ((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 0) certTree8_266 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_263, Bool.and_eq_true_iff.mpr ⟨certOK8_264, certOK8_265⟩⟩

private def certTree8_267 : Tree :=
  (.splitD 2 (.splitD 4 (.splitR 4 (.splitR 5 (.leaf 1) (.leaf 10)) (.leaf 0)) (.splitR 5 (.leaf 1) (.leaf
  10)) (.splitR 4 (.splitR 5 (.leaf 1) (.leaf 10)) (.leaf 0))) (.splitD 3 (.splitD 4 (.leaf 2) (.leaf 2)
  (.leaf 2)) (.leaf 8) (.leaf 8)) (.splitR 4 (.splitD 3 (.splitD 4 (.leaf 2) (.leaf 2) (.leaf 2)) (.leaf 8)
  (.leaf 8)) (.leaf 0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_267 : verify 8 (((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 1).setD 0 0) certTree8_267 = true := by rfl

private def certTree8_268 : Tree :=
  (.splitD 2 (.splitD 4 (.splitR 4 (.splitR 5 (.leaf 1) (.leaf 10)) (.leaf 0)) (.splitR 5 (.leaf 1) (.leaf
  10)) (.splitR 4 (.splitR 5 (.leaf 1) (.leaf 10)) (.leaf 0))) (.leaf 8) (.leaf 8))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_268 : verify 8 (((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 1).setD 0 1) certTree8_268 = true := by rfl

private def certTree8_269 : Tree :=
  (.splitR 5 (.leaf 1) (.leaf 10))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_269 : verify 8 (((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 1).setD 0 2) certTree8_269 = true := by rfl

private def certTree8_270 : Tree := .splitD 0 certTree8_267 certTree8_268 certTree8_269

private theorem certOK8_270 : verify 8 ((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 1) certTree8_270 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_267, Bool.and_eq_true_iff.mpr ⟨certOK8_268, certOK8_269⟩⟩

private def certTree8_271 : Tree :=
  (.splitR 4 (.splitR 5 (.leaf 1) (.leaf 10)) (.leaf 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_271 : verify 8 ((((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true).setD 1 2) certTree8_271 = true := by rfl

private def certTree8_272 : Tree := .splitD 1 certTree8_266 certTree8_270 certTree8_271

private theorem certOK8_272 : verify 8 (((((blank).setR 0 false).setR 2 false).setR 3 false).setR 1 true) certTree8_272 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_266, Bool.and_eq_true_iff.mpr ⟨certOK8_270, certOK8_271⟩⟩

private def certTree8_273 : Tree := .splitR 1 certTree8_262 certTree8_272

private theorem certOK8_273 : verify 8 ((((blank).setR 0 false).setR 2 false).setR 3 false) certTree8_273 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_262, certOK8_272⟩

private def certTree8_274 : Tree :=
  (.splitD 2 (.splitD 3 (.leaf 8) (.leaf 8) (.splitR 5 (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3)) (.leaf
  1))) (.splitD 3 (.leaf 8) (.leaf 8) (.splitR 5 (.splitD 5 (.leaf 3) (.leaf 3) (.splitD 4 (.leaf 2) (.leaf
  2) (.leaf 2))) (.leaf 1))) (.splitR 4 (.leaf 0) (.leaf 9)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_274 : verify 8 (((((((blank).setR 0 false).setR 2 false).setR 3 true).setR 1 false).setD 0 0).setD 1 0) certTree8_274 = true := by rfl

private def certTree8_275 : Tree :=
  (.splitD 3 (.leaf 8) (.leaf 8) (.splitR 5 (.splitR 4 (.leaf 0) (.splitD 2 (.leaf 9) (.splitD 5 (.leaf 3)
  (.leaf 3) (.leaf 3)) (.leaf 9))) (.leaf 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_275 : verify 8 (((((((blank).setR 0 false).setR 2 false).setR 3 true).setR 1 false).setD 0 0).setD 1 1) certTree8_275 = true := by rfl

private def certTree8_276 : Tree :=
  (.splitR 4 (.leaf 0) (.splitR 5 (.splitD 3 (.leaf 8) (.leaf 8) (.splitD 2 (.leaf 9) (.splitD 5 (.leaf 5)
  (.leaf 3) (.leaf 3)) (.leaf 9))) (.leaf 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_276 : verify 8 (((((((blank).setR 0 false).setR 2 false).setR 3 true).setR 1 false).setD 0 0).setD 1 2) certTree8_276 = true := by rfl

private def certTree8_277 : Tree := .splitD 1 certTree8_274 certTree8_275 certTree8_276

private theorem certOK8_277 : verify 8 ((((((blank).setR 0 false).setR 2 false).setR 3 true).setR 1 false).setD 0 0) certTree8_277 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_274, Bool.and_eq_true_iff.mpr ⟨certOK8_275, certOK8_276⟩⟩

private def certTree8_278 : Tree :=
  (.splitD 2 (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3)) (.splitD 5 (.leaf 3) (.leaf 3) (.splitR 5 (.splitD 4
  (.leaf 7) (.splitR 4 (.leaf 0) (.splitD 3 (.leaf 2) (.leaf 2) (.leaf 2))) (.splitR 4 (.leaf 0) (.leaf
  7))) (.leaf 1))) (.splitR 4 (.leaf 0) (.leaf 9)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_278 : verify 8 (((((((blank).setR 0 false).setR 2 false).setR 3 true).setR 1 false).setD 0 1).setD 1 0) certTree8_278 = true := by rfl

private def certTree8_279 : Tree :=
  (.splitR 4 (.leaf 0) (.splitR 5 (.splitD 2 (.leaf 9) (.splitD 4 (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3))
  (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3)) (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3))) (.leaf 9)) (.leaf
  1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_279 : verify 8 (((((((blank).setR 0 false).setR 2 false).setR 3 true).setR 1 false).setD 0 1).setD 1 1) certTree8_279 = true := by rfl

private def certTree8_280 : Tree :=
  (.splitR 4 (.leaf 0) (.splitR 5 (.splitD 2 (.leaf 9) (.splitD 4 (.splitD 5 (.leaf 5) (.leaf 3) (.leaf 3))
  (.splitD 5 (.leaf 5) (.leaf 3) (.leaf 3)) (.splitD 5 (.leaf 5) (.leaf 3) (.leaf 3))) (.leaf 9)) (.leaf
  1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_280 : verify 8 (((((((blank).setR 0 false).setR 2 false).setR 3 true).setR 1 false).setD 0 1).setD 1 2) certTree8_280 = true := by rfl

private def certTree8_281 : Tree := .splitD 1 certTree8_278 certTree8_279 certTree8_280

private theorem certOK8_281 : verify 8 ((((((blank).setR 0 false).setR 2 false).setR 3 true).setR 1 false).setD 0 1) certTree8_281 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_278, Bool.and_eq_true_iff.mpr ⟨certOK8_279, certOK8_280⟩⟩

private def certTree8_282 : Tree :=
  (.splitD 2 (.splitD 4 (.splitR 4 (.leaf 0) (.leaf 9)) (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3)) (.splitR
  4 (.leaf 0) (.leaf 9))) (.splitD 4 (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 7)) (.splitD 5 (.leaf 3) (.leaf
  3) (.splitR 5 (.splitD 3 (.leaf 7) (.leaf 2) (.leaf 7)) (.leaf 1))) (.splitR 4 (.leaf 0) (.splitD 5
  (.leaf 3) (.leaf 3) (.leaf 7)))) (.splitR 4 (.leaf 0) (.leaf 9)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_282 : verify 8 (((((((blank).setR 0 false).setR 2 false).setR 3 true).setR 1 false).setD 0 2).setD 1 0) certTree8_282 = true := by rfl

private def certTree8_283 : Tree :=
  (.splitR 4 (.leaf 0) (.splitR 5 (.splitD 2 (.leaf 9) (.splitD 4 (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3))
  (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3)) (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3))) (.leaf 9)) (.leaf
  1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_283 : verify 8 (((((((blank).setR 0 false).setR 2 false).setR 3 true).setR 1 false).setD 0 2).setD 1 1) certTree8_283 = true := by rfl

private def certTree8_284 : Tree :=
  (.splitR 4 (.leaf 0) (.splitR 5 (.splitD 2 (.leaf 9) (.splitD 4 (.splitD 5 (.leaf 5) (.leaf 3) (.leaf 3))
  (.splitD 5 (.leaf 5) (.leaf 3) (.leaf 3)) (.splitD 5 (.leaf 5) (.leaf 3) (.leaf 3))) (.leaf 9)) (.leaf
  1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_284 : verify 8 (((((((blank).setR 0 false).setR 2 false).setR 3 true).setR 1 false).setD 0 2).setD 1 2) certTree8_284 = true := by rfl

private def certTree8_285 : Tree := .splitD 1 certTree8_282 certTree8_283 certTree8_284

private theorem certOK8_285 : verify 8 ((((((blank).setR 0 false).setR 2 false).setR 3 true).setR 1 false).setD 0 2) certTree8_285 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_282, Bool.and_eq_true_iff.mpr ⟨certOK8_283, certOK8_284⟩⟩

private def certTree8_286 : Tree := .splitD 0 certTree8_277 certTree8_281 certTree8_285

private theorem certOK8_286 : verify 8 (((((blank).setR 0 false).setR 2 false).setR 3 true).setR 1 false) certTree8_286 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_277, Bool.and_eq_true_iff.mpr ⟨certOK8_281, certOK8_285⟩⟩

private def certTree8_287 : Tree :=
  (.splitR 4 (.leaf 0) (.splitR 5 (.leaf 1) (.splitD 1 (.leaf 4) (.leaf 4) (.leaf 10))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_287 : verify 8 (((((blank).setR 0 false).setR 2 false).setR 3 true).setR 1 true) certTree8_287 = true := by rfl

private def certTree8_288 : Tree := .splitR 1 certTree8_286 certTree8_287

private theorem certOK8_288 : verify 8 ((((blank).setR 0 false).setR 2 false).setR 3 true) certTree8_288 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_286, certOK8_287⟩

private def certTree8_289 : Tree := .splitR 3 certTree8_273 certTree8_288

private theorem certOK8_289 : verify 8 (((blank).setR 0 false).setR 2 false) certTree8_289 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_273, certOK8_288⟩

private def certTree8_290 : Tree :=
  (.splitD 0 (.splitD 2 (.splitD 1 (.leaf 4) (.leaf 4) (.splitR 4 (.splitR 5 (.leaf 1) (.leaf 1)) (.leaf
  0))) (.splitD 1 (.leaf 4) (.leaf 4) (.splitR 4 (.splitR 5 (.leaf 1) (.leaf 1)) (.leaf 0))) (.splitR 4
  (.splitD 3 (.leaf 8) (.leaf 8) (.leaf 8)) (.leaf 0))) (.leaf 8) (.splitD 1 (.leaf 4) (.leaf 4) (.splitR 5
  (.leaf 1) (.leaf 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_290 : verify 8 (((((blank).setR 0 false).setR 2 true).setR 1 false).setR 3 false) certTree8_290 = true := by rfl

private def certTree8_291 : Tree :=
  (.splitD 2 (.splitR 5 (.leaf 1) (.leaf 1)) (.splitR 5 (.leaf 1) (.leaf 1)) (.splitR 4 (.leaf 0) (.leaf
  0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_291 : verify 8 (((((blank).setR 0 false).setR 2 true).setR 1 false).setR 3 true) certTree8_291 = true := by rfl

private def certTree8_292 : Tree := .splitR 3 certTree8_290 certTree8_291

private theorem certOK8_292 : verify 8 ((((blank).setR 0 false).setR 2 true).setR 1 false) certTree8_292 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_290, certOK8_291⟩

private def certTree8_293 : Tree :=
  (.splitD 1 (.splitD 3 (.leaf 8) (.splitD 4 (.leaf 2) (.leaf 7) (.leaf 7)) (.leaf 8)) (.splitD 3 (.leaf 8)
  (.splitD 4 (.leaf 2) (.leaf 7) (.leaf 7)) (.leaf 8)) (.splitR 5 (.leaf 1) (.leaf 10)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_293 : verify 8 ((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 0).setR 4 false).setD 0 0) certTree8_293 = true := by rfl

private def certTree8_294 : Tree :=
  (.splitD 1 (.splitD 4 (.splitR 5 (.leaf 1) (.leaf 10)) (.splitR 5 (.leaf 1) (.leaf 10)) (.splitR 5 (.leaf
  1) (.leaf 10))) (.splitD 4 (.splitD 3 (.leaf 2) (.leaf 2) (.leaf 12)) (.splitR 5 (.leaf 1) (.splitD 3
  (.leaf 7) (.leaf 7) (.leaf 14))) (.splitD 3 (.leaf 2) (.leaf 12) (.leaf 12))) (.splitR 5 (.leaf 1) (.leaf
  10)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_294 : verify 8 ((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 0).setR 4 false).setD 0 1) certTree8_294 = true := by rfl

private def certTree8_295 : Tree :=
  (.splitD 1 (.splitR 5 (.leaf 1) (.leaf 10)) (.splitD 4 (.leaf 7) (.splitR 5 (.leaf 1) (.splitD 5 (.leaf
  5) (.leaf 5) (.leaf 5))) (.leaf 7)) (.splitR 5 (.leaf 1) (.leaf 10)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_295 : verify 8 ((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 0).setR 4 false).setD 0 2) certTree8_295 = true := by rfl

private def certTree8_296 : Tree := .splitD 0 certTree8_293 certTree8_294 certTree8_295

private theorem certOK8_296 : verify 8 (((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 0).setR 4 false) certTree8_296 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_293, Bool.and_eq_true_iff.mpr ⟨certOK8_294, certOK8_295⟩⟩

private def certTree8_297 : Tree :=
  (.leaf 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_297 : verify 8 (((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 0).setR 4 true) certTree8_297 = true := by rfl

private def certTree8_298 : Tree := .splitR 4 certTree8_296 certTree8_297

private theorem certOK8_298 : verify 8 ((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 0) certTree8_298 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_296, certOK8_297⟩

private def certTree8_299 : Tree :=
  (.splitD 4 (.leaf 7) (.splitD 5 (.leaf 9) (.splitR 5 (.leaf 1) (.splitD 3 (.leaf 7) (.leaf 7) (.leaf
  13))) (.leaf 9)) (.leaf 7))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_299 : verify 8 ((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 1).setR 4 false).setD 0 0) certTree8_299 = true := by rfl

private def certTree8_300 : Tree :=
  (.splitD 1 (.splitD 3 (.leaf 2) (.leaf 2) (.leaf 2)) (.splitD 3 (.leaf 2) (.leaf 2) (.splitR 5 (.leaf 1)
  (.splitD 5 (.leaf 5) (.leaf 5) (.leaf 5)))) (.splitR 5 (.leaf 1) (.splitD 3 (.leaf 2) (.leaf 2) (.leaf
  2))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_300 : verify 8 (((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 1).setR 4 false).setD 0 1).setD 4 0) certTree8_300 = true := by rfl

private def certTree8_301 : Tree :=
  (.splitD 5 (.splitR 5 (.leaf 1) (.splitD 3 (.leaf 7) (.leaf 7) (.leaf 13))) (.splitR 5 (.leaf 1) (.splitD
  3 (.leaf 7) (.leaf 7) (.leaf 13))) (.splitR 5 (.leaf 1) (.splitD 3 (.leaf 7) (.leaf 7) (.leaf 14))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_301 : verify 8 (((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 1).setR 4 false).setD 0 1).setD 4 1) certTree8_301 = true := by rfl

private def certTree8_302 : Tree :=
  (.splitD 1 (.splitD 3 (.leaf 2) (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3)) (.leaf 2)) (.splitD 3 (.leaf 2)
  (.splitR 5 (.leaf 1) (.splitD 5 (.leaf 5) (.leaf 5) (.leaf 5))) (.splitR 5 (.leaf 1) (.splitD 5 (.leaf 5)
  (.leaf 5) (.leaf 5)))) (.splitR 5 (.leaf 1) (.splitD 3 (.leaf 2) (.splitD 5 (.leaf 3) (.leaf 11) (.leaf
  3)) (.leaf 2))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_302 : verify 8 (((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 1).setR 4 false).setD 0 1).setD 4 2) certTree8_302 = true := by rfl

private def certTree8_303 : Tree := .splitD 4 certTree8_300 certTree8_301 certTree8_302

private theorem certOK8_303 : verify 8 ((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 1).setR 4 false).setD 0 1) certTree8_303 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_300, Bool.and_eq_true_iff.mpr ⟨certOK8_301, certOK8_302⟩⟩

private def certTree8_304 : Tree :=
  (.splitD 1 (.splitD 4 (.leaf 7) (.splitD 5 (.leaf 3) (.leaf 3) (.leaf 3)) (.leaf 7)) (.splitD 4 (.leaf 7)
  (.splitD 5 (.leaf 5) (.leaf 5) (.leaf 9)) (.leaf 7)) (.splitR 5 (.leaf 1) (.splitD 4 (.leaf 7) (.splitD 5
  (.leaf 3) (.leaf 11) (.leaf 3)) (.leaf 7))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_304 : verify 8 ((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 1).setR 4 false).setD 0 2) certTree8_304 = true := by rfl

private def certTree8_305 : Tree := .splitD 0 certTree8_299 certTree8_303 certTree8_304

private theorem certOK8_305 : verify 8 (((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 1).setR 4 false) certTree8_305 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_299, Bool.and_eq_true_iff.mpr ⟨certOK8_303, certOK8_304⟩⟩

private def certTree8_306 : Tree :=
  (.leaf 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_306 : verify 8 (((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 1).setR 4 true) certTree8_306 = true := by rfl

private def certTree8_307 : Tree := .splitR 4 certTree8_305 certTree8_306

private theorem certOK8_307 : verify 8 ((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 1) certTree8_307 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_305, certOK8_306⟩

private def certTree8_308 : Tree :=
  (.splitD 3 (.leaf 8) (.splitD 4 (.leaf 2) (.leaf 7) (.leaf 7)) (.leaf 8))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_308 : verify 8 ((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 2).setR 4 false).setD 0 0) certTree8_308 = true := by rfl

private def certTree8_309 : Tree :=
  (.splitD 1 (.splitD 3 (.leaf 2) (.leaf 2) (.leaf 2)) (.splitD 3 (.leaf 2) (.leaf 2) (.leaf 12)) (.splitR
  5 (.leaf 1) (.leaf 10)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_309 : verify 8 (((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 2).setR 4 false).setD 0 1).setD 4 0) certTree8_309 = true := by rfl

private def certTree8_310 : Tree :=
  (.splitR 5 (.leaf 1) (.splitD 5 (.splitD 3 (.leaf 7) (.leaf 7) (.leaf 12)) (.splitD 3 (.leaf 7) (.leaf 7)
  (.leaf 13)) (.splitD 3 (.leaf 7) (.leaf 7) (.leaf 12))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_310 : verify 8 (((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 2).setR 4 false).setD 0 1).setD 4 1) certTree8_310 = true := by rfl

private def certTree8_311 : Tree :=
  (.splitD 1 (.splitD 3 (.leaf 2) (.leaf 12) (.leaf 2)) (.splitD 3 (.leaf 2) (.leaf 12) (.leaf 12))
  (.splitR 5 (.leaf 1) (.leaf 10)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_311 : verify 8 (((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 2).setR 4 false).setD 0 1).setD 4 2) certTree8_311 = true := by rfl

private def certTree8_312 : Tree := .splitD 4 certTree8_309 certTree8_310 certTree8_311

private theorem certOK8_312 : verify 8 ((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 2).setR 4 false).setD 0 1) certTree8_312 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_309, Bool.and_eq_true_iff.mpr ⟨certOK8_310, certOK8_311⟩⟩

private def certTree8_313 : Tree :=
  (.splitD 1 (.splitR 5 (.leaf 1) (.leaf 10)) (.splitR 5 (.leaf 1) (.splitD 3 (.splitD 4 (.leaf 2) (.splitD
  5 (.leaf 6) (.leaf 6) (.leaf 9)) (.leaf 2)) (.splitD 4 (.leaf 7) (.splitD 5 (.leaf 9) (.leaf 13) (.leaf
  9)) (.leaf 7)) (.splitD 4 (.leaf 7) (.splitD 5 (.leaf 6) (.leaf 6) (.leaf 9)) (.leaf 2)))) (.splitR 5
  (.leaf 1) (.leaf 10)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_313 : verify 8 ((((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 2).setR 4 false).setD 0 2) certTree8_313 = true := by rfl

private def certTree8_314 : Tree := .splitD 0 certTree8_308 certTree8_312 certTree8_313

private theorem certOK8_314 : verify 8 (((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 2).setR 4 false) certTree8_314 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_308, Bool.and_eq_true_iff.mpr ⟨certOK8_312, certOK8_313⟩⟩

private def certTree8_315 : Tree :=
  (.leaf 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_315 : verify 8 (((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 2).setR 4 true) certTree8_315 = true := by rfl

private def certTree8_316 : Tree := .splitR 4 certTree8_314 certTree8_315

private theorem certOK8_316 : verify 8 ((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false).setD 2 2) certTree8_316 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_314, certOK8_315⟩

private def certTree8_317 : Tree := .splitD 2 certTree8_298 certTree8_307 certTree8_316

private theorem certOK8_317 : verify 8 (((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 false) certTree8_317 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_298, Bool.and_eq_true_iff.mpr ⟨certOK8_307, certOK8_316⟩⟩

private def certTree8_318 : Tree :=
  (.splitR 4 (.leaf 0) (.leaf 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_318 : verify 8 ((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 true).setD 2 0) certTree8_318 = true := by rfl

private def certTree8_319 : Tree :=
  (.splitD 4 (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR 5 (.leaf 1) (.splitD 5 (.splitR 4 (.leaf 0) (.leaf
  0)) (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR 4 (.leaf 0) (.leaf 0)))) (.splitR 4 (.leaf 0) (.leaf 0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_319 : verify 8 (((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 true).setD 2 1).setD 0 0) certTree8_319 = true := by rfl

private def certTree8_320 : Tree :=
  (.splitD 4 (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR 5 (.leaf 1) (.splitD 5 (.splitR 4 (.leaf 0) (.leaf
  0)) (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR 4 (.leaf 0) (.leaf 0)))) (.splitR 4 (.leaf 0) (.leaf 0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_320 : verify 8 (((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 true).setD 2 1).setD 0 1) certTree8_320 = true := by rfl

private def certTree8_321 : Tree :=
  (.splitD 1 (.splitD 4 (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR 5 (.leaf 1) (.splitD 5 (.leaf 3) (.leaf 3)
  (.leaf 3))) (.splitR 4 (.leaf 0) (.leaf 0))) (.splitD 4 (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR 5 (.leaf
  1) (.splitR 4 (.leaf 0) (.leaf 0))) (.splitR 4 (.leaf 0) (.leaf 0))) (.splitR 4 (.leaf 0) (.leaf 0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_321 : verify 8 (((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 true).setD 2 1).setD 0 2) certTree8_321 = true := by rfl

private def certTree8_322 : Tree := .splitD 0 certTree8_319 certTree8_320 certTree8_321

private theorem certOK8_322 : verify 8 ((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 true).setD 2 1) certTree8_322 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_319, Bool.and_eq_true_iff.mpr ⟨certOK8_320, certOK8_321⟩⟩

private def certTree8_323 : Tree :=
  (.splitR 4 (.leaf 0) (.leaf 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_323 : verify 8 ((((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 true).setD 2 2) certTree8_323 = true := by rfl

private def certTree8_324 : Tree := .splitD 2 certTree8_318 certTree8_322 certTree8_323

private theorem certOK8_324 : verify 8 (((((blank).setR 0 false).setR 2 true).setR 1 true).setR 3 true) certTree8_324 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_318, Bool.and_eq_true_iff.mpr ⟨certOK8_322, certOK8_323⟩⟩

private def certTree8_325 : Tree := .splitR 3 certTree8_317 certTree8_324

private theorem certOK8_325 : verify 8 ((((blank).setR 0 false).setR 2 true).setR 1 true) certTree8_325 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_317, certOK8_324⟩

private def certTree8_326 : Tree := .splitR 1 certTree8_292 certTree8_325

private theorem certOK8_326 : verify 8 (((blank).setR 0 false).setR 2 true) certTree8_326 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_292, certOK8_325⟩

private def certTree8_327 : Tree := .splitR 2 certTree8_289 certTree8_326

private theorem certOK8_327 : verify 8 ((blank).setR 0 false) certTree8_327 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_289, certOK8_326⟩

private def certTree8_328 : Tree :=
  (.splitR 1 (.splitD 1 (.leaf 4) (.leaf 4) (.splitR 4 (.leaf 0) (.leaf 0))) (.splitD 1 (.splitR 4 (.leaf
  0) (.leaf 0)) (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR 4 (.leaf 0) (.leaf 0))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_328 : verify 8 ((((blank).setR 0 true).setR 2 false).setR 3 false) certTree8_328 = true := by rfl

private def certTree8_329 : Tree :=
  (.leaf 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_329 : verify 8 ((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 4 0).setR 4 false) certTree8_329 = true := by rfl

private def certTree8_330 : Tree :=
  (.splitD 0 (.splitD 2 (.leaf 5) (.leaf 3) (.leaf 11)) (.splitD 2 (.leaf 5) (.leaf 3) (.leaf 11)) (.splitD
  2 (.leaf 5) (.leaf 3) (.leaf 11)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_330 : verify 8 ((((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 4 0).setR 4 true).setD 1 0).setD 5 0) certTree8_330 = true := by rfl

private def certTree8_331 : Tree :=
  (.splitD 0 (.splitD 3 (.leaf 8) (.leaf 8) (.leaf 10)) (.splitD 3 (.leaf 2) (.leaf 2) (.leaf 10)) (.splitD
  3 (.leaf 14) (.leaf 2) (.leaf 10)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_331 : verify 8 ((((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 4 0).setR 4 true).setD 1 0).setD 5 1) certTree8_331 = true := by rfl

private def certTree8_332 : Tree :=
  (.splitD 0 (.splitD 3 (.leaf 8) (.leaf 8) (.leaf 10)) (.splitD 3 (.leaf 2) (.leaf 2) (.leaf 10)) (.splitD
  3 (.leaf 14) (.leaf 2) (.leaf 10)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_332 : verify 8 ((((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 4 0).setR 4 true).setD 1 0).setD 5 2) certTree8_332 = true := by rfl

private def certTree8_333 : Tree := .splitD 5 certTree8_330 certTree8_331 certTree8_332

private theorem certOK8_333 : verify 8 (((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 4 0).setR 4 true).setD 1 0) certTree8_333 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_330, Bool.and_eq_true_iff.mpr ⟨certOK8_331, certOK8_332⟩⟩

private def certTree8_334 : Tree :=
  (.splitD 2 (.splitD 0 (.splitD 3 (.leaf 8) (.leaf 8) (.splitD 5 (.leaf 5) (.leaf 5) (.leaf 5))) (.splitD
  3 (.leaf 2) (.leaf 2) (.leaf 2)) (.splitD 3 (.leaf 13) (.leaf 2) (.leaf 2))) (.leaf 9) (.leaf 9))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_334 : verify 8 (((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 4 0).setR 4 true).setD 1 1) certTree8_334 = true := by rfl

private def certTree8_335 : Tree :=
  (.splitD 2 (.splitD 0 (.splitD 3 (.leaf 8) (.leaf 8) (.splitD 5 (.leaf 5) (.leaf 6) (.leaf 6))) (.splitD
  3 (.leaf 2) (.leaf 2) (.leaf 2)) (.splitD 3 (.leaf 14) (.leaf 2) (.leaf 2))) (.leaf 9) (.leaf 9))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_335 : verify 8 (((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 4 0).setR 4 true).setD 1 2) certTree8_335 = true := by rfl

private def certTree8_336 : Tree := .splitD 1 certTree8_333 certTree8_334 certTree8_335

private theorem certOK8_336 : verify 8 ((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 4 0).setR 4 true) certTree8_336 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_333, Bool.and_eq_true_iff.mpr ⟨certOK8_334, certOK8_335⟩⟩

private def certTree8_337 : Tree := .splitR 4 certTree8_329 certTree8_336

private theorem certOK8_337 : verify 8 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 4 0) certTree8_337 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_329, certOK8_336⟩

private def certTree8_338 : Tree :=
  (.splitR 4 (.leaf 0) (.splitD 0 (.splitD 1 (.splitD 2 (.leaf 5) (.leaf 3) (.leaf 3)) (.splitD 2 (.leaf 5)
  (.leaf 3) (.leaf 3)) (.splitD 2 (.leaf 5) (.leaf 5) (.leaf 9))) (.leaf 8) (.leaf 8)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_338 : verify 8 ((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 4 1).setD 5 0) certTree8_338 = true := by rfl

private def certTree8_339 : Tree :=
  (.splitD 3 (.splitD 2 (.splitD 0 (.leaf 8) (.leaf 2) (.leaf 8)) (.splitD 0 (.leaf 8) (.leaf 2) (.leaf 8))
  (.splitR 4 (.leaf 0) (.splitD 0 (.leaf 8) (.leaf 2) (.leaf 8)))) (.leaf 7) (.leaf 7))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_339 : verify 8 ((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 4 1).setD 5 1) certTree8_339 = true := by rfl

private def certTree8_340 : Tree :=
  (.splitD 3 (.splitD 2 (.splitD 0 (.leaf 8) (.leaf 2) (.leaf 8)) (.splitD 0 (.leaf 8) (.leaf 2) (.leaf 8))
  (.splitR 4 (.leaf 0) (.splitD 0 (.leaf 8) (.leaf 2) (.leaf 8)))) (.leaf 7) (.leaf 7))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_340 : verify 8 ((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 4 1).setD 5 2) certTree8_340 = true := by rfl

private def certTree8_341 : Tree := .splitD 5 certTree8_338 certTree8_339 certTree8_340

private theorem certOK8_341 : verify 8 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 4 1) certTree8_341 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_338, Bool.and_eq_true_iff.mpr ⟨certOK8_339, certOK8_340⟩⟩

private def certTree8_342 : Tree :=
  (.leaf 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_342 : verify 8 ((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 4 2).setR 4 false) certTree8_342 = true := by rfl

private def certTree8_343 : Tree :=
  (.splitD 5 (.splitD 0 (.splitD 2 (.leaf 5) (.leaf 3) (.leaf 3)) (.leaf 8) (.leaf 8)) (.splitD 0 (.splitD
  2 (.leaf 6) (.leaf 3) (.leaf 3)) (.leaf 8) (.leaf 8)) (.splitD 0 (.splitD 3 (.splitD 2 (.leaf 13) (.leaf
  3) (.leaf 3)) (.leaf 10) (.leaf 10)) (.leaf 8) (.leaf 8)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_343 : verify 8 (((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 4 2).setR 4 true).setD 1 0) certTree8_343 = true := by rfl

private def certTree8_344 : Tree :=
  (.splitD 2 (.splitD 0 (.splitD 5 (.leaf 5) (.leaf 5) (.leaf 5)) (.leaf 8) (.leaf 8)) (.leaf 9) (.leaf 9))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_344 : verify 8 (((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 4 2).setR 4 true).setD 1 1) certTree8_344 = true := by rfl

private def certTree8_345 : Tree :=
  (.splitD 2 (.splitD 0 (.splitD 5 (.leaf 5) (.leaf 6) (.leaf 6)) (.leaf 8) (.leaf 8)) (.leaf 9) (.leaf 9))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_345 : verify 8 (((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 4 2).setR 4 true).setD 1 2) certTree8_345 = true := by rfl

private def certTree8_346 : Tree := .splitD 1 certTree8_343 certTree8_344 certTree8_345

private theorem certOK8_346 : verify 8 ((((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 4 2).setR 4 true) certTree8_346 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_343, Bool.and_eq_true_iff.mpr ⟨certOK8_344, certOK8_345⟩⟩

private def certTree8_347 : Tree := .splitR 4 certTree8_342 certTree8_346

private theorem certOK8_347 : verify 8 (((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false).setD 4 2) certTree8_347 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_342, certOK8_346⟩

private def certTree8_348 : Tree := .splitD 4 certTree8_337 certTree8_341 certTree8_347

private theorem certOK8_348 : verify 8 ((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 false) certTree8_348 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_337, Bool.and_eq_true_iff.mpr ⟨certOK8_341, certOK8_347⟩⟩

private def certTree8_349 : Tree :=
  (.leaf 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_349 : verify 8 ((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false).setR 5 true) certTree8_349 = true := by rfl

private def certTree8_350 : Tree := .splitR 5 certTree8_348 certTree8_349

private theorem certOK8_350 : verify 8 (((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 false) certTree8_350 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_348, certOK8_349⟩

private def certTree8_351 : Tree :=
  (.splitD 4 (.splitR 4 (.leaf 0) (.splitD 0 (.splitD 2 (.splitR 5 (.leaf 1) (.leaf 1)) (.splitR 5 (.leaf
  1) (.leaf 1)) (.splitR 5 (.leaf 1) (.leaf 1))) (.splitR 5 (.leaf 1) (.leaf 1)) (.splitR 5 (.leaf 1)
  (.leaf 1)))) (.splitD 5 (.splitR 5 (.leaf 1) (.leaf 1)) (.splitR 5 (.leaf 1) (.leaf 1)) (.splitR 5 (.leaf
  1) (.leaf 1))) (.splitR 4 (.leaf 0) (.splitD 2 (.splitR 5 (.leaf 1) (.leaf 1)) (.splitR 5 (.leaf 1)
  (.leaf 1)) (.splitR 5 (.leaf 1) (.leaf 1)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_351 : verify 8 ((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 true).setD 1 0) certTree8_351 = true := by rfl

private def certTree8_352 : Tree :=
  (.splitR 4 (.leaf 0) (.splitR 5 (.leaf 1) (.leaf 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_352 : verify 8 ((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 true).setD 1 1) certTree8_352 = true := by rfl

private def certTree8_353 : Tree :=
  (.splitR 4 (.leaf 0) (.splitR 5 (.leaf 1) (.leaf 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_353 : verify 8 ((((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 true).setD 1 2) certTree8_353 = true := by rfl

private def certTree8_354 : Tree := .splitD 1 certTree8_351 certTree8_352 certTree8_353

private theorem certOK8_354 : verify 8 (((((blank).setR 0 true).setR 2 false).setR 3 true).setR 1 true) certTree8_354 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_351, Bool.and_eq_true_iff.mpr ⟨certOK8_352, certOK8_353⟩⟩

private def certTree8_355 : Tree := .splitR 1 certTree8_350 certTree8_354

private theorem certOK8_355 : verify 8 ((((blank).setR 0 true).setR 2 false).setR 3 true) certTree8_355 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_350, certOK8_354⟩

private def certTree8_356 : Tree := .splitR 3 certTree8_328 certTree8_355

private theorem certOK8_356 : verify 8 (((blank).setR 0 true).setR 2 false) certTree8_356 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_328, certOK8_355⟩

private def certTree8_357 : Tree :=
  (.splitD 0 (.splitD 1 (.leaf 4) (.leaf 4) (.splitR 4 (.leaf 0) (.leaf 0))) (.splitD 1 (.leaf 4) (.leaf 4)
  (.splitR 4 (.leaf 0) (.leaf 0))) (.splitD 1 (.leaf 4) (.leaf 4) (.splitR 5 (.leaf 1) (.leaf 1))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_357 : verify 8 (((((blank).setR 0 true).setR 2 true).setR 1 false).setR 3 false) certTree8_357 = true := by rfl

private def certTree8_358 : Tree :=
  (.splitD 2 (.splitR 5 (.leaf 1) (.leaf 1)) (.splitD 5 (.splitR 5 (.leaf 1) (.leaf 1)) (.splitR 5 (.leaf
  1) (.leaf 1)) (.splitR 5 (.leaf 1) (.leaf 1))) (.splitD 4 (.splitR 4 (.leaf 0) (.splitR 5 (.leaf 1)
  (.leaf 1))) (.splitR 5 (.leaf 1) (.leaf 1)) (.splitR 4 (.leaf 0) (.splitR 5 (.leaf 1) (.leaf 1)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_358 : verify 8 (((((blank).setR 0 true).setR 2 true).setR 1 false).setR 3 true) certTree8_358 = true := by rfl

private def certTree8_359 : Tree := .splitR 3 certTree8_357 certTree8_358

private theorem certOK8_359 : verify 8 ((((blank).setR 0 true).setR 2 true).setR 1 false) certTree8_359 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_357, certOK8_358⟩

private def certTree8_360 : Tree :=
  (.splitD 1 (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR 4 (.leaf 0) (.leaf 0)) (.splitR 4 (.leaf 0) (.leaf
  0)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_360 : verify 8 (((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 false) certTree8_360 = true := by rfl

private def certTree8_361 : Tree :=
  (.leaf 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_361 : verify 8 (((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 2 0).setR 4 false) certTree8_361 = true := by rfl

private def certTree8_362 : Tree :=
  (.leaf 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_362 : verify 8 ((((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 2 0).setR 4 true).setR 5 false) certTree8_362 = true := by rfl

private def certTree8_363 : Tree :=
  (.splitD 1 (.leaf 4) (.leaf 4) (.splitD 4 (.splitD 5 (.leaf 4) (.leaf 4) (.leaf 3)) (.splitD 5 (.leaf 4)
  (.leaf 4) (.leaf 3)) (.splitD 5 (.leaf 4) (.leaf 4) (.leaf 3))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_363 : verify 8 (((((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 2 0).setR 4 true).setR 5 true).setD 0 0) certTree8_363 = true := by rfl

private def certTree8_364 : Tree :=
  (.splitD 1 (.leaf 4) (.leaf 4) (.splitD 4 (.splitD 5 (.leaf 4) (.leaf 4) (.leaf 3)) (.splitD 5 (.leaf 4)
  (.leaf 4) (.leaf 3)) (.splitD 5 (.leaf 4) (.leaf 4) (.leaf 3))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_364 : verify 8 (((((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 2 0).setR 4 true).setR 5 true).setD 0 1) certTree8_364 = true := by rfl

private def certTree8_365 : Tree :=
  (.splitD 1 (.leaf 4) (.leaf 4) (.splitD 5 (.leaf 4) (.leaf 4) (.leaf 3)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_365 : verify 8 (((((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 2 0).setR 4 true).setR 5 true).setD 0 2) certTree8_365 = true := by rfl

private def certTree8_366 : Tree := .splitD 0 certTree8_363 certTree8_364 certTree8_365

private theorem certOK8_366 : verify 8 ((((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 2 0).setR 4 true).setR 5 true) certTree8_366 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_363, Bool.and_eq_true_iff.mpr ⟨certOK8_364, certOK8_365⟩⟩

private def certTree8_367 : Tree := .splitR 5 certTree8_362 certTree8_366

private theorem certOK8_367 : verify 8 (((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 2 0).setR 4 true) certTree8_367 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_362, certOK8_366⟩

private def certTree8_368 : Tree := .splitR 4 certTree8_361 certTree8_367

private theorem certOK8_368 : verify 8 ((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 2 0) certTree8_368 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_361, certOK8_367⟩

private def certTree8_369 : Tree :=
  (.splitR 4 (.leaf 0) (.splitR 5 (.leaf 1) (.leaf 4)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_369 : verify 8 (((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 2 1).setD 1 0) certTree8_369 = true := by rfl

private def certTree8_370 : Tree :=
  (.splitR 4 (.leaf 0) (.splitR 5 (.leaf 1) (.leaf 4)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_370 : verify 8 (((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 2 1).setD 1 1) certTree8_370 = true := by rfl

private def certTree8_371 : Tree :=
  (.splitR 5 (.leaf 1) (.splitR 4 (.leaf 0) (.splitD 0 (.splitD 4 (.splitD 5 (.leaf 4) (.leaf 4) (.leaf 3))
  (.splitD 5 (.leaf 4) (.leaf 4) (.leaf 3)) (.splitD 5 (.leaf 4) (.leaf 4) (.leaf 3))) (.splitD 4 (.splitD
  5 (.leaf 4) (.leaf 4) (.leaf 3)) (.leaf 8) (.leaf 8)) (.splitD 5 (.leaf 4) (.leaf 4) (.leaf 3)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_371 : verify 8 (((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 2 1).setD 1 2) certTree8_371 = true := by rfl

private def certTree8_372 : Tree := .splitD 1 certTree8_369 certTree8_370 certTree8_371

private theorem certOK8_372 : verify 8 ((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 2 1) certTree8_372 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_369, Bool.and_eq_true_iff.mpr ⟨certOK8_370, certOK8_371⟩⟩

private def certTree8_373 : Tree :=
  (.leaf 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_373 : verify 8 (((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 2 2).setR 4 false) certTree8_373 = true := by rfl

private def certTree8_374 : Tree :=
  (.splitR 5 (.leaf 1) (.splitD 0 (.splitD 1 (.leaf 4) (.leaf 4) (.splitD 5 (.leaf 4) (.leaf 4) (.leaf 3)))
  (.splitD 1 (.leaf 4) (.leaf 4) (.splitD 5 (.leaf 4) (.leaf 4) (.leaf 3))) (.splitD 1 (.leaf 4) (.leaf 4)
  (.splitD 5 (.leaf 4) (.leaf 4) (.leaf 3)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_374 : verify 8 ((((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 2 2).setR 4 true).setD 4 0) certTree8_374 = true := by rfl

private def certTree8_375 : Tree :=
  (.splitR 5 (.leaf 1) (.splitD 0 (.splitD 5 (.splitD 1 (.leaf 3) (.leaf 4) (.leaf 4)) (.splitD 3 (.leaf 7)
  (.leaf 7) (.leaf 13)) (.splitD 1 (.leaf 3) (.leaf 4) (.leaf 3))) (.leaf 8) (.leaf 8)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_375 : verify 8 ((((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 2 2).setR 4 true).setD 4 1) certTree8_375 = true := by rfl

private def certTree8_376 : Tree :=
  (.splitR 5 (.leaf 1) (.splitD 0 (.splitD 1 (.leaf 4) (.leaf 4) (.splitD 5 (.leaf 4) (.leaf 4) (.leaf 3)))
  (.leaf 8) (.leaf 8)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certOK8_376 : verify 8 ((((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 2 2).setR 4 true).setD 4 2) certTree8_376 = true := by rfl

private def certTree8_377 : Tree := .splitD 4 certTree8_374 certTree8_375 certTree8_376

private theorem certOK8_377 : verify 8 (((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 2 2).setR 4 true) certTree8_377 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_374, Bool.and_eq_true_iff.mpr ⟨certOK8_375, certOK8_376⟩⟩

private def certTree8_378 : Tree := .splitR 4 certTree8_373 certTree8_377

private theorem certOK8_378 : verify 8 ((((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true).setD 2 2) certTree8_378 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_373, certOK8_377⟩

private def certTree8_379 : Tree := .splitD 2 certTree8_368 certTree8_372 certTree8_378

private theorem certOK8_379 : verify 8 (((((blank).setR 0 true).setR 2 true).setR 1 true).setR 3 true) certTree8_379 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_368, Bool.and_eq_true_iff.mpr ⟨certOK8_372, certOK8_378⟩⟩

private def certTree8_380 : Tree := .splitR 3 certTree8_360 certTree8_379

private theorem certOK8_380 : verify 8 ((((blank).setR 0 true).setR 2 true).setR 1 true) certTree8_380 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_360, certOK8_379⟩

private def certTree8_381 : Tree := .splitR 1 certTree8_359 certTree8_380

private theorem certOK8_381 : verify 8 (((blank).setR 0 true).setR 2 true) certTree8_381 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_359, certOK8_380⟩

private def certTree8_382 : Tree := .splitR 2 certTree8_356 certTree8_381

private theorem certOK8_382 : verify 8 ((blank).setR 0 true) certTree8_382 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_356, certOK8_381⟩

private def certTree8_383 : Tree := .splitR 0 certTree8_327 certTree8_382

private theorem certOK8_383 : verify 8 (blank) certTree8_383 = true :=
  Bool.and_eq_true_iff.mpr ⟨certOK8_327, certOK8_382⟩

theorem checked8 (r : Rep) (d : Dist) :
    ∃ t : Term 5, testWord 8 (act (op r d) t (word 8)) = true :=
  verify_sound 8 certTree8_383 blank r d (extends_blank r d) certOK8_383


/-- The selected pattern and rotation depend only on the five input indices. -/
private def normTable : List (Fin 5 × Fin 9) := [
  (0,0), (0,1), (0,1), (4,1), (0,2), (0,4), (4,1), (0,4), (0,2), (3,1), (0,3), (0,5), (4,2), (2,2),
  (0,6), (4,4), (0,7), (3,6), (3,1), (0,5), (0,3), (4,4), (3,6), (0,7), (4,2), (0,6), (2,2), (2,1),
  (2,3), (2,5), (4,3), (3,3), (0,8), (4,5), (4,8), (3,7), (3,2), (1,3), (1,7), (1,2), (1,1), (1,4),
  (4,6), (1,5), (1,6), (3,4), (3,8), (2,8), (4,7), (3,5), (1,8), (2,6), (2,7), (2,4), (2,1), (2,5),
  (2,3), (4,5), (3,7), (4,8), (4,3), (0,8), (3,3), (3,4), (2,8), (3,8), (2,6), (2,4), (2,7), (4,7),
  (1,8), (3,5), (3,2), (1,7), (1,3), (4,6), (1,6), (1,5), (1,2), (1,4), (1,1), (1,1), (1,2), (1,4),
  (1,3), (3,2), (1,7), (1,5), (4,6), (1,6), (3,3), (4,3), (0,8), (2,3), (2,1), (2,5), (4,8), (4,5),
  (3,7), (3,5), (4,7), (1,8), (3,8), (3,4), (2,8), (2,7), (2,6), (2,4), (2,2), (4,2), (0,6), (0,3),
  (3,1), (0,5), (0,7), (4,4), (3,6), (0,2), (4,1), (0,4), (0,1), (0,0), (0,1), (0,4), (4,1), (0,2),
  (3,6), (4,4), (0,7), (0,5), (3,1), (0,3), (0,6), (4,2), (2,2), (2,4), (2,6), (2,7), (2,8), (3,4),
  (3,8), (1,8), (4,7), (3,5), (3,7), (4,5), (4,8), (2,5), (2,1), (2,3), (0,8), (4,3), (3,3), (1,6),
  (4,6), (1,5), (1,7), (3,2), (1,3), (1,4), (1,2), (1,1), (1,1), (1,4), (1,2), (1,5), (1,6), (4,6),
  (1,3), (1,7), (3,2), (3,5), (1,8), (4,7), (2,7), (2,4), (2,6), (3,8), (2,8), (3,4), (3,3), (0,8),
  (4,3), (4,8), (3,7), (4,5), (2,3), (2,5), (2,1), (2,4), (2,7), (2,6), (1,8), (3,5), (4,7), (2,8),
  (3,8), (3,4), (1,6), (1,5), (4,6), (1,4), (1,1), (1,2), (1,7), (1,3), (3,2), (3,7), (4,8), (4,5),
  (0,8), (3,3), (4,3), (2,5), (2,3), (2,1), (2,2), (0,6), (4,2), (0,7), (3,6), (4,4), (0,3), (0,5),
  (3,1), (3,6), (0,7), (4,4), (0,6), (2,2), (4,2), (0,5), (0,3), (3,1), (0,2), (0,4), (4,1), (0,4),
  (0,2), (4,1), (0,1), (0,1), (0,0)]

def normChoice (x : Word C) : Fin 5 × Fin 9 :=
  normTable[81*(x 0).val+27*(x 1).val+9*(x 2).val+3*(x 3).val+(x 4).val]?.getD (0,0)

def reps : Fin 9 → C → Fin 5 := ![![0,0,0],![0,4,0],![0,3,0],![0,2,0],![0,3,4],
  ![0,2,4],![0,2,4],![0,2,3],![0,1,4]]

def normMap (x : Word C) (c : C) : C := rot x (normChoice x).1 (reps (normChoice x).2 c)

def normOK (x : Word C) : Bool :=
  (List.finRange 5).all (fun i => decide (rot x (normChoice x).1 i = normMap x (word (normChoice x).2 i))) &&
  (if (List.finRange 5).all (fun i => decide (x i ≠ 2)) then decide ((normChoice x).2.val < 4) else true)

private theorem normOK000 : ∀ d e : C, normOK ![0,0,0,d,e] = true := by decide
private theorem normOK001 : ∀ d e : C, normOK ![0,0,1,d,e] = true := by decide
private theorem normOK002 : ∀ d e : C, normOK ![0,0,2,d,e] = true := by decide
private theorem normOK010 : ∀ d e : C, normOK ![0,1,0,d,e] = true := by decide
private theorem normOK011 : ∀ d e : C, normOK ![0,1,1,d,e] = true := by decide
private theorem normOK012 : ∀ d e : C, normOK ![0,1,2,d,e] = true := by decide
private theorem normOK020 : ∀ d e : C, normOK ![0,2,0,d,e] = true := by decide
private theorem normOK021 : ∀ d e : C, normOK ![0,2,1,d,e] = true := by decide
private theorem normOK022 : ∀ d e : C, normOK ![0,2,2,d,e] = true := by decide
private theorem normOK100 : ∀ d e : C, normOK ![1,0,0,d,e] = true := by decide
private theorem normOK101 : ∀ d e : C, normOK ![1,0,1,d,e] = true := by decide
private theorem normOK102 : ∀ d e : C, normOK ![1,0,2,d,e] = true := by decide
private theorem normOK110 : ∀ d e : C, normOK ![1,1,0,d,e] = true := by decide
private theorem normOK111 : ∀ d e : C, normOK ![1,1,1,d,e] = true := by decide
private theorem normOK112 : ∀ d e : C, normOK ![1,1,2,d,e] = true := by decide
private theorem normOK120 : ∀ d e : C, normOK ![1,2,0,d,e] = true := by decide
private theorem normOK121 : ∀ d e : C, normOK ![1,2,1,d,e] = true := by decide
private theorem normOK122 : ∀ d e : C, normOK ![1,2,2,d,e] = true := by decide
private theorem normOK200 : ∀ d e : C, normOK ![2,0,0,d,e] = true := by decide
private theorem normOK201 : ∀ d e : C, normOK ![2,0,1,d,e] = true := by decide
private theorem normOK202 : ∀ d e : C, normOK ![2,0,2,d,e] = true := by decide
private theorem normOK210 : ∀ d e : C, normOK ![2,1,0,d,e] = true := by decide
private theorem normOK211 : ∀ d e : C, normOK ![2,1,1,d,e] = true := by decide
private theorem normOK212 : ∀ d e : C, normOK ![2,1,2,d,e] = true := by decide
private theorem normOK220 : ∀ d e : C, normOK ![2,2,0,d,e] = true := by decide
private theorem normOK221 : ∀ d e : C, normOK ![2,2,1,d,e] = true := by decide
private theorem normOK222 : ∀ d e : C, normOK ![2,2,2,d,e] = true := by decide

theorem normOK_all (x : Word C) : normOK x = true := by
  have h : ![x 0,x 1,x 2,x 3,x 4] = x := by funext i; fin_cases i <;> rfl
  rw [← h]
  generalize x 0 = a, x 1 = b, x 2 = c, x 3 = d, x 4 = e
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact normOK000 d e
  · exact normOK001 d e
  · exact normOK002 d e
  · exact normOK010 d e
  · exact normOK011 d e
  · exact normOK012 d e
  · exact normOK020 d e
  · exact normOK021 d e
  · exact normOK022 d e
  · exact normOK100 d e
  · exact normOK101 d e
  · exact normOK102 d e
  · exact normOK110 d e
  · exact normOK111 d e
  · exact normOK112 d e
  · exact normOK120 d e
  · exact normOK121 d e
  · exact normOK122 d e
  · exact normOK200 d e
  · exact normOK201 d e
  · exact normOK202 d e
  · exact normOK210 d e
  · exact normOK211 d e
  · exact normOK212 d e
  · exact normOK220 d e
  · exact normOK221 d e
  · exact normOK222 d e

theorem normalize (x : Word C) :
    ∃ (k : Fin 5) (j : Fin 9) (m : C → C),
      (∀ i, rot x k i = m (word j i)) ∧ ((∀ i, x i ≠ 2) → j.val < 4) := by
  have h := Bool.and_eq_true_iff.mp (normOK_all x)
  refine ⟨(normChoice x).1,(normChoice x).2,normMap x,?_,?_⟩
  · intro i
    exact of_decide_eq_true ((List.all_eq_true.mp h.1) i (List.mem_finRange i))
  · intro hx
    have he : (List.finRange 5).all (fun i => decide (x i ≠ 2)) = true :=
      List.all_eq_true.mpr (fun i _ => decide_eq_true (hx i))
    have hd := h.2
    change (if (List.finRange 5).all (fun i => decide (x i ≠ 2)) then
      decide ((normChoice x).2.val < 4) else true) = true at hd
    rw [he] at hd
    exact of_decide_eq_true hd

theorem checked (r : Rep) (d : Dist) (j : Fin 9) :
    ∃ t : Term 5, testWord j (act (op r d) t (word j)) = true := by
  fin_cases j
  · exact checked0 r d
  · exact checked1 r d
  · exact checked2 r d
  · exact checked3 r d
  · exact checked4 r d
  · exact checked5 r d
  · exact checked6 r d
  · exact checked7 r d
  · exact checked8 r d

theorem constant_sound {x : Word C} (h : constant x = true) : Constant x := by
  intro i; exact of_decide_eq_true ((List.all_eq_true.mp h) i (List.mem_finRange i))

theorem missing_sound {x : Word C} (h : missing x = true) : Two x := by
  obtain ⟨c,_,hc⟩ := List.any_eq_true.mp h
  have cover : ∀ c : C, ∃ a b : C, ∀ z : C, z ≠ c → z = a ∨ z = b := by decide
  obtain ⟨a,b,hab⟩ := cover c
  exact ⟨a,b,fun i => hab _ (of_decide_eq_true ((List.all_eq_true.mp hc) i (List.mem_finRange i)))⟩

theorem Constant.two {x : Word C} (h : Constant x) : Two x := ⟨x 0,x 0,fun i => Or.inl (h i)⟩

theorem checked_two (r : Rep) (d : Dist) (j : Fin 9) :
    ∃ t : Term 5, Two (act (op r d) t (word j)) := by
  obtain ⟨t,ht⟩ := checked r d j
  refine ⟨t,?_⟩
  by_cases hj : j.val < 4
  · exact Constant.two (constant_sound (by simpa only [testWord, ite_eq_left hj] using ht))
  · exact missing_sound (by simpa only [testWord, ite_eq_right hj] using ht)

theorem checked_constant (r : Rep) (d : Dist) (j : Fin 9) (hj : j.val < 4) :
    ∃ t : Term 5, Constant (act (op r d) t (word j)) := by
  obtain ⟨t,ht⟩ := checked r d j
  exact ⟨t,constant_sound (by simpa only [testWord, ite_eq_left hj] using ht)⟩


theorem idx_pair : ∀ a b : C, a ≠ b → first (idx a b) = a ∧ second (idx a b) = b := by decide

theorem idx_triple : ∀ a b c : C, a ≠ b → a ≠ c → b ≠ c → third (idx a b) = c := by decide

noncomputable def liftR (f : A → A → A → A) (e : C → A) : Rep := by
  classical
  exact fun k => if f (e (first k)) (e (first k)) (e (second k)) = e (first k) then false else true

noncomputable def liftD (f : A → A → A → A) (e : C → A) : Dist := by
  classical
  exact fun k => let v := f (e (first k)) (e (second k)) (e (third k))
    if v = e 0 then 0 else if v = e 1 then 1 else 2

theorem rep_hom (f : A → A → A → A) (hf : Term.Conservative f) (e : C → A) {a b : C} (h : a ≠ b) :
    e (rep (liftR f e) a b) = f (e a) (e a) (e b) := by
  classical
  obtain ⟨ha,hb⟩ := idx_pair a b h
  by_cases he : f (e a) (e a) (e b) = e a
  · simp [rep, liftR, ha, hb, he]
  · have hh : f (e a) (e a) (e b) = e b := by
      rcases hf (e a) (e a) (e b) with h'|h'|h'
      · exact (he h').elim
      · exact (he h').elim
      · exact h'
    have heq : liftR f e (idx a b) = true := by simp [liftR, ha, hb, he]
    rw [rep, heq]
    exact hh.symm

theorem dist_hom (f : A → A → A → A) (hf : Term.Conservative f) (e : C → A) {a b c : C}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    e (liftD f e (idx a b)) = f (e a) (e b) (e c) := by
  classical
  obtain ⟨ha,hb⟩ := idx_pair a b hab
  have hc := idx_triple a b c hab hac hbc
  let v := f (e a) (e b) (e c)
  change e (liftD f e (idx a b)) = v
  have cover : ∀ z : C, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  have hv : v = e 0 ∨ v = e 1 ∨ v = e 2 := by
    rcases hf (e a) (e b) (e c) with h|h|h
    · rcases cover a with h'|h'|h' <;> simp_all [v]
    · rcases cover b with h'|h'|h' <;> simp_all [v]
    · rcases cover c with h'|h'|h' <;> simp_all [v]
  change e (if f (e (first (idx a b))) (e (second (idx a b))) (e (third (idx a b))) = e 0 then 0
    else if f (e (first (idx a b))) (e (second (idx a b))) (e (third (idx a b))) = e 1 then 1 else 2) = v
  rw [ha,hb,hc]
  change e (if v = e 0 then 0 else if v = e 1 then 1 else 2) = v
  by_cases h0 : v = e 0
  · simp [h0]
  · by_cases h1 : v = e 1
    · rw [ite_eq_right h0, ite_eq_left h1]
      exact h1.symm
    · have h2 : v = e 2 := hv.resolve_left h0 |>.resolve_left h1
      rw [ite_eq_right h0, ite_eq_right h1]
      exact h2.symm

theorem lift_hom (f : A → A → A → A) (hf : Term.Conservative f) (hw : WNU3 f) (e : C → A)
    (a b c : C) : e (op (liftR f e) (liftD f e) a b c) = f (e a) (e b) (e c) := by
  by_cases hab : a = b
  · by_cases hac : a = c
    · rw [op, ite_eq_left hab, ite_eq_left hac]
      rw [← hab, ← hac, (hw (e a) (e a)).1]
    · rw [op, ite_eq_left hab, ite_eq_right hac, rep_hom f hf e hac, ← hab]
  · by_cases hac : a = c
    · rw [op, ite_eq_right hab, ite_eq_left hac, rep_hom f hf e hab, ← hac]
      exact (hw (e a) (e b)).2.1
    · by_cases hbc : b = c
      · rw [op, ite_eq_right hab, ite_eq_right hac, ite_eq_left hbc, rep_hom f hf e (Ne.symm hab), ← hbc]
        exact (hw (e b) (e a)).2.1.trans (hw (e b) (e a)).2.2
      · rw [op, ite_eq_right hab, ite_eq_right hac, ite_eq_right hbc]
        exact dist_hom f hf e hab hac hbc

theorem act_map (f : A → A → A → A) (hf : Term.Conservative f) (hw : WNU3 f) (e : C → A)
    (t : Term 5) (x : Word C) :
    act f t (fun i => e (x i)) = fun i => e (act (op (liftR f e) (liftD f e)) t x i) := by
  funext i
  exact (Term.eval_map _ f e (lift_hom f hf hw e) t (rot x i)).symm

theorem normalize_map (e : C → A) (x : Word C) :
    ∃ (k : Fin 5) (j : Fin 9) (g : C → A),
      rot (fun i => e (x i)) k = (fun i => g (word j i)) ∧ ((∀ i, x i ≠ 2) → j.val < 4) := by
  obtain ⟨k,j,m,hm,hj⟩ := normalize x
  refine ⟨k,j,e ∘ m,?_,hj⟩
  funext i; exact congrArg e (hm i)

theorem map_two {x : Word C} (h : Two x) (g : C → A) : Two (fun i => g (x i)) := by
  obtain ⟨a,b,hab⟩ := h
  exact ⟨g a,g b,fun i => (hab i).imp (congrArg g) (congrArg g)⟩

theorem map_constant {x : Word C} (h : Constant x) (g : C → A) : Constant (fun i => g (x i)) :=
  fun i => congrArg g (h i)

theorem reduce_three (f : A → A → A → A) (hf : Term.Conservative f) (hw : WNU3 f) (x : Word A)
    (hx : Small x) : ∃ t, Two (act f t x) := by
  classical
  obtain ⟨a,b,c,h⟩ := hx
  let e : C → A := ![a,b,c]
  let z : Word C := fun i => if x i = a then 0 else if x i = b then 1 else 2
  have hz : (fun i => e (z i)) = x := by
    funext i
    by_cases ha : x i = a
    · simp [e,z,ha]
    · by_cases hb : x i = b
      · change e (if x i = a then 0 else if x i = b then 1 else 2) = x i
        rw [ite_eq_right ha, ite_eq_left hb]
        exact hb.symm
      · have hc := (h i).resolve_left ha |>.resolve_left hb
        change e (if x i = a then 0 else if x i = b then 1 else 2) = x i
        rw [ite_eq_right ha, ite_eq_right hb]
        exact hc.symm
  obtain ⟨k,j,g,hg,_⟩ := normalize_map e z
  rw [hz] at hg
  obtain ⟨t,ht⟩ := checked_two (liftR f g) (liftD f g) j
  refine ⟨t,Two.unrotate (k := k) ?_⟩
  rw [← act_rot, hg, act_map f hf hw]
  exact map_two ht g

theorem reduce_two (f : A → A → A → A) (hf : Term.Conservative f) (hw : WNU3 f) (x : Word A)
    (hx : Two x) : ∃ t, Constant (act f t x) := by
  classical
  obtain ⟨a,b,h⟩ := hx
  let e : C → A := ![a,b,a]
  let z : Word C := fun i => if x i = a then 0 else 1
  have hz : (fun i => e (z i)) = x := by
    funext i
    by_cases ha : x i = a
    · simp [e,z,ha]
    · have hb := (h i).resolve_left ha
      change e (if x i = a then 0 else 1) = x i
      rw [ite_eq_right ha]
      exact hb.symm
  have hz2 : ∀ i, z i ≠ 2 := by
    intro i; by_cases ha : x i = a <;> simp [z,ha]
  obtain ⟨k,j,g,hg,hj⟩ := normalize_map e z
  rw [hz] at hg
  obtain ⟨t,ht⟩ := checked_constant (liftR f g) (liftD f g) j (hj hz2)
  refine ⟨t,Constant.unrotate (k := k) ?_⟩
  rw [← act_rot, hg, act_map f hf hw]
  exact map_constant ht g

end SmallModel

theorem local_term (f : A → A → A → A) (hf : Term.Conservative f) (hw : WNU3 f) (x : Word A)
    (hx : Small x) : ∃ t, Constant (act f t x) := by
  obtain ⟨p,hp⟩ := SmallModel.reduce_three f hf hw x hx
  obtain ⟨q,hq⟩ := SmallModel.reduce_two f hf hw (act f p x) hp
  exact ⟨combine q p,by rw [act_combine]; exact hq⟩

theorem exists_siggers_term [Finite A] (f : A → A → A → A) (hf : Term.Conservative f) (hw : WNU3 f) :
    ∃ t : Term 4, Siggers (t.eval f) := by
  have hi : ∀ a, f a a a = a := fun a => (hw a a).1
  obtain ⟨t,ht⟩ := global_small f hf hi (local_term f hf hw)
  exact ⟨sigTerm t,sig_of_small f hi t ht⟩

theorem exists_siggers_polymorphism [Finite A] {Rel : Type v} (arity : Rel → Nat) (sem : Rel → List A → Bool)
    (f : A → A → A → A) (hf : Term.Conservative f) (hw : WNU3 f)
    (hp : CSP.HasPolymorphism arity sem (indexed f)) :
    ∃ g : (Fin 4 → A) → A, Siggers g ∧ (∀ x, ∃ i, g x = x i) ∧ CSP.HasPolymorphism arity sem g := by
  obtain ⟨t,ht⟩ := exists_siggers_term f hf hw
  exact ⟨t.eval f,ht,t.eval_mem f hf,t.preserves arity sem f hp⟩

end NspFormalization.FiniteTermTheorem
