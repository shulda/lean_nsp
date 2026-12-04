import NspFormalization.BooleanCode

namespace NspFormalization.BooleanHardness

open BooleanCode (NotAllEqual)

/-- A signed variable. The second coordinate is true for the positive literal. -/
abbrev Literal (n : Nat) := Fin n × Bool

def literalValue {n : Nat} (a : Fin n → Bool) (l : Literal n) : Bool :=
  if l.2 then a l.1 else !(a l.1)

abbrev Clause (n : Nat) := Fin 3 → Literal n

/-- Input is a finite list of signed triples, with repetitions permitted. -/
def Sat {n : Nat} (cs : List (Clause n)) : Prop :=
  ∃ a : Fin n → Bool, ∀ c ∈ cs, ∃ i : Fin 3, literalValue a (c i) = true

def triple {α : Type*} (a b c : α) : Fin 3 → α := fun i =>
  if i = 0 then a else if i = 1 then b else c

def NAE (a b c : Bool) : Prop := NotAllEqual (triple a b c)

theorem nae_iff (a b c : Bool) : NAE a b c ↔ a ≠ b ∨ b ≠ c := by
  constructor
  · rintro ⟨i,j,h⟩
    by_contra hn
    have hab : a = b := by by_contra hh; exact hn (Or.inl hh)
    have hbc : b = c := by by_contra hh; exact hn (Or.inr hh)
    subst b; subst c
    apply h
    simp [triple]
  · intro h
    rcases h with h | h
    · exact ⟨0,1,by simpa [triple] using h⟩
    · exact ⟨1,2,by simpa [triple] using h⟩

theorem nae_complement (a b c : Bool) : NAE (!a) (!b) (!c) ↔ NAE a b c := by
  simp only [nae_iff]
  cases a <;> cases b <;> cases c <;> decide

theorem nae_duplicate (a b : Bool) : NAE a a b ↔ b = !a := by
  rw [nae_iff]
  cases a <;> cases b <;> decide

theorem nae_four (a b c d : Bool) :
    (a ≠ b ∨ b ≠ c ∨ c ≠ d) ↔
    ∃ t : Bool, ∃ nt : Bool, NAE a b t ∧ NAE nt c d ∧ NAE t t nt := by
  simp only [nae_iff]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Two variables per input variable, one common reference variable, and
    two fresh variables per input clause. -/
inductive Var (n m : Nat) where
  | lit : Literal n → Var n m
  | ref : Var n m
  | aux : Fin m → Bool → Var n m

abbrev NAEClause (n m : Nat) := Fin 3 → Var n m

/-- The three constraints for one clause, with a private auxiliary pair. -/
def clauseGadget {n : Nat} (cs : List (Clause n)) (k : Fin cs.length) :
    List (NAEClause n cs.length) :=
  let c := cs[k.val]
  [triple (.lit (c 0)) (.lit (c 1)) (.aux k true),
   triple (.aux k false) (.lit (c 2)) .ref,
   triple (.aux k true) (.aux k true) (.aux k false)]

def compile {n : Nat} (cs : List (Clause n)) : List (NAEClause n cs.length) :=
  (List.finRange n).map (fun i => triple (.lit (i,true)) (.lit (i,true)) (.lit (i,false))) ++
  (List.finRange cs.length).flatMap (clauseGadget cs)

def NAESat {n m : Nat} (cs : List (NAEClause n m)) : Prop :=
  ∃ a : Var n m → Bool, ∀ c ∈ cs, NotAllEqual (fun i => a (c i))

theorem eval_triple {α : Type*} (f : α → Bool) (a b c : α) :
    NotAllEqual (fun i => f (triple a b c i)) ↔ NAE (f a) (f b) (f c) := by
  have h : (fun i => f (triple a b c i)) = triple (f a) (f b) (f c) := by
    funext i; simp only [triple]; split <;> first | rfl | (split <;> rfl)
  rw [h]; rfl

/-- The Boolean reduction, independent of any complexity-class axiom. -/
theorem compile_correct {n : Nat} (cs : List (Clause n)) : Sat cs ↔ NAESat (compile cs) := by
  classical
  constructor
  · rintro ⟨a,ha⟩
    have gadgetExists (k : Fin cs.length) : ∃ t : Bool, ∃ nt : Bool,
        NAE (literalValue a (cs[k.val] 0)) (literalValue a (cs[k.val] 1)) t ∧
        NAE nt (literalValue a (cs[k.val] 2)) false ∧ NAE t t nt := by
      apply (nae_four _ _ _ _).mp
      obtain ⟨i,hi⟩ := ha cs[k.val] (List.getElem_mem k.isLt)
      by_contra hn
      push Not at hn
      have h0 := hn.1.trans (hn.2.1.trans hn.2.2)
      have h1 := hn.2.1.trans hn.2.2
      have h2 := hn.2.2
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi' with rfl | rfl | rfl <;> simp_all
    let t (k : Fin cs.length) := Classical.choose (gadgetExists k)
    let nt (k : Fin cs.length) := Classical.choose (Classical.choose_spec (gadgetExists k))
    have hg (k : Fin cs.length) := Classical.choose_spec (Classical.choose_spec (gadgetExists k))
    let bits : Var n cs.length → Bool := fun x => match x with
      | .lit l => literalValue a l
      | .ref => false
      | .aux k b => if b then t k else nt k
    refine ⟨bits, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
      apply (eval_triple _ _ _ _).mpr
      apply (nae_duplicate _ _).mpr
      simp [bits,literalValue]
    · obtain ⟨k,_,hc⟩ := List.mem_flatMap.mp hc
      simp only [clauseGadget,List.mem_cons,List.mem_nil_iff,or_false] at hc
      rcases hc with rfl | rfl | rfl <;> apply (eval_triple _ _ _ _).mpr
      · exact (hg k).1
      · exact (hg k).2.1
      · exact (hg k).2.2
  · rintro ⟨bits,hbits⟩
    let b : Var n cs.length → Bool := fun x => if bits .ref then !(bits x) else bits x
    have hnorm : b .ref = false := by cases h : bits .ref <;> simp [b,h]
    have hb (c : NAEClause n cs.length) (hc : c ∈ compile cs) :
        NotAllEqual (fun i => b (c i)) := by
      obtain ⟨i,j,h⟩ := hbits c hc
      refine ⟨i,j,?_⟩
      change b (c i) ≠ b (c j)
      cases h' : bits .ref <;> simp [b,h',h]
    let a : Fin n → Bool := fun i => b (.lit (i,true))
    have hneg (i : Fin n) : b (.lit (i,false)) = !(a i) := by
      change b (.lit (i,false)) = !(b (.lit (i,true)))
      apply (nae_duplicate _ _).mp
      apply (eval_triple _ _ _ _).mp
      apply hb
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
    have hl (l : Literal n) : b (.lit l) = literalValue a l := by
      obtain ⟨i,sgn⟩ := l
      cases sgn <;> simp [literalValue,a,hneg]
    refine ⟨a,?_⟩
    intro c hc
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hc
    have hlocal (d : NAEClause n cs.length) (hd : d ∈ clauseGadget cs k) :=
      hb d (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨k,List.mem_finRange k,hd⟩)))
    have hfour : b (.lit (c 0)) ≠ b (.lit (c 1)) ∨
        b (.lit (c 1)) ≠ b (.lit (c 2)) ∨ b (.lit (c 2)) ≠ b .ref := by
      apply (nae_four _ _ _ _).mpr
      refine ⟨b (.aux k true), b (.aux k false), ?_,?_,?_⟩
      all_goals apply (eval_triple _ _ _ _).mp; apply hlocal; simp [clauseGadget,← hk]
    simp only [hl,hnorm] at hfour
    by_contra hn
    push Not at hn
    have hfalse (i : Fin 3) : literalValue a (c i) = false := by
      cases h : literalValue a (c i) <;> simp_all
    simp [hfalse] at hfour

theorem compile_length {n : Nat} (cs : List (Clause n)) :
    (compile cs).length = n + 3 * cs.length := by
  have h (ks : List (Fin cs.length)) : (ks.flatMap (clauseGadget cs)).length = 3 * ks.length := by
    induction ks with
    | nil => simp
    | cons k ks ih => simp [clauseGadget,List.flatMap_cons,ih,Nat.mul_add,Nat.add_comm]; omega
  simp [compile,h]

end NspFormalization.BooleanHardness
