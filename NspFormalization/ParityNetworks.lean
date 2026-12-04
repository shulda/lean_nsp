import NspFormalization.PairTerms
import NspFormalization.BinaryExtraction

namespace NspFormalization.ParityNetworks

structure Equation (n : Nat) where
  left : Fin n
  right : Fin n
  parity : Bool
  deriving DecidableEq

def Equation.Holds {n : Nat} (e : Equation n) (a : Fin n → Bool) : Prop :=
  (a e.left ^^ a e.right) = e.parity

/-- The state stores a component name and a relative bit for each vertex. -/
structure State (n : Nat) where
  names : Vector (Fin n) n
  offsets : Vector Bool n

namespace State
variable {n : Nat} (D : State n)

def tag (x : Fin n) : Fin n := D.names[x.val]
def off (x : Fin n) : Bool := D.offsets[x.val]

def Represents (a : Fin n → Bool) : Prop :=
  ∃ root : Fin n → Bool, ∀ i, a i = (D.off i ^^ root (D.tag i))

def initial (n : Nat) : State n := ⟨Vector.ofFn id,Vector.ofFn (fun _ => false)⟩

theorem initial_represents (a : Fin n → Bool) : (initial n).Represents a := by
  refine ⟨a,?_⟩
  intro i
  simp [initial,tag,off]

theorem represents_some : ∃ a : Fin n → Bool, D.Represents a :=
  ⟨D.off,fun _ => false,fun _ => (Bool.xor_false _).symm⟩

variable (e : Equation n)

def shift : Bool := e.parity ^^ D.off e.left ^^ D.off e.right

def merge : State n where
  names := Vector.ofFn (fun i => if D.tag i = D.tag e.right then D.tag e.left else D.tag i)
  offsets := Vector.ofFn (fun i => if D.tag i = D.tag e.right then D.off i ^^ D.shift e else D.off i)

@[simp] theorem merge_tag (i : Fin n) : (D.merge e).tag i =
    if D.tag i = D.tag e.right then D.tag e.left else D.tag i := by
  simp [tag,merge]

@[simp] theorem merge_off (i : Fin n) : (D.merge e).off i =
    if D.tag i = D.tag e.right then D.off i ^^ D.shift e else D.off i := by
  simp [off,merge]

private theorem xor_link (a b x y c : Bool) :
    ((a ^^ x) ^^ (b ^^ y)) = c ↔ y = ((c ^^ a ^^ b) ^^ x) := by
  cases a <;> cases b <;> cases x <;> cases y <;> cases c <;> decide

private theorem xor_same (a b x : Bool) : ((a ^^ x) ^^ (b ^^ x)) = (a ^^ b) := by
  cases a <;> cases b <;> cases x <;> decide

theorem forced_parity {a : Fin n → Bool} (ha : D.Represents a)
    (he : D.tag e.left = D.tag e.right) :
    e.Holds a ↔ (D.off e.left ^^ D.off e.right) = e.parity := by
  obtain ⟨r,hr⟩ := ha
  unfold Equation.Holds
  rw [hr e.left,hr e.right,he,xor_same]

theorem merge_represents {a : Fin n → Bool} (he : D.tag e.left ≠ D.tag e.right) :
    (D.merge e).Represents a ↔ D.Represents a ∧ e.Holds a := by
  constructor
  · rintro ⟨r,hr⟩
    let old (j : Fin n) : Bool := if j = D.tag e.right then D.shift e ^^ r (D.tag e.left) else r j
    have hl : old (D.tag e.left) = r (D.tag e.left) := by simp [old,he]
    have hh : old (D.tag e.right) = (D.shift e ^^ r (D.tag e.left)) := by simp [old]
    have hp (i : Fin n) : a i = (D.off i ^^ old (D.tag i)) := by
      specialize hr i
      by_cases h : D.tag i = D.tag e.right
      · rw [merge_off,merge_tag,ite_eq_left h,ite_eq_left h] at hr
        rw [hr,h,hh,Bool.xor_assoc]
      · rw [merge_off,merge_tag,ite_eq_right h,ite_eq_right h] at hr
        simpa [old,h] using hr
    refine ⟨⟨old,hp⟩,?_⟩
    unfold Equation.Holds
    rw [hp e.left,hp e.right,xor_link,hl,hh]
    rfl
  · rintro ⟨⟨r,hr⟩,h⟩
    have hr' : r (D.tag e.right) = (D.shift e ^^ r (D.tag e.left)) := by
      unfold Equation.Holds at h
      rw [hr e.left,hr e.right,xor_link] at h
      exact h
    refine ⟨r,?_⟩
    intro i
    by_cases h : D.tag i = D.tag e.right
    · rw [merge_off,merge_tag,ite_eq_left h,ite_eq_left h,hr i,h,hr',Bool.xor_assoc]
    · rw [merge_off,merge_tag,ite_eq_right h,ite_eq_right h,hr i]

/-- A same-component edge is checked; an edge between components shifts
    all relative bits in the right component before merging it. -/
def step : Option (State n) :=
  if D.tag e.left = D.tag e.right then
    if (D.off e.left ^^ D.off e.right) = e.parity then some D else none
  else some (D.merge e)

theorem step_correct (a : Fin n → Bool) :
    (∃ E, D.step e = some E ∧ E.Represents a) ↔ D.Represents a ∧ e.Holds a := by
  unfold step
  by_cases he : D.tag e.left = D.tag e.right
  · rw [ite_eq_left he]
    by_cases hp : (D.off e.left ^^ D.off e.right) = e.parity
    · rw [ite_eq_left hp]
      constructor
      · rintro ⟨E,hE,hr⟩
        obtain rfl := Option.some.inj hE
        exact ⟨hr,(D.forced_parity e hr he).mpr hp⟩
      · rintro ⟨h,_⟩; exact ⟨D,rfl,h⟩
    · rw [ite_eq_right hp]
      constructor
      · rintro ⟨_,h,_⟩; contradiction
      · rintro ⟨h,h'⟩; exact (hp ((D.forced_parity e h he).mp h')).elim
  · rw [ite_eq_right he]
    constructor
    · rintro ⟨E,hE,hr⟩
      obtain rfl := Option.some.inj hE
      exact (D.merge_represents e he).mp hr
    · intro h; exact ⟨D.merge e,rfl,(D.merge_represents e he).mpr h⟩

/-- The count is the actual number of tested equations, stopping on the
    first contradiction. A successful merge builds two n-entry vectors. -/
def run : List (Equation n) → State n → Option (State n) × Nat
  | [],D => (some D,0)
  | e::es,D => match D.step e with
    | none => (none,1)
    | some E => let r := run es E; (r.1,r.2+1)

theorem run_correct (es : List (Equation n)) (D : State n) (a : Fin n → Bool) :
    (∃ E, (run es D).1 = some E ∧ E.Represents a) ↔
    D.Represents a ∧ ∀ e ∈ es, e.Holds a := by
  induction es generalizing D with
  | nil => simp [run]
  | cons e es ih =>
    cases he : D.step e with
    | none =>
      constructor
      · rintro ⟨E,hE,_⟩
        simp [run,he] at hE
      · rintro ⟨hD,hE⟩
        obtain ⟨E,hE',_⟩ := (D.step_correct e a).mpr ⟨hD,hE e (by simp)⟩
        rw [he] at hE'; contradiction
    | some E =>
      simp only [run,he,ih,List.forall_mem_cons]
      have hs : E.Represents a ↔ D.Represents a ∧ e.Holds a := by
        rw [← D.step_correct e a,he]
        simp
      rw [hs,and_assoc]

theorem run_bound (es : List (Equation n)) (D : State n) : (run es D).2 ≤ es.length := by
  induction es generalizing D with
  | nil => simp [run]
  | cons e es ih => cases he : D.step e <;> simp [run,he,ih]

end State

def solve {n : Nat} (es : List (Equation n)) : Bool := (State.run es (State.initial n)).1.isSome

theorem solve_correct {n : Nat} (es : List (Equation n)) :
    solve es = true ↔ ∃ a : Fin n → Bool, ∀ e ∈ es, e.Holds a := by
  rw [solve,Option.isSome_iff_exists]
  constructor
  · rintro ⟨E,hE⟩
    obtain ⟨a,ha⟩ := E.represents_some
    exact ⟨a,((State.run_correct es _ a).mp ⟨E,hE,ha⟩).2⟩
  · rintro ⟨a,ha⟩
    obtain ⟨E,hE,_⟩ := (State.run_correct es _ a).mpr ⟨State.initial_represents a,ha⟩
    exact ⟨E,hE⟩

-- Regression tests, checked by kernel reduction.
example : solve ([⟨0,1,true⟩,⟨1,2,true⟩,⟨0,2,false⟩] : List (Equation 3)) = true := by decide
example : solve ([⟨0,1,true⟩,⟨1,2,true⟩,⟨0,2,true⟩] : List (Equation 3)) = false := by decide
example : solve ([⟨0,0,true⟩] : List (Equation 1)) = false := by decide
example : solve ([] : List (Equation 0)) = true := by decide

section SmallSorts
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette S X}

/-- A one- or two-point carrier, explicitly encoded in Bool. -/
structure SmallSort (α : Type v) where
  double : Bool
  bit : α → Bool
  rep : Bool → α
  rep_bit : ∀ x, rep (bit x) = x
  bit_rep : ∀ b, bit (rep b) = if double then b else false

namespace SmallSort

/-- Construct the encoding without requiring decidable equality on the carrier. -/
noncomputable def ofSingleton {α : Type v} (a : α) (h : ∀ x : α, x = a) : SmallSort α where
  double := false
  bit := fun _ => false
  rep := fun _ => a
  rep_bit := fun x => (h x).symm
  bit_rep := fun _ => rfl

noncomputable def ofDouble {α : Type v} (a b : α) (hne : a ≠ b)
    (h : ∀ x : α, x = a ∨ x = b) : SmallSort α := by
  classical
  exact {
    double := true
    bit := fun x => decide (x = b)
    rep := fun p => if p then b else a
    rep_bit := by intro x; rcases h x with rfl | rfl <;> simp [hne]
    bit_rep := by intro p; cases p <;> simp [hne] }

/-- Every nonempty carrier with no three distinct elements admits an encoding. -/
theorem exists_smallSort {α : Type v} [Nonempty α]
    (h : ∀ x y z : α, x = y ∨ x = z ∨ y = z) : Nonempty (SmallSort α) := by
  classical
  by_cases hn : ∃ a b : α, a ≠ b
  · obtain ⟨a,b,hab⟩ := hn
    refine ⟨ofDouble a b hab (fun x => ?_)⟩
    rcases h a b x with he | he | he
    · exact (hab he).elim
    · exact Or.inl he.symm
    · exact Or.inr he.symm
  · let a : α := Classical.choice inferInstance
    exact ⟨ofSingleton a (fun x => by by_contra he; exact hn ⟨x,a,he⟩)⟩

variable {α : Type v} (E : SmallSort α)

theorem bit_injective : Function.Injective E.bit := by
  intro x y he
  simpa only [E.rep_bit] using congrArg E.rep he

theorem singleton_bit (h : E.double = false) (x : α) : E.bit x = false := by
  have he := E.bit_rep (E.bit x)
  rw [E.rep_bit,h] at he
  exact he

theorem singleton_eq (h : E.double = false) (x y : α) : x = y :=
  E.bit_injective ((E.singleton_bit h x).trans (E.singleton_bit h y).symm)

theorem rep_distinct (h : E.double = true) : E.rep false ≠ E.rep true := by
  intro he
  have hc := congrArg E.bit he
  simp [E.bit_rep,h] at hc

theorem double_rep_bit (h : E.double = true) (b : Bool) : E.bit (E.rep b) = b := by simp [E.bit_rep,h]

theorem translate (h : E.double = true) (f : α → α) (hf : Function.Injective f) (x : α) :
    E.bit (f x) = (E.bit (f (E.rep false)) ^^ E.bit x) := by
  have hx : x = E.rep (E.bit x) := (E.rep_bit x).symm
  have hne : E.bit (f (E.rep false)) ≠ E.bit (f (E.rep true)) :=
    fun he => E.rep_distinct h (hf (E.bit_injective he))
  cases hb : E.bit x
  · rw [hx,hb,Bool.xor_false]
  · rw [hx,hb]
    cases h0 : E.bit (f (E.rep false)) <;> cases h1 : E.bit (f (E.rep true)) <;> simp_all

def xor3 (x y z : α) : α := E.rep (E.bit x ^^ E.bit y ^^ E.bit z)

theorem xor3_bit (x y z : α) : E.bit (E.xor3 x y z) = (E.bit x ^^ E.bit y ^^ E.bit z) := by
  unfold xor3
  rw [E.bit_rep]
  cases h : E.double
  · simp [E.singleton_bit h]
  · rfl

theorem xor3_conservative (x y z : α) : E.xor3 x y z = x ∨ E.xor3 x y z = y ∨ E.xor3 x y z = z := by
  have hb : (E.bit x ^^ E.bit y ^^ E.bit z) = E.bit x ∨
    (E.bit x ^^ E.bit y ^^ E.bit z) = E.bit y ∨ (E.bit x ^^ E.bit y ^^ E.bit z) = E.bit z := by
    cases E.bit x <;> cases E.bit y <;> cases E.bit z <;> decide
  rw [← E.xor3_bit] at hb
  exact hb.elim (fun h => Or.inl (E.bit_injective h)) (fun h => h.elim
    (fun h => Or.inr (Or.inl (E.bit_injective h))) (fun h => Or.inr (Or.inr (E.bit_injective h))))

theorem xor3_wnu (x y : α) : E.xor3 x x x = x ∧ E.xor3 x x y = y ∧
    E.xor3 x y x = y ∧ E.xor3 y x x = y := by
  have h (a b : Bool) : (a ^^ a ^^ a) = a ∧ (a ^^ a ^^ b) = b ∧
    (a ^^ b ^^ a) = b ∧ (b ^^ a ^^ a) = b := by cases a <;> cases b <;> decide
  obtain ⟨h0,h1,h2,h3⟩ := h (E.bit x) (E.bit y)
  exact ⟨E.bit_injective ((E.xor3_bit _ _ _).trans h0),E.bit_injective ((E.xor3_bit _ _ _).trans h1),
    E.bit_injective ((E.xor3_bit _ _ _).trans h2),E.bit_injective ((E.xor3_bit _ _ _).trans h3)⟩

end SmallSort

/-- The four entries of a two-bit colour table are either constant or
    classified by parity, if the action is transitive on each coordinate. -/
theorem bool_table {K : Type w} (c : Bool → Bool → K)
    (hl : ∃ b : Bool, ∀ x y, c (!x) (y ^^ b) = c x y)
    (hr : ∃ b : Bool, ∀ x y, c (x ^^ b) (!y) = c x y) :
    (∀ x y, c x y = c false false) ∨
    (∀ x y a b, c x y = c a b ↔ (x ^^ y) = (a ^^ b)) := by
  classical
  obtain ⟨b,hb⟩ := hl
  obtain ⟨d,hd⟩ := hr
  have leftSame : c true (false ^^ b) = c false false := hb false false
  have leftOther : c true (true ^^ b) = c false true := hb false true
  have rightSame : c (false ^^ d) true = c false false := hd false false
  have rightOther : c (true ^^ d) true = c true false := hd true false
  clear hb hd
  cases b <;> cases d
  · left
    intro x y; cases x <;> cases y <;> simp_all
  · left
    intro x y; cases x <;> cases y <;> simp_all
  · left
    intro x y; cases x <;> cases y <;> simp_all
  · have h00 : c true true = c false false := leftSame
    have h01 : c true false = c false true := leftOther
    by_cases h : c false false = c false true
    · left; intro x y; cases x <;> cases y <;> simp_all
    · right; intro x y a b; cases x <;> cases y <;> cases a <;> cases b <;> simp_all [Ne.symm h]

variable (E : ∀ s, SmallSort (X s))

def PointTransitive (A : Palette S X) : Prop := ∀ s (x y : X s), ∃ a : Relabelling A, a.forward s x = y

theorem point_transitive (hh : (BinaryExtraction.full A).EdgeTransitive) : PointTransitive A := by
  intro s x y
  obtain ⟨a,_,he⟩ := hh s s (x,x) (y,y)
    (((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm))
  exact ⟨a,congrArg Prod.fst he⟩

/-- Actual pair-colour equality is constant or exactly the parity bit.
    No independent flips of the two carriers are assumed. -/
theorem palette_mode (hp : PointTransitive A) (s t : S) :
    (∀ (x x' : X s) (y y' : X t), A.colour s t x y = A.colour s t x' y') ∨
    ((E s).double = true ∧ (E t).double = true ∧
      ∀ (x x' : X s) (y y' : X t), A.colour s t x y = A.colour s t x' y' ↔
        ((E s).bit x ^^ (E t).bit y) = ((E s).bit x' ^^ (E t).bit y')) := by
  by_cases hs : (E s).double = true
  · by_cases ht : (E t).double = true
    · let c (x y : Bool) := A.colour s t ((E s).rep x) ((E t).rep y)
      obtain ⟨a,ha⟩ := hp s ((E s).rep false) ((E s).rep true)
      obtain ⟨b,hb⟩ := hp t ((E t).rep false) ((E t).rep true)
      have inj (a : Relabelling A) (r : S) : Function.Injective (a.forward r) := by
        intro x y he; simpa only [a.backward_forward] using congrArg (a.backward r) he
      have flip (r : S) (hr : (E r).double = true) (a : Relabelling A) (x : Bool) :
          a.forward r ((E r).rep x) = (E r).rep ((E r).bit (a.forward r ((E r).rep false)) ^^ x) := by
        apply (E r).bit_injective
        rw [(E r).translate hr _ (inj a r),(E r).double_rep_bit hr,(E r).double_rep_bit hr]
      have hleft : ∃ p : Bool, ∀ x y, c (!x) (y ^^ p) = c x y := by
        refine ⟨(E t).bit (a.forward t ((E t).rep false)),?_⟩
        intro x y
        have hl := flip s hs a x
        rw [ha,(E s).double_rep_bit hs] at hl
        have hx : (true ^^ x) = !x := by cases x <;> decide
        rw [hx] at hl
        unfold c
        rw [Bool.xor_comm y,← hl,← flip t ht a y,a.preserves]
      have hright : ∃ p : Bool, ∀ x y, c (x ^^ p) (!y) = c x y := by
        refine ⟨(E s).bit (b.forward s ((E s).rep false)),?_⟩
        intro x y
        have hr := flip t ht b y
        rw [hb,(E t).double_rep_bit ht] at hr
        have hy : (true ^^ y) = !y := by cases y <;> decide
        rw [hy] at hr
        unfold c
        rw [Bool.xor_comm x,← flip s hs b x,← hr,b.preserves]
      rcases bool_table c hleft hright with h | h
      · left; intro x x' y y'
        have h1 := h ((E s).bit x) ((E t).bit y)
        have h2 := h ((E s).bit x') ((E t).bit y')
        simpa only [c,SmallSort.rep_bit] using h1.trans h2.symm
      · right; refine ⟨hs,ht,?_⟩
        intro x x' y y'
        simpa only [c,SmallSort.rep_bit] using h ((E s).bit x) ((E t).bit y) ((E s).bit x') ((E t).bit y')
    · left; intro x x' y y'
      obtain ⟨a,ha⟩ := hp s x x'
      have hy : a.forward t y = y' := (E t).singleton_eq (Bool.eq_false_of_not_eq_true ht) _ _
      rw [← ha,← hy,a.preserves]
  · left; intro x x' y y'
    obtain ⟨a,ha⟩ := hp t y y'
    have hx : a.forward s x = x' := (E s).singleton_eq (Bool.eq_false_of_not_eq_true hs) _ _
    rw [← hx,← ha,a.preserves]

/-- The actual colour of a pair is read from its parity. On a constant
    palette the two entries of this readout coincide. -/
theorem pair_colour (hp : PointTransitive A) (s t : S) (x : X s) (y : X t) :
    A.colour s t x y = A.colour s t ((E s).rep false) ((E t).rep ((E s).bit x ^^ (E t).bit y)) := by
  rcases palette_mode E hp s t with h | ⟨hs,ht,h⟩
  · exact h _ _ _ _
  · apply (h _ _ _ _).mpr
    rw [(E s).double_rep_bit hs,(E t).double_rep_bit ht,Bool.false_xor]

theorem rep_pair_colour (hp : PointTransitive A) (s t : S) (x y : Bool) :
    A.colour s t ((E s).rep x) ((E t).rep y) = A.colour s t ((E s).rep false) ((E t).rep (x ^^ y)) := by
  rcases palette_mode E hp s t with h | ⟨hs,ht,h⟩
  · exact h _ _ _ _
  · apply (h _ _ _ _).mpr
    simp only [SmallSort.double_rep_bit _ hs,SmallSort.double_rep_bit _ ht,Bool.false_xor]

section Compile
variable {n : Nat} {typ : Fin n → S}

structure TypedConstraint (A : Palette S X) (typ : Fin n → S) where
  left : Fin n
  right : Fin n
  allowed : List (A.Colour (typ left) (typ right))

namespace TypedConstraint
variable (c : TypedConstraint A typ) [∀ s t, DecidableEq (A.Colour s t)]

def allowedBit (b : Bool) : Bool := decide (A.colour _ _ ((E (typ c.left)).rep false)
    ((E (typ c.right)).rep b) ∈ c.allowed)

def encode : Option (List (Equation n)) :=
  match c.allowedBit E false,c.allowedBit E true with
  | true,true => some []
  | false,false => none
  | true,false => some [⟨c.left,c.right,false⟩]
  | false,true => some [⟨c.left,c.right,true⟩]

def Holds (f : ∀ i, X (typ i)) : Prop := A.colour _ _ (f c.left) (f c.right) ∈ c.allowed

theorem encode_correct (hp : PointTransitive A) (bits : Fin n → Bool) :
    (∃ es, c.encode E = some es ∧ ∀ e ∈ es, e.Holds bits) ↔
    c.Holds (fun i => (E (typ i)).rep (bits i)) := by
  unfold Holds
  rw [rep_pair_colour E hp]
  have hb : c.allowedBit E (bits c.left ^^ bits c.right) = true ↔
      A.colour _ _ ((E (typ c.left)).rep false) ((E (typ c.right)).rep (bits c.left ^^ bits c.right)) ∈ c.allowed := by
    simp [allowedBit]
  rw [← hb]
  cases h0 : c.allowedBit E false <;> cases h1 : c.allowedBit E true <;>
    cases hp' : bits c.left ^^ bits c.right <;> simp [encode,h0,h1,hp',Equation.Holds]

end TypedConstraint

variable [∀ s t, DecidableEq (A.Colour s t)]

def compile : List (TypedConstraint A typ) → Option (List (Equation n))
  | [] => some []
  | c::cs => do
    let es ← c.encode E
    let rest ← compile cs
    pure (es++rest)

theorem compile_correct (hp : PointTransitive A) (cs : List (TypedConstraint A typ)) (bits : Fin n → Bool) :
    (∃ es, compile E cs = some es ∧ ∀ e ∈ es, e.Holds bits) ↔
      ∀ c ∈ cs, c.Holds (fun i => (E (typ i)).rep (bits i)) := by
  induction cs with
  | nil => simp [compile]
  | cons c cs ih =>
    rw [List.forall_mem_cons,← c.encode_correct E hp bits,← ih]
    cases h : c.encode E <;> cases h' : compile E cs <;> simp [compile,h,h']
    constructor
    · intro h; exact ⟨fun e he => h e (Or.inl he),fun e he => h e (Or.inr he)⟩
    · rintro ⟨hl,hr⟩ e (he | he)
      · exact hl e he
      · exact hr e he

def solveLists (cs : List (TypedConstraint A typ)) : Bool :=
  match compile E cs with
  | none => false
  | some es => solve es

theorem solveLists_correct (hp : PointTransitive A) (cs : List (TypedConstraint A typ)) :
    solveLists E cs = true ↔ ∃ f : ∀ i, X (typ i), ∀ c ∈ cs, c.Holds f := by
  constructor
  · intro h
    cases he : compile E cs with
    | none => simp [solveLists,he] at h
    | some es =>
      have hs : solve es = true := by simpa [solveLists,he] using h
      obtain ⟨bits,hbits⟩ := (solve_correct es).mp hs
      exact ⟨fun i => (E (typ i)).rep (bits i),(compile_correct E hp cs bits).mp ⟨es,he,hbits⟩⟩
  · rintro ⟨f,hf⟩
    let bits (i : Fin n) := (E (typ i)).bit (f i)
    have he : (fun i => (E (typ i)).rep (bits i)) = f := funext (fun i => (E (typ i)).rep_bit _)
    obtain ⟨es,hes,hs⟩ := (compile_correct E hp cs bits).mpr (he ▸ hf)
    rw [solveLists,hes]
    exact (solve_correct _).mpr ⟨bits,hs⟩

theorem compile_length (cs : List (TypedConstraint A typ)) {es : List (Equation n)} (h : compile E cs = some es) :
    es.length ≤ cs.length := by
  induction cs generalizing es with
  | nil => simpa [compile] using congrArg (fun o => (o.getD []).length) h.symm
  | cons c cs ih =>
    cases h₁ : c.encode E with
    | none => simp [compile,h₁] at h
    | some l =>
      cases h₂ : compile E cs with
      | none => simp [compile,h₁,h₂] at h
      | some r =>
        have he : l ++ r = es := by simpa [compile,h₁,h₂] using h
        have hl : l.length ≤ 1 := by
          cases h0 : c.allowedBit E false <;> cases h1 : c.allowedBit E true <;>
            simp [TypedConstraint.encode,h0,h1] at h₁
          all_goals subst l; simp
        have hr := ih h₂
        rw [← he,List.length_append,List.length_cons]
        omega

end Compile

/-- The minority operation on a palette, with arbitrary conservative
    behaviour when its three arguments are pairwise distinct. -/
def minority {K : Type w} [DecidableEq K] (a b c : K) : K :=
  if a = b then c else if a = c then b else a

theorem minority_conservative {K : Type w} [DecidableEq K] (a b c : K) :
    minority a b c = a ∨ minority a b c = b ∨ minority a b c = c := by
  unfold minority; split <;> first | exact Or.inr (Or.inr rfl) | (split <;> first | exact Or.inr (Or.inl rfl) | exact Or.inl rfl)

theorem minority_wnu {K : Type w} [DecidableEq K] (a b : K) :
    minority a a a = a ∧ minority a a b = b ∧ minority a b a = b ∧ minority b a a = b := by
  by_cases h : a = b
  · subst b; simp [minority]
  · simp [minority,h,Ne.symm h]

theorem minority_read {K : Type w} [DecidableEq K] (c : Bool → K) (x y z : Bool) :
    minority (c x) (c y) (c z) = c (x ^^ y ^^ z) := by
  by_cases h : c false = c true
  · cases x <;> cases y <;> cases z <;> simp [minority,h]
  · cases x <;> cases y <;> cases z <;> simp [minority,h,Ne.symm h]

theorem xor3_pair [∀ s t, DecidableEq (A.Colour s t)] (hp : PointTransitive A)
    (s t : S) (x y z : X s) (a b c : X t) :
    A.colour s t ((E s).xor3 x y z) ((E t).xor3 a b c) =
    minority (A.colour s t x a) (A.colour s t y b) (A.colour s t z c) := by
  let read (p : Bool) := A.colour s t ((E s).rep false) ((E t).rep p)
  have he (x : X s) (y : X t) := pair_colour E hp s t x y
  rw [he ((E s).xor3 x y z) ((E t).xor3 a b c),he x a,he y b,he z c]
  rw [(E s).xor3_bit,(E t).xor3_bit]
  change read _ = minority (read _) (read _) (read _)
  rw [minority_read]
  congr 1
  generalize (E s).bit x = p; generalize (E s).bit y = q; generalize (E s).bit z = r
  generalize (E t).bit a = d; generalize (E t).bit b = e; generalize (E t).bit c = f
  cases p <;> cases q <;> cases r <;> cases d <;> cases e <;> cases f <;> decide

/-- A common conservative WNU on the fine pair-colour sorts. -/
def atomOp [∀ s t, DecidableEq (A.Colour s t)] : PairTerms.Op3 (fun p : S × S => A.Colour p.1 p.2) :=
  fun _ => minority

theorem atom_wnu [∀ s t, DecidableEq (A.Colour s t)] : PairTerms.WNU (atomOp (A := A)) := by
  intro p a b
  obtain ⟨h0,h1,h2,h3⟩ := minority_wnu a b
  exact ⟨h0,h1.trans h2.symm,h2.trans h3.symm⟩

theorem atom_conservative [∀ s t, DecidableEq (A.Colour s t)] : PairTerms.Conservative (atomOp (A := A)) :=
  fun _ => minority_conservative

include E in
/-- Every actual triangle relation is preserved by the same fine atom WNU. -/
theorem atom_triangles [∀ s t, DecidableEq (A.Colour s t)] (hp : PointTransitive A)
    (s t r : S) (p : Fin 3 → A.Colour s t) (q : Fin 3 → A.Colour t r) (d : Fin 3 → A.Colour s r)
    (h : ∀ i, ∃ (x : X s) (y : X t) (z : X r), A.colour s t x y = p i ∧ A.colour t r y z = q i ∧ A.colour s r x z = d i) :
    ∃ (x : X s) (y : X t) (z : X r),
      A.colour s t x y = minority (p 0) (p 1) (p 2) ∧
      A.colour t r y z = minority (q 0) (q 1) (q 2) ∧
      A.colour s r x z = minority (d 0) (d 1) (d 2) := by
  obtain ⟨x0,y0,z0,h0,h0',h0''⟩ := h 0
  obtain ⟨x1,y1,z1,h1,h1',h1''⟩ := h 1
  obtain ⟨x2,y2,z2,h2,h2',h2''⟩ := h 2
  refine ⟨(E s).xor3 x0 x1 x2,(E t).xor3 y0 y1 y2,(E r).xor3 z0 z1 z2,?_,?_,?_⟩
  · rw [xor3_pair E hp,h0,h1,h2]
  · rw [xor3_pair E hp,h0',h1',h2']
  · rw [xor3_pair E hp,h0'',h1'',h2'']

end SmallSorts
end NspFormalization.ParityNetworks
