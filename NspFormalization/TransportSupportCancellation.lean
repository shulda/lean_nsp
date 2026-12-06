import NspFormalization.TransportReturns

namespace NspFormalization.TransportSupportCancellation
open TransportReturns
universe u v w z
section Iteration
variable {V : Type u}

/-- A positive-arity tuple is encoded by iterating the same binary map. -/
def iterated (j : V × V → V) : (n : Nat) → (Fin (n+1) → V) → V
  | 0, x => x 0
  | n+1, x => j (x 0,iterated j n (fun i => x i.succ))

theorem iterated_injective (j : V × V → V) (hj : Function.Injective j) (n : Nat) :
    Function.Injective (iterated j n) := by
  induction n with
  | zero =>
    intro x y h
    funext i
    have e : i = 0 := by omega
    change x 0 = y 0 at h
    simpa only [e] using h
  | succ n ih =>
    intro x y h
    have e := hj h
    have h0 : x 0 = y 0 := congrArg Prod.fst e
    have ht : (fun i : Fin (n+1) => x i.succ) = (fun i : Fin (n+1) => y i.succ) :=
      ih (congrArg Prod.snd e)
    funext i
    exact Fin.cases h0 (fun r => congrFun ht r) i

/-- Adding an arbitrary first component to an injective tuple encoding
    still gives an injective map when the outer binary map is injective. -/
theorem enhance_injective (j : V × V → V) (hj : Function.Injective j) (n : Nat)
    (f : (Fin (n+1) → V) → V) :
    Function.Injective (fun x => j (f x,iterated j n x)) := by
  intro x y e
  exact iterated_injective j hj n (congrArg Prod.snd (hj e))

theorem iterated_read {W : Type v} (read : V → W) (j : V × V → V) (k : W × W → W)
    (commute : ∀ a b, read (j (a,b)) = k (read a,read b)) (n : Nat) (x : Fin (n+1) → V) :
    read (iterated j n x) = iterated k n (fun i => read (x i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterated,commute,ih,iterated]

end Iteration

section Padding
variable {D : Type u} {I : Type v} {C : I → Type w}

def KernelOn (read : ∀ i, D → C i) (J : I → Prop) (x y : D) : Prop :=
  ∀ i, J i → read i x = read i y

/-- Readouts on the two states share their actual coordinate types and the
    induced binary operations. -/
structure Padding (state : D → Bool) (K : Setoid D) (read : ∀ i, D → C i)
    (P : Bool → I → Prop) where
  combine : D → D → D
  coord : ∀ i, C i × C i → C i
  injective : ∀ i, Function.Injective (coord i)
  first_state : ∀ a x, state (combine a x) = state a
  reads : ∀ i a x, read i (combine a x) = coord i (read i a,read i x)
  preserved : ∀ a b x y, K.r a b → K.r x y → K.r (combine a x) (combine b y)
  kernel : ∀ b x y, state x = b → state y = b → (K.r x y ↔ KernelOn read (P b) x y)
  onto : Function.Surjective state

variable {state : D → Bool} {K : Setoid D} {read : ∀ i, D → C i} {P : Bool → I → Prop}
variable (h : Padding state K read P)
include h

/-- A related pair agrees on the readouts of either state, even when the
    pair itself does not belong to that state. -/
theorem pad_transfer {x y : D} (xy : K.r x y) (b : Bool) : KernelOn read (P b) x y := by
  obtain ⟨a,ha⟩ := h.onto b
  have p := h.preserved a a x y (K.iseqv.refl a) xy
  have q := (h.kernel b _ _ ((h.first_state a x).trans ha) ((h.first_state a y).trans ha)).mp p
  intro i hi
  have e := q i hi
  rw [h.reads,h.reads] at e
  exact congrArg Prod.snd (h.injective i e)

/-- Equality on either state's readouts suffices in both states. -/
theorem pad_reflect {x y : D} (same : state x = state y) (b : Bool)
    (xy : KernelOn read (P b) x y) : K.r x y := by
  obtain ⟨a,ha⟩ := h.onto b
  have eq : KernelOn read (P b) (h.combine a x) (h.combine a y) := by
    intro i hi
    rw [h.reads,h.reads,xy i hi]
  have he := (h.kernel b _ _ ((h.first_state a x).trans ha) ((h.first_state a y).trans ha)).mpr eq
  have back := pad_transfer h he (state x)
  apply (h.kernel (state x) x y rfl same.symm).mpr
  intro i hi
  have e := back i hi
  rw [h.reads,h.reads] at e
  exact congrArg Prod.snd (h.injective i e)

theorem common_kernel (same_state : ∀ x y, K.r x y → state x = state y)
    (b : Bool) (x y : D) : K.r x y ↔ state x = state y ∧ KernelOn read (P b) x y :=
  ⟨fun xy => ⟨same_state x y xy,pad_transfer h xy b⟩,fun xy => pad_reflect h xy.1 b xy.2⟩

end Padding
section Supports
variable {T : Type u} {C : T → Type v} {n : Nat}
variable (enc : ∀ t, (Fin n → C t) → C t)

def pack (x : Σ t, Fin n → C t) : Sigma C := ⟨x.1,enc x.1 x.2⟩

def atArgument (r : Fin n) (x : Σ t, Fin n → C t) : Sigma C := ⟨x.1,x.2 r⟩

theorem pack_injective (hi : ∀ t, Function.Injective (enc t)) : Function.Injective (pack enc) := by
  rintro ⟨t,x⟩ ⟨s,y⟩ h
  have e : t = s := congrArg Sigma.fst h
  subst s
  have he : enc t x = enc t y := eq_of_heq (Sigma.mk.inj h).2
  exact congrArg (Sigma.mk t) (hi t he)

/-- Injective enumerations of exactly the same range have one common matching
    of their positions. This includes empty supports. -/
theorem range_match {I : Type w} {J : Type z} {V : Type v} (x : I → V) (y : J → V)
    (hx : Function.Injective x) (hy : Function.Injective y) (h : Set.range x = Set.range y) :
    ∃ e : I ≃ J, ∀ i, x i = y (e i) := by
  classical
  have ex (i : I) : ∃ j, y j = x i := by
    have he : x i ∈ Set.range x := ⟨i,rfl⟩
    rw [h] at he
    exact he
  let f (i : I) : J := Classical.choose (ex i)
  have hf (i : I) : y (f i) = x i := Classical.choose_spec (ex i)
  have inj : Function.Injective f := by
    intro i j e
    apply hx
    rw [← hf i,← hf j,e]
  have surj : Function.Surjective f := by
    intro j
    have he : y j ∈ Set.range y := ⟨j,rfl⟩
    rw [← h] at he
    obtain ⟨i,hi⟩ := he
    exact ⟨i,hy ((hf i).trans hi)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,fun i => (hf i).symm⟩

/-- Cancel the full coordinate products, retaining one permutation for all
    arguments, not a separately chosen permutation for each argument. -/
theorem cancel_support {I : Type w} {J : Type z} (hi : ∀ t, Function.Injective (enc t))
    (x : I → Σ t, Fin n → C t) (y : J → Σ t, Fin n → C t)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (h : Set.range (pack enc ∘ x) = Set.range (pack enc ∘ y)) :
    ∃ e : I ≃ J, (∀ i, x i = y (e i)) ∧
      (∀ i r, atArgument r (x i) = atArgument r (y (e i))) := by
  obtain ⟨e,he⟩ := range_match (pack enc ∘ x) (pack enc ∘ y)
    ((pack_injective enc hi).comp hx) ((pack_injective enc hi).comp hy) h
  have same (i : I) : x i = y (e i) := pack_injective enc hi (he i)
  exact ⟨e,same,fun i r => congrArg (atArgument r) (same i)⟩

/-- With a common fixed argument of distinct typed generators, no nonidentity
    permutation can survive cancellation. -/
theorem cancel_fixed_argument {I : Type w} (hi : ∀ t, Function.Injective (enc t))
    (x y : I → Σ t, Fin n → C t) (r : Fin n)
    (distinct : Function.Injective (atArgument r ∘ x))
    (fixed : ∀ i, atArgument r (x i) = atArgument r (y i))
    (h : Set.range (pack enc ∘ x) = Set.range (pack enc ∘ y)) : ∀ i, x i = y i := by
  have hx : Function.Injective x := fun _ _ he => distinct (congrArg (atArgument r) he)
  have hy : Function.Injective y := by
    intro i j he
    apply distinct
    exact (fixed i).trans ((congrArg (atArgument r) he).trans (fixed j).symm)
  obtain ⟨e,he,ha⟩ := cancel_support enc hi x y hx hy h
  intro i
  have ei : i = e i := distinct ((ha i r).trans (fixed (e i)).symm)
  exact (he i).trans (congrArg y ei.symm)

/-- For two positions the same permutation is identity or reversal on the
    full product, hence on every individual input argument. -/
theorem cancel_two (hi : ∀ t, Function.Injective (enc t))
    (x y : Fin 2 → Σ t, Fin n → C t)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (h : Set.range (pack enc ∘ x) = Set.range (pack enc ∘ y)) :
    (∀ r, atArgument r (x 0) = atArgument r (y 0) ∧ atArgument r (x 1) = atArgument r (y 1)) ∨
    (∀ r, atArgument r (x 0) = atArgument r (y 1) ∧ atArgument r (x 1) = atArgument r (y 0)) := by
  obtain ⟨e,_,he⟩ := cancel_support enc hi x y hx hy h
  have cases2 (i : Fin 2) : i = 0 ∨ i = 1 := by omega
  rcases cases2 (e 0) with h0 | h0
  · have h1 : e 1 = 1 := (cases2 (e 1)).resolve_left (fun h => by
      have bad := e.injective (h0.trans h.symm)
      omega)
    exact Or.inl (fun r => ⟨by simpa only [h0] using he 0 r,by simpa only [h1] using he 1 r⟩)
  · have h1 : e 1 = 0 := (cases2 (e 1)).resolve_right (fun h => by
      have bad := e.injective (h0.trans h.symm)
      omega)
    exact Or.inr (fun r => ⟨by simpa only [h0] using he 0 r,by simpa only [h1] using he 1 r⟩)

end Supports
end NspFormalization.TransportSupportCancellation
