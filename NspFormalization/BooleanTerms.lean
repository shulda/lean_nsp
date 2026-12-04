import NspFormalization.BooleanCode
import NspFormalization.PairTerms
import Mathlib.Data.Finset.Basic

namespace NspFormalization.BooleanTerms

universe u v w

abbrev Op (I : Type u) := (I → Bool) → Bool

variable {I : Type u}

def Idempotent (f : Op I) : Prop := ∀ b : Bool, f (fun _ => b) = b

def Projection (f : Op I) : Prop := ∃ i : I, ∀ x, f x = x i

def neg (x : I → Bool) : I → Bool := fun i => !(x i)

def join (x y : I → Bool) : I → Bool := fun i => x i || y i

def SelfDual (f : Op I) : Prop := ∀ x, f (neg x) = !(f x)

def Disjoint (x y : I → Bool) : Prop := ∀ i, ¬ (x i = true ∧ y i = true)

def Splits (f : Op I) : Prop := ∀ x y, Disjoint x y →
  f (join x y) = (f x || f y) ∧ ¬ (f x = true ∧ f y = true)

def NAE (a b c : Bool) : Prop := a ≠ b ∨ b ≠ c

def PreservesNAE (f : Op I) : Prop := ∀ x y z, (∀ i, NAE (x i) (y i) (z i)) →
  NAE (f x) (f y) (f z)

def triple (a b c : Bool) : Fin 3 → Bool :=
  Fin.cases a (Fin.cases b (fun _ => c))

@[simp] theorem triple_zero (a b c : Bool) : triple a b c 0 = a := rfl
@[simp] theorem triple_one (a b c : Bool) : triple a b c 1 = b := rfl
@[simp] theorem triple_two (a b c : Bool) : triple a b c 2 = c := rfl

theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have h := i.isLt
  by_cases h0 : i.val = 0
  · exact Or.inl (Fin.ext h0)
  by_cases h1 : i.val = 1
  · exact Or.inr (Or.inl (Fin.ext h1))
  exact Or.inr (Or.inr (Fin.ext (by omega)))

theorem triple_eta (x : Fin 3 → Bool) : triple (x 0) (x 1) (x 2) = x := by
  funext i
  rcases fin3_cases i with h | h | h <;> subst i <;> rfl

theorem nae_iff_code (a b c : Bool) : NAE a b c ↔ BooleanCode.NotAllEqual (triple a b c) := by
  constructor
  · rintro (h | h)
    · exact ⟨0, 1, h⟩
    · exact ⟨1, 2, h⟩
  · rintro ⟨i, j, h⟩
    by_cases hab : a = b
    · by_cases hbc : b = c
      · subst b; subst c
        exfalso
        apply h
        rcases fin3_cases i with hi | hi | hi <;> rcases fin3_cases j with hj | hj | hj <;>
          subst i <;> subst j <;> rfl
      · exact Or.inr hbc
    · exact Or.inl hab

theorem preservesNAE_iff_code (f : Op I) : PreservesNAE f ↔
    ∀ x : Fin 3 → I → Bool, (∀ i, BooleanCode.NotAllEqual (fun r => x r i)) →
      BooleanCode.NotAllEqual (fun r => f (x r)) := by
  constructor
  · intro h x hx
    have hpoint (i : I) : NAE (x 0 i) (x 1 i) (x 2 i) := by
      apply (nae_iff_code _ _ _).mpr
      rw [triple_eta (fun r => x r i)]
      exact hx i
    have h' := (nae_iff_code _ _ _).mp (h (x 0) (x 1) (x 2) hpoint)
    rwa [triple_eta (fun r => f (x r))] at h'
  · intro h x y z hx
    let ts : Fin 3 → I → Bool := Fin.cases x (Fin.cases y (fun _ => z))
    have he (i : I) : (fun r => ts r i) = triple (x i) (y i) (z i) := by
      funext r
      rcases fin3_cases r with hr | hr | hr <;> subst r <;> rfl
    have h' := h ts (fun i => by rw [he i]; exact (nae_iff_code _ _ _).mp (hx i))
    apply (nae_iff_code _ _ _).mpr
    have he' : (fun r => f (ts r)) = triple (f x) (f y) (f z) := by
      funext r
      rcases fin3_cases r with hr | hr | hr <;> subst r <;> rfl
    rwa [he'] at h'

theorem selfDual_of_nae {f : Op I} (hi : Idempotent f) (h : PreservesNAE f) : SelfDual f := by
  intro x
  have hn := h x (neg x) (fun _ => f x) (by intro i; cases hx : x i <;> simp [NAE, neg, hx])
  rw [hi] at hn
  cases hx : f x <;> cases hy : f (neg x) <;> simp_all [NAE]

theorem disjoint_winners_of_nae {f : Op I} (hi : Idempotent f) (h : PreservesNAE f)
    {x y : I → Bool} (hd : Disjoint x y) : ¬ (f x = true ∧ f y = true) := by
  intro hf
  have hn := h x y (fun _ => true) (by
    intro i
    have hd' := hd i
    cases hx : x i <;> cases hy : y i <;> simp_all [NAE])
  rw [hi, hf.1, hf.2] at hn
  exact hn.elim (fun h => h rfl) (fun h => h rfl)

theorem splits_of_nae {f : Op I} (hi : Idempotent f) (h : PreservesNAE f) : Splits f := by
  intro x y hd
  have hdual := selfDual_of_nae hi h
  have hw := disjoint_winners_of_nae hi h hd
  have hn := h x y (neg (join x y)) (by
    intro i
    cases hx : x i <;> cases hy : y i <;> simp [NAE, neg, join, hx, hy])
  have hxw := disjoint_winners_of_nae hi h (x := x) (y := neg (join x y)) (by
    intro i
    cases hx : x i <;> cases hy : y i <;> simp [neg, join, hx, hy])
  have hyw := disjoint_winners_of_nae hi h (x := y) (y := neg (join x y)) (by
    intro i
    cases hx : x i <;> cases hy : y i <;> simp [neg, join, hx, hy])
  rw [hdual] at hn hxw hyw
  refine ⟨?_, hw⟩
  cases hx : f x <;> cases hy : f y <;> cases hz : f (join x y) <;> simp_all [NAE]

section Finite

variable [DecidableEq I]

def single (i : I) : I → Bool := fun j => decide (j = i)

def indicator (s : Finset I) : I → Bool := fun j => decide (j ∈ s)

theorem indicator_insert (i : I) (s : Finset I) :
    indicator (insert i s) = join (single i) (indicator s) := by
  funext j
  simp [indicator, join, single, Finset.mem_insert]

theorem disjoint_single_indicator {i : I} {s : Finset I} (hi : i ∉ s) :
    Disjoint (single i) (indicator s) := by
  intro j hj
  have hji : j = i := by simpa [single] using hj.1
  have hjs : j ∈ s := by simpa [indicator] using hj.2
  exact hi (hji ▸ hjs)

variable [Fintype I]

theorem projection_of_splits {f : Op I} (hi : Idempotent f) (h : Splits f) : Projection f := by
  classical
  have hw : ∃ i : I, f (single i) = true := by
    by_contra hn
    have hf (i : I) : f (single i) = false := by
      cases hfi : f (single i)
      · rfl
      · exact False.elim (hn ⟨i, hfi⟩)
    have hzero (s : Finset I) : f (indicator s) = false := by
      induction s using Finset.induction_on with
      | empty =>
        have he : indicator (∅ : Finset I) = fun _ => false := by funext j; simp [indicator]
        rw [he, hi]
      | @insert i s his ih =>
        rw [indicator_insert, (h _ _ (disjoint_single_indicator his)).1, hf, ih]
        rfl
    have he : indicator (Finset.univ : Finset I) = fun _ => true := by funext j; simp [indicator]
    have hf' := hzero Finset.univ
    rw [he, hi] at hf'
    cases hf'
  obtain ⟨i, hfi⟩ := hw
  refine ⟨i, fun x => ?_⟩
  cases hx : x i
  · have hd : Disjoint (single i) x := by
      intro j hj
      have hji : j = i := by simpa [single] using hj.1
      rw [hji, hx] at hj
      exact Bool.noConfusion hj.2
    have hn := (h _ _ hd).2
    cases hf : f x
    · rfl
    · exact False.elim (hn ⟨hfi, hf⟩)
  · let y : I → Bool := fun j => if j = i then false else x j
    have hd : Disjoint (single i) y := by
      intro j hj
      have hji : j = i := by simpa [single] using hj.1
      simp [y, hji] at hj
    have he : join (single i) y = x := by
      funext j
      by_cases hj : j = i
      · subst j; simp [join, single, y, hx]
      · simp [join, single, y, hj]
    rw [← he, (h _ _ hd).1, hfi]
    rfl

theorem projection_of_nae {f : Op I} (hi : Idempotent f) (h : PreservesNAE f) : Projection f :=
  projection_of_splits hi (splits_of_nae hi h)

end Finite


variable {J : Type v} {K : Type w}

def minor (f : Op I) (m : I → J) : Op J := fun x => f (fun i => x (m i))

theorem minor_idempotent {f : Op I} (hi : Idempotent f) (m : I → J) :
    Idempotent (minor f m) := hi

theorem minor_selfDual {f : Op I} (hd : SelfDual f) (m : I → J) :
    SelfDual (minor f m) := fun x => hd (fun i => x (m i))

theorem splits_of_ternary_minors {f : Op I}
    (h : ∀ m : I → Fin 3, Projection (minor f m)) : Splits f := by
  intro x y hd
  let m : I → Fin 3 := fun i => if x i then 0 else if y i then 1 else 2
  obtain ⟨r, hr⟩ := h m
  have hx : (fun i => triple true false false (m i)) = x := by
    funext i
    cases hxi : x i <;> cases hyi : y i <;> simp [m, hxi, hyi]
  have hy : (fun i => triple false true false (m i)) = y := by
    funext i
    have hdi := hd i
    cases hxi : x i <;> cases hyi : y i <;> simp_all [m]
  have hz : (fun i => triple true true false (m i)) = join x y := by
    funext i
    cases hxi : x i <;> cases hyi : y i <;> simp [m, join, hxi, hyi]
  have hfx := hr (triple true false false)
  have hfy := hr (triple false true false)
  have hfz := hr (triple true true false)
  simp only [minor, hx] at hfx
  simp only [minor, hy] at hfy
  simp only [minor, hz] at hfz
  rw [hfx, hfy, hfz]
  rcases fin3_cases r with h0 | h1 | h2 <;> subst r <;> decide

theorem projection_of_ternary_minors [Fintype I] [DecidableEq I] {f : Op I}
    (hi : Idempotent f) (h : ∀ m : I → Fin 3, Projection (minor f m)) : Projection f :=
  projection_of_splits hi (splits_of_ternary_minors h)

def pair (a b : Bool) : Bool → Bool := fun i => if i then b else a

theorem pair_same (b : Bool) : pair b b = fun _ => b := by
  funext i; cases i <;> rfl

theorem pair_eta (x : Bool → Bool) : pair (x false) (x true) = x := by
  funext i; cases i <;> rfl

theorem binary_ext {g h : Op Bool} (he : ∀ a b, g (pair a b) = h (pair a b)) : g = h := by
  funext x
  rw [← pair_eta x]
  exact he _ _

def meet2 : Op Bool := fun x => x false && x true

def join2 : Op Bool := fun x => x false || x true

theorem binary_alternatives {g : Op Bool} (hi : Idempotent g) :
    Projection g ∨ g = meet2 ∨ g = join2 := by
  have h00 : g (pair false false) = false := by rw [pair_same, hi]
  have h11 : g (pair true true) = true := by rw [pair_same, hi]
  cases h01 : g (pair false true) <;> cases h10 : g (pair true false)
  · right; left
    apply binary_ext
    intro a b; cases a <;> cases b <;> assumption
  · left
    have he : g = fun x => x false := by
      apply binary_ext
      intro a b; cases a <;> cases b <;> assumption
    exact ⟨false, fun x => congrFun he x⟩
  · left
    have he : g = fun x => x true := by
      apply binary_ext
      intro a b; cases a <;> cases b <;> assumption
    exact ⟨true, fun x => congrFun he x⟩
  · right; right
    apply binary_ext
    intro a b; cases a <;> cases b <;> assumption

theorem selfDual_of_binary_minors {f : Op I}
    (h : ∀ m : I → Bool, Projection (minor f m)) : SelfDual f := by
  intro x
  obtain ⟨b, hb⟩ := h x
  have hx : minor f x (pair false true) = f x := by
    apply congrArg f
    funext i
    cases hxi : x i <;> simp [pair]
  have hn : minor f x (pair true false) = f (neg x) := by
    apply congrArg f
    funext i
    cases hxi : x i <;> simp [pair, neg, hxi]
  rw [← hx, ← hn, hb, hb]
  cases b <;> rfl

inductive Generated (f : Op I) (J : Type v) : Op J → Prop
  | proj (j : J) : Generated f J (fun x => x j)
  | comp (gs : I → Op J) : (∀ i, Generated f J (gs i)) →
      Generated f J (fun x => f (fun i => gs i x))

theorem Generated.subst {f : Op I} {g : Op J} (hg : Generated f J g)
    (hs : J → Op K) (hh : ∀ j, Generated f K (hs j)) :
    Generated f K (fun x => g (fun j => hs j x)) := by
  induction hg with
  | proj j => exact hh j
  | comp gs _ ih => exact Generated.comp (fun i x => gs i (fun j => hs j x)) ih

theorem Generated.minor {f : Op I} {g : Op J} (hg : Generated f J g) (m : J → K) :
    Generated f K (minor g m) :=
  hg.subst (fun j x => x (m j)) (fun j => Generated.proj (m j))

theorem generated_minor (f : Op I) (m : I → J) : Generated f J (minor f m) :=
  Generated.comp (fun i x => x (m i)) (fun i => Generated.proj (m i))

theorem Generated.idempotent {f : Op I} (hi : Idempotent f) {g : Op J}
    (hg : Generated f J g) : Idempotent g := by
  intro b
  induction hg with
  | proj j => rfl
  | comp gs _ ih =>
    change f (fun i => gs i (fun _ => b)) = b
    have he : (fun i => gs i (fun _ => b)) = fun _ => b := funext ih
    rw [he, hi]


def meet3 : Op (Fin 3) := fun x => (x 0 && x 1) && x 2
def join3 : Op (Fin 3) := fun x => (x 0 || x 1) || x 2
def majority : Op (Fin 3) := fun x => (x 0 && x 1) || (x 1 && x 2) || (x 2 && x 0)
def minority : Op (Fin 3) := fun x => Bool.xor (Bool.xor (x 0) (x 1)) (x 2)

def Cyclic (g : Op (Fin 3)) : Prop := ∀ a b c, g (triple a b c) = g (triple b c a)

theorem triple_same (b : Bool) : triple b b b = fun _ => b := by
  funext i; rcases fin3_cases i with h | h | h <;> subst i <;> rfl

theorem neg_triple (a b c : Bool) : neg (triple a b c) = triple (!a) (!b) (!c) := by
  funext i; rcases fin3_cases i with h | h | h <;> subst i <;> rfl

theorem eval_neg_triple {g : Op (Fin 3)} (hd : SelfDual g) (a b c : Bool) :
    g (triple (!a) (!b) (!c)) = !(g (triple a b c)) := by
  rw [← neg_triple, hd]

theorem ternary_ext {g h : Op (Fin 3)} (hgi : Idempotent g) (hhi : Idempotent h)
    (hgd : SelfDual g) (hhd : SelfDual h)
    (h0 : g (triple true false false) = h (triple true false false))
    (h1 : g (triple false true false) = h (triple false true false))
    (h2 : g (triple false false true) = h (triple false false true)) : g = h := by
  have h000 : g (triple false false false) = h (triple false false false) := by
    rw [triple_same, hgi, hhi]
  have h111 : g (triple true true true) = h (triple true true true) := by
    rw [triple_same, hgi, hhi]
  have h011 : g (triple false true true) = h (triple false true true) := by
    have e := congrArg Bool.not h0
    rw [← eval_neg_triple hgd, ← eval_neg_triple hhd] at e
    exact e
  have h101 : g (triple true false true) = h (triple true false true) := by
    have e := congrArg Bool.not h1
    rw [← eval_neg_triple hgd, ← eval_neg_triple hhd] at e
    exact e
  have h110 : g (triple true true false) = h (triple true true false) := by
    have e := congrArg Bool.not h2
    rw [← eval_neg_triple hgd, ← eval_neg_triple hhd] at e
    exact e
  funext x
  rw [← triple_eta x]
  generalize x 0 = a, x 1 = b, x 2 = c
  cases a <;> cases b <;> cases c <;> assumption

theorem projection_idempotent (r : Fin 3) : Idempotent (fun x => x r) := fun _ => rfl
theorem projection_selfDual (r : Fin 3) : SelfDual (fun x => x r) := fun _ => rfl

theorem majority_idempotent : Idempotent majority := by intro b; cases b <;> rfl
theorem minority_idempotent : Idempotent minority := by intro b; cases b <;> rfl

theorem majority_selfDual : SelfDual majority := by
  intro x
  rw [← triple_eta x, neg_triple]
  generalize x 0 = a, x 1 = b, x 2 = c
  cases a <;> cases b <;> cases c <;> rfl

theorem minority_selfDual : SelfDual minority := by
  intro x
  rw [← triple_eta x, neg_triple]
  generalize x 0 = a, x 1 = b, x 2 = c
  cases a <;> cases b <;> cases c <;> rfl

theorem meet3_cyclic : Cyclic meet3 := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem join3_cyclic : Cyclic join3 := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem majority_cyclic : Cyclic majority := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem minority_cyclic : Cyclic minority := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl

theorem majority_of_two_winners {g : Op (Fin 3)} (hi : Idempotent g) (hd : SelfDual g)
    (h0 : g (triple true false false) = true)
    (h1 : g (triple false true false) = true)
    (h2 : g (triple false false true) = false) :
    (fun x => g (triple (x 0) (x 1) (g x))) = majority := by
  have h000 : g (triple false false false) = false := by rw [triple_same, hi]
  have h111 : g (triple true true true) = true := by rw [triple_same, hi]
  have h011 : g (triple false true true) = false := by
    have h := eval_neg_triple hd true false false
    rw [h0] at h
    exact h
  have h101 : g (triple true false true) = false := by
    have h := eval_neg_triple hd false true false
    rw [h1] at h
    exact h
  have h110 : g (triple true true false) = true := by
    have h := eval_neg_triple hd false false true
    rw [h2] at h
    exact h
  funext x
  rw [← triple_eta x]
  generalize x 0 = a, x 1 = b, x 2 = c
  cases a <;> cases b <;> cases c <;>
    simp only [triple_zero, triple_one, h000, h111, h0, h1, h2, h011, h101, h110] <;> rfl

theorem Generated.majority_of_two_winners {f : Op I} {g : Op (Fin 3)}
    (hg : Generated f (Fin 3) g) (hi : Idempotent g) (hd : SelfDual g)
    (h0 : g (triple true false false) = true)
    (h1 : g (triple false true false) = true)
    (h2 : g (triple false false true) = false) : Generated f (Fin 3) majority := by
  let hs : Fin 3 → Op (Fin 3) := Fin.cases (fun x => x 0) (Fin.cases (fun x => x 1) (fun _ => g))
  have hh (r : Fin 3) : Generated f (Fin 3) (hs r) := by
    rcases fin3_cases r with h | h | h
    · subst r; exact Generated.proj 0
    · subst r; exact Generated.proj 1
    · subst r; exact hg
  have he (x : Fin 3 → Bool) : (fun r => hs r x) = triple (x 0) (x 1) (g x) := by
    funext r; rcases fin3_cases r with h | h | h <;> subst r <;> rfl
  have he' : (fun x => g (fun r => hs r x)) = fun x => g (triple (x 0) (x 1) (g x)) := by
    funext x; rw [he]
  have h := hg.subst hs hh
  rwa [he', BooleanTerms.majority_of_two_winners hi hd h0 h1 h2] at h

def rot : Fin 3 → Fin 3 := Fin.cases 1 (Fin.cases 2 (fun _ => 0))
def rotBack : Fin 3 → Fin 3 := Fin.cases 2 (Fin.cases 0 (fun _ => 1))

theorem minor_rot (g : Op (Fin 3)) (a b c : Bool) :
    minor g rot (triple a b c) = g (triple b c a) := by
  apply congrArg g
  funext r; rcases fin3_cases r with h | h | h <;> subst r <;> rfl

theorem minor_rotBack (g : Op (Fin 3)) (a b c : Bool) :
    minor g rotBack (triple a b c) = g (triple c a b) := by
  apply congrArg g
  funext r; rcases fin3_cases r with h | h | h <;> subst r <;> rfl

theorem ternary_alternatives {f : Op I} {g : Op (Fin 3)} (hg : Generated f (Fin 3) g)
    (hi : Idempotent g) (hd : SelfDual g) : Projection g ∨
    Generated f (Fin 3) majority ∨ Generated f (Fin 3) minority := by
  cases h0 : g (triple true false false) <;> cases h1 : g (triple false true false) <;>
    cases h2 : g (triple false false true)
  · right; left
    have he := ternary_ext hi majority_idempotent hd majority_selfDual h0 h1 h2
    exact he ▸ hg
  · left
    have he := ternary_ext hi (projection_idempotent 2) hd (projection_selfDual 2) h0 h1 h2
    exact ⟨2, fun x => congrFun he x⟩
  · left
    have he := ternary_ext hi (projection_idempotent 1) hd (projection_selfDual 1) h0 h1 h2
    exact ⟨1, fun x => congrFun he x⟩
  · right; left
    apply (hg.minor rotBack).majority_of_two_winners (minor_idempotent hi _) (minor_selfDual hd _)
    · rw [minor_rotBack]; exact h1
    · rw [minor_rotBack]; exact h2
    · rw [minor_rotBack]; exact h0
  · left
    have he := ternary_ext hi (projection_idempotent 0) hd (projection_selfDual 0) h0 h1 h2
    exact ⟨0, fun x => congrFun he x⟩
  · right; left
    apply (hg.minor rot).majority_of_two_winners (minor_idempotent hi _) (minor_selfDual hd _)
    · rw [minor_rot]; exact h2
    · rw [minor_rot]; exact h0
    · rw [minor_rot]; exact h1
  · right; left
    exact hg.majority_of_two_winners hi hd h0 h1 h2
  · right; right
    have he := ternary_ext hi minority_idempotent hd minority_selfDual h0 h1 h2
    exact he ▸ hg

theorem idempotent_term_alternatives [Fintype I] [DecidableEq I] {f : Op I}
    (hi : Idempotent f) (hn : ¬ Projection f) :
    Generated f Bool meet2 ∨ Generated f Bool join2 ∨
    Generated f (Fin 3) majority ∨ Generated f (Fin 3) minority := by
  classical
  by_cases hb : ∀ m : I → Bool, Projection (minor f m)
  · have hd := selfDual_of_binary_minors hb
    have ht : ∃ m : I → Fin 3, ¬ Projection (minor f m) := by
      by_contra h
      apply hn
      apply projection_of_ternary_minors hi
      intro m
      by_contra hm
      exact h ⟨m, hm⟩
    obtain ⟨m, hm⟩ := ht
    exact Or.inr (Or.inr ((ternary_alternatives (generated_minor f m)
      (minor_idempotent hi m) (minor_selfDual hd m)).resolve_left hm))
  · obtain ⟨m, hm⟩ := not_forall.mp hb
    rcases (binary_alternatives (minor_idempotent hi m)).resolve_left hm with he | he
    · exact Or.inl (he ▸ generated_minor f m)
    · exact Or.inr (Or.inl (he ▸ generated_minor f m))


theorem Generated.meet {f : Op I} (hg : Generated f Bool meet2) {a b : Op J}
    (ha : Generated f J a) (hb : Generated f J b) :
    Generated f J (fun x => a x && b x) := by
  let hs : Bool → Op J := fun i => if i then b else a
  exact hg.subst hs (by intro i; cases i; exact ha; exact hb)

theorem Generated.join {f : Op I} (hg : Generated f Bool join2) {a b : Op J}
    (ha : Generated f J a) (hb : Generated f J b) :
    Generated f J (fun x => a x || b x) := by
  let hs : Bool → Op J := fun i => if i then b else a
  exact hg.subst hs (by intro i; cases i; exact ha; exact hb)

theorem exists_generated_cyclic [Fintype I] [DecidableEq I] {f : Op I}
    (hi : Idempotent f) (hn : ¬ Projection f) :
    ∃ g : Op (Fin 3), Generated f (Fin 3) g ∧ Idempotent g ∧ Cyclic g := by
  rcases idempotent_term_alternatives hi hn with hm | hj | hm | hm
  · have hg : Generated f (Fin 3) meet3 :=
      hm.meet (hm.meet (Generated.proj 0) (Generated.proj 1)) (Generated.proj 2)
    exact ⟨meet3, hg, hg.idempotent hi, meet3_cyclic⟩
  · have hg : Generated f (Fin 3) join3 :=
      hj.join (hj.join (Generated.proj 0) (Generated.proj 1)) (Generated.proj 2)
    exact ⟨join3, hg, hg.idempotent hi, join3_cyclic⟩
  · exact ⟨majority, hm, majority_idempotent, majority_cyclic⟩
  · exact ⟨minority, hm, minority_idempotent, minority_cyclic⟩

section Code

variable {S : Type u} {X : S → Type v} {V : S → Type w}

def Induces (C : BooleanCode X V) {n : Nat} (F : Operation X n) (f : Op (Fin n)) : Prop :=
  ∀ ts : Fin n → Assignment V X, (∀ i, C.domain (ts i)) →
    C.domain (evaluate (columns ts) F) ∧
      C.bit (evaluate (columns ts) F) = f (fun i => C.bit (ts i))

theorem projectionAction_of_induced_nae (C : BooleanCode X V) {n : Nat}
    {F : Operation X n} {f : Op (Fin n)} (hF : Induces C F f)
    (hi : Idempotent f) (hn : PreservesNAE f) : C.ProjectionAction F := by
  obtain ⟨i, hi⟩ := projection_of_nae hi hn
  refine ⟨i, fun ts hs => ⟨(hF ts hs).1, ?_⟩⟩
  rw [(hF ts hs).2, hi]

theorem induces_nae_of_preserves (C : BooleanCode X V) {n : Nat}
    {F : Operation X n} {f : Op (Fin n)} (hF : Induces C F f)
    (hp : PreservesRelation F C.NAERelation) : PreservesNAE f := by
  classical
  apply (preservesNAE_iff_code f).mpr
  intro x hx
  let rep (b : Bool) : Assignment V X := Classical.choose (C.onto b)
  have hrep (b : Bool) := Classical.choose_spec (C.onto b)
  let ts : Fin n → Assignment (BooleanCode.Copies V 3) X :=
    fun i s p => rep (x p.1 i) s p.2
  have hcomp (i : Fin n) (r : Fin 3) : BooleanCode.component (ts i) r = rep (x r i) := rfl
  have ht (i : Fin n) : C.NAERelation (ts i) := by
    refine ⟨fun r => (hrep (x r i)).1, ?_⟩
    have he : (fun r => C.bit (BooleanCode.component (ts i) r)) = fun r => x r i := by
      funext r; rw [hcomp]; exact (hrep (x r i)).2
    rw [he]
    exact hx i
  have h := hp ts ht
  have he (r : Fin 3) : C.bit (BooleanCode.component (evaluate (columns ts) F) r) = f (x r) := by
    have hb := (hF (fun i => BooleanCode.component (ts i) r) (fun i => (ht i).1 r)).2
    have he' : (fun i => C.bit (BooleanCode.component (ts i) r)) = x r := by
      funext i; rw [hcomp]; exact (hrep (x r i)).2
    rw [he'] at hb
    exact hb
  obtain ⟨r,k,hrk⟩ := h.2
  change C.bit (BooleanCode.component (evaluate (columns ts) F) r) ≠
    C.bit (BooleanCode.component (evaluate (columns ts) F) k) at hrk
  rw [he r, he k] at hrk
  exact ⟨r,k,hrk⟩


theorem projectionAction_of_preserves_nae (C : BooleanCode X V) {n : Nat}
    {F : Operation X n} {f : Op (Fin n)} (hF : Induces C F f)
    (hi : Idempotent f) (hp : PreservesRelation F C.NAERelation) : C.ProjectionAction F :=
  projectionAction_of_induced_nae C hF hi (induces_nae_of_preserves C hF hp)

/-- The same term acts on real code tuples, preserving the pinned frame and lists. -/
theorem Generated.lift_code {A : Palette S X} {W : S → Type w}
    (frame : Assignment W X) (C : BooleanCode X V) {n m : Nat}
    {F : Operation X n} {f : Op (Fin n)} {g : Op (Fin m)}
    (hpin : Pins frame F) (hlist : ListPreserving A F) (hF : Induces C F f)
    (hg : Generated f (Fin m) g) :
    ∃ G : Operation X m, Pins frame G ∧ ListPreserving A G ∧ Induces C G g := by
  classical
  induction hg with
  | proj i => exact ⟨projection i, projection_pins frame i, projection_preserves i,
      fun ts ht => ⟨ht i, rfl⟩⟩
  | comp gs _ ih =>
    let G (i : Fin n) : Operation X m := Classical.choose (ih i)
    have hG (i : Fin n) := Classical.choose_spec (ih i)
    refine ⟨compose F G, compose_pins hpin (fun i => (hG i).1),
      compose_preserves hlist (fun i => (hG i).2.1), ?_⟩
    intro ts ht
    let us : Fin n → Assignment V X := fun i => evaluate (columns ts) (G i)
    have hu (i : Fin n) : C.domain (us i) ∧
        C.bit (us i) = gs i (fun r => C.bit (ts r)) := (hG i).2.2 ts ht
    have hb := hF us (fun i => (hu i).1)
    refine ⟨hb.1, ?_⟩
    change C.bit (evaluate (columns us) F) = f (fun i => gs i (fun r => C.bit (ts r)))
    rw [hb.2]
    exact congrArg f (funext fun i => (hu i).2)

theorem exists_cyclic_code_term {A : Palette S X} {W : S → Type w}
    (frame : Assignment W X) (C : BooleanCode X V) {n : Nat}
    {F : Operation X n} {f : Op (Fin n)}
    (hpin : Pins frame F) (hlist : ListPreserving A F) (hF : Induces C F f)
    (hi : Idempotent f) (hn : ¬ Projection f) :
    ∃ (G : Operation X 3) (g : Op (Fin 3)),
      Pins frame G ∧ ListPreserving A G ∧ Induces C G g ∧ Idempotent g ∧ Cyclic g := by
  obtain ⟨g, hg, hgi, hgc⟩ := exists_generated_cyclic hi hn
  obtain ⟨G, hGp, hGl, hGi⟩ := hg.lift_code frame C hpin hlist hF
  exact ⟨G, g, hGp, hGl, hGi, hgi, hgc⟩

end Code

/-- Transport a cyclic Boolean rule to the corresponding typed pair. -/
theorem cyclicOn_of_encoded_rule {S : Type u} {D : S → Type v}
    (p : PairTerms.Op3 D) (s : S) (e : Bool → D s) (g : Op (Fin 3))
    (hg : Cyclic g) (he : ∀ a b c, p s (e a) (e b) (e c) = e (g (triple a b c))) :
    PairTerms.CyclicOn p s (e false) (e true) := by
  intro x y z hx hy hz
  have rep (t : D s) (ht : t = e false ∨ t = e true) : ∃ b : Bool, t = e b := by
    rcases ht with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨a,rfl⟩ := rep x hx
  obtain ⟨b,rfl⟩ := rep y hy
  obtain ⟨c,rfl⟩ := rep z hz
  rw [he, he, hg]

end NspFormalization.BooleanTerms
