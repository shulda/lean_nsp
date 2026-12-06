import NspFormalization.RankMenuGadget

namespace NspFormalization.RankMenuReduction
open CutGeometry RankTransversal RankOrdered RankSigns RankMenuGeometry RankMenuGadget
open BooleanCode (NotAllEqual)
universe v

abbrev Row (V K : Type v) := Option (V ⊕ (Bool × K × Slot))

def rep {V K : Type v} (x : V) : Row V K := some (.inl x)
def privateRow {V K : Type v} (side : Bool) (k : K) (i : Slot) : Row V K :=
  some (.inr (side,k,i))

def Link {V K : Type v} (cs : K → Fin 3 → V) (x y : Row V K) : Prop :=
  (∃ k i, x = privateRow true k (false,i) ∧ y = rep (cs k i)) ∨
  (∃ k i, x = rep (cs k i) ∧ y = privateRow false k (false,i))

def Test {V K : Type v} (x y : Row V K) : Prop :=
  (∃ k i, x = privateRow true k (true,i) ∧ y = privateRow true k (false,i)) ∨
  (∃ k i, x = privateRow false k (false,i) ∧ y = privateRow false k (true,i))

def Cross {V K : Type v} (x y : Row V K) : Prop :=
  (∃ k i, x = privateRow true k (true,i) ∧ y = privateRow true k (false,next i)) ∨
  (∃ k i, x = privateRow false k (false,next i) ∧ y = privateRow false k (true,i))

def PositiveSat {V K : Type v} (cs : K → Fin 3 → V) : Prop :=
  ∃ σ : V → Bool, ∀ k, NotAllEqual (fun i => σ (cs k i))

private theorem next_ne (i : Fin 3) : next i ≠ i := by
  have h : ∀ i : Fin 3, next i ≠ i := by decide
  exact h i

private theorem test_asymm {V K : Type v} {x y : Row V K} (h : Test x y) : ¬ Test y x := by
  rcases h with ⟨k,i,rfl,rfl⟩|⟨k,i,rfl,rfl⟩ <;> simp [Test,privateRow]

private theorem link_not_test {V K : Type v} {cs : K → Fin 3 → V} {x y : Row V K}
    (h : Link cs x y) : ¬ Test x y ∧ ¬ Test y x := by
  rcases h with ⟨k,i,rfl,rfl⟩|⟨k,i,rfl,rfl⟩ <;> simp [Test,privateRow,rep]

private theorem cross_not_test {V K : Type v} {x y : Row V K} (h : Cross x y) : ¬ Test x y ∧ ¬ Test y x := by
  rcases h with ⟨k,i,rfl,rfl⟩|⟨k,i,rfl,rfl⟩
  · simp [Test,privateRow,eq_comm]; exact (next_ne i).symm
  · simp [Test,privateRow,eq_comm]; exact (next_ne i).symm

def rowBit {V K : Type v} (cs : K → Fin 3 → V) (σ : V → Bool) : Row V K → Bool
  | none => true
  | some (.inl x) => σ x
  | some (.inr (side,k,(b,i))) => if b then side else σ (cs k i)

section Layout
variable {V K : Type v} {n m : Nat}
variable (ev : V ≃ Fin n) (ek : K ≃ Fin m) (kp kn : K → Fin 3)

def key : Row V K → Nat
  | none => 0
  | some (.inl x) => 1 + 6*m + (ev x).val
  | some (.inr (true,k,i)) => 1 + 6*(ek k).val + (positiveOrder (kp k) i).val
  | some (.inr (false,k,i)) => 1 + 6*m + n + 6*(ek k).val + (negativeOrder (kn k) i).val

private theorem key_pos (k : K) (i : Slot) :
    0 < key ev ek kp kn (privateRow true k i) ∧ key ev ek kp kn (privateRow true k i) < 1+6*m := by
  have hk := (ek k).isLt
  have hi := (positiveOrder (kp k) i).isLt
  simp only [privateRow,key]
  omega

private theorem key_rep (x : V) :
    1+6*m ≤ key ev ek kp kn (rep x) ∧ key ev ek kp kn (rep x) < 1+6*m+n := by
  have hx := (ev x).isLt
  simp only [rep,key]
  omega

private theorem key_neg (k : K) (i : Slot) :
    1+6*m+n ≤ key ev ek kp kn (privateRow false k i) := by
  simp only [privateRow,key]
  omega

private theorem key_pos_inj {k l : K} {i j : Slot}
    (h : key ev ek kp kn (privateRow true k i) = key ev ek kp kn (privateRow true l j)) :
    k = l ∧ i = j := by
  have hi := (positiveOrder (kp k) i).isLt
  have hj := (positiveOrder (kp l) j).isLt
  simp only [privateRow,key] at h
  have he : (ek k).val = (ek l).val := by omega
  have hkl := ek.injective (Fin.ext he)
  subst l
  exact ⟨rfl,positive_injective (kp k) (Fin.ext (by omega))⟩

private theorem key_neg_inj {k l : K} {i j : Slot}
    (h : key ev ek kp kn (privateRow false k i) = key ev ek kp kn (privateRow false l j)) :
    k = l ∧ i = j := by
  have hi := (negativeOrder (kn k) i).isLt
  have hj := (negativeOrder (kn l) j).isLt
  simp only [privateRow,key] at h
  have he : (ek k).val = (ek l).val := by omega
  have hkl := ek.injective (Fin.ext he)
  subst l
  exact ⟨rfl,negative_injective (kn k) (Fin.ext (by omega))⟩

private theorem key_injective : Function.Injective (key ev ek kp kn) := by
  rintro (_ | (x | ⟨s,k,i⟩)) (_ | (y | ⟨t,l,j⟩)) h
  · rfl
  · have := key_rep ev ek kp kn y
    change 0 = key ev ek kp kn (rep y) at h
    omega
  · cases t
    · have := key_neg ev ek kp kn l j
      change 0 = key ev ek kp kn (privateRow false l j) at h
      omega
    · have := key_pos ev ek kp kn l j
      change 0 = key ev ek kp kn (privateRow true l j) at h
      omega
  · have := key_rep ev ek kp kn x
    change key ev ek kp kn (rep x) = 0 at h
    omega
  · have he : (ev x).val = (ev y).val := by simpa [key] using h
    rw [ev.injective (Fin.ext he)]
  · cases t
    · have := key_rep ev ek kp kn x
      have := key_neg ev ek kp kn l j
      change key ev ek kp kn (rep x) = key ev ek kp kn (privateRow false l j) at h
      omega
    · have := key_rep ev ek kp kn x
      have := key_pos ev ek kp kn l j
      change key ev ek kp kn (rep x) = key ev ek kp kn (privateRow true l j) at h
      omega
  · cases s
    · have := key_neg ev ek kp kn k i
      change key ev ek kp kn (privateRow false k i) = 0 at h
      omega
    · have := key_pos ev ek kp kn k i
      change key ev ek kp kn (privateRow true k i) = 0 at h
      omega
  · cases s
    · have := key_neg ev ek kp kn k i
      have := key_rep ev ek kp kn y
      change key ev ek kp kn (privateRow false k i) = key ev ek kp kn (rep y) at h
      omega
    · have := key_pos ev ek kp kn k i
      have := key_rep ev ek kp kn y
      change key ev ek kp kn (privateRow true k i) = key ev ek kp kn (rep y) at h
      omega
  · cases s <;> cases t
    · obtain ⟨rfl,rfl⟩ := key_neg_inj ev ek kp kn h
      rfl
    · have := key_neg ev ek kp kn k i
      have := key_pos ev ek kp kn l j
      change key ev ek kp kn (privateRow false k i) = key ev ek kp kn (privateRow true l j) at h
      omega
    · have := key_pos ev ek kp kn k i
      have := key_neg ev ek kp kn l j
      change key ev ek kp kn (privateRow true k i) = key ev ek kp kn (privateRow false l j) at h
      omega
    · obtain ⟨rfl,rfl⟩ := key_pos_inj ev ek kp kn h
      rfl

@[instance_reducible] noncomputable def rowOrder : LinearOrder (Row V K) :=
  PrimitiveAcyclicOrder.strictOrder (fun x y => key ev ek kp kn x < key ev ek kp kn y)
    ⟨fun _ => lt_irrefl _,fun h h' => h.trans h'⟩
    (fun x y => by
      rcases lt_trichotomy (key ev ek kp kn x) (key ev ek kp kn y) with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (key_injective ev ek kp kn h)
      · exact Or.inr (Or.inr h))


-- Use an explicit comparison rather than relying on any preexisting sum order.
private theorem link_lt {cs : K → Fin 3 → V} {x y : Row V K} (h : Link cs x y) :
    @LT.lt _ (rowOrder ev ek kp kn).toLT x y := by
  rcases h with ⟨k,i,rfl,rfl⟩|⟨k,i,rfl,rfl⟩
  · change key ev ek kp kn (privateRow true k (false,i)) < key ev ek kp kn (rep (cs k i))
    exact (key_pos ev ek kp kn _ _).2.trans_le (key_rep ev ek kp kn _).1
  · change key ev ek kp kn (rep (cs k i)) < key ev ek kp kn (privateRow false k (false,i))
    exact (key_rep ev ek kp kn _).2.trans_le (key_neg ev ek kp kn _ _)

private theorem cross_lt {x y : Row V K} (h : Cross x y) :
    @LT.lt _ (rowOrder ev ek kp kn).toLT x y := by
  rcases h with ⟨k,i,rfl,rfl⟩|⟨k,i,rfl,rfl⟩
  · change key ev ek kp kn (privateRow true k (true,i)) < key ev ek kp kn (privateRow true k (false,next i))
    have he := positive_cross (kp k) i
    simp only [key,privateRow]
    exact Nat.add_lt_add_left he _
  · change key ev ek kp kn (privateRow false k (false,next i)) < key ev ek kp kn (privateRow false k (true,i))
    have he := negative_cross (kn k) i
    simp only [key,privateRow]
    exact Nat.add_lt_add_left he _

private theorem forward_test_bit {cs : K → Fin 3 → V} {σ : V → Bool}
    (hp : ∀ k, σ (cs k (kp k)) = true) (hn : ∀ k, σ (cs k (kn k)) = false)
    {x y : Row V K} (ht : Test x y) (hlt : @LT.lt _ (rowOrder ev ek kp kn).toLT x y) :
    rowBit cs σ x = rowBit cs σ y := by
  rcases ht with ⟨k,i,rfl,rfl⟩|⟨k,i,rfl,rfl⟩
  · change key ev ek kp kn (privateRow true k (true,i)) < key ev ek kp kn (privateRow true k (false,i)) at hlt
    have hl : positiveOrder (kp k) (true,i) < positiveOrder (kp k) (false,i) := by
      simp only [privateRow,key] at hlt
      exact Nat.lt_of_add_lt_add_left hlt
    have hi := (positive_test _ _).mp hl
    subst i
    simpa [privateRow,rowBit] using (hp k).symm
  · change key ev ek kp kn (privateRow false k (false,i)) < key ev ek kp kn (privateRow false k (true,i)) at hlt
    have hl : negativeOrder (kn k) (false,i) < negativeOrder (kn k) (true,i) := by
      simp only [privateRow,key] at hlt
      exact Nat.lt_of_add_lt_add_left hlt
    have hi := (negative_test _ _).mp hl
    subst i
    simpa [privateRow,rowBit] using hn k

end Layout


section Actual
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}
variable {E F : Setoid (X s)} {h : Adjacent (A := A) E F} {o : X s}
variable (D : Data h o)
variable {V K : Type v} (cs : K → Fin 3 → V)
variable (p q r b : A.Colour s s)

/-- The actual finite constraints of the reduction, with a single shared
    class guard (the row `none`). The exterior anchor is not pinned. -/
def Sat : Prop :=
  ∃ x : Row V K → X s, ∃ y : X s,
    (∀ i, F.r (x none) (x i)) ∧
    (∀ i, A.colour s s (x i) y = p ∨ A.colour s s (x i) y = q) ∧
    (∀ side k i, A.colour s s (x (privateRow side k (true,i))) y = state p q side) ∧
    (∀ i j, Link cs i j → A.colour s s (x i) (x j) = r) ∧
    (∀ i j, Cross i j → D.Forward (A.colour s s (x i) (x j))) ∧
    (∀ i j, Test i j → A.colour s s (x i) (x j) = r ∨ A.colour s s (x i) (x j) = b)

/-- Soundness holds without any distinctness requirement on the terminal
    variables or on their assigned points. -/
theorem sound (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hb : RankColour E F b) (hback : ¬ D.Forward b) (missing : ¬ Menu p q r) :
    Sat D cs p q r b → PositiveSat cs := by
  classical
  rintro ⟨x,y,hclass,hstate,hpin,hlink,hcross,htest⟩
  obtain ⟨g,hg,hcol⟩ := BinarySections.pointAlign_of_homogeneous hh s (x none) o
  let xx (i : Row V K) : Point h.upper o := ofClass h.upper o ⟨g (x i),by
    rw [← hg]
    exact (h.upper _ _ _ _ (hcol _ _)).mpr (hclass i)⟩
  have edge (i j : Row V K) : A.colour s s (xx i).val (xx j).val = A.colour s s (x i) (x j) := hcol _ _
  have spoke (i : Row V K) : A.colour s s (xx i).val (g y) = A.colour s s (x i) y := hcol _ _
  let bit (i : Row V K) : Bool := if A.colour s s (x i) y = p then true else false
  have bit_eq (i : Row V K) : A.colour s s (xx i).val (g y) = state p q (bit i) := by
    rw [spoke]
    unfold bit
    split
    · rename_i he; exact he
    · rename_i he; exact (hstate i).resolve_left he
  refine ⟨fun a => bit (rep a),fun k => ?_⟩
  exact actual_sound D p q r b (g y) hb hback missing
    (fun i => bit (rep (cs k i))) (fun i => bit (privateRow true k (false,i)))
    (fun i => bit (privateRow false k (false,i)))
    (fun i => xx (rep (cs k i)))
    (fun i => xx (privateRow true k (false,i))) (fun i => xx (privateRow true k (true,i)))
    (fun i => xx (privateRow false k (false,i))) (fun i => xx (privateRow false k (true,i)))
    (fun i => bit_eq _) (fun i => bit_eq _) (fun i => bit_eq _)
    (fun i => (spoke _).trans (hpin true k i))
    (fun i => (spoke _).trans (hpin false k i))
    (fun i => (edge _ _).trans (hlink _ _ (Or.inl ⟨k,i,rfl,rfl⟩)))
    (fun i => (edge _ _).trans (hlink _ _ (Or.inr ⟨k,i,rfl,rfl⟩)))
    (fun i => (edge _ _).symm ▸ hcross _ _ (Or.inl ⟨k,i,rfl,rfl⟩))
    (fun i => (edge _ _).symm ▸ hcross _ _ (Or.inr ⟨k,i,rfl,rfl⟩))
    (fun i => (edge _ _).symm ▸ htest _ _ (Or.inl ⟨k,i,rfl,rfl⟩))
    (fun i => (edge _ _).symm ▸ htest _ _ (Or.inr ⟨k,i,rfl,rfl⟩))

private theorem equal_menu {σ : V → Bool} {i j : Row V K}
    (he : rowBit cs σ i = rowBit cs σ j) {c : A.Colour s s}
    (hpp : Menu p p c) (hqq : Menu q q c) : Menu (state p q (rowBit cs σ i)) (state p q (rowBit cs σ j)) c := by
  rw [he]
  cases rowBit cs σ j
  · exact hqq
  · exact hpp

private theorem link_bit {σ : V → Bool} {i j : Row V K} (hl : Link cs i j) :
    rowBit cs σ i = rowBit cs σ j := by
  rcases hl with ⟨k,t,rfl,rfl⟩|⟨k,t,rfl,rfl⟩ <;> rfl

private theorem reverse_test_menu {σ : V → Bool} {i j : Row V K}
    (ht : Test j i) (hpp : Menu p p (A.converse s s b)) (hqq : Menu q q (A.converse s s b))
    (hm : Menu p q b) : Menu (state p q (rowBit cs σ i)) (state p q (rowBit cs σ j)) (A.converse s s b) := by
  rcases ht with ⟨k,t,rfl,rfl⟩|⟨k,t,rfl,rfl⟩
  · change Menu (state p q (σ (cs k t))) p (A.converse s s b)
    cases he : σ (cs k t)
    · exact hm.swap12
    · exact hpp
  · change Menu q (state p q (σ (cs k t))) (A.converse s s b)
    cases he : σ (cs k t)
    · exact hqq
    · exact hm.swap12

/-- Completeness of the direct reduction: all shared representatives and
    all private rows are chosen together. There is no prescribed real
    representative and no requirement of distinct terminal names. -/
theorem complete [Finite V] [Finite K]
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (a : A.Colour s s) (hr : D.Forward r) (ha : D.Forward a)
    (hb : RankColour E F b) (hback : ¬ D.Forward b)
    (realP : ∃ x y : X s, A.colour s s x y = p) (realQ : ∃ x y : X s, A.colour s s x y = q)
    (hpp : ∀ c, RankColour E F c → Menu p p c) (hqq : ∀ c, RankColour E F c → Menu q q c)
    (hm : Menu p q a) (hm' : Menu p q b) :
    PositiveSat cs → Sat D cs p q r b := by
  classical
  rintro ⟨σ,hσ⟩
  have both (k : K) : (∃ i, σ (cs k i) = true) ∧ (∃ i, σ (cs k i) = false) := by
    obtain ⟨i,j,hij⟩ := hσ k
    cases hi : σ (cs k i) <;> cases hj : σ (cs k j) <;> simp_all
    · exact ⟨⟨j,hj⟩,⟨i,hi⟩⟩
    · exact ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  let kp (k : K) := Classical.choose (both k).1
  let kn (k : K) := Classical.choose (both k).2
  have hp (k : K) : σ (cs k (kp k)) = true := Classical.choose_spec (both k).1
  have hneg (k : K) : σ (cs k (kn k)) = false := Classical.choose_spec (both k).2
  let : Fintype V := Fintype.ofFinite V
  let : Fintype K := Fintype.ofFinite K
  let ev := Fintype.equivFin V
  let ek := Fintype.equivFin K
  let : Nonempty (Row V K) := ⟨none⟩
  let : LinearOrder (Row V K) := rowOrder ev ek kp kn
  let bits := rowBit cs σ
  let want (i j : Row V K) (c : A.Colour s s) := D.Forward c ∧
    (Link cs i j → c = r) ∧
    (Test i j → c = r ∨ c = b) ∧
    (Test j i → A.converse s s c = r ∨ A.converse s s c = b)
  have hcv : A.converse s s (A.converse s s b) = b := by
    obtain ⟨u,v,huv,_,_⟩ := hb
    exact DiagramGlue.converse_twice ⟨u,v,huv⟩
  have hchoice (i j : Row V K) (hij : i < j) :
      ∃ c, D.Forward c ∧ Menu (state p q (bits i)) (state p q (bits j)) c ∧ want i j c := by
    by_cases hl : Link cs i j
    · have hnot := link_not_test hl
      refine ⟨r,hr,equal_menu cs p q (link_bit cs hl) (hpp r (D.forward_rank hr)) (hqq r (D.forward_rank hr)),
        hr,fun _ => rfl,fun _ => Or.inl rfl,fun ht => (hnot.2 ht).elim⟩
    · by_cases ht : Test i j
      · have he := forward_test_bit ev ek kp kn hp hneg ht hij
        exact ⟨r,hr,equal_menu cs p q he (hpp r (D.forward_rank hr)) (hqq r (D.forward_rank hr)),hr,
          fun hl' => (hl hl').elim,fun _ => Or.inl rfl,fun hrev => (test_asymm ht hrev).elim⟩
      · by_cases hrev : Test j i
        · have hf := (converse_forward D hb).mpr hback
          exact ⟨A.converse s s b,hf,reverse_test_menu cs p q b hrev
            (hpp _ (converse_rank hb)) (hqq _ (converse_rank hb)) hm',hf,
            fun hl' => (hl hl').elim,fun ht' => (ht ht').elim,fun _ => Or.inr hcv⟩
        · obtain ⟨c,hc,hm⟩ := default_forward D p q r a b hr ha hb hback
            (hpp r (D.forward_rank hr)) (hqq r (D.forward_rank hr)) hm hm' (bits i) (bits j)
          exact ⟨c,hc,hm,hc,fun h => (hl h).elim,fun h => (ht h).elim,fun h => (hrev h).elim⟩
  have hreal (i : Row V K) : ∃ x y : X s, A.colour s s x y = state p q (bits i) := by
    cases bits i
    · exact realQ
    · exact realP
  obtain ⟨x,y,hstate,hrow⟩ := realize_choices D hn hh (fun i => state p q (bits i)) want hreal hchoice
  refine ⟨x,y,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rcases lt_trichotomy (none : Row V K) i with hi|he|hi
    · exact (hrow _ _ hi).2.1
    · rw [← he]
    · exact F.iseqv.symm (hrow _ _ hi).2.1
  · intro i
    rw [hstate]
    cases bits i
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro side k i
    exact hstate _
  · intro i j hl
    exact (hrow i j (link_lt ev ek kp kn hl)).1.2.1 hl
  · intro i j hc
    exact (hrow i j (cross_lt ev ek kp kn hc)).1.1
  · intro i j ht
    have hne : i ≠ j := by
      intro he; subst j; exact test_asymm ht ht
    rcases lt_or_gt_of_ne hne with hij|hji
    · exact (hrow i j hij).1.2.2.1 ht
    · rw [A.colour_converse s s (x j) (x i)]
      exact (hrow j i hji).1.2.2.2 ht

/-- Exact satisfiability equivalence of the finite direct reduction. -/
theorem correct [Finite V] [Finite K]
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (a : A.Colour s s) (hr : D.Forward r) (ha : D.Forward a)
    (hb : RankColour E F b) (hback : ¬ D.Forward b)
    (realP : ∃ x y : X s, A.colour s s x y = p) (realQ : ∃ x y : X s, A.colour s s x y = q)
    (hpp : ∀ c, RankColour E F c → Menu p p c) (hqq : ∀ c, RankColour E F c → Menu q q c)
    (hm : Menu p q a) (hm' : Menu p q b) (missing : ¬ Menu p q r) :
    Sat D cs p q r b ↔ PositiveSat cs :=
  ⟨sound D cs p q r b hh hb hback missing,
   complete D cs p q r b hn hh a hr ha hb hback realP realQ hpp hqq hm hm'⟩

end Actual
end NspFormalization.RankMenuReduction
