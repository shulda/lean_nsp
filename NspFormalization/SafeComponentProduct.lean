import NspFormalization.SafeComponentIndependence

namespace NspFormalization.SafeComponentProduct
open OrderPlacement OrderPlacement.LocalOrder SafeComponentIndependence
open Cslib.Complexity
universe v a
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Network
variable {K : Type v} {B : K → Type v} {V : S → Type v}
variable {J : K → S → Type v} {g : ∀ k, Assignment (J k) X}
variable {Q : K → Type a} [∀ k, LinearOrder (Q k)]
variable (L : ∀ k, LocalOrder A (g k) (Q k))
variable (node : ∀ k, B k → Sigma V) (cs : List (BinaryConstraint A V))

/-- The selected components of one real network are pinned by their actual
    membership lists. Non-displayed variables are unrestricted. -/
def Valid (w : Assignment V X) : Prop :=
  (∀ k i, (L k).Domain (node k i).1 (w (node k i).1 (node k i).2)) ∧
  (∀ k, Function.Injective (networkPos (L k) (node k) w)) ∧
  ∀ c ∈ cs, c.Holds w

abbrev Comparison (B : K → Type v) := Sigma (fun k => B k × B k)

def holds (w : Assignment V X) (c : Comparison B) : Prop :=
  networkPos (L c.1) (node c.1) w c.2.1 < networkPos (L c.1) (node c.1) w c.2.2

/-- An added comparison uses the exact fine-colour list, rather than a
    relation on a hypothetical quotient. -/
def comparisonList (c : Comparison B) : BinaryConstraint A V :=
  ⟨(node c.1 c.2.1).1,(node c.1 c.2.2).1,(node c.1 c.2.1).2,(node c.1 c.2.2).2,
    (L c.1).lessList (node c.1 c.2.1).1 (node c.1 c.2.2).1⟩

theorem comparison_iff {w : Assignment V X} (hw : Valid L node cs w) (c : Comparison B) :
    (comparisonList L node c).Holds w ↔ holds L node w c :=
  ((L c.1).reads _ _ _ _ (hw.1 _ _) (hw.1 _ _)).symm

theorem append_iff (w : Assignment V X) (ds : List (Comparison B)) :
    Valid L node (cs ++ ds.map (comparisonList L node)) w ↔
    Valid L node cs w ∧ ∀ d ∈ ds, holds L node w d := by
  constructor
  · intro h
    have hw : Valid L node cs w := ⟨h.1,h.2.1,fun c hc => h.2.2 c (List.mem_append_left _ hc)⟩
    exact ⟨hw,fun d hd => (comparison_iff L node cs hw d).mp
      (h.2.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨d,hd,rfl⟩)))⟩
  · rintro ⟨hw,hd⟩
    refine ⟨hw.1,hw.2.1,?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hw.2.2 c hc
    · obtain ⟨d,hm,rfl⟩ := List.mem_map.mp hc
      exact (comparison_iff L node cs hw d).mpr (hd d hm)

/-- All naming frames can be pinned simultaneously by one real operation. -/
def familyFrame : Assignment (fun t => Sigma (fun k => J k t)) X := fun t p => g p.1 t p.2

theorem familyFrame_finite [Finite K] (hJ : ∀ k, FiniteFamily (J k)) :
    FiniteFamily (fun t => Sigma (fun k => J k t)) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let js (k : K) := Classical.choose (hJ k)
  refine ⟨Finset.univ.toList.flatMap (fun k => (js k).map (fun p => ⟨p.1,k,p.2⟩)),?_⟩
  rintro ⟨t,k,j⟩
  exact List.mem_flatMap.mpr ⟨k,by simp,List.mem_map.mpr ⟨⟨t,j⟩,Classical.choose_spec (hJ k) _,rfl⟩⟩

theorem family_pins {n : Nat} {f : Operation X n} (hp : Pins (familyFrame (g := g)) f) (k : K) : Pins (g k) f :=
  fun t j => hp t ⟨k,j⟩

/-- Validity is preserved by every list polymorphism fixing the joint
    naming frame. Both signs of disequality use the original palette. -/
theorem valid_closed {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (hp : Pins (familyFrame (g := g)) f) (ws : Fin n → Assignment V X)
    (hw : ∀ r, Valid L node cs (ws r)) : Valid L node cs (evaluate (columns ws) f) := by
  let z := evaluate (columns ws) f
  have hd (k : K) (i : B k) : (L k).Domain (node k i).1 (z (node k i).1 (node k i).2) := by
    intro t j
    have h := (listPreserving_iff f).mp hf t (node k i).1 ((L k).domainList t (node k i).1 j)
      (fun _ => g k t j) (fun r => ws r (node k i).1 (node k i).2) (fun r => (hw r).1 k i t j)
    have hpin : f t (fun _ => g k t j) = g k t j := family_pins hp k t j
    rw [hpin] at h
    exact h
  refine ⟨hd,?_,?_⟩
  · intro k i j he
    by_contra hn
    have h := (listPreserving_iff f).mp hf (node k i).1 (node k j).1
      ((L k).differentList (node k i).1 (node k j).1)
      (fun r => ws r (node k i).1 (node k i).2) (fun r => ws r (node k j).1 (node k j).2)
      (fun r => ((L k).different_iff ((hw r).1 k i) ((hw r).1 k j)).mpr
        (fun h => hn ((hw r).2.1 k h)))
    exact (((L k).different_iff (hd k i) (hd k j)).mp h) he
  · intro c hc
    exact (listPreserving_iff f).mp hf c.s c.t c.allowed _ _ (fun r => (hw r).2.2 c hc)

variable [Finite K] [∀ k, Finite (B k)]
variable [∀ k, DenselyOrdered (Q k)] [∀ k, NoMinOrder (Q k)] [∀ k, NoMaxOrder (Q k)]
variable [∀ k, Nonempty (Q k)]
variable (ref : K → S) (P : ∀ k, Geometry (L k) (ref k))
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)

include P hn hh in
/-- Move a selected factor, fixing the actual real points of all other
    displays and applying the same automorphism to the entire network. -/
theorem factor_place (hsep : ∀ k l, k ≠ l → ∀ t x, (L l).Domain t x → ¬ (L k).Domain t x)
    (k : K) (w : Assignment V X) (hw : Valid L node cs w)
    (lo hi : B k → Q k) (hint : ∀ i, lo i < hi i)
    (hord : ∀ i j, networkPos (L k) (node k) w i < networkPos (L k) (node k) w j → hi i ≤ lo j) :
    ∃ z, Valid L node cs z ∧
      (∀ c, holds L node z c ↔ holds L node w c) ∧
      (∀ l, l ≠ k → ∀ i, networkPos (L l) (node l) z i = networkPos (L l) (node l) w i) ∧
      ∀ i, lo i < networkPos (L k) (node k) z i ∧ networkPos (L k) (node k) z i < hi i := by
  classical
  let I := {i : Sigma B // i.1 ≠ k}
  let typ (i : I) := (node i.val.1 i.val.2).1
  let e : Assignment (Slot typ) X := pack typ (fun i => w (node i.val.1 i.val.2).1 (node i.val.1 i.val.2).2)
  have he (t : S) (j : Slot typ t) : ¬ (L k).Domain t (e t j) := by
    obtain ⟨i,hi⟩ := j
    subst t
    exact hsep k i.val.1 (Ne.symm i.property) _ _ (hw.1 _ _)
  obtain ⟨b,hb,hplaced⟩ := place_over_exterior (L k) e (slot_finite typ) (P k).link hn hh
    (P k).triangles (P k).colour (P k).forward (P k).menu (P k).dense
    (fun i => (node k i).1) (fun i => w (node k i).1 (node k i).2) id
    (networkPos (L k) (node k) w) lo hi (hw.1 k) (fun _ => rfl) (hw.2.1 k) hint hord he
  let z : Assignment V X := fun t x => b.forward t (w t x)
  have hdom (l : K) (i : B l) : (L l).Domain (node l i).1 (z (node l i).1 (node l i).2) := by
    by_cases h : l = k
    · subst l
      exact (hplaced i).1
    · have hfix : b.forward (node l i).1 (w (node l i).1 (node l i).2) = w (node l i).1 (node l i).2 :=
        hb (node l i).1 (slot typ ⟨⟨l,i⟩,h⟩)
      change (L l).Domain (node l i).1 (b.forward _ _)
      rw [hfix]
      exact hw.1 l i
  have hc (l : K) (i j : B l) :
      networkPos (L l) (node l) z i < networkPos (L l) (node l) z j ↔
      networkPos (L l) (node l) w i < networkPos (L l) (node l) w j := by
    change (L l).value _ (b.forward _ _) < (L l).value _ (b.forward _ _) ↔ _
    rw [(L l).reads _ _ _ _ (hdom l i) (hdom l j),b.preserves,← (L l).reads _ _ _ _ (hw.1 l i) (hw.1 l j)]
    rfl
  refine ⟨z,⟨hdom,?_,?_⟩,fun c => hc c.1 c.2.1 c.2.2,?_,fun i => (hplaced i).2⟩
  · intro l i j h
    apply hw.2.1 l
    exact le_antisymm (le_of_not_gt (fun hn => (lt_irrefl _) (h ▸ (hc l j i).mpr hn)))
      (le_of_not_gt (fun hn => (lt_irrefl _) (h ▸ (hc l i j).mpr hn)))
  · intro c hm
    change c.allowed (A.colour _ _ (b.forward _ _) (b.forward _ _))
    rw [b.preserves]
    exact hw.2.2 c hm
  · intro l hl i
    exact congrArg ((L l).value (node l i).1) (hb (node l i).1 (slot typ ⟨⟨l,i⟩,hl⟩))

include P hn hh in
/-- Macro-interval placement while keeping all original strict comparisons
    of every other factor. -/
theorem factor_macro (hsep : ∀ k l, k ≠ l → ∀ t x, (L l).Domain t x → ¬ (L k).Domain t x)
    (k : K) (w : Assignment V X) (hw : Valid L node cs w)
    (lo hi : B k → Q k) (hint : ∀ i, lo i < hi i)
    (hord : ∀ i j, networkPos (L k) (node k) w i < networkPos (L k) (node k) w j → hi i ≤ hi j) :
    ∃ z, Valid L node cs z ∧ (∀ c, holds L node z c ↔ holds L node w c) ∧
      (∀ l, l ≠ k → ∀ i, networkPos (L l) (node l) z i = networkPos (L l) (node l) w i) ∧
      ∀ i, lo i < networkPos (L k) (node k) z i ∧ networkPos (L k) (node k) z i < hi i := by
  let T : DisplayTest (B k) (Q k) (Assignment V X) := {
    valid := fun z => Valid L node cs z ∧ (∀ c, holds L node z c ↔ holds L node w c) ∧
      ∀ l, l ≠ k → ∀ i, networkPos (L l) (node l) z i = networkPos (L l) (node l) w i
    pos := networkPos (L k) (node k)
    distinct := fun _ h => h.1.2.1 k
    place := by
      intro z hz lo hi hint hord
      obtain ⟨a,ha,hc,hfix,hp⟩ := factor_place L node cs ref P hn hh hsep k z hz.1 lo hi hint hord
      exact ⟨a,⟨ha,fun c => (hc c).trans (hz.2.1 c),fun l hl i => (hfix l hl i).trans (hz.2.2 l hl i)⟩,hp⟩ }
  obtain ⟨z,hz,hp⟩ := T.macro_place w ⟨hw,fun _ => Iff.rfl,fun _ _ _ => rfl⟩ lo hi hint hord
  exact ⟨z,hz.1,hz.2.1,hz.2.2,hp⟩

include P hn hh in
/-- The guarded comparison x<a, b<y is attainable over arbitrary a,b:
    for a<b it requires the comparison, and for b<a it imposes no order
    constraint. All other factors retain their positions. -/
theorem guard_place (hsep : ∀ k l, k ≠ l → ∀ t x, (L l).Domain t x → ¬ (L k).Domain t x)
    (k : K) (i j : B k) (w : Assignment V X) (hw : Valid L node cs w)
    (a b : Q k) (hab : a ≠ b) (hcomp : a < b → holds L node w ⟨k,i,j⟩) :
    ∃ z, Valid L node cs z ∧ (∀ c, holds L node z c ↔ holds L node w c) ∧
      (∀ l, l ≠ k → ∀ t, networkPos (L l) (node l) z t = networkPos (L l) (node l) w t) ∧
      networkPos (L k) (node k) z i < a ∧ b < networkPos (L k) (node k) z j := by
  classical
  rcases lt_or_gt_of_ne hab with hab | hba
  · obtain ⟨l,hl⟩ := exists_lt a
    obtain ⟨r,hr⟩ := exists_gt b
    let pos := networkPos (L k) (node k) w
    let lo (t : B k) := if pos t ≤ pos i then l else b
    let hi (t : B k) := if pos t ≤ pos i then a else r
    have hne (t : B k) : lo t < hi t := by
      by_cases h : pos t ≤ pos i <;> simp [lo,hi,h,hl,hr]
    have hm (t u : B k) (h : pos t < pos u) : hi t ≤ hi u := by
      by_cases hu : pos u ≤ pos i
      · have ht := le_trans (le_of_lt h) hu
        simp [hi,ht,hu]
      · by_cases ht : pos t ≤ pos i
        · simpa [hi,ht,hu] using le_of_lt (lt_trans hab hr)
        · simp [hi,ht,hu]
    obtain ⟨z,hz,horder,hfix,hp⟩ := factor_macro L node cs ref P hn hh hsep k w hw lo hi hne hm
    have hij : pos i < pos j := hcomp hab
    exact ⟨z,hz,horder,hfix,by simpa [hi] using (hp i).2,
      by simpa [lo,not_le_of_gt hij] using (hp j).1⟩
  · obtain ⟨z,hz,horder,hfix,hp⟩ := factor_macro L node cs ref P hn hh hsep k w hw
      (fun _ => b) (fun _ => a) (fun _ => hba) (fun _ _ _ => le_rfl)
    exact ⟨z,hz,horder,hfix,(hp i).2,(hp j).1⟩

/-- The actual two guards of a network. Terminal values are not new
    constants: they are arbitrary values in the two ordered components. -/
def Guard (c d : Comparison B) (a b : Q c.1) (p q : Q d.1) : Prop :=
  ∃ w, Valid L node cs w ∧
    networkPos (L c.1) (node c.1) w c.2.1 < a ∧ b < networkPos (L c.1) (node c.1) w c.2.2 ∧
    networkPos (L d.1) (node d.1) w d.2.1 < p ∧ q < networkPos (L d.1) (node d.1) w d.2.2

include P hn hh in
/-- Two separately feasible but incompatible comparisons yield exactly
    a forbidden corner over every choice of distinct terminal values. -/
theorem guard_iff (hsep : ∀ k l, k ≠ l → ∀ t x, (L l).Domain t x → ¬ (L k).Domain t x)
    (c d : Comparison B) (hne : c.1 ≠ d.1)
    (hc : ∃ w, Valid L node cs w ∧ holds L node w c)
    (hd : ∃ w, Valid L node cs w ∧ holds L node w d)
    (hbad : ∀ w, Valid L node cs w → holds L node w c → ¬ holds L node w d)
    (a b : Q c.1) (p q : Q d.1) (hab : a ≠ b) (hpq : p ≠ q) :
    Guard L node cs c d a b p q ↔ ¬ (a < b ∧ p < q) := by
  constructor
  · rintro ⟨w,hw,h1,h2,h3,h4⟩ ⟨h5,h6⟩
    exact hbad w hw (lt_trans h1 (lt_trans h5 h2)) (lt_trans h3 (lt_trans h6 h4))
  · intro h
    have hw : ∃ w, Valid L node cs w ∧ (a < b → holds L node w c) ∧ (p < q → holds L node w d) := by
      by_cases h₁ : a < b
      · obtain ⟨w,hw,hc⟩ := hc
        exact ⟨w,hw,fun _ => hc,fun h₂ => (h ⟨h₁,h₂⟩).elim⟩
      · obtain ⟨w,hw,hd⟩ := hd
        exact ⟨w,hw,fun h₂ => (h₁ h₂).elim,fun _ => hd⟩
    obtain ⟨w,hw,hc,hd⟩ := hw
    obtain ⟨z,hz,hcmp,_,h1,h2⟩ := guard_place L node cs ref P hn hh hsep c.1 c.2.1 c.2.2 w hw a b hab hc
    obtain ⟨u,hu,_,hfix,h3,h4⟩ := guard_place L node cs ref P hn hh hsep d.1 d.2.1 d.2.2 z hz p q hpq
      (fun h => (hcmp d).mpr (hd h))
    exact ⟨u,hu,by rw [hfix c.1 hne]; exact h1,by rw [hfix c.1 hne]; exact h2,h3,h4⟩

omit [Finite K] [∀ k, Finite (B k)] [∀ k, DenselyOrdered (Q k)] [∀ k, NoMinOrder (Q k)] [∀ k, NoMaxOrder (Q k)] [∀ k, Nonempty (Q k)] in
/-- The guarded relation is preserved by real list polymorphisms pinned
    on all parent naming frames. -/
theorem guard_closed {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (hp : Pins (familyFrame (g := g)) f) (c d : Comparison B)
    (a b : Fin n → ((L c.1).reference (ref c.1) (P c.1).dense).Point)
    (p q : Fin n → ((L d.1).reference (ref d.1) (P d.1).dense).Point)
    (h : ∀ i, Guard L node cs c d ((L c.1).value (ref c.1) (a i).val)
      ((L c.1).value (ref c.1) (b i).val) ((L d.1).value (ref d.1) (p i).val)
      ((L d.1).value (ref d.1) (q i).val)) :
    Guard L node cs c d ((L c.1).value (ref c.1) (f (ref c.1) (fun i => (a i).val)))
      ((L c.1).value (ref c.1) (f (ref c.1) (fun i => (b i).val)))
      ((L d.1).value (ref d.1) (f (ref d.1) (fun i => (p i).val)))
      ((L d.1).value (ref d.1) (f (ref d.1) (fun i => (q i).val))) := by
  classical
  let ws (i : Fin n) := Classical.choose (h i)
  have spec (i : Fin n) := Classical.choose_spec (h i)
  let z := evaluate (columns ws) f
  have hz := valid_closed L node cs hf hp ws (fun i => (spec i).1)
  have right (k : K) (j : B k) (ts : Fin n → ((L k).reference (ref k) (P k).dense).Point)
      (ht : ∀ i, networkPos (L k) (node k) (ws i) j < (L k).value (ref k) (ts i).val) :
      networkPos (L k) (node k) z j < (L k).value (ref k) (f (ref k) (fun i => (ts i).val)) := by
    apply ((L k).reads _ _ _ _ (hz.1 k j)
      (((L k).reference (ref k) (P k).dense).domain_closed hf (family_pins hp k) ts)).mpr
    exact (listPreserving_iff f).mp hf _ _ _ _ _ (fun i =>
      ((L k).reads _ _ _ _ ((spec i).1.1 k j) (ts i).property).mp (ht i))
  have left (k : K) (j : B k) (ts : Fin n → ((L k).reference (ref k) (P k).dense).Point)
      (ht : ∀ i, (L k).value (ref k) (ts i).val < networkPos (L k) (node k) (ws i) j) :
      (L k).value (ref k) (f (ref k) (fun i => (ts i).val)) < networkPos (L k) (node k) z j := by
    apply ((L k).reads _ _ _ _
      (((L k).reference (ref k) (P k).dense).domain_closed hf (family_pins hp k) ts) (hz.1 k j)).mpr
    exact (listPreserving_iff f).mp hf _ _ _ _ _ (fun i =>
      ((L k).reads _ _ _ _ (ts i).property ((spec i).1.1 k j)).mp (ht i))
  exact ⟨z,hz,right c.1 c.2.1 a (fun i => (spec i).2.1),
    left c.1 c.2.2 b (fun i => (spec i).2.2.1),
    right d.1 d.2.1 p (fun i => (spec i).2.2.2.1),
    left d.1 d.2.2 q (fun i => (spec i).2.2.2.2)⟩

end Network

section Pairs
variable {J : S → Type v} {g : Assignment J X} {s : S} {α : Type a} [LinearOrder α]
variable (R : Reference A g s α)

/-- The code uses two real reference representatives at distinct values. -/
structure Pair where
  first : R.Point
  second : R.Point
  ne : R.val first ≠ R.val second

namespace Pair
variable {R}

def bit (p : Pair R) : Bool := decide (R.val p.first < R.val p.second)

def swap (p : Pair R) : Pair R := ⟨p.second,p.first,Ne.symm p.ne⟩

theorem swap_bit (p : Pair R) : p.swap.bit = !p.bit := by
  rcases lt_or_gt_of_ne p.ne with h | h
  · simp [bit,swap,h,not_lt_of_ge (le_of_lt h)]
  · simp [bit,swap,h,not_lt_of_ge (le_of_lt h)]

def op {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (hp : Pins g f)
    (ps : Fin n → Pair R) : Pair R := by
  refine ⟨R.op f hf hp (fun i => (ps i).first), R.op f hf hp (fun i => (ps i).second),?_⟩
  let dl (c : A.Colour s s) := R.lessList c ∨ R.lessList (A.converse s s c)
  have hdl (x y : R.Point) : dl (A.colour s s x.val y.val) ↔ R.val x ≠ R.val y := by
    unfold dl
    rw [← A.colour_converse,← R.reads _ _ x.property y.property,← R.reads _ _ y.property x.property]
    exact ⟨fun h => h.elim ne_of_lt ne_of_gt,lt_or_gt_of_ne⟩
  exact (hdl _ _).mp ((listPreserving_iff f).mp hf s s dl _ _ (fun i => (hdl _ _).mpr (ps i).ne))

theorem op_swap {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (hp : Pins g f)
    (ps : Fin n → Pair R) : op hf hp (fun i => (ps i).swap) = (op hf hp ps).swap := rfl

end Pair

/-- A comparison bit is realizable with either value in a dense fibre. -/
theorem pair_onto [NoMaxOrder α] [Nonempty α] (b : Bool) : ∃ p : Pair R, p.bit = b := by
  obtain ⟨x,hx⟩ := R.point_above (Classical.choice (inferInstance : Nonempty α))
  obtain ⟨y,hy⟩ := R.point_above (R.val x)
  let p : Pair R := ⟨x,y,ne_of_lt hy⟩
  have hp : p.bit = true := by simp [p,Pair.bit,hy]
  cases b
  · exact ⟨p.swap,by rw [Pair.swap_bit,hp]; rfl⟩
  · exact ⟨p,hp⟩

/-- The order on the two reference representatives reads the two bits
    of the guard without identifying or naming the representatives. -/
theorem pair_bit_true (p : Pair R) : p.bit = true ↔ R.val p.first < R.val p.second := by
  simp [Pair.bit]

theorem pair_bit_false (p : Pair R) : p.bit = false ↔ R.val p.second < R.val p.first := by
  change p.bit = false ↔ R.val p.swap.first < R.val p.swap.second
  rw [← pair_bit_true R p.swap,Pair.swap_bit]
  cases p.bit <;> decide

abbrev PairSlots (s : S) := BooleanCode.Copies (RefSlot.{0,v} s) 2

def pairEntry (t : Assignment (PairSlots s) X) (i : Fin 2) : X s := entry (BooleanCode.component t i)

def pairEncode (p : Pair R) : Assignment (PairSlots s) X := fun t i =>
  unaryAssignment (if i.1 = 0 then p.first.val else p.second.val) t i.2

@[simp] theorem pairEntry_zero (p : Pair R) : pairEntry (pairEncode R p) 0 = p.first.val := by
  simp [pairEntry,pairEncode,BooleanCode.component,entry,unaryAssignment]

@[simp] theorem pairEntry_one (p : Pair R) : pairEntry (pairEncode R p) 1 = p.second.val := by
  simp [pairEntry,pairEncode,BooleanCode.component,entry,unaryAssignment]

/-- The original comparison pairs are a Boolean code on real tuples. -/
def pairCode [NoMaxOrder α] [Nonempty α] : BooleanCode X (PairSlots s) where
  domain t := R.Domain (pairEntry t 0) ∧ R.Domain (pairEntry t 1) ∧
    R.value (pairEntry t 0) ≠ R.value (pairEntry t 1)
  bit t := decide (R.value (pairEntry t 0) < R.value (pairEntry t 1))
  onto b := by
    obtain ⟨p,hp⟩ := pair_onto R b
    exact ⟨pairEncode R p,by simp [p.first.property,p.second.property,p.ne],by simpa [Pair.bit] using hp⟩

variable [NoMaxOrder α] [Nonempty α]

def codePair (t : Assignment (PairSlots s) X) (h : (pairCode R).domain t) : Pair R :=
  ⟨⟨pairEntry t 0,h.1⟩,⟨pairEntry t 1,h.2.1⟩,h.2.2⟩

theorem codePair_bit (t : Assignment (PairSlots s) X) (h : (pairCode R).domain t) :
    (codePair R t h).bit = (pairCode R).bit t := rfl

theorem pairCode_invariant (a : Relabelling A) (ha : ∀ t j, a.forward t (g t j) = g t j)
    (t : Assignment (PairSlots s) X) (ht : (pairCode R).domain t) :
    (pairCode R).domain (fun s i => a.forward s (t s i)) ∧
    (pairCode R).bit (fun s i => a.forward s (t s i)) = (pairCode R).bit t := by
  let p := codePair R t ht
  have h := R.lt_relabel a ha p.first p.second
  have h' := R.lt_relabel a ha p.second p.first
  refine ⟨⟨(R.relabel a ha p.first).property,(R.relabel a ha p.second).property,?_⟩,?_⟩
  · change R.val (R.relabel a ha p.first) ≠ R.val (R.relabel a ha p.second)
    exact (lt_or_gt_of_ne p.ne).elim (fun h₀ => ne_of_lt (h.mpr h₀)) (fun h₀ => ne_of_gt (h'.mpr h₀))
  · change decide (R.val (R.relabel a ha p.first) < R.val (R.relabel a ha p.second)) = decide (R.val p.first < R.val p.second)
    by_cases h₀ : R.val p.first < R.val p.second
    · simp [h₀,h.mpr h₀]
    · exact (decide_eq_false (fun h₁ => h₀ (h.mp h₁))).trans (decide_eq_false h₀).symm

/-- Evaluation of the real code is exactly coordinatewise evaluation of
    the two representatives, including preservation of their disequality. -/
theorem pairCode_eval {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (hp : Pins g f)
    (ts : Fin n → Assignment (PairSlots s) X) (ht : ∀ r, (pairCode R).domain (ts r)) :
    (pairCode R).domain (evaluate (columns ts) f) ∧
    (pairCode R).bit (evaluate (columns ts) f) = (Pair.op hf hp (fun r => codePair R (ts r) (ht r))).bit := by
  let q := Pair.op hf hp (fun r => codePair R (ts r) (ht r))
  exact ⟨⟨q.first.property,q.second.property,q.ne⟩,rfl⟩

end Pairs

section Cycles
variable {J : S → Type v} {g : Assignment J X} {s : S} {α : Type a} [LinearOrder α]
variable (R : Reference A g s α)

def Cycle (ps : Fin 3 → Pair R) : Prop :=
  (ps 0).second = (ps 1).first ∧ (ps 1).second = (ps 2).first ∧ (ps 2).second = (ps 0).first

theorem cycle_nae (ps : Fin 3 → Pair R) (h : Cycle R ps) : BooleanCode.NotAllEqual (fun i => (ps i).bit) := by
  by_contra hn
  have he (i j : Fin 3) : (ps i).bit = (ps j).bit := by
    by_contra hne
    exact hn ⟨i,j,hne⟩
  cases hb : (ps 0).bit
  · have h0 := (pair_bit_false R (ps 0)).mp hb
    have h1 := (pair_bit_false R (ps 1)).mp ((he 1 0).trans hb)
    have h2 := (pair_bit_false R (ps 2)).mp ((he 2 0).trans hb)
    rw [h.1] at h0
    rw [h.2.1] at h1
    rw [h.2.2] at h2
    exact (lt_irrefl _) (lt_trans h2 (lt_trans h1 h0))
  · have h0 := (pair_bit_true R (ps 0)).mp hb
    have h1 := (pair_bit_true R (ps 1)).mp ((he 1 0).trans hb)
    have h2 := (pair_bit_true R (ps 2)).mp ((he 2 0).trans hb)
    rw [h.1] at h0
    rw [h.2.1] at h1
    rw [h.2.2] at h2
    exact (lt_irrefl _) (lt_trans h0 (lt_trans h1 h2))

theorem cycle_closed {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (hp : Pins g f)
    (ps : Fin n → Fin 3 → Pair R) (h : ∀ r, Cycle R (ps r)) :
    Cycle R (fun i => Pair.op hf hp (fun r => ps r i)) := by
  refine ⟨?_,?_,?_⟩
  · exact congrArg (R.op f hf hp) (funext fun r => (h r).1)
  · exact congrArg (R.op f hf hp) (funext fun r => (h r).2.1)
  · exact congrArg (R.op f hf hp) (funext fun r => (h r).2.2)

/-- All six nonconstant Boolean patterns are cyclic comparisons of three
    distinct actual reference values. -/
theorem cycle_realize [NoMaxOrder α] [Nonempty α] (b : Fin 3 → Bool) (hb : BooleanCode.NotAllEqual b) :
    ∃ ps : Fin 3 → Pair R, Cycle R ps ∧ ∀ i, (ps i).bit = b i := by
  obtain ⟨x,_⟩ := R.point_above (Classical.choice (inferInstance : Nonempty α))
  obtain ⟨y,hxy⟩ := R.point_above (R.val x)
  obtain ⟨z,hyz⟩ := R.point_above (R.val y)
  have hxz := lt_trans hxy hyz
  have build (p q r : R.Point) (hpq : R.val p ≠ R.val q) (hqr : R.val q ≠ R.val r) (hrp : R.val r ≠ R.val p)
      (h0 : decide (R.val p < R.val q) = b 0) (h1 : decide (R.val q < R.val r) = b 1)
      (h2 : decide (R.val r < R.val p) = b 2) : ∃ ps : Fin 3 → Pair R, Cycle R ps ∧ ∀ i, (ps i).bit = b i := by
    let ps : Fin 3 → Pair R := fun i => if i = 0 then ⟨p,q,hpq⟩ else if i = 1 then ⟨q,r,hqr⟩ else ⟨r,p,hrp⟩
    refine ⟨ps,by simp [Cycle,ps],?_⟩
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · simpa [ps,Pair.bit] using h0
    · simpa [ps,Pair.bit] using h1
    · simpa [ps,Pair.bit] using h2
  have neqall (c : Bool) (h0 : b 0 = c) (h1 : b 1 = c) (h2 : b 2 = c) : False := by
    obtain ⟨i,j,hij⟩ := hb
    have all (i : Fin 3) : b i = c := by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl | rfl <;> assumption
    exact hij ((all i).trans (all j).symm)
  cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2
  · exact (neqall false h0 h1 h2).elim
  · exact build z y x (ne_of_gt hyz) (ne_of_gt hxy) (ne_of_lt hxz)
      (by simp [h0,not_lt_of_ge (le_of_lt hyz)]) (by simp [h1,not_lt_of_ge (le_of_lt hxy)]) (by simp [h2,hxz])
  · exact build y x z (ne_of_gt hxy) (ne_of_lt hxz) (ne_of_gt hyz)
      (by simp [h0,not_lt_of_ge (le_of_lt hxy)]) (by simp [h1,hxz]) (by simp [h2,not_lt_of_ge (le_of_lt hyz)])
  · exact build z x y (ne_of_gt hxz) (ne_of_lt hxy) (ne_of_lt hyz)
      (by simp [h0,not_lt_of_ge (le_of_lt hxz)]) (by simp [h1,hxy]) (by simp [h2,hyz])
  · exact build x z y (ne_of_lt hxz) (ne_of_gt hyz) (ne_of_gt hxy)
      (by simp [h0,hxz]) (by simp [h1,not_lt_of_ge (le_of_lt hyz)]) (by simp [h2,not_lt_of_ge (le_of_lt hxy)])
  · exact build y z x (ne_of_lt hyz) (ne_of_gt hxz) (ne_of_lt hxy)
      (by simp [h0,hyz]) (by simp [h1,not_lt_of_ge (le_of_lt hxz)]) (by simp [h2,hxy])
  · exact build x y z (ne_of_lt hxy) (ne_of_lt hyz) (ne_of_gt hxz)
      (by simp [h0,hxy]) (by simp [h1,hyz]) (by simp [h2,not_lt_of_ge (le_of_lt hxz)])
  · exact (neqall true h0 h1 h2).elim

end Cycles
section BitCopy
variable {J J' : S → Type v} {g : Assignment J X} {g' : Assignment J' X}
variable {s t : S} {α β : Type a} [LinearOrder α] [LinearOrder β]
variable {R : Reference A g s α} {T : Reference A g' t β}

/-- A forbidden positive corner, applied twice with swapped terminal
    pairs, copies comparison bits under the same ambient operation. -/
theorem copy_bits {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (hp : Pins g f) (hq : Pins g' f)
    (forbid : ∀ (ps : Fin n → Pair R) (qs : Fin n → Pair T),
      (∀ r, ¬ ((ps r).bit = true ∧ (qs r).bit = true)) →
      ¬ ((Pair.op hf hp ps).bit = true ∧ (Pair.op hf hq qs).bit = true))
    (ps : Fin n → Pair R) (qs : Fin n → Pair T) (he : ∀ r, (ps r).bit = (qs r).bit) :
    (Pair.op hf hp ps).bit = (Pair.op hf hq qs).bit := by
  have h₁ := forbid ps (fun r => (qs r).swap) (fun r => by rw [Pair.swap_bit,he r]; cases (qs r).bit <;> decide)
  have h₂ := forbid (fun r => (ps r).swap) qs (fun r => by rw [Pair.swap_bit,he r]; cases (qs r).bit <;> decide)
  rw [Pair.op_swap,Pair.swap_bit] at h₁ h₂
  cases hP : (Pair.op hf hp ps).bit <;> cases hQ : (Pair.op hf hq qs).bit <;> simp_all

variable [NoMaxOrder α] [Nonempty α] [NoMaxOrder β] [Nonempty β]

/-- Copy the three bits to the three cyclic comparisons in the second
    reference image. Their outputs are again a cycle on distinct values,
    so the original code preserves NAE. -/
theorem copied_nae {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (hp : Pins g f) (hq : Pins g' f)
    (copy : ∀ (ps : Fin n → Pair R) (qs : Fin n → Pair T), (∀ r, (ps r).bit = (qs r).bit) →
      (Pair.op hf hp ps).bit = (Pair.op hf hq qs).bit) : PreservesRelation f (pairCode R).NAERelation := by
  classical
  intro ts hts
  let p (r : Fin n) (i : Fin 3) := codePair R (BooleanCode.component (ts r) i) ((hts r).1 i)
  have hc (r : Fin n) : ∃ qs : Fin 3 → Pair T, Cycle T qs ∧ ∀ i, (qs i).bit = (p r i).bit :=
    cycle_realize T _ ((hts r).2)
  let q (r : Fin n) := Classical.choose (hc r)
  have hq' (r : Fin n) := Classical.choose_spec (hc r)
  have he (i : Fin 3) := pairCode_eval R hf hp (fun r => BooleanCode.component (ts r) i) (fun r => (hts r).1 i)
  refine ⟨fun i => (he i).1,?_⟩
  have hnae := cycle_nae T _ (cycle_closed T hf hq q (fun r => (hq' r).1))
  obtain ⟨i,j,hij⟩ := hnae
  refine ⟨i,j,?_⟩
  change (pairCode R).bit (evaluate (columns (fun r => BooleanCode.component (ts r) i)) f) ≠
    (pairCode R).bit (evaluate (columns (fun r => BooleanCode.component (ts r) j)) f)
  rw [(he i).2,(he j).2,copy (fun r => p r i) (fun r => q r i) (fun r => ((hq' r).2 i).symm),
    copy (fun r => p r j) (fun r => q r j) (fun r => ((hq' r).2 j).symm)]
  exact hij

end BitCopy

section Product
variable {K : Type v} {B : K → Type v} {V : S → Type v}
variable {J : K → S → Type v} {g : ∀ k, Assignment (J k) X}
variable {Q : K → Type a} [∀ k, LinearOrder (Q k)]
variable [Finite K] [∀ k, Finite (B k)]
variable [∀ k, DenselyOrdered (Q k)] [∀ k, NoMinOrder (Q k)] [∀ k, NoMaxOrder (Q k)] [∀ k, Nonempty (Q k)]
variable (L : ∀ k, LocalOrder A (g k) (Q k)) (node : ∀ k, B k → Sigma V)
variable (ref : K → S) (P : ∀ k, Geometry (L k) (ref k))
variable [Countable S] [∀ t, Countable (X t)] [∀ t r, Finite (A.Colour t r)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
include P hn hh

/-- A forbidden comparison corner in a genuine real network yields the
    actual pp-NAE obstruction; no product rule is a hypothesis. -/
theorem corner_obstruction (hJ : ∀ k, FiniteFamily (J k))
    (hsep : ∀ k l, k ≠ l → ∀ t x, (L l).Domain t x → ¬ (L k).Domain t x)
    (cs : List (BinaryConstraint A V)) (c d : Comparison B) (hne : c.1 ≠ d.1)
    (hc : ∃ w, Valid L node cs w ∧ holds L node w c)
    (hd : ∃ w, Valid L node cs w ∧ holds L node w d)
    (hbad : ∀ w, Valid L node cs w → holds L node w c → ¬ holds L node w d) :
    CoordinateCharts.Coordinate.HasNAEObstruction A := by
  let R := (L c.1).reference (ref c.1) (P c.1).dense
  let T := (L d.1).reference (ref d.1) (P d.1).dense
  let frame := familyFrame (g := g)
  have hframe := familyFrame_finite hJ
  have hslots : FiniteFamily (PairSlots (ref c.1)) := BooleanCode.copies_finite (refSlot_finite _) 2
  refine ⟨_,_,frame,hframe,hslots,pairCode R,?_⟩
  apply finite_power_definition frame hframe (BooleanCode.copies_finite hslots 3) hh
    (relocates_of_homogeneous hh) (pairCode R).NAERelation
    ((pairCode R).nae_invariant frame (fun a ha => pairCode_invariant R a (fun t j => ha t ⟨c.1,j⟩)))
    (pairCode R).nae_nonempty
  intro n _ f hp hf
  have hpR : Pins (g c.1) f := family_pins hp c.1
  have hpT : Pins (g d.1) f := family_pins hp d.1
  apply copied_nae (R := R) (T := T) hf hpR hpT
  apply copy_bits hf hpR hpT
  intro ps qs h
  have inGuard (r : Fin n) : Guard L node cs c d (R.val (ps r).first) (R.val (ps r).second)
      (T.val (qs r).first) (T.val (qs r).second) := by
    apply (guard_iff L node cs ref P hn hh hsep c d hne hc hd hbad _ _ _ _ (ps r).ne (qs r).ne).mpr
    rintro ⟨h₁,h₂⟩
    exact h r ⟨(pair_bit_true R _).mpr h₁,(pair_bit_true T _).mpr h₂⟩
  have hout := guard_closed L node cs ref P hf hp c d (fun r => (ps r).first) (fun r => (ps r).second)
    (fun r => (qs r).first) (fun r => (qs r).second) inGuard
  have hno := (guard_iff L node cs ref P hn hh hsep c d hne hc hd hbad _ _ _ _
    (Pair.op hf hpR ps).ne (Pair.op hf hpT qs).ne).mp hout
  rintro ⟨h₁,h₂⟩
  exact hno ⟨(pair_bit_true R _).mp h₁,(pair_bit_true T _).mp h₂⟩

/-- Nonhardness excludes the separately feasible but incompatible corner
    in any of the actual networks, including networks with extra lists. -/
theorem two_feasible [Finite S] [DecidableEq S]
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hJ : ∀ k, FiniteFamily (J k))
    (hsep : ∀ k l, k ≠ l → ∀ t x, (L l).Domain t x → ¬ (L k).Domain t x)
    (cs : List (BinaryConstraint A V)) (c d : Comparison B) (hne : c.1 ≠ d.1)
    (hc : ∃ w, Valid L node cs w ∧ holds L node w c)
    (hd : ∃ w, Valid L node cs w ∧ holds L node w d) :
    ∃ w, Valid L node cs w ∧ holds L node w c ∧ holds L node w d := by
  by_contra hb
  exact StandardNonhard.no_nae hno (fun _ => relocates_of_homogeneous hh)
    (corner_obstruction L node ref P hn hh hJ hsep cs c d hne hc hd
      (fun w hw hc hd => hb ⟨w,hw,hc,hd⟩))

open RowSearch in
/-- The product rule for any finite list of demanded comparisons. A
    minimal failed set must involve two distinct factors. Deleting each
    of their tests gives a witness for the other over the remaining lists. -/
theorem product_feasible [Finite S] [DecidableEq S]
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hJ : ∀ k, FiniteFamily (J k))
    (hsep : ∀ k l, k ≠ l → ∀ t x, (L l).Domain t x → ¬ (L k).Domain t x)
    (cs : List (BinaryConstraint A V)) (ds : List (Comparison B))
    (hbase : ∃ w, Valid L node cs w)
    (hfactor : ∀ k, ∃ w, Valid L node cs w ∧ ∀ d ∈ ds, d.1 = k → holds L node w d) :
    ∃ w, Valid L node cs w ∧ ∀ d ∈ ds, holds L node w d := by
  classical
  by_contra hb
  let oracle (xs : List (Comparison B)) : Bool := decide (∃ w, Valid L node cs w ∧ ∀ d ∈ xs, holds L node w d)
  have mono {xs ys : List (Comparison B)} (hsub : xs ⊆ ys) (hy : oracle ys = true) : oracle xs = true := by
    obtain ⟨w,hw,hws⟩ := of_decide_eq_true hy
    exact decide_eq_true ⟨w,hw,fun c hc => hws c (hsub hc)⟩
  let bad := minimalFailed oracle ds
  obtain ⟨hsub,hbad,hdel⟩ := minimalFailed_spec oracle (fun h => mono h) ds (decide_eq_false hb)
  have fail : ¬ ∃ w, Valid L node cs w ∧ ∀ d ∈ bad, holds L node w d := of_decide_eq_false hbad
  have rem (c : Comparison B) (hc : c ∈ bad) : ∃ w, Valid L node cs w ∧ ∀ d ∈ drop c bad, holds L node w d :=
    of_decide_eq_true (hdel c hc)
  have hnonempty : ∃ c ∈ bad, True := by
    by_contra h
    obtain ⟨w,hw⟩ := hbase
    exact fail ⟨w,hw,fun c hc => (h ⟨c,hc,trivial⟩).elim⟩
  obtain ⟨c,hc,_⟩ := hnonempty
  have other : ∃ d ∈ bad, c.1 ≠ d.1 := by
    by_contra h
    obtain ⟨w,hw,hws⟩ := hfactor c.1
    exact fail ⟨w,hw,fun d hd => hws d (hsub hd) (by
      by_contra hn
      exact h ⟨d,hd,Ne.symm hn⟩)⟩
  obtain ⟨d,hd,hne⟩ := other
  have hcne : c ≠ d := fun he => hne (congrArg Sigma.fst he)
  let pre := drop c (drop d bad)
  let cs' := cs ++ pre.map (comparisonList L node)
  obtain ⟨w,hw,hwc⟩ := rem d hd
  obtain ⟨z,hz,hzd⟩ := rem c hc
  have hcw : Valid L node cs' w ∧ holds L node w c :=
    ⟨(append_iff L node cs w pre).mpr ⟨hw,fun t ht => hwc t (drop_subset _ _ ht)⟩,
      hwc c ((mem_drop _ _ _).mpr ⟨hc,hcne⟩)⟩
  have hdz : Valid L node cs' z ∧ holds L node z d :=
    ⟨(append_iff L node cs z pre).mpr ⟨hz,fun t ht => hzd t
      ((mem_drop _ _ _).mpr ⟨drop_subset _ _ (drop_subset _ _ ht),((mem_drop _ _ _).mp ht).2⟩)⟩,
      hzd d ((mem_drop _ _ _).mpr ⟨hd,Ne.symm hcne⟩)⟩
  obtain ⟨u,hu,huc,hud⟩ := two_feasible L node ref P hn hh hno hJ hsep cs' c d hne ⟨w,hcw⟩ ⟨z,hdz⟩
  obtain ⟨hu₀,hus⟩ := (append_iff L node cs u pre).mp hu
  apply fail ⟨u,hu₀,?_⟩
  intro t ht
  by_cases htc : t = c
  · simpa [htc] using huc
  by_cases htd : t = d
  · simpa [htd] using hud
  exact hus t ((mem_drop _ _ _).mpr ⟨(mem_drop _ _ _).mpr ⟨ht,htd⟩,htc⟩)

end Product
end NspFormalization.SafeComponentProduct
