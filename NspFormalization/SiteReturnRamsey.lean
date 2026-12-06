import NspFormalization.FiniteRamsey
import NspFormalization.AlternatingWalks

namespace NspFormalization.SiteReturnRamsey
open DirectedWalks
universe u v w
variable {T : Type u} {C : Type v} {G : Type w}

/-- The actual ordered-pair records of a transitive site action. Equal
    records must be aligned by a single simultaneous action map. -/
structure PairData (act : G → T → T) (rec : T → T → C) : Prop where
  transitive : ∀ a b, ∃ g, act g a = b
  invariant : ∀ g a b, rec (act g a) (act g b) = rec a b
  align : ∀ a b x y, rec a b = rec x y → ∃ g, act g a = x ∧ act g b = y

def Orbital (rec : T → T → C) (c : C) : T → T → Prop := fun a b => rec a b = c

def Returns (R : T → T → Prop) : Prop := ∃ x : T, ∃ n : Nat, 0 < n ∧ Directed R x n x

def ForwardTriple (rec : T → T → C) (c : C) : Prop :=
  ∃ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ rec x y = c ∧ rec y z = c ∧ rec x z = c

variable {act : G → T → T} {rec : T → T → C}

theorem orbital_iff (h : PairData act rec) (a b x y : T) :
    Orbital rec (rec a b) x y ↔ AlternatingWalks.PairOrbit act a b x y := by
  constructor
  · intro he
    exact h.align a b x y he.symm
  · rintro ⟨g,hx,hy⟩
    unfold Orbital
    rw [← hx, ← hy]
    exact h.invariant g a b

/-- A realized orbital is serial, including diagonal orbitals. -/
theorem serial (h : PairData act rec) {c : C} {a b : T} (he : Orbital rec c a b) :
    ∀ x : T, ∃ y, Orbital rec c x y := by
  intro x
  obtain ⟨g,hg⟩ := h.transitive a x
  exact ⟨act g b, by rw [← hg]; exact (h.invariant g a b).trans he⟩

/-- Choose an infinite indexed path in a serial relation. -/
theorem serial_path {R : T → T → Prop} (hs : ∀ x, ∃ y, R x y) (x : T) :
    ∃ a : Nat → T, a 0 = x ∧ ∀ i, R (a i) (a (i+1)) := by
  classical
  let next (y : T) := Classical.choose (hs y)
  let a : Nat → T := Nat.rec x (fun _ y => next y)
  exact ⟨a,rfl,fun i => Classical.choose_spec (hs (a i))⟩

/-- Every interval of an indexed path is an actual directed walk. -/
theorem segment {R : T → T → Prop} (a : Nat → T) (he : ∀ i, R (a i) (a (i+1)))
    (i n : Nat) : Directed R (a i) n (a (i+n)) := by
  induction n generalizing i with
  | zero => exact .nil _
  | succ n ih =>
    have heq : i+(n+1) = i+1+n := by omega
    rw [heq]
    exact .cons (he i) (ih (i+1))

/-- Replace each step by an actual walk of a common length. -/
theorem expand {R Q : T → T → Prop} {m : Nat}
    (hstep : ∀ x y, Q x y → Directed R x m y)
    {x y : T} {n : Nat} (h : Directed Q x n y) : Directed R x (n*m) y := by
  induction h with
  | nil x => simpa only [Nat.zero_mul] using (Directed.nil (R := R) x)
  | cons h _ ih =>
    simpa [Nat.succ_mul,Nat.add_comm] using (hstep _ _ h).append ih

/-- Use the ordering of indices to colour unordered two-element subsets
    by their forward pair record. The value on other subsets is immaterial. -/
noncomputable def pairColour (rec : T → T → C) (a : Nat → T) (fallback : C)
    (p : Finset Nat) : C := by
  classical
  exact if h : ∃ ij : Nat × Nat, ij.1 < ij.2 ∧ p = {ij.1,ij.2} then
    rec (a (Classical.choose h).1) (a (Classical.choose h).2)
  else fallback

theorem pairColour_pair (rec : T → T → C) (a : Nat → T) (fallback : C)
    {i j : Nat} (hij : i < j) : pairColour rec a fallback {i,j} = rec (a i) (a j) := by
  classical
  let h : ∃ ij : Nat × Nat, ij.1 < ij.2 ∧ ({i,j} : Finset Nat) = {ij.1,ij.2} := ⟨(i,j),hij,rfl⟩
  unfold pairColour
  rw [dite_eq_left h]
  let ij := Classical.choose h
  have hs : ij.1 < ij.2 ∧ ({i,j} : Finset Nat) = {ij.1,ij.2} := Classical.choose_spec h
  have ha : ij.1 ∈ ({i,j} : Finset Nat) := by rw [hs.2]; simp
  have hb : ij.2 ∈ ({i,j} : Finset Nat) := by rw [hs.2]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  have h₁ : ij.1 = i := by omega
  have h₂ : ij.2 = j := by omega
  change rec (a ij.1) (a ij.2) = _
  rw [h₁,h₂]

/-- Three distinct natural-number indices can be read in increasing order. -/
theorem ordered_three {t : Finset Nat} (hc : t.card = 3) :
    ∃ i j k : Nat, i ∈ t ∧ j ∈ t ∧ k ∈ t ∧ i < j ∧ j < k := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hc
  have ha : a ∈ ({a,b,c} : Finset Nat) := by simp
  have hb : b ∈ ({a,b,c} : Finset Nat) := by simp
  have hcc : c ∈ ({a,b,c} : Finset Nat) := by simp
  by_cases hab' : a < b
  · by_cases hbc' : b < c
    · exact ⟨a,b,c,ha,hb,hcc,hab',hbc'⟩
    · by_cases hac' : a < c
      · exact ⟨a,c,b,ha,hcc,hb,hac',by omega⟩
      · exact ⟨c,a,b,hcc,ha,hb,by omega,hab'⟩
  · by_cases hac' : a < c
    · exact ⟨b,a,c,hb,ha,hcc,by omega,hac'⟩
    · by_cases hbc' : b < c
      · exact ⟨b,c,a,hb,hcc,ha,hbc',by omega⟩
      · exact ⟨c,b,a,hcc,hb,ha,by omega,by omega⟩

/-- Finite Ramsey reduces recurrence of realized site orbitals to
    orbitals admitting three distinct sites with all forward records equal. -/
theorem returns_of_three [Finite C] (h : PairData act rec)
    (hthree : ∀ d : C, ForwardTriple rec d → Returns (Orbital rec d))
    {c : C} {x y : T} (he : Orbital rec c x y) : Returns (Orbital rec c) := by
  classical
  let : Nonempty C := ⟨c⟩
  obtain ⟨N,hN⟩ := FiniteRamsey.exists_finite_bound.{0,v} (C := C) 2 3
  obtain ⟨a,_,ha⟩ := serial_path (serial h he) x
  by_cases hrepeated : ∃ i j : Nat, i < j ∧ j < N ∧ a i = a j
  · obtain ⟨i,j,hij,_,heq⟩ := hrepeated
    have hw := segment a ha i (j-i)
    have he' : i+(j-i) = j := by omega
    rw [he', ← heq] at hw
    exact ⟨a i,j-i,by omega,hw⟩
  obtain ⟨t,ht,htc,d,hd⟩ := hN Nat (Finset.range N) (by simp) (pairColour rec a c)
  obtain ⟨i,j,k,hi,hj,hk,hij,hjk⟩ := ordered_three htc
  have bound (l : Nat) (hl : l ∈ t) : l < N := Finset.mem_range.mp (ht hl)
  have distinct (l r : Nat) (hlr : l < r) (hr : r ∈ t) : a l ≠ a r :=
    fun e => hrepeated ⟨l,r,hlr,bound r hr,e⟩
  have same (l r : Nat) (hl : l ∈ t) (hr : r ∈ t) (hlr : l < r) : rec (a l) (a r) = d := by
    have hs : ({l,r} : Finset Nat) ⊆ t := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl <;> assumption
    exact (pairColour_pair rec a c hlr).symm.trans (hd _ hs (Finset.card_pair (Nat.ne_of_lt hlr)))
  have h₃ : ForwardTriple rec d :=
    ⟨a i,a j,a k,distinct i j hij hj,distinct j k hjk hk,distinct i k (by omega) hk,
      same i j hi hj hij,same j k hj hk hjk,same i k hi hk (by omega)⟩
  obtain ⟨z,n,hn,hw⟩ := hthree d h₃
  let m := j-i
  have hseg : Directed (Orbital rec c) (a i) m (a j) := by
    have hseg := segment a ha i m
    have hm : i+m = j := by dsimp [m]; omega
    simpa only [hm] using hseg
  have hstep (u v : T) (hpair : Orbital rec d u v) : Directed (Orbital rec c) u m v := by
    obtain ⟨g,hgu,hgv⟩ := h.align (a i) (a j) u v ((same i j hi hj hij).trans hpair.symm)
    have hh := hseg.map (R' := Orbital rec c) (act g) (fun u v h' => (h.invariant g u v).trans h')
    simpa only [hgu,hgv] using hh
  exact ⟨z,n*m,Nat.mul_pos hn (by dsimp [m]; omega),expand hstep hw⟩

/-- A return transports to any site in the same transitive action. -/
theorem return_at (h : PairData act rec) {c : C} (hr : Returns (Orbital rec c)) (x : T) :
    ∃ n, 0 < n ∧ Directed (Orbital rec c) x n x := by
  obtain ⟨z,n,hn,hw⟩ := hr
  obtain ⟨g,hg⟩ := h.transitive z x
  exact ⟨n,hn,by simpa only [hg] using hw.map (act g) (fun u v he => (h.invariant g u v).trans he)⟩

/-- A positive return gives a backward walk for every realized edge,
    using pair alignment on its first step. -/
theorem back_of_return (h : PairData act rec) {c : C} (hr : Returns (Orbital rec c))
    {x y : T} (he : Orbital rec c x y) : ∃ n, Directed (Orbital rec c) y n x := by
  obtain ⟨z,n,hn,hw⟩ := hr
  cases hw with
  | nil => omega
  | @cons _ b _ m h₁ ht =>
    obtain ⟨g,hg,hgb⟩ := h.align z b x y (h₁.trans he.symm)
    exact ⟨m,by simpa only [hg,hgb] using ht.map (act g) (fun u v h' => (h.invariant g u v).trans h')⟩

/-- The reduction implies recurrence in the actual pair orbitals of the
    supplied action, not merely in a coarsening of those orbitals. -/
theorem point_recurrence [Finite C] (h : PairData act rec)
    (hthree : ∀ d : C, ForwardTriple rec d → Returns (Orbital rec d)) :
    AlternatingWalks.PointRecurrence act := by
  intro x y
  have he : Orbital rec (rec x y) x y := rfl
  obtain ⟨n,hw⟩ := back_of_return h (returns_of_three h hthree he) he
  exact ⟨n,hw.map id (fun a b hab => (orbital_iff h x y a b).mp hab)⟩

end NspFormalization.SiteReturnRamsey
