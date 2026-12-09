import NspFormalization.HierarchicalCopiedAge
import NspFormalization.ProjectedOwnerReadout
import NspFormalization.FiniteProductRamsey
import NspFormalization.FineTableWNUBridge

namespace NspFormalization.HierarchicalIndexTable

open HierarchicalProjectionReadout HierarchicalCopiedAge SafeBandProjectedAge HierarchicalProjectionMatch
open BinaryExtraction Cslib.Complexity PairTerms
open FiniteProductRamsey

universe v

/-- Weak comparison of indices; unlike the particular numerical labels,
    this is a letter of a fixed finite alphabet. -/
def cmp (a b : Nat) : Ordering := if a < b then .lt else if b < a then .gt else .eq

@[simp] theorem cmp_lt (a b : Nat) : cmp a b = .lt ↔ a < b := by
  unfold cmp
  by_cases h : a < b
  · simp [h]
  · by_cases h' : b < a <;> simp [h,h']

@[simp] theorem cmp_gt (a b : Nat) : cmp a b = .gt ↔ b < a := by
  unfold cmp
  by_cases h : a < b
  · simp [h,not_lt_of_ge h.le]
  · simp [h]

@[simp] theorem cmp_eq (a b : Nat) : cmp a b = .eq ↔ a = b := by
  unfold cmp
  by_cases h : a < b
  · simp [h,ne_of_lt h]
  · by_cases h' : b < a
    · simp [h,h',ne_of_gt h']
    · simp [Nat.le_antisymm (Nat.le_of_not_gt h') (Nat.le_of_not_gt h)]

theorem cmp_swap (a b : Nat) : cmp b a = (cmp a b).swap := by
  by_cases h : a < b
  · rw [(cmp_lt _ _).mpr h,(cmp_gt _ _).mpr h]; rfl
  · by_cases h' : b < a
    · rw [(cmp_lt _ _).mpr h',(cmp_gt _ _).mpr h']; rfl
    · have he : a = b := Nat.le_antisymm (Nat.le_of_not_gt h') (Nat.le_of_not_gt h)
      rw [(cmp_eq _ _).mpr he,(cmp_eq _ _).mpr he.symm]; rfl

abbrev Pattern (K : Type v) := K → Ordering

def pattern {K : Type v} {n : K → Nat} (a b : ∀ k, Fin (n k)) : Pattern K :=
  fun k => cmp (a k).val (b k).val

def leftPos : Ordering → Fin 2
  | .gt => 1
  | _ => 0

def rightPos : Ordering → Fin 2
  | .lt => 1
  | _ => 0

@[simp] theorem cmp_positions (p : Ordering) : cmp (leftPos p).val (rightPos p).val = p := by
  cases p <;> rfl

theorem pattern_positions {K : Type v} (p : Pattern K) :
    pattern (n := fun _ => 2) (fun k => leftPos (p k)) (fun k => rightPos (p k)) = p := by
  funext k; exact cmp_positions _

/-- Strictly increasing reindexing keeps the comparison letters. -/
theorem cmp_mono {m n : Nat} {f : Fin m → Fin n} (hf : StrictMono f) (a b : Fin m) :
    cmp (f a).val (f b).val = cmp a.val b.val := by
  rcases lt_trichotomy a b with h | h | h
  · rw [(cmp_lt _ _).mpr (hf h),(cmp_lt _ _).mpr h]
  · subst b; rw [(cmp_eq _ _).mpr rfl,(cmp_eq _ _).mpr rfl]
  · rw [(cmp_gt _ _).mpr (hf h),(cmp_gt _ _).mpr h]

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)

/-- A fine edge is admissible at an index comparison exactly when every
    selected chart containing both ends respects its orientation, and no
    strict selected rank is hidden. Charts not containing both ends impose
    no condition. -/
def Fits {s t : S} (p : Pattern H.Rank) (x : X s) (y : X t) : Prop :=
  (∀ k, H.Together k x y → p k = .lt → H.Oriented k x y) ∧
  (∀ k, H.Together k y x → p k = .gt → H.Oriented k y x) ∧
  (∀ k, H.Strict k x y → p k ≠ .eq)

theorem fits_fine {s t : S} {p : Pattern H.Rank} {x a : X s} {y b : X t}
    (he : A.colour s t x y = A.colour s t a b) : Fits H p x y ↔ Fits H p a b := by
  have hr : A.colour t s y x = A.colour t s b a := by rw [A.colour_converse s t x y,A.colour_converse s t a b,he]
  have step : ∀ (x a : X s) (y b : X t), A.colour s t x y = A.colour s t a b →
      A.colour t s y x = A.colour t s b a → Fits H p x y → Fits H p a b := by
    intro x a y b h h' hf
    exact ⟨fun k ht hl => (H.oriented_fine h).mp (hf.1 k ((H.together_fine h).mpr ht) hl),
      fun k ht hl => (H.oriented_fine h').mp (hf.2.1 k ((H.together_fine h').mpr ht) hl),
      fun k hs => hf.2.2 k ((H.strict_fine h).mpr hs)⟩
  exact ⟨step x a y b he hr,step a x b y he.symm hr.symm⟩

def Allowed (s t : S) (p : Pattern H.Rank) (c : A.Colour s t) : Prop :=
  ∃ x : X s, ∃ y : X t, A.colour s t x y = c ∧ Fits H p x y

/-- Only actually realized fine colours are in an index domain. -/
abbrev Colour (s t : S) (p : Pattern H.Rank) := {c : A.Colour s t // Allowed H s t p c}

theorem colour_iff {s t : S} {p : Pattern H.Rank} (x : X s) (y : X t) :
    (∃ c : Colour H s t p, c.val = A.colour s t x y) ↔ Fits H p x y := by
  constructor
  · rintro ⟨⟨c,a,b,he,hf⟩,hc⟩
    exact (fits_fine H (he.trans hc)).mp hf
  · intro h
    exact ⟨⟨_,x,y,rfl,h⟩,rfl⟩

theorem strict_swap {k : H.Rank} {s t : S} {x : X s} {y : X t} :
    H.Strict k x y ↔ H.Strict k y x := by
  constructor
  · intro h
    exact ((hidden_swap H (l := fun _ => 0) (m := fun _ => 0) k).mp ⟨h,rfl⟩).1
  · intro h
    exact ((hidden_swap H (l := fun _ => 0) (m := fun _ => 0) k).mpr ⟨h,rfl⟩).1

theorem fits_swap {s t : S} {p : Pattern H.Rank} {x : X s} {y : X t}
    (h : Fits H p x y) : Fits H (fun k => (p k).swap) y x := by
  refine ⟨?_,?_,?_⟩
  · intro k ht he
    exact h.2.1 k ht (by cases hp : p k <;> simp_all [Ordering.swap])
  · intro k ht he
    exact h.1 k ht (by cases hp : p k <;> simp_all [Ordering.swap])
  · intro k hs he
    exact h.2.2 k ((strict_swap H).mpr hs) (by cases hp : p k <;> simp_all [Ordering.swap])

/-- Pair eligibility in both orientations, with the strict erased case
    excluded, is precisely the index-domain condition. -/
theorem fits_labels_iff {s t : S} (l m : H.Rank → Nat) (x : X s) (y : X t) :
    Fits H (fun k => cmp (l k) (m k)) x y ↔
    H.EligiblePair l m x y ∧ H.EligiblePair m l y x ∧ ¬ ∃ k, H.Hidden k l m x y := by
  constructor
  · intro h
    exact ⟨fun k ht hl => h.1 k ht ((cmp_lt _ _).mpr hl),
      fun k ht hl => h.2.1 k ht ((cmp_gt _ _).mpr hl),
      fun ⟨k,hs,he⟩ => h.2.2 k hs ((cmp_eq _ _).mpr he)⟩
  · rintro ⟨h,h',hv⟩
    exact ⟨fun k ht hl => h k ht ((cmp_lt _ _).mp hl),
      fun k ht hl => h' k ht ((cmp_gt _ _).mp hl),
      fun k hs he => hv ⟨k,hs,(cmp_eq _ _).mp he⟩⟩

theorem fits_diagonal (l : H.Rank → Nat) {s : S} (x : X s) :
    Fits H (fun k => cmp (l k) (l k)) x x := by
  rw [fits_labels_iff]
  exact ⟨fun _ _ h => (lt_irrefl _ h).elim,fun _ _ h => (lt_irrefl _ h).elim,
    fun ⟨k,hs,_⟩ => no_strict_diagonal H k s x hs⟩


/-- Compress three indices to the number of strictly smaller entries.
    Repeated entries never use the largest position. -/
def level (x y z : Nat) : Fin 3 :=
  ⟨(if y < x then 1 else 0) + (if z < x then 1 else 0),by split <;> split <;> omega⟩

theorem level_lt {x y : Nat} (z : Nat) (h : x < y) :
    level x y z < level y x z := by
  change (if y < x then 1 else 0) + (if z < x then 1 else 0) <
    (if x < y then 1 else 0) + (if z < y then 1 else 0)
  by_cases hx : z < x
  · have hy : z < y := hx.trans h
    simp [h,not_lt_of_ge h.le,hx,hy]
  · by_cases hy : z < y <;> simp [h,not_lt_of_ge h.le,hx,hy]

theorem level_swap (x y z : Nat) : level x y z = level x z y := by
  apply Fin.ext
  exact Nat.add_comm _ _

theorem level_cmp (x y z : Nat) : cmp (level x y z).val (level y x z).val = cmp x y := by
  rcases lt_trichotomy x y with h | h | h
  · rw [(cmp_lt _ _).mpr (level_lt z h),(cmp_lt _ _).mpr h]
  · subst y; rw [(cmp_eq _ _).mpr rfl,(cmp_eq _ _).mpr rfl]
  · rw [(cmp_gt _ _).mpr (level_lt z h),(cmp_gt _ _).mpr h]

theorem level_tie (x z : Nat) : (level x x z).val < 2 := by
  change (if x < x then 1 else 0) + (if z < x then 1 else 0) < 2
  simp only [lt_irrefl,ite_false,Nat.zero_add]
  split <;> omega

theorem level_eq_imp {x y z : Nat} (h : level x y z = level y x z) : x = y := by
  exact (cmp_eq _ _).mp ((level_cmp x y z).symm.trans ((cmp_eq _ _).mpr (congrArg Fin.val h)))

/-- Any two positions of the triple, with an equal pair not at the top,
    are the prescribed comparison's canonical two-position reading. -/
theorem pair_embedding (a b : Fin 3) (h : a = b → a.val < 2) :
    ∃ e : Fin 2 → Fin 3, StrictMono e ∧
      e (leftPos (cmp a.val b.val)) = a ∧ e (rightPos (cmp a.val b.val)) = b := by
  have mono (x y : Fin 3) (hlt : x < y) : StrictMono (Fin.cases x (fun _ => y) : Fin 2 → Fin 3) := by
    intro i j hij
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · exact (lt_irrefl _ hij).elim
    · exact hlt
    · exact (not_lt_of_ge (by decide : (0 : Fin 2) ≤ 1) hij).elim
    · exact (lt_irrefl _ hij).elim
  rcases lt_trichotomy a b with hl | he | hg
  · refine ⟨Fin.cases a (fun _ => b),mono a b hl,?_,?_⟩ <;>
      rw [(cmp_lt _ _).mpr hl] <;> rfl
  · subst b
    let b : Fin 3 := ⟨a.val+1,by have := h rfl; omega⟩
    refine ⟨Fin.cases a (fun _ => b),mono a b (by change a.val < a.val+1; omega),?_,?_⟩ <;>
      rw [(cmp_eq _ _).mpr rfl] <;> rfl
  · refine ⟨Fin.cases b (fun _ => a),mono b a hg,?_,?_⟩ <;>
      rw [(cmp_gt _ _).mpr hg] <;> rfl

abbrev Place (n : H.Rank → Nat) := (k : H.Rank) → Fin (n k)

abbrev Word (s t : S) := Fin 3 → A.Colour s t
abbrev RawIndexOp := (s t : S) → Pattern H.Rank → Word (A := A) s t → A.Colour s t
abbrev RawPlaceOp (n : H.Rank → Nat) :=
  (s t : S) → Place H n → Place H n → Word (A := A) s t → A.Colour s t

open FineTableWNUBridge (tuple3)

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

/-- Exact preservation requirements on fully visible copied palettes.
    Values on words outside those palettes are irrelevant. -/
structure PlaceLaws {n : H.Rank → Nat} (f : RawPlaceOp H n) : Prop where
  choice : ∀ s t a b (x : Word (A := A) s t),
    (∀ i, Allowed H s t (pattern a b) (x i)) → ∃ i, f s t a b x = x i
  weak : ∀ s t a b (x y : A.Colour s t),
    Allowed H s t (pattern a b) x → Allowed H s t (pattern a b) y →
    f s t a b (tuple3 x x y) = f s t a b (tuple3 x y x) ∧
    f s t a b (tuple3 x y x) = f s t a b (tuple3 y x x)
  reverse : ∀ s t a b (x : Word (A := A) s t) (y : Word (A := A) t s),
    (∀ i, Allowed H s t (pattern a b) (x i) ∧ Allowed H t s (pattern b a) (y i) ∧
      y i = A.converse s t (x i)) →
    f t s b a y = A.converse s t (f s t a b x)
  triangle : ∀ s t r a b c (x : Word (A := A) s t) (y : Word (A := A) t r)
    (z : Word (A := A) s r),
    (∀ i, Allowed H s t (pattern a b) (x i) ∧ Allowed H t r (pattern b c) (y i) ∧
      Allowed H s r (pattern a c) (z i) ∧ Triangle A s t r (x i) (y i) (z i)) →
    Triangle A s t r (f s t a b x) (f t r b c y) (f s r a c z)

/-- The same laws on the fixed finite comparison domains, independent of
    the number and the actual names of the supplied indices. -/
structure IndexLaws (f : RawIndexOp H) : Prop where
  choice : ∀ s t p (x : Word (A := A) s t),
    (∀ i, Allowed H s t p (x i)) → ∃ i, f s t p x = x i
  weak : ∀ s t p (x y : A.Colour s t),
    Allowed H s t p x → Allowed H s t p y →
    f s t p (tuple3 x x y) = f s t p (tuple3 x y x) ∧
    f s t p (tuple3 x y x) = f s t p (tuple3 y x x)
  reverse : ∀ s t p (x : Word (A := A) s t) (y : Word (A := A) t s),
    (∀ i, Allowed H s t p (x i) ∧ Allowed H t s (fun k => (p k).swap) (y i) ∧
      y i = A.converse s t (x i)) →
    f t s (fun k => (p k).swap) y = A.converse s t (f s t p x)
  triangle : ∀ s t r (a b c : H.Rank → Nat) (x : Word (A := A) s t)
    (y : Word (A := A) t r) (z : Word (A := A) s r),
    (∀ i, Allowed H s t (fun k => cmp (a k) (b k)) (x i) ∧
      Allowed H t r (fun k => cmp (b k) (c k)) (y i) ∧
      Allowed H s r (fun k => cmp (a k) (c k)) (z i) ∧ Triangle A s t r (x i) (y i) (z i)) →
    Triangle A s t r (f s t (fun k => cmp (a k) (b k)) x)
      (f t r (fun k => cmp (b k) (c k)) y) (f s r (fun k => cmp (a k) (c k)) z)

variable [Finite H.Rank]

/-- The record is finite independently of the size of the ambient band
    sets. No enumeration of polymorphisms of the ambient structure is used. -/
abbrev Record := RawPlaceOp H (fun _ => 2)

theorem record_finite : Finite (Record H) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let : Fintype H.Rank := Fintype.ofFinite _
  let (s t : S) : Fintype (A.Colour s t) := Fintype.ofFinite _
  let : Fintype (Place H (fun _ => 2)) := by dsimp [Place]; infer_instance
  let (s t : S) : Fintype (Word (A := A) s t) := by dsimp [Word]; infer_instance
  exact Finite.of_fintype _

instance record_nonempty : Nonempty (Record H) := ⟨fun _ _ _ _ x => x 0⟩

noncomputable def liftPair {n : H.Rank → Nat} (p : ∀ k, Pair (n k))
    (a : Place H (fun _ => 2)) : Place H n := fun k => pairOrder (p k) (a k)

omit [Finite H.Rank] in
theorem pattern_liftPair {n : H.Rank → Nat} (p : ∀ k, Pair (n k)) (a b : Place H (fun _ => 2)) :
    pattern (liftPair H p a) (liftPair H p b) = pattern a b := by
  funext k
  exact cmp_mono (pairOrder_mono (p k)) (a k) (b k)

/-- Finite product Ramsey extracts one common operation from actual
    placement operations. Equal pairs use the spare third position. -/
theorem extract (available : ∀ n : H.Rank → Nat, (∀ k, 3 ≤ n k) →
    ∃ f : RawPlaceOp H n, PlaceLaws H f) : ∃ f : RawIndexOp H, IndexLaws H f := by
  classical
  let : Finite (Record H) := record_finite H
  obtain ⟨n,hn,hR⟩ := FiniteProductRamsey.exists_bound H.Rank (Record H)
  obtain ⟨f,hf⟩ := available n hn
  let χ (p : ∀ k, Pair (n k)) : Record H := fun s t a b x => f s t (liftPair H p a) (liftPair H p b) x
  obtain ⟨U,hU,R,hR⟩ := hR χ
  let u (k : H.Rank) : Fin 3 → Fin (n k) := (U k).orderEmbOfFin (hU k)
  have hum (k : H.Rank) : StrictMono (u k) := ((U k).orderEmbOfFin (hU k)).strictMono
  have hu (k : H.Rank) (i : Fin 3) : u k i ∈ U k := (U k).orderEmbOfFin_mem (hU k) i
  let g : RawIndexOp H := fun s t p x => R s t (fun k => leftPos (p k)) (fun k => rightPos (p k)) x
  have agree (a b : Place H (fun _ => 3)) (ht : ∀ k, a k = b k → (a k).val < 2)
      (s t : S) (x : Word (A := A) s t) :
      f s t (fun k => u k (a k)) (fun k => u k (b k)) x = g s t (pattern a b) x := by
    choose e he ha hb using fun k => pair_embedding (a k) (b k) (ht k)
    let p (k : H.Rank) := pairOf (fun i => u k (e k i)) ((hum k).comp (he k))
    have hp (k : H.Rank) : (p k).val ⊆ U k := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact hu k _
    have hχ := hR p hp
    have hleft : liftPair H p (fun k => leftPos (pattern a b k)) = fun k => u k (a k) := by
      funext k
      change pairOrder (p k) (leftPos (pattern a b k)) = u k (a k)
      rw [pairOrder_pairOf]
      exact congrArg (u k) (ha k)
    have hright : liftPair H p (fun k => rightPos (pattern a b k)) = fun k => u k (b k) := by
      funext k
      change pairOrder (p k) (rightPos (pattern a b k)) = u k (b k)
      rw [pairOrder_pairOf]
      exact congrArg (u k) (hb k)
    have eq := congrArg (fun Q : Record H => Q s t (fun k => leftPos (pattern a b k))
      (fun k => rightPos (pattern a b k)) x) hχ
    change f s t (liftPair H p (fun k => leftPos (pattern a b k)))
      (liftPair H p (fun k => rightPos (pattern a b k))) x = g s t (pattern a b) x at eq
    rwa [hleft,hright] at eq
  have placed_pattern (a b : Place H (fun _ => 3)) :
      pattern (fun k => u k (a k)) (fun k => u k (b k)) = pattern a b := by
    funext k
    exact cmp_mono (hum k) (a k) (b k)
  have canonical (p : Pattern H.Rank) : ∃ a b : Place H (fun _ => 3),
      pattern a b = p ∧ (∀ k, (a k).val < 2) ∧ (∀ k, (b k).val < 2) := by
    let a (k : H.Rank) : Fin 3 := ⟨(leftPos (p k)).val,by have := (leftPos (p k)).isLt; omega⟩
    let b (k : H.Rank) : Fin 3 := ⟨(rightPos (p k)).val,by have := (rightPos (p k)).isLt; omega⟩
    exact ⟨a,b,pattern_positions p,fun k => (leftPos (p k)).isLt,fun k => (rightPos (p k)).isLt⟩
  refine ⟨g,⟨?_,?_,?_,?_⟩⟩
  · intro s t p x hx
    obtain ⟨a,b,hab,ha,_⟩ := canonical p
    have he := (placed_pattern a b).trans hab
    obtain ⟨i,hi⟩ := hf.choice s t (fun k => u k (a k)) (fun k => u k (b k)) x
      (fun j => he.symm ▸ hx j)
    exact ⟨i,(hab ▸ agree a b (fun k _ => ha k) s t x).symm.trans hi⟩
  · intro s t p x y hx hy
    obtain ⟨a,b,hab,ha,_⟩ := canonical p
    have he := (placed_pattern a b).trans hab
    have h := hf.weak s t (fun k => u k (a k)) (fun k => u k (b k)) x y (he.symm ▸ hx) (he.symm ▸ hy)
    simpa only [agree a b (fun k _ => ha k),hab] using h
  · intro s t p x y hx
    obtain ⟨a,b,hab,ha,hb⟩ := canonical p
    have hba : pattern b a = fun k => (p k).swap := by
      funext k
      exact (cmp_swap _ _).trans (congrArg Ordering.swap (congrFun hab k))
    have he := (placed_pattern a b).trans hab
    have he' := (placed_pattern b a).trans hba
    have h := hf.reverse s t (fun k => u k (a k)) (fun k => u k (b k)) x y (fun i =>
      ⟨he.symm ▸ (hx i).1,he'.symm ▸ (hx i).2.1,(hx i).2.2⟩)
    simpa only [agree a b (fun k _ => ha k),agree b a (fun k _ => hb k),hab,hba] using h
  · intro s t r a b c x y z hx
    let a' : Place H (fun _ => 3) := fun k => level (a k) (b k) (c k)
    let b' : Place H (fun _ => 3) := fun k => level (b k) (a k) (c k)
    let c' : Place H (fun _ => 3) := fun k => level (c k) (a k) (b k)
    have hab : pattern a' b' = fun k => cmp (a k) (b k) := by
      funext k; exact level_cmp _ _ _
    have hbc : pattern b' c' = fun k => cmp (b k) (c k) := by
      funext k
      change cmp (level (b k) (a k) (c k)).val (level (c k) (a k) (b k)).val = _
      rw [level_swap (b k) (a k) (c k),level_swap (c k) (a k) (b k)]
      exact level_cmp _ _ _
    have hac : pattern a' c' = fun k => cmp (a k) (c k) := by
      funext k
      change cmp (level (a k) (b k) (c k)).val (level (c k) (a k) (b k)).val = _
      rw [level_swap (a k) (b k) (c k)]
      exact level_cmp _ _ _
    have tie (x y z : Nat) (he : level x y z = level y x z) : (level x y z).val < 2 := by
      have eq := level_eq_imp he
      subst y; exact level_tie _ _
    have ht₁ (k : H.Rank) (he : a' k = b' k) : (a' k).val < 2 := tie _ _ _ he
    have ht₂ (k : H.Rank) (he : b' k = c' k) : (b' k).val < 2 := by
      change level (b k) (a k) (c k) = level (c k) (a k) (b k) at he
      change (level (b k) (a k) (c k)).val < 2
      rw [level_swap (b k) (a k) (c k),level_swap (c k) (a k) (b k)] at he
      rw [level_swap (b k) (a k) (c k)]
      exact tie _ _ _ he
    have ht₃ (k : H.Rank) (he : a' k = c' k) : (a' k).val < 2 := by
      change level (a k) (b k) (c k) = level (c k) (a k) (b k) at he
      change (level (a k) (b k) (c k)).val < 2
      rw [level_swap (a k) (b k) (c k)] at he ⊢
      exact tie _ _ _ he
    have h1 := (placed_pattern a' b').trans hab
    have h2 := (placed_pattern b' c').trans hbc
    have h3 := (placed_pattern a' c').trans hac
    have h := hf.triangle s t r (fun k => u k (a' k)) (fun k => u k (b' k)) (fun k => u k (c' k))
      x y z (fun i => ⟨h1.symm ▸ (hx i).1,h2.symm ▸ (hx i).2.1,h3.symm ▸ (hx i).2.2.1,(hx i).2.2.2⟩)
    simpa only [agree a' b' ht₁,agree b' c' ht₂,agree a' c' ht₃,hab,hbc,hac] using h



/-- The fixed comparison table has one sort per pair of original types
    and vector of index comparisons, not one sort per numerical index. -/
abbrev PairSort := S × S × Pattern H.Rank
abbrev Domain (p : PairSort H) := Colour H p.1 p.2.1 p.2.2
abbrev TripleSort := S × S × S × Place H (fun _ => 3) × Place H (fun _ => 3) × Place H (fun _ => 3)
abbrev Rel := (Σ p : PairSort H, Set (Domain H p)) ⊕ (PairSort H ⊕ TripleSort H)

abbrev pos : Rel H → Type
  | .inl _ => Fin 1
  | .inr (.inl _) => Fin 2
  | .inr (.inr _) => Fin 3

abbrev sort : (r : Rel H) → pos H r → PairSort H
  | .inl ⟨p,_⟩, _ => p
  | .inr (.inl (s,t,p)), i => Fin.cases (s,t,p) (fun _ => (t,s,fun k => (p k).swap)) i
  | .inr (.inr (s,t,r,a,b,c)), i => tuple3 (s,t,pattern a b) (t,r,pattern b c) (s,r,pattern a c) i

abbrev table : Table (PairSort H) (Domain H) where
  Relation := Rel H
  Position := pos H
  sort := sort H
  holds := fun r => match r with
    | .inl ⟨_,L⟩ => fun x => x 0 ∈ L
    | .inr (.inl (s,t,_)) => fun x => (x 1).val = A.converse s t (x 0).val
    | .inr (.inr (s,t,r,_,_,_)) => fun x => Triangle A s t r (x 0).val (x 1).val (x 2).val

instance (r : Rel H) : Fintype (pos H r) := by
  rcases r with r | r | r <;> dsimp [pos] <;> infer_instance

theorem pairSort_finite : Finite (PairSort H) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let : Fintype H.Rank := Fintype.ofFinite _
  exact Finite.of_fintype _

theorem rel_finite : Finite (Rel H) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let : Fintype H.Rank := Fintype.ofFinite _
  let : Finite (PairSort H) := pairSort_finite H
  let : Fintype (PairSort H) := Fintype.ofFinite _
  let (p : PairSort H) : Fintype (Domain H p) := Fintype.ofFinite _
  let (p : PairSort H) : Finite (Set (Domain H p)) := Finite.of_injective
    (fun L : Set (Domain H p) => fun c => decide (c ∈ L)) (by
      intro L M he
      ext c
      exact ⟨fun h => of_decide_eq_true ((congrFun he c).symm.trans (decide_eq_true h)),
        fun h => of_decide_eq_true ((congrFun he c).trans (decide_eq_true h))⟩)
  let (p : PairSort H) : Fintype (Set (Domain H p)) := Fintype.ofFinite _
  let : Fintype (Place H (fun _ => 3)) := by dsimp [Place]; infer_instance
  exact Finite.of_fintype _

variable {f : RawIndexOp H} (hf : IndexLaws H f)

/-- The output is in the domain by conservativity, including domains
    that have no element (where the operation has no inputs). -/
noncomputable def indexOp : Op3 (Domain H) := fun p a b c =>
  ⟨f p.1 p.2.1 p.2.2 (tuple3 a.val b.val c.val),by
    have hall (i : Fin 3) : Allowed H p.1 p.2.1 p.2.2 (tuple3 a.val b.val c.val i) := by
      rcases fin3_cases i with rfl | rfl | rfl
      · exact a.property
      · exact b.property
      · exact c.property
    obtain ⟨i,hi⟩ := hf.choice p.1 p.2.1 p.2.2 _ hall
    exact hi.symm ▸ hall i⟩

omit [Finite H.Rank] in
theorem indexOp_conservative : Conservative (indexOp H hf) := by
  intro p a b c
  have hall (i : Fin 3) : Allowed H p.1 p.2.1 p.2.2 (tuple3 a.val b.val c.val i) := by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact a.property
    · exact b.property
    · exact c.property
  obtain ⟨i,hi⟩ := hf.choice p.1 p.2.1 p.2.2 _ hall
  rcases fin3_cases i with rfl | rfl | rfl
  · exact Or.inl (Subtype.ext hi)
  · exact Or.inr (Or.inl (Subtype.ext hi))
  · exact Or.inr (Or.inr (Subtype.ext hi))

omit [Finite H.Rank] in
theorem indexOp_wnu : WNU (indexOp H hf) := by
  intro p a b
  obtain ⟨h,h'⟩ := hf.weak p.1 p.2.1 p.2.2 a.val b.val a.property b.property
  exact ⟨(indexOp_conservative H hf).idempotent p a,Subtype.ext h,Subtype.ext h'⟩

omit [Finite H.Rank] in
theorem indexOp_preserves : Preserves (table H) (indexOp H hf) := by
  intro rel a b c ha hb hc
  rcases rel with ⟨p,L⟩ | ⟨s,t,p⟩ | ⟨s,t,r,l,m,n⟩
  · change indexOp H hf p (a 0) (b 0) (c 0) ∈ L
    rcases indexOp_conservative H hf p (a 0) (b 0) (c 0) with h | h | h
    · rw [h]; exact ha
    · rw [h]; exact hb
    · rw [h]; exact hc
  · apply hf.reverse s t p
    intro i
    rcases fin3_cases i with rfl | rfl | rfl
    · exact ⟨(a 0).property,(a 1).property,ha⟩
    · exact ⟨(b 0).property,(b 1).property,hb⟩
    · exact ⟨(c 0).property,(c 1).property,hc⟩
  · apply hf.triangle s t r (fun k => (l k).val) (fun k => (m k).val) (fun k => (n k).val)
    intro i
    rcases fin3_cases i with rfl | rfl | rfl
    · exact ⟨(a 0).property,(a 1).property,(a 2).property,ha⟩
    · exact ⟨(b 0).property,(b 1).property,(b 2).property,hb⟩
    · exact ⟨(c 0).property,(c 1).property,(c 2).property,hc⟩

theorem common_wnu (available : ∀ n : H.Rank → Nat, (∀ k, 3 ≤ n k) →
    ∃ f : RawPlaceOp H n, PlaceLaws H f) :
    ∃ f : Op3 (Domain H), Conservative f ∧ WNU f ∧ Preserves (table H) f := by
  obtain ⟨f,hf⟩ := extract H available
  exact ⟨indexOp H hf,indexOp_conservative H hf,indexOp_wnu H hf,indexOp_preserves H hf⟩



section Native
open AgeExtensionSchedule

variable {n : H.Rank → Nat} (positive : ∀ k, 0 < n k)

omit [Finite H.Rank] in
/-- The two endpoints of a common chart necessarily participate in it. -/
theorem together_participates {s t : S} {k : H.Rank} {x : X s} {y : X t}
    (h : H.Together k x y) : Participates H s k ∧ Participates H t k := by
  cases k with
  | inl r =>
    obtain ⟨q,hx,hy⟩ := h
    exact ⟨⟨x,q,hx,hx⟩,⟨y,q,hy,hy⟩⟩
  | inr r =>
    obtain ⟨q,hx,hy⟩ := h
    exact ⟨⟨x,q,hx,hx⟩,⟨y,q,hy,hy⟩⟩

omit [Finite H.Rank] in
theorem strict_participates {s t : S} {k : H.Rank} {x : X s} {y : X t}
    (h : H.Strict k x y) : Participates H s k ∧ Participates H t k := by
  cases k with
  | inl r =>
    obtain ⟨q,hx,hy,_,_⟩ := h
    exact ⟨⟨x,q,hx,hx⟩,⟨y,q,hy,hy⟩⟩
  | inr r =>
    obtain ⟨q,hx,hy,_,_⟩ := h
    exact ⟨⟨x,q,hx,hx⟩,⟨y,q,hy,hy⟩⟩

/-- Forget the indices of a sort at ranks in which it does not participate.
    Those ranks impose no pair condition involving that sort. -/
noncomputable def placeBand (s : S) (a : Place H n) : BandChoice H n s := by
  classical
  exact ⟨fun k => if Participates H s k then a k else ⟨0,positive k⟩,
    fun k hk => by simp [hk]⟩

noncomputable def placeCopy (s : S) (a : Place H n) : Copy (nativeScheme H n) :=
  ⟨s,bandEquiv H n s (placeBand H positive s a)⟩

theorem placeCopy_label {s : S} (a : Place H n) {k : H.Rank} (h : Participates H s k) :
    copyLabels (nativeScheme H n) (placeCopy H positive s a) k = (a k).val := by
  classical
  change (((bandEquiv H n s).symm (bandEquiv H n s (placeBand H positive s a))).val k).val = _
  rw [Equiv.symm_apply_apply]
  simp [placeBand,h]

def copyPattern (P : Scheme S n) (c d : Copy P) : Pattern H.Rank :=
  fun k => cmp (copyLabels P c k) (copyLabels P d k)

theorem fits_placeCopy {s t : S} (a b : Place H n) (x : X s) (y : X t) :
    Fits H (pattern a b) x y ↔ Fits H (copyPattern H (nativeScheme H n)
      (placeCopy H positive s a) (placeCopy H positive t b)) x y := by
  have eq (k : H.Rank) (hs : Participates H s k) (ht : Participates H t k) :
      copyPattern H (nativeScheme H n) (placeCopy H positive s a) (placeCopy H positive t b) k = pattern a b k := by
    change cmp (copyLabels _ _ k) (copyLabels _ _ k) = _
    rw [placeCopy_label H positive a hs,placeCopy_label H positive b ht]
    rfl
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro k ht he
      have hp := together_participates H ht
      exact h.1 k ht ((eq k hp.1 hp.2).symm.trans he)
    · intro k ht he
      have hp := together_participates H ht
      exact h.2.1 k ht ((eq k hp.2 hp.1).symm.trans he)
    · intro k hs he
      have hp := strict_participates H hs
      exact h.2.2 k hs ((eq k hp.1 hp.2).symm.trans he)
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro k ht he
      have hp := together_participates H ht
      exact h.1 k ht ((eq k hp.1 hp.2).trans he)
    · intro k ht he
      have hp := together_participates H ht
      exact h.2.1 k ht ((eq k hp.2 hp.1).trans he)
    · intro k hs he
      have hp := strict_participates H hs
      exact h.2.2 k hs ((eq k hp.1 hp.2).trans he)

variable {P : Scheme S n} (M : Model.{0,v,0} (copyLanguage P A))

omit [Finite H.Rank] in
/-- Every visible fine label in an exact age lift has the index-domain
    property; a hidden label cannot be mistaken for a fine colour. -/
theorem read_visible {c d : Copy P} {x : X c.1} {y : X d.1} {p : A.Colour c.1 d.1}
    (hg : PairGood H (copyLabels P c) (copyLabels P d) x y)
    (hr : PairGood H (copyLabels P d) (copyLabels P c) y x)
    (he : pairProject H (copyLabels P c) (copyLabels P d) x y = Sum.inl p) :
    A.colour c.1 d.1 x y = p ∧ Fits H (copyPattern H P c d) x y := by
  have hv : ¬ ∃ k, H.Hidden k (copyLabels P c) (copyLabels P d) x y := by
    rintro ⟨k,hk⟩
    rw [pairProject_hidden H hk] at he
    cases he
  rw [pairProject_visible H hv] at he
  exact ⟨Sum.inl.inj he,(fits_labels_iff H _ _ _ _).mpr ⟨hg.1,hr.1,hv⟩⟩

abbrev FinePoint (P : Scheme S n) := Σ c : Copy P, X c.1

def FitsAt (P : Scheme S n) (x y : FinePoint (X := X) H P) : Prop :=
  Fits H (copyPattern H P x.1 y.1) x.2 y.2

omit [Finite H.Rank] in
theorem fitsAt_refl (P : Scheme S n) (x : FinePoint (X := X) H P) : FitsAt H P x x :=
  fits_diagonal H _ x.2

omit [Finite H.Rank] in
theorem fitsAt_symm (P : Scheme S n) {x y : FinePoint (X := X) H P}
    (h : FitsAt H P x y) : FitsAt H P y x := by
  have e : copyPattern H P y.1 x.1 = fun k => (copyPattern H P x.1 y.1 k).swap := by
    funext k; exact cmp_swap _ _
  change Fits H (copyPattern H P y.1 x.1) y.2 x.2
  rw [e]
  exact fits_swap H h

def FineFrame (P : Scheme S n) (L : List (FinePoint (X := X) H P)) (c : Copy P) :=
  {x : X c.1 // Sigma.mk c x ∈ L}

omit [Finite H.Rank] in
theorem fineFrame_finite (P : Scheme S n) (L : List (FinePoint (X := X) H P)) :
    FiniteFamily (FineFrame H P L) := by
  classical
  let f (z : Sigma (FineFrame H P L)) : {z : FinePoint (X := X) H P // z ∈ L.toFinset} :=
    ⟨⟨z.1,z.2.val⟩,List.mem_toFinset.mpr z.2.property⟩
  let : Finite (Sigma (FineFrame H P L)) := Finite.of_injective f (by
    rintro ⟨c,x⟩ ⟨d,y⟩ h
    have he := congrArg Subtype.val h
    change (Sigma.mk c x.val : FinePoint (X := X) H P) = Sigma.mk d y.val at he
    have hc : c = d := congrArg Sigma.fst he
    subst d
    have hv : x.val = y.val := by injection he
    exact congrArg (Sigma.mk c) (Subtype.ext hv))
  exact FiniteFamily.of_finite

omit [Finite H.Rank] in
/-- A whole fine display with the compatibility masks realizes in the
    exact copied age, with all its original labels visible. -/
theorem realize_visible_frame (ha : ExactAge H P M) (L : List (FinePoint (X := X) H P))
    (h : ∀ x ∈ L, ∀ y ∈ L, FitsAt H P x y) :
    ∃ g : Assignment (FineFrame H P L) M.Point,
      ∀ c d x y, M.colour c d (g c x) (g d y) = Sum.inl (A.colour c.1 d.1 x.val y.val) := by
  let f : Lift (X := X) P (FineFrame H P L) := fun _ x => x.val
  have hg (c d : Copy P) (x : FineFrame H P L c) (y : FineFrame H P L d) :=
    (fits_labels_iff H (copyLabels P c) (copyLabels P d) x.val y.val).mp
      (h ⟨c,x.val⟩ x.property ⟨d,y.val⟩ y.property)
  obtain ⟨hv,hm⟩ := (good_iff H P f).mpr (fun c d x y =>
    ⟨(hg c d x y).1,fun k hk => ((hg c d x y).2.2 ⟨k,hk⟩).elim⟩)
  obtain ⟨g,he⟩ := realize_assignment H P M ha (fineFrame_finite H P L) f hv hm
  exact ⟨g,fun c d x y => (he c d x y).trans (pairProject_visible H (hg c d x y).2.2)⟩

omit [Finite H.Rank] in
/-- In a specified native copied palette the actually realized visible
    colours are precisely the index domain. -/
theorem visible_pair_iff (ha : ExactAge H P M) (c d : Copy P) (p : A.Colour c.1 d.1) :
    (∃ x : M.Point c, ∃ y : M.Point d, M.colour c d x y = Sum.inl p) ↔
    Allowed H c.1 d.1 (copyPattern H P c d) p := by
  constructor
  · rintro ⟨x,y,hxy⟩
    let L : List (Sigma M.Point) := [⟨c,x⟩,⟨d,y⟩]
    let u : ProjectedOwnerReadout.Frame H P M L c := ⟨x,by simp [L]⟩
    let v : ProjectedOwnerReadout.Frame H P M L d := ⟨y,by simp [L]⟩
    obtain ⟨f,hv,hm,he⟩ := ProjectedOwnerReadout.lift_frame H P M ha L
    have hg := (good_iff H P f).mp ⟨hv,hm⟩
    obtain ⟨hp,hf⟩ := read_visible H (hg c d u v) (hg d c v u) ((he c d u v).trans hxy)
    exact ⟨f c u,f d v,hp,hf⟩
  · rintro ⟨x,y,hxy,hf⟩
    let u : FinePoint (X := X) H P := ⟨c,x⟩
    let v : FinePoint (X := X) H P := ⟨d,y⟩
    let L := [u,v]
    have h : ∀ i ∈ L, ∀ j ∈ L, FitsAt H P i j := by
      intro i hi j hj
      simp only [L,List.mem_cons,List.mem_nil_iff,or_false] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact fitsAt_refl H P u
      · exact hf
      · exact fitsAt_symm H P hf
      · exact fitsAt_refl H P v
    obtain ⟨g,he⟩ := realize_visible_frame H M ha L h
    let a : FineFrame H P L c := ⟨x,by simp [L,u]⟩
    let b : FineFrame H P L d := ⟨y,by simp [L,v]⟩
    exact ⟨g c a,g d b,(he c d a b).trans (congrArg Sum.inl hxy)⟩

omit [Finite H.Rank] in
/-- Fully visible triangles are tested jointly: three admissible colours
    form a projected triangle iff their original fine triangle is real. -/
theorem visible_triangle_iff (ha : ExactAge H P M) (c d e : Copy P)
    (p : A.Colour c.1 d.1) (q : A.Colour d.1 e.1) (r : A.Colour c.1 e.1) :
    Triangle M.palette c d e (Sum.inl p) (Sum.inl q) (Sum.inl r) ↔
    Allowed H c.1 d.1 (copyPattern H P c d) p ∧
      Allowed H d.1 e.1 (copyPattern H P d e) q ∧
      Allowed H c.1 e.1 (copyPattern H P c e) r ∧ Triangle A c.1 d.1 e.1 p q r := by
  constructor
  · rintro ⟨x,y,z,hxy,hyz,hxz⟩
    let L : List (Sigma M.Point) := [⟨c,x⟩,⟨d,y⟩,⟨e,z⟩]
    let u : ProjectedOwnerReadout.Frame H P M L c := ⟨x,by simp [L]⟩
    let v : ProjectedOwnerReadout.Frame H P M L d := ⟨y,by simp [L]⟩
    let w : ProjectedOwnerReadout.Frame H P M L e := ⟨z,by simp [L]⟩
    obtain ⟨f,hv,hm,he⟩ := ProjectedOwnerReadout.lift_frame H P M ha L
    have hg := (good_iff H P f).mp ⟨hv,hm⟩
    obtain ⟨hp,hp'⟩ := read_visible H (hg c d u v) (hg d c v u) ((he c d u v).trans hxy)
    obtain ⟨hq,hq'⟩ := read_visible H (hg d e v w) (hg e d w v) ((he d e v w).trans hyz)
    obtain ⟨hr,hr'⟩ := read_visible H (hg c e u w) (hg e c w u) ((he c e u w).trans hxz)
    exact ⟨⟨_,_,hp,hp'⟩,⟨_,_,hq,hq'⟩,⟨_,_,hr,hr'⟩,⟨_,_,_,hp,hq,hr⟩⟩
  · rintro ⟨⟨a,b,hab,hp⟩,⟨b',c',hbc,hq⟩,⟨a',c'',hac,hr⟩,x,y,z,hxy,hyz,hxz⟩
    have hp' := (fits_fine H (hab.trans hxy.symm)).mp hp
    have hq' := (fits_fine H (hbc.trans hyz.symm)).mp hq
    have hr' := (fits_fine H (hac.trans hxz.symm)).mp hr
    let u : FinePoint (X := X) H P := ⟨c,x⟩
    let v : FinePoint (X := X) H P := ⟨d,y⟩
    let w : FinePoint (X := X) H P := ⟨e,z⟩
    let L := [u,v,w]
    have h : ∀ i ∈ L, ∀ j ∈ L, FitsAt H P i j := by
      intro i hi j hj
      simp only [L,List.mem_cons,List.mem_nil_iff,or_false] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
      · exact fitsAt_refl H P u
      · exact hp'
      · exact hr'
      · exact fitsAt_symm H P hp'
      · exact fitsAt_refl H P v
      · exact hq'
      · exact fitsAt_symm H P hr'
      · exact fitsAt_symm H P hq'
      · exact fitsAt_refl H P w
    obtain ⟨g,he⟩ := realize_visible_frame H M ha L h
    let aa : FineFrame H P L c := ⟨x,by simp [L,u]⟩
    let bb : FineFrame H P L d := ⟨y,by simp [L,v]⟩
    let cc : FineFrame H P L e := ⟨z,by simp [L,w]⟩
    exact ⟨g c aa,g d bb,g e cc,(he c d aa bb).trans (congrArg Sum.inl hxy),
      (he d e bb cc).trans (congrArg Sum.inl hyz),(he c e aa cc).trans (congrArg Sum.inl hxz)⟩

/-- Read the actually realized visible palette, not the unused letters of
    the copy language. -/
def Visible (c d : Copy P) (p : A.Colour c.1 d.1) : Prop :=
  ∃ x : M.Point c, ∃ y : M.Point d, M.colour c d x y = Sum.inl p

abbrev RawCopyOp (P : Scheme S n) :=
  (c d : Copy P) → Word (A := A) c.1 d.1 → A.Colour c.1 d.1

/-- A common conservative WNU on the visible copied palettes, with
    converse and jointly realized fully visible triangle preservation.
    A raw operation may be arbitrary outside its realized domains. -/
structure CopyLaws (f : RawCopyOp (A := A) H P) : Prop where
  choice : ∀ c d (x : Word (A := A) c.1 d.1),
    (∀ i, Visible H M c d (x i)) → ∃ i, f c d x = x i
  weak : ∀ c d (x y : A.Colour c.1 d.1), Visible H M c d x → Visible H M c d y →
    f c d (tuple3 x x y) = f c d (tuple3 x y x) ∧
    f c d (tuple3 x y x) = f c d (tuple3 y x x)
  reverse : ∀ c d (x : Word (A := A) c.1 d.1) (y : Word (A := A) d.1 c.1),
    (∀ i, Visible H M c d (x i) ∧ Visible H M d c (y i) ∧ y i = A.converse c.1 d.1 (x i)) →
    f d c y = A.converse c.1 d.1 (f c d x)
  triangle : ∀ c d e (x : Word (A := A) c.1 d.1) (y : Word (A := A) d.1 e.1)
    (z : Word (A := A) c.1 e.1),
    (∀ i, Triangle M.palette c d e (Sum.inl (x i)) (Sum.inl (y i)) (Sum.inl (z i))) →
    Triangle M.palette c d e (Sum.inl (f c d x)) (Sum.inl (f d e y)) (Sum.inl (f c e z))

variable (N : Model.{0,v,0} (copyLanguage (nativeScheme H n) A))

theorem place_visible_iff (ha : ExactAge H (nativeScheme H n) N)
    (s t : S) (a b : Place H n) (p : A.Colour s t) :
    Visible H N (placeCopy H positive s a) (placeCopy H positive t b) p ↔
      Allowed H s t (pattern a b) p := by
  refine (visible_pair_iff H N ha (placeCopy H positive s a) (placeCopy H positive t b) p).trans ?_
  constructor <;> rintro ⟨x,y,h,hf⟩
  · exact ⟨x,y,h,(fits_placeCopy H positive a b x y).mpr hf⟩
  · exact ⟨x,y,h,(fits_placeCopy H positive a b x y).mp hf⟩

theorem place_laws (ha : ExactAge H (nativeScheme H n) N)
    {f : RawCopyOp (A := A) H (nativeScheme H n)} (hf : CopyLaws H N f) :
    PlaceLaws H (fun s t a b x => f (placeCopy H positive s a) (placeCopy H positive t b) x) := by
  constructor
  · intro s t a b x h
    exact hf.choice (placeCopy H positive s a) (placeCopy H positive t b) x (fun i => (place_visible_iff H positive N ha s t a b (x i)).mpr (h i))
  · intro s t a b x y hx hy
    exact hf.weak (placeCopy H positive s a) (placeCopy H positive t b) x y ((place_visible_iff H positive N ha s t a b x).mpr hx)
      ((place_visible_iff H positive N ha s t a b y).mpr hy)
  · intro s t a b x y h
    exact hf.reverse (placeCopy H positive s a) (placeCopy H positive t b) x y (fun i =>
      ⟨(place_visible_iff H positive N ha s t a b (x i)).mpr (h i).1,
        (place_visible_iff H positive N ha t s b a (y i)).mpr (h i).2.1,(h i).2.2⟩)
  · intro s t r a b c x y z h
    let ca := placeCopy H positive s a
    let cb := placeCopy H positive t b
    let cc := placeCopy H positive r c
    have ht (i : Fin 3) : Triangle N.palette ca cb cc (Sum.inl (x i)) (Sum.inl (y i)) (Sum.inl (z i)) := by
      apply (visible_triangle_iff H N ha ca cb cc (x i) (y i) (z i)).mpr
      obtain ⟨px,py,he,hp⟩ := (h i).1
      obtain ⟨qy,qz,he',hq⟩ := (h i).2.1
      obtain ⟨rx,rz,he'',hr⟩ := (h i).2.2.1
      exact ⟨⟨px,py,he,(fits_placeCopy H positive a b px py).mp hp⟩,
        ⟨qy,qz,he',(fits_placeCopy H positive b c qy qz).mp hq⟩,
        ⟨rx,rz,he'',(fits_placeCopy H positive a c rx rz).mp hr⟩,(h i).2.2.2⟩
    exact ((visible_triangle_iff H N ha ca cb cc _ _ _).mp (hf.triangle ca cb cc x y z ht)).2.2.2

/-- From common operations on the actual native copies at every sufficiently
    large size, obtain one conservative WNU on the fixed index table. -/
theorem native_common_wnu
    (available : ∀ n : H.Rank → Nat, (∀ k, 3 ≤ n k) →
      ∃ N : Model.{0,v,0} (copyLanguage (nativeScheme H n) A),
        ExactAge H (nativeScheme H n) N ∧
          ∃ f : RawCopyOp (A := A) H (nativeScheme H n), CopyLaws H N f) :
    ∃ f : Op3 (Domain H), Conservative f ∧ WNU f ∧ Preserves (table H) f := by
  apply common_wnu H
  intro n hn
  obtain ⟨N,ha,f,hf⟩ := available n hn
  let positive : ∀ k, 0 < n k := fun k => by have := hn k; omega
  exact ⟨_,place_laws H positive N ha hf⟩

end Native

end NspFormalization.HierarchicalIndexTable
