import NspFormalization.SafeNativeRowPlacement

namespace NspFormalization.SafeNativeRowCompiler
open OrderPlacement OrderPlacement.LocalOrder SafeComponentIndependence SafeComponentProduct
open SafeNativeRowPlacement RowSearch
universe v a y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Membership
variable {J : S → Type v} {g : Assignment J X} {Q : Type a} [LinearOrder Q]
variable (L : LocalOrder A g Q)

/-- Read membership from any actual point of the component. -/
structure DomainReader where
  allowed : ∀ t r, A.Colour t r → Prop
  reads : ∀ t r (x : X t) (z : X r), L.Domain t x →
    (allowed t r (A.colour t r x z) ↔ L.Domain r z)

end Membership
section Native
open TopSlice SafeComponentOrder CutRigidity
variable {Y : Type y} (C : Chart A Y) (q : Y)
variable {Q : Type v} [LinearOrder Q]
variable (act : CutRigidity.Action (Relabelling (C.palette q)) Q)
variable (base : OpenCut Q) {ref : S} (p : C.Point q ref)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)

/-- The native mixed component has this reader even if its chosen block
    representative is not on the reference sort. -/
def nativeReader : DomainReader (localOrder C q act base hh p) where
  allowed t r c := HasReading C q act r ∧ SameParent C q t r c
  reads t r x z hx := by
    obtain ⟨hx',_⟩ := (local_domain C q act base hh p t x).mp hx
    rw [local_domain C q act base hh p r z]
    exact ⟨fun h => ⟨(same_parent_left C q hh (⟨x,hx'⟩ : C.Point q t) z).mp h.2,h.1⟩,
      fun h => ⟨h.2,(same_parent_left C q hh (⟨x,hx'⟩ : C.Point q t) z).mpr h.1⟩⟩

end Native
section Partition
variable {K : Type v} {B : K → Type v} {V : S → Type v}
variable {J : K → S → Type v} {g : ∀ k, Assignment (J k) X}
variable {Q : K → Type a} [∀ k, LinearOrder (Q k)]
variable (L : ∀ k, LocalOrder A (g k) (Q k)) (reader : ∀ k, DomainReader (L k))
variable (tag : ∀ k, Sigma V → Option (B k)) (node : ∀ k, B k → Sigma V)
variable (anchor : ∀ k, B k)

/-- The anchor is one of the displayed blocks; its membership is already
    enforced by Valid. Nonparticipating components need not be displayed. -/
def membershipList (k : K) (i : Sigma V) : BinaryConstraint A V :=
  ⟨(node k (anchor k)).1,i.1,(node k (anchor k)).2,i.2,
    fun c => match tag k i with
      | none => ¬ (reader k).allowed _ _ c
      | some _ => (reader k).allowed _ _ c⟩

def tieList (k : K) (i : Sigma V) (b : B k) : BinaryConstraint A V :=
  ⟨i.1,(node k b).1,i.2,(node k b).2,fun c => ¬ (L k).differentList _ _ c⟩

variable [Finite K]
/-- Use a covering list of the entire network, not just its selected display. -/
noncomputable def partitionLists (hV : FiniteFamily V) : List (BinaryConstraint A V) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  exact Finset.univ.toList.flatMap fun k => (Classical.choose hV).flatMap fun i =>
    membershipList L reader tag node anchor k i ::
      (match tag k i with | none => [] | some b => [tieList L node k i b])

omit [Finite K] in
theorem membership_iff (w : Assignment V X) (k : K) (i : Sigma V)
    (hd : (L k).Domain (node k (anchor k)).1 (w (node k (anchor k)).1 (node k (anchor k)).2)) :
    (membershipList L reader tag node anchor k i).Holds w ↔
      (match tag k i with
       | none => ¬ (L k).Domain i.1 (w i.1 i.2)
       | some _ => (L k).Domain i.1 (w i.1 i.2)) := by
  have h := (reader k).reads (node k (anchor k)).1 i.1 (w (node k (anchor k)).1 (node k (anchor k)).2) (w i.1 i.2) hd
  cases ht : tag k i with
  | none => simpa [membershipList,BinaryConstraint.Holds,ht] using not_congr h
  | some b => simpa [membershipList,BinaryConstraint.Holds,ht] using h

omit [Finite K] in
theorem tie_iff (w : Assignment V X) (k : K) (i : Sigma V) (b : B k)
    (hi : (L k).Domain i.1 (w i.1 i.2))
    (hb : (L k).Domain (node k b).1 (w (node k b).1 (node k b).2)) :
    (tieList L node k i b).Holds w ↔ (L k).value i.1 (w i.1 i.2) = networkPos (L k) (node k) w b := by
  classical
  exact (not_congr ((L k).different_iff hi hb)).trans not_not

/-- Exact binary compilation of the full partition condition. -/
theorem partition_iff (hV : FiniteFamily V) (w : Assignment V X)
    (hd : ∀ k b, (L k).Domain (node k b).1 (w (node k b).1 (node k b).2)) :
    Partitioned L tag node w ↔ ∀ c ∈ partitionLists L reader tag node anchor hV, c.Holds w := by
  classical
  let cs := partitionLists L reader tag node anchor hV
  have memD (k : K) (i : Sigma V) : membershipList L reader tag node anchor k i ∈ cs := by
    unfold cs partitionLists
    apply List.mem_flatMap.mpr
    refine ⟨k,by simp,List.mem_flatMap.mpr ⟨i,Classical.choose_spec hV i,?_⟩⟩
    exact List.mem_cons_self
  have memT (k : K) (i : Sigma V) (b : B k) (he : tag k i = some b) : tieList L node k i b ∈ cs := by
    unfold cs partitionLists
    apply List.mem_flatMap.mpr
    refine ⟨k,by simp,List.mem_flatMap.mpr ⟨i,Classical.choose_spec hV i,?_⟩⟩
    simp [he]
  constructor
  · intro hp c hc
    change c ∈ cs at hc
    unfold cs partitionLists at hc
    obtain ⟨k,_,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨i,_,hc⟩ := List.mem_flatMap.mp hc
    rcases List.mem_cons.mp hc with he | he
    · subst c
      apply (membership_iff L reader tag node anchor w k i (hd k (anchor k))).mpr
      cases htag : tag k i with
      | none => exact (hp k).1 i htag
      | some b => exact ((hp k).2 i b htag).1
    · cases htag : tag k i with
      | none => simp [htag] at he
      | some b =>
        simp only [htag,List.mem_singleton] at he
        subst c
        exact (tie_iff L node w k i b ((hp k).2 i b htag).1 (hd k b)).mpr ((hp k).2 i b htag).2
  · intro hw k
    constructor
    · intro i he
      have h := (membership_iff L reader tag node anchor w k i (hd k (anchor k))).mp (hw _ (memD k i))
      simpa only [he] using h
    · intro i b he
      have h := (membership_iff L reader tag node anchor w k i (hd k (anchor k))).mp (hw _ (memD k i))
      have hi : (L k).Domain i.1 (w i.1 i.2) := by simpa only [he] using h
      exact ⟨hi,(tie_iff L node w k i b hi (hd k b)).mp (hw _ (memT k i b he))⟩

theorem valid_partition_iff (hV : FiniteFamily V) (cs : List (BinaryConstraint A V)) (w : Assignment V X) :
    SafeComponentProduct.Valid L node (partitionLists L reader tag node anchor hV ++ cs) w ↔
      Partitioned L tag node w ∧ SafeComponentProduct.Valid L node cs w := by
  simp only [SafeComponentProduct.Valid,List.mem_append]
  constructor
  · rintro ⟨hd,hi,hcs⟩
    exact ⟨(partition_iff L reader tag node anchor hV w hd).mpr (fun c hc => hcs c (Or.inl hc)),hd,hi,fun c hc => hcs c (Or.inr hc)⟩
  · rintro ⟨hp,hd,hi,hcs⟩
    exact ⟨hd,hi,fun c hc => hc.elim ((partition_iff L reader tag node anchor hV w hd).mp hp c) (hcs c)⟩

end Partition
section Relaxation
variable {K : Type v} {B : K → Type v} {V : S → Type v}
variable {J : K → S → Type v} {g : ∀ k, Assignment (J k) X}
variable {Q : K → Type a} [∀ k, LinearOrder (Q k)]
variable (L : ∀ k, LocalOrder A (g k) (Q k))
variable (tag : ∀ k, Sigma V → Option (B k)) (node : ∀ k, B k → Sigma V)
variable (xs : ∀ k, List (B k))

/-- A strict list between two different blocks, read in the direction of
    the proposed final order. Its endpoints may be any representatives. -/
structure Edge where
  factor : K
  leftBlock : B factor
  rightBlock : B factor
  before : Before (xs factor) leftBlock rightBlock
  constraint : BinaryConstraint A V
  left_tag : tag factor ⟨constraint.s,constraint.left⟩ = some leftBlock
  right_tag : tag factor ⟨constraint.t,constraint.right⟩ = some rightBlock

variable {tag xs}
namespace Edge
/-- Reverse colours, not the underlying real sorts. -/
def swapConstraint (c : BinaryConstraint A V) : BinaryConstraint A V :=
  ⟨c.t,c.s,c.right,c.left,fun d => c.allowed (A.converse c.t c.s d)⟩

theorem swap_iff (c : BinaryConstraint A V) (w : Assignment V X) :
    (swapConstraint c).Holds w ↔ c.Holds w := by
  change c.allowed (A.converse c.t c.s (A.colour c.t c.s (w c.t c.right) (w c.s c.left))) ↔ _
  rw [← A.colour_converse]
  rfl

/-- Orient any strict list, without requiring the input to be oriented. -/
noncomputable def orient (k : K) (a b : B k) (c : BinaryConstraint A V)
    (ha : tag k ⟨c.s,c.left⟩ = some a) (hb : tag k ⟨c.t,c.right⟩ = some b)
    (hne : a ≠ b) (hall : ∀ k x, x ∈ xs k) : Edge (A := A) tag xs := by
  classical
  exact if h : Before (xs k) a b then ⟨k,a,b,h,c,ha,hb⟩
    else ⟨k,b,a,(Before.total (hall k a) (hall k b) hne).resolve_left h,swapConstraint c,hb,ha⟩

theorem orient_iff (k : K) (a b : B k) (c : BinaryConstraint A V)
    (ha : tag k ⟨c.s,c.left⟩ = some a) (hb : tag k ⟨c.t,c.right⟩ = some b)
    (hne : a ≠ b) (hall : ∀ k x, x ∈ xs k) (w : Assignment V X) :
    (orient (xs := xs) (tag := tag) k a b c ha hb hne hall).constraint.Holds w ↔ c.Holds w := by
  classical
  by_cases h : Before (xs k) a b
  · simp [orient,h]
  · simpa [orient,h] using swap_iff c w

/-- Backwards colours impose no restriction in the intermediate instance. -/
def relaxed (e : Edge (A := A) tag xs) : BinaryConstraint A V :=
  { e.constraint with allowed := fun c => e.constraint.allowed c ∨
    (L e.factor).lessList e.constraint.t e.constraint.s (A.converse e.constraint.s e.constraint.t c) }

theorem relaxed_iff (e : Edge (A := A) tag xs) (w : Assignment V X)
    (hp : Partitioned L tag node w) :
    (relaxed L e).Holds w ↔ e.constraint.Holds w ∨
      networkPos (L e.factor) (node e.factor) w e.rightBlock <
      networkPos (L e.factor) (node e.factor) w e.leftBlock := by
  have hl := (hp e.factor).2 ⟨e.constraint.s,e.constraint.left⟩ e.leftBlock e.left_tag
  have hr := (hp e.factor).2 ⟨e.constraint.t,e.constraint.right⟩ e.rightBlock e.right_tag
  change (e.constraint.Holds w ∨ (L e.factor).lessList _ _ (A.converse _ _ (A.colour _ _ (w _ e.constraint.left) (w _ e.constraint.right)))) ↔ _
  rw [← A.colour_converse,← (L e.factor).reads _ _ _ _ hr.1 hl.1,hr.2,hl.2]

end Edge

variable (reader : ∀ k, DomainReader (L k)) (anchor : ∀ k, B k) [Finite K]
variable (base : List (BinaryConstraint A V)) (es : List (Edge (A := A) tag xs))

/-- The actual finite intermediate instance, with full partition pins. -/
noncomputable def intermediate (hV : FiniteFamily V) : List (BinaryConstraint A V) :=
  partitionLists L reader tag node anchor hV ++ (base ++ es.map (Edge.relaxed L))

theorem intermediate_iff (hV : FiniteFamily V) (w : Assignment V X) :
    SafeComponentProduct.Valid L node (intermediate L node reader anchor base es hV) w ↔
    Partitioned L tag node w ∧ SafeComponentProduct.Valid L node base w ∧
      ∀ e ∈ es, e.constraint.Holds w ∨
        networkPos (L e.factor) (node e.factor) w e.rightBlock < networkPos (L e.factor) (node e.factor) w e.leftBlock := by
  rw [intermediate,valid_partition_iff]
  constructor
  · rintro ⟨hp,hd,hi,hcs⟩
    refine ⟨hp,⟨hd,hi,fun c hc => hcs c (List.mem_append_left _ hc)⟩,?_⟩
    intro e he
    exact (e.relaxed_iff L node w hp).mp (hcs _ (List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩)))
  · rintro ⟨hp,⟨hd,hi,hbase⟩,he⟩
    refine ⟨hp,hd,hi,?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hbase c hc
    · obtain ⟨e,hm,rfl⟩ := List.mem_map.mp hc
      exact (e.relaxed_iff L node w hp).mpr (he e hm)

/-- Recover exactly the original strict lists after attaining the trial order. -/
theorem full_of_intermediate (hV : FiniteFamily V) (w : Assignment V X)
    (hw : SafeComponentProduct.Valid L node (intermediate L node reader anchor base es hV) w)
    (ho : SafeNativeRowPlacement.Realizes L Sigma.fst node xs (fun i : Sigma V => w i.1 i.2)) :
    Partitioned L tag node w ∧ SafeComponentProduct.Valid L node (base ++ es.map Edge.constraint) w := by
  obtain ⟨hp,hb,he⟩ := (intermediate_iff L node reader anchor base es hV w).mp hw
  refine ⟨hp,hb.1,hb.2.1,?_⟩
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hb.2.2 c hc
  · obtain ⟨e,hm,rfl⟩ := List.mem_map.mp hc
    exact (he e hm).resolve_right (not_lt_of_ge (le_of_lt (ho e.factor e.leftBlock e.rightBlock e.before)))

end Relaxation
section Orders
variable {B : Type v}

/-- Reverse every noncentral block, and place the selected centre at
    the beginning or end according to the chosen orientation. -/
noncomputable def placedOrder (xs : List B) (centre : Option B) (front : Bool) : List B := by
  classical
  exact match centre with
    | none => xs.reverse
    | some c => if front then c :: (drop c xs).reverse else (drop c xs).reverse ++ [c]

theorem placed_valid (xs : List B) (hn : xs.Nodup) (hall : ∀ b : B, b ∈ xs)
    (centre : Option B) (front : Bool) : (placedOrder xs centre front).Nodup ∧ ∀ b, b ∈ placedOrder xs centre front := by
  classical
  cases centre with
  | none => exact ⟨List.nodup_reverse.mpr hn,fun b => List.mem_reverse.mpr (hall b)⟩
  | some c =>
    have hnd : (drop c xs).Nodup := hn.filter _
    have hnc : c ∉ (drop c xs).reverse := by simp [mem_drop]
    have hmem (b : B) : b = c ∨ b ∈ (drop c xs).reverse := by
      by_cases h : b = c
      · exact Or.inl h
      · exact Or.inr (List.mem_reverse.mpr ((mem_drop c b xs).mpr ⟨hall b,h⟩))
    cases front
    · refine ⟨?_,?_⟩
      · rw [show placedOrder xs (some c) false = (drop c xs).reverse ++ [c] from rfl]
        exact List.nodup_append.mpr ⟨List.nodup_reverse.mpr hnd,by simp,by
          intro a ha b hb he
          have h : b = c := List.mem_singleton.mp hb
          exact hnc (Eq.mp (congrArg (fun z => z ∈ (drop c xs).reverse) (he.trans h)) ha)⟩
      · intro b
        change b ∈ (drop c xs).reverse ++ [c]
        rcases hmem b with h | h <;> simp [h]
    · refine ⟨?_,?_⟩
      · change (c :: (drop c xs).reverse).Nodup
        exact List.nodup_cons.mpr ⟨hnc,List.nodup_reverse.mpr hnd⟩
      · intro b; exact List.mem_cons.mpr (hmem b)

/-- Only selected centre spokes can agree with the trial orientation. -/
theorem placed_forward (xs : List B) (hn : xs.Nodup) (centre : Option B) (front : Bool)
    {a b : B} (ht : Before xs a b) (hp : Before (placedOrder xs centre front) a b) :
    if front then centre = some a else centre = some b := by
  classical
  cases centre with
  | none => exact (ht.asymmetric hn (Before.reverse_iff.mp hp)).elim
  | some c =>
    cases front
    · change Before ((drop c xs).reverse ++ [c]) a b at hp
      rcases Before.append_iff.mp hp with h | h | ⟨_,h⟩
      · exact (ht.asymmetric hn (Before.of_drop (Before.reverse_iff.mp h))).elim
      · rcases Before.cons_iff.mp h with ⟨_,h⟩ | h
        · simp at h
        · exact (Before.not_nil h).elim
      · exact congrArg some (List.mem_singleton.mp h).symm
    · change Before (c :: (drop c xs).reverse) a b at hp
      rcases Before.cons_iff.mp hp with ⟨h,_⟩ | h
      · exact congrArg some h.symm
      · exact (ht.asymmetric hn (Before.of_drop (Before.reverse_iff.mp h))).elim

theorem placed_centre (xs : List B) (hall : ∀ b : B, b ∈ xs) (c b : B) (hne : b ≠ c) (front : Bool) :
    if front then Before (placedOrder xs (some c) front) c b else Before (placedOrder xs (some c) front) b c := by
  classical
  have hm := List.mem_reverse.mpr ((mem_drop c b xs).mpr ⟨hall b,hne⟩)
  cases front
  · change Before ((drop c xs).reverse ++ [c]) b c
    exact Before.append_iff.mpr (Or.inr (Or.inr ⟨hm,by simp⟩))
  · change Before (c :: (drop c xs).reverse) c b
    exact .here hm

end Orders

section Rows
variable {K : Type v} [Finite K] {B : K → Type v} [∀ k, Finite (B k)] {V : S → Type v}
variable {J : K → S → Type v} {g : ∀ k, Assignment (J k) X}
variable {Q : K → Type a} [∀ k, LinearOrder (Q k)]
variable (L : ∀ k, LocalOrder A (g k) (Q k))
variable (tag : ∀ k, Sigma V → Option (B k)) (node : ∀ k, B k → Sigma V)
variable (xs : ∀ k, List (B k))
variable (reader : ∀ k, DomainReader (L k)) (anchor : ∀ k, B k)
variable (base : List (BinaryConstraint A V)) (es : List (Edge (A := A) tag xs))
variable (centre : ∀ k, Option (B k)) (front : K → Bool)

variable {tag xs}
def selected (e : Edge (A := A) tag xs) : Prop :=
  if front e.factor then centre e.factor = some e.leftBlock else centre e.factor = some e.rightBlock

variable (xs)
def tested (k : K) (b : B k) : Prop := ∃ c, centre k = some c ∧
  (if front k then Before (xs k) c b else Before (xs k) b c)

def rowComparison (p : Comparison B) : Prop := Before (xs p.1) p.2.1 p.2.2 ∧
  (if front p.1 then centre p.1 = some p.2.1 else centre p.1 = some p.2.2)

variable {xs}
noncomputable def rowBase : List (BinaryConstraint A V) := by
  classical
  exact base ++ (es.filter fun e => decide (selected centre front e)).map Edge.constraint

variable (xs)
noncomputable def rowComparisons : List (Comparison B) := by
  classical
  let : Fintype (Comparison B) := Fintype.ofFinite (Comparison B)
  exact Finset.univ.toList.filter fun p => decide (rowComparison xs centre front p)

variable {xs}
/-- A concrete query restores the chosen centre spokes, and enforces
    their strict signs and all the original partition pins. -/
noncomputable def rowNetwork (hV : FiniteFamily V) : List (BinaryConstraint A V) :=
  partitionLists L reader tag node anchor hV ++
    (rowBase base es centre front ++ (rowComparisons xs centre front).map (comparisonList L node))

variable (xs)
theorem rowComparison_mem (p : Comparison B) : p ∈ rowComparisons xs centre front ↔ rowComparison xs centre front p := by
  classical
  simp [rowComparisons]

variable {xs}
variable [∀ k, DenselyOrdered (Q k)] [∀ k, NoMinOrder (Q k)] [∀ k, NoMaxOrder (Q k)]
variable [∀ k, Nonempty (Q k)]
variable (ref : K → S) (P : ∀ k, Geometry (L k) (ref k))
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hsep : ∀ k l, k ≠ l → ∀ t x, (L l).Domain t x → ¬ (L k).Domain t x)

include P hn hh hsep in
/-- Real row feasibility yields the corresponding first/last witness of J.
    No abstract row placement or prepending assumption is used here. -/
theorem placed_intermediate (hV : FiniteFamily V) (w : Assignment V X)
    (hw : SafeComponentProduct.Valid L node (rowNetwork L node reader anchor base es centre front hV) w)
    (hnode : ∀ k b, tag k (node k b) = some b)
    (hnd : ∀ k, (xs k).Nodup) (hall : ∀ k b, b ∈ xs k)
    (hbase : ∀ c ∈ base, ∀ k, tag k ⟨c.s,c.left⟩ = none ∨ tag k ⟨c.t,c.right⟩ = none ∨
      tag k ⟨c.s,c.left⟩ = tag k ⟨c.t,c.right⟩) :
    ∃ z, SafeComponentProduct.Valid L node (intermediate L node reader anchor base es hV) z ∧
      ∀ k i j, Before (placedOrder (xs k) (centre k) (front k)) i j →
        networkPos (L k) (node k) z i < networkPos (L k) (node k) z j := by
  classical
  let placed (k : K) := placedOrder (xs k) (centre k) (front k)
  have hv (k : K) := placed_valid (xs k) (hnd k) (hall k) (centre k) (front k)
  obtain ⟨hp,hw'⟩ := (valid_partition_iff L reader tag node anchor hV _ w).mp hw
  obtain ⟨hb,hcmp⟩ := (append_iff L node (rowBase base es centre front) w (rowComparisons xs centre front)).mp hw'
  have hs (c : BinaryConstraint A V) (hc : c ∈ rowBase base es centre front) :
      FamilyProtected tag centre (tested xs centre front) ⟨c.s,c.left⟩ ⟨c.t,c.right⟩ := by
    intro k
    rcases List.mem_append.mp hc with hm | hm
    · rcases hbase c hm k with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
      have he' : selected centre front e := of_decide_eq_true (List.mem_filter.mp he).2
      by_cases hk : k = e.factor
      · subst k
        unfold selected at he'
        cases hf : front e.factor with
        | false =>
          simp only [hf,Bool.false_eq_true,ite_false] at he'
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e.right_tag.trans he'.symm,e.leftBlock,e.left_tag,
            ⟨e.rightBlock,he',by simpa [hf] using e.before⟩⟩)))
        | true =>
          simp only [hf,ite_true] at he'
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.left_tag.trans he'.symm,e.rightBlock,e.right_tag,
            ⟨e.leftBlock,he',by simpa [hf] using e.before⟩⟩)))
      · left
        cases ht : tag k ⟨e.constraint.s,e.constraint.left⟩ with
        | none => rfl
        | some b => exact (hsep k e.factor hk _ _ ((hp e.factor).2 _ _ e.left_tag).1 ((hp k).2 _ _ ht).1).elim
  have hside (k : K) (b c : B k) (hc : centre k = some c) (hne : b ≠ c) (ht : tested xs centre front k b) :
      (Before (placed k) c b ∧ networkPos (L k) (node k) w c < networkPos (L k) (node k) w b) ∨
        (Before (placed k) b c ∧ networkPos (L k) (node k) w b < networkPos (L k) (node k) w c) := by
    obtain ⟨d,hd,ht⟩ := ht
    have he : c = d := Option.some.inj (hc.symm.trans hd)
    subst d
    have hplace := placed_centre (xs k) (hall k) c b hne (front k)
    cases hf : front k with
    | false =>
      have h : rowComparison xs centre front ⟨k,b,c⟩ := ⟨by simpa [hf] using ht,by simp [hf,hc]⟩
      exact Or.inr ⟨by simpa [placed,hc,hf] using hplace,hcmp _ ((rowComparison_mem xs centre front _).mpr h)⟩
    | true =>
      have h : rowComparison xs centre front ⟨k,c,b⟩ := ⟨by simpa [hf] using ht,by simp [hf,hc]⟩
      exact Or.inl ⟨by simpa [placed,hc,hf] using hplace,hcmp _ ((rowComparison_mem xs centre front _).mpr h)⟩
  obtain ⟨z,hz,hvalid,horder⟩ := network_rearrange L ref P hn hh tag node hV (rowBase base es centre front) w centre
    (tested xs centre front) placed hnode hp hb hsep (fun k => (hv k).1) (fun k => (hv k).2) hs hside
  refine ⟨z,(intermediate_iff L node reader anchor base es hV z).mpr ⟨hz,⟨hvalid.1,hvalid.2.1,fun c hc =>
    hvalid.2.2 c (List.mem_append_left _ hc)⟩,?_⟩,horder⟩
  intro e he
  have hne : e.leftBlock ≠ e.rightBlock := by
    intro h; exact (e.before.asymmetric (hnd e.factor)) (by simpa only [h] using e.before)
  rcases Before.total ((hv e.factor).2 e.leftBlock) ((hv e.factor).2 e.rightBlock) hne with h | h
  · have hs' : selected centre front e := placed_forward (xs e.factor) (hnd e.factor) (centre e.factor) (front e.factor) e.before h
    exact Or.inl (hvalid.2.2 e.constraint (List.mem_append_right _ (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,decide_eq_true hs'⟩,rfl⟩)))
  · exact Or.inr (horder e.factor e.rightBlock e.leftBlock h)

end Rows
section Assembly
open SafeComponentDisplay Cslib.Complexity
variable {K : Type v} [Finite K] {B : K → Type v} [∀ k, Finite (B k)] {V : S → Type v}
variable {J : K → S → Type v} {g : ∀ k, Assignment (J k) X}
variable {Q : K → Type a} [∀ k, LinearOrder (Q k)]
variable (L : ∀ k, LocalOrder A (g k) (Q k))
variable {tag : ∀ k, Sigma V → Option (B k)} (node : ∀ k, B k → Sigma V)
variable {xs : ∀ k, List (B k)}
variable (reader : ∀ k, DomainReader (L k)) (anchor : ∀ k, B k)
variable (base : List (BinaryConstraint A V)) (es : List (Edge (A := A) tag xs))

/-- The selected centre is in exactly one actual component. -/
noncomputable def oneCentre (k : K) (b : B k) (l : K) : Option (B l) := by
  classical
  exact if h : l = k then some (h.symm ▸ b) else none

omit [Finite K] [∀ k, Finite (B k)] in
@[simp] theorem oneCentre_self (k : K) (b : B k) : oneCentre k b k = some b := by
  classical
  simp [oneCentre]

variable (front : K → Bool)

theorem rowNetwork_none (hV : FiniteFamily V) :
    rowNetwork L node reader anchor base es (fun _ => none) front hV =
      partitionLists L reader tag node anchor hV ++ base := by
  classical
  have h₁ : ∀ e : Edge (A := A) tag xs, ¬ selected (fun _ => none) front e := by
    intro e; cases h : front e.factor <;> simp [selected,h]
  have h₂ : ∀ p : Comparison B, ¬ rowComparison xs (fun _ => none) front p := by
    intro p; cases h : front p.1 <;> simp [rowComparison,h]
  simp [rowNetwork,rowBase,rowComparisons,h₁,h₂]

/-- Every solution in the requested full order solves every one-centre
    query (indeed every simultaneous selection of centre spokes). -/
theorem row_of_full (hV : FiniteFamily V) (w : Assignment V X)
    (hp : Partitioned L tag node w) (hw : SafeComponentProduct.Valid L node (base ++ es.map Edge.constraint) w)
    (ho : ∀ k i j, Before (xs k) i j → networkPos (L k) (node k) w i < networkPos (L k) (node k) w j)
    (centre : ∀ k, Option (B k)) :
    SafeComponentProduct.Valid L node (rowNetwork L node reader anchor base es centre front hV) w := by
  apply (valid_partition_iff L reader tag node anchor hV _ w).mpr
  refine ⟨hp,(append_iff L node (rowBase base es centre front) w (rowComparisons xs centre front)).mpr ⟨?_,?_⟩⟩
  · refine ⟨hw.1,hw.2.1,?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hm | hm
    · exact hw.2.2 c (List.mem_append_left _ hm)
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
      exact hw.2.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨e,(List.mem_filter.mp he).1,rfl⟩))
  · intro p hp'
    exact ho p.1 p.2.1 p.2.2 ((rowComparison_mem xs centre front p).mp hp').1

variable [∀ k, DenselyOrdered (Q k)] [∀ k, NoMinOrder (Q k)] [∀ k, NoMaxOrder (Q k)]
variable [∀ k, Nonempty (Q k)]
variable (ref : K → S) (P : ∀ k, Geometry (L k) (ref k))
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hsep : ∀ k l, k ≠ l → ∀ t x, (L l).Domain t x → ¬ (L k).Domain t x)
variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)] [∀ t r, Finite (A.Colour t r)]

include hh in
/-- There is a choice of directions supplied by native nonhardness. -/
theorem exists_directions (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hJ : ∀ k, FiniteFamily (J k)) :
    ∃ front : K → Bool, ∀ k, if front k then (familyReference L ref P k).PrependRule
      else (familyReference L ref P k).reverse.PrependRule := by
  classical
  let front (k : K) := decide ((familyReference L ref P k).PrependRule)
  refine ⟨front,?_⟩
  intro k
  rcases family_orientation L ref P hh hno hJ k with h | h
  · simp [front,h]
  · by_cases hf : (familyReference L ref P k).PrependRule
    · simp [front,hf]
    · simp [front,hf,h]

include P hn hh hsep in
/-- Fixed-parent, fixed-partition strict row sufficiency, in the actual
    finite network. Every query uses the original palette and domain pins.
    No independent abstract placement, product, or prepend axiom remains. -/
theorem strict_rows_suffice (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hJ : ∀ k, FiniteFamily (J k)) (hV : FiniteFamily V)
    (hnode : ∀ k b, tag k (node k b) = some b)
    (hnd : ∀ k, (xs k).Nodup) (hall : ∀ k b, b ∈ xs k)
    (hbase : ∀ c ∈ base, ∀ k, tag k ⟨c.s,c.left⟩ = none ∨ tag k ⟨c.t,c.right⟩ = none ∨
      tag k ⟨c.s,c.left⟩ = tag k ⟨c.t,c.right⟩)
    (hdir : ∀ k, if front k then (familyReference L ref P k).PrependRule else
      (familyReference L ref P k).reverse.PrependRule)
    (hb : ∃ w, SafeComponentProduct.Valid L node (partitionLists L reader tag node anchor hV ++ base) w)
    (hr : ∀ k b, ∃ w, SafeComponentProduct.Valid L node (rowNetwork L node reader anchor base es (oneCentre k b) front hV) w) :
    ∃ w, Partitioned L tag node w ∧ SafeComponentProduct.Valid L node (base ++ es.map Edge.constraint) w ∧
      ∀ k i j, Before (xs k) i j → networkPos (L k) (node k) w i < networkPos (L k) (node k) w j := by
  obtain ⟨w,hw⟩ := hb
  have hw' : SafeComponentProduct.Valid L node (rowNetwork L node reader anchor base es (fun _ => none) front hV) w := by
    rwa [rowNetwork_none]
  obtain ⟨z,hz,_⟩ := placed_intermediate L node reader anchor base es (fun _ => none) front ref P hn hh hsep hV w hw' hnode hnd hall hbase
  let cs := intermediate L node reader anchor base es hV
  have hf (k : K) : ((familyReference L ref P k).PrependRule ∧ ∀ x : B k, ∃ u,
      SafeComponentProduct.Valid L node cs u ∧ ∀ y, y ≠ x →
        networkPos (L k) (node k) u x < networkPos (L k) (node k) u y) ∨
      ((familyReference L ref P k).reverse.PrependRule ∧ ∀ x : B k, ∃ u,
      SafeComponentProduct.Valid L node cs u ∧ ∀ y, y ≠ x →
        networkPos (L k) (node k) u y < networkPos (L k) (node k) u x) := by
    cases h : front k with
    | false =>
      refine Or.inr ⟨by simpa [h] using hdir k,?_⟩
      intro x
      obtain ⟨u,hu⟩ := hr k x
      obtain ⟨v,hv,ho⟩ := placed_intermediate L node reader anchor base es (oneCentre k x) front ref P hn hh hsep hV u hu hnode hnd hall hbase
      refine ⟨v,hv,?_⟩
      intro y hne
      exact ho k y x (by simpa [h] using placed_centre (xs k) (hall k) x y hne false)
    | true =>
      refine Or.inl ⟨by simpa [h] using hdir k,?_⟩
      intro x
      obtain ⟨u,hu⟩ := hr k x
      obtain ⟨v,hv,ho⟩ := placed_intermediate L node reader anchor base es (oneCentre k x) front ref P hn hh hsep hV u hu hnode hnd hall hbase
      refine ⟨v,hv,?_⟩
      intro y hne
      exact ho k x y (by simpa [h] using placed_centre (xs k) (hall k) x y hne true)
  obtain ⟨u,hu,ho⟩ := SafeNativeOrientation.assemble_orders L node cs ref P hn hh hJ hV hsep hno ⟨z,hz⟩ hf xs hnd
  obtain ⟨hp,hfull⟩ := full_of_intermediate L node reader anchor base es hV u hu ho
  exact ⟨u,hp,hfull,ho⟩

end Assembly
end NspFormalization.SafeNativeRowCompiler
