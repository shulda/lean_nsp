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
end NspFormalization.SafeNativeRowCompiler
