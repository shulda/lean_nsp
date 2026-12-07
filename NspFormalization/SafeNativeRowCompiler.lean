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
end NspFormalization.SafeNativeRowCompiler
