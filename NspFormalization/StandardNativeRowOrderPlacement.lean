import NspFormalization.StandardNativeRowFamily

namespace NspFormalization.StandardNativeRowOrderPlacement
open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowReadout StandardNativeRowSemantics StandardNativeRowCompleteness
open StandardNativeRowFamily StandardNativeRowAtlas
open StandardNativeStarRowCompleteness (SpokeLists)
open StandardParentQueries (Values Holds All)
open StandardIndexedCertificate (varOf var_finite)
open StandardRowStateSize (ChildState)
open StandardProtectedLevelMotion (WithinValues config)
open StandardWindowAudit (Protected ProtectedRel)
open HierarchicalProjectionReadout SafeBandCorrespondence BinaryExtraction Cslib.Complexity
open Cslib.Logic.PL hiding occurrences
attribute [local instance] Atlas.order

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Labels

/-- Position in a finite prescribed order, with a total fallback on absent labels. -/
def position : List Nat → Nat → Nat
  | [], _ => 0
  | a :: xs, x => if x = a then 0 else position xs x + 1

theorem position_before {xs : List Nat} {x y : Nat} (hn : xs.Nodup)
    (h : RowSearch.Before xs x y) : position xs x < position xs y := by
  induction h with
  | @here x y xs hy =>
    have hne : y ≠ x := fun e => (List.nodup_cons.mp hn).1 (e ▸ hy)
    simp [position,hne]
  | @later x y z xs h ih =>
    have hh := List.nodup_cons.mp hn
    have hx : x ≠ z := fun e => hh.1 (e ▸ h.members.1)
    have hy : y ≠ z := fun e => hh.1 (e ▸ h.members.2)
    simpa [position,hx,hy] using ih hh.2

theorem position_inj {xs : List Nat} (hn : xs.Nodup) {x y : Nat}
    (hx : x ∈ xs) (hy : y ∈ xs) (h : position xs x = position xs y) : x = y := by
  by_contra he
  rcases RowSearch.Before.total hx hy he with hlt | hgt
  · exact (ne_of_lt (position_before hn hlt)) h
  · exact (ne_of_lt (position_before hn hgt)) h.symm

/-- Relabel the two index coordinates without changing the original variable names. -/
def rankName (f : Nat → Nat → Nat) (a : Name) : Name :=
  (0,[display a, f (display a) (child a)])

def rankTags (I : Packet A) (f : Nat → Nat → Nat) : List (Tag S) :=
  (occurrences I).map fun a => (a.1,rankName f a.2)

def rankLabel (I : Packet A) (f : Nat → Nat → Nat) (i : Sigma (RowVar I)) :
    Fin ((rankTags I f).length+1) :=
  ⟨index baseRow (rankTags I f) (rankName f (tag I i).2),
    Nat.lt_succ_of_le (index_bound _ _ _)⟩

theorem rank_mem (I : Packet A) (f : Nat → Nat → Nat) (i : Sigma (RowVar I)) :
    (i.1,rankName f (tag I i).2) ∈ rankTags I f :=
  List.mem_map.mpr ⟨tag I i,tag_mem I i,rfl⟩

theorem rankLabel_eq (I : Packet A) (f : Nat → Nat → Nat) (i j : Sigma (RowVar I)) :
    rankLabel I f i = rankLabel I f j ↔ display (tag I i).2 = display (tag I j).2 ∧
      f (display (tag I i).2) (child (tag I i).2) = f (display (tag I j).2) (child (tag I j).2) := by
  rw [Fin.ext_iff]
  exact index_eq_blocks baseRow (rankTags I f) _ _ _ _ (rank_mem I f i) (rank_mem I f j)

theorem rankLabel_lt (I : Packet A) (f : Nat → Nat → Nat) (i j : Sigma (RowVar I))
    (hd : display (tag I i).2 = display (tag I j).2)
    (hl : f (display (tag I i).2) (child (tag I i).2) < f (display (tag I j).2) (child (tag I j).2)) :
    rankLabel I f i < rankLabel I f j := by
  change index baseRow (rankTags I f) _ < index baseRow (rankTags I f) _
  apply index_lt baseRow (rankTags I f) _ _ i.1 (rank_mem I f i)
  simp [keyLT,key,centre,inDisplay,baseRow,rankName,display,child] at hd hl ⊢
  exact Or.inr ⟨hd,hl⟩

end Labels

section Native
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)

/-- The order on the numeric labels is immaterial for retaining the old lists. -/
theorem adapt_move (q : Row) {m : Nat} (l : Sigma (RowVar I) → Fin m)
    (c : Option (Fin m)) (t : Fin m → Prop)
    (heq : ∀ i j, label I q i = label I q j → l i = l j)
    (hc : ∀ i, centreLabel I q = some (label I q i) → c = some (l i))
    (ht : ∀ i, testedLabel I q (label I q i) → t (l i))
    {w z : Assignment (RowVar I) X} (hm : RowMove (levelAtlas H p) l c t w z) :
    RowMove (levelAtlas H p) (label I q) (centreLabel I q) (testedLabel I q) w z := by
  refine ⟨⟨hm.level.domain,hm.level.parent,hm.level.absent,?_⟩,?_,?_⟩
  · intro i j h
    exact hm.level.colour i j (h.imp (heq i j) id)
  · intro i hi
    exact hm.fixedCentre i (hc i hi)
  · intro i j h
    apply hm.kept i j
    rcases h with he | ⟨hi,hj⟩ | ⟨hj,hi⟩
    · exact Or.inl (heq i j he)
    · exact Or.inr (Or.inl ⟨hc i hi,ht j hj⟩)
    · exact Or.inr (Or.inr ⟨hc j hj,ht i hi⟩)

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem reassemble_values (g : Values X) (z : Assignment (RowVar I) X) :
    values I (reassemble I g z) = z := by
  funext s i
  exact reassemble_on I g z s i

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem rowLists_base (q : Row) (g : Values X) (h : RowLists I q g) : RowLists I baseRow g := by
  refine ⟨?_,h.2⟩
  intro b hb
  rcases h.1 b hb with ho | hh
  · exact Or.inl (by rw [base_opened]; exact ((opened_iff _ _ _).mp ho).1)
  · exact Or.inr hh

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (P : Packet A) (hv : valid (n+1) (P.1 ++ P.2) = true)
variable (done : List (Level (A := A))) (hb : ∀ r ∈ done, Before r p) (hprefix : ∀ i, ls i ∈ done)
variable (extra : Input A)
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)
variable (hP : Protected (done.map (config H)) P)
variable (hpE : ∀ b ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) b)

include hv hb hprefix hs hP hpE in
/-- Actual movement with any strict order of the same child labels, retaining
    all earlier indices, the base and the requested original source lists. -/
theorem place_with_labels (q : Row) {m : Nat} (l : Sigma (RowVar I) → Fin m)
    (c : Option (Fin m)) (t : Fin m → Prop)
    (heq : ∀ i j, l i = l j ↔ label I q i = label I q j)
    (hc : ∀ i, centreLabel I q = some (label I q i) → c = some (l i))
    (ht : ∀ i, testedLabel I q (label I q i) → t (l i))
    (g : Values X) (hbase : Base H p ls I g) (hl : RowLists I q g)
    (htest : ∀ k : Component H p, ∀ i j : Sigma (RowVar I),
      H.Together (atRank H p k) (values I g i.1 i.2) (values I g j.1 j.2) →
      c = some (l i) → t (l j) → l i ≠ l j →
      (l i < l j → H.Oriented (atRank H p k) (values I g i.1 i.2) (values I g j.1 j.2)) ∧
      (l j < l i → H.Oriented (atRank H p k) (values I g j.1 j.2) (values I g i.1 i.2))) :
    ∃ h : Values X, WithinValues H p g h ∧ Base H p ls I h ∧ RowLists I q h ∧
      ∀ k : Component H p, ∀ i j : Sigma (RowVar I),
        H.Together (atRank H p k) (values I h i.1 i.2) (values I h j.1 j.2) → l i < l j →
        H.Oriented (atRank H p k) (values I h i.1 i.2) (values I h j.1 j.2) := by
  have htied : ∀ k : Component H p, ∀ i j : Sigma (RowVar I), l i = l j →
      ¬ H.Strict (atRank H p k) (values I g i.1 i.2) (values I g j.1 j.2) := by
    intro k i j he
    obtain ⟨hd,hch⟩ := (label_eq I q i j).mp ((heq i j).mp he)
    exact hbase.1 k (tag I i) (tag_mem I i) (tag I j) (tag_mem I j) hd hch
  obtain ⟨z,hm,hz,hw⟩ := native_place H l c t p (var_finite (I.1 ++ I.2)) (values I g) htied htest
  let h := reassemble I g z
  have hmove := adapt_move H p I q l c t (fun i j => (heq i j).mpr) hc ht hm
  have hwithin := within_reassemble H p I q hmove
  have hlist := lists_kept H p I q P hv done hb extra hs hP hpE hmove hl
  refine ⟨h,hwithin,⟨?_,(oldMask_kept H p I ls (fun i => hb _ (hprefix i)) hwithin).mp hbase.2.1,
    rowLists_base I q h hlist⟩,hlist,?_⟩
  · intro k a ha b hbm hd hch
    let i := varOf (I.1 ++ I.2) a.1 a.2 ha
    let j := varOf (I.1 ++ I.2) b.1 b.2 hbm
    have hi := reassemble_on I g z a.1 i
    have hj := reassemble_on I g z b.1 j
    change h a.1 a.2 = z a.1 i at hi
    change h b.1 b.2 = z b.1 j at hj
    rw [hi,hj]
    exact hz k ⟨a.1,i⟩ ⟨b.1,j⟩ ((heq _ _).mpr ((label_eq I q _ _).mpr ⟨hd,hch⟩))
  · intro k i j
    rw [show values I h = z from reassemble_values I g z]
    exact hw k i j

end Native
end NspFormalization.StandardNativeRowOrderPlacement
