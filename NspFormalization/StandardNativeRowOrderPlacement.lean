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
section Orders
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)

/-- Keep the zero display's old child labels; use the prescribed positions elsewhere. -/
def orderRank (o : Nat → List Nat) (d x : Nat) : Nat :=
  if d = 0 then x else position (o d) x

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem active_tag (a : Tag S) (ha : a ∈ occurrences I) (hd : display a.2 ≠ 0) :
    child a.2 ∈ active I (display a.2) := (active_iff I _ _).mpr ⟨hd,a,ha,rfl,rfl⟩

/-- Valid per-display orders induce exactly the original equivalence of labels. -/
theorem orderLabel_eq (o : Nat → List Nat) (ho : (assembly H p ls I).Valid o) (q : Row)
    (i j : Sigma (RowVar I)) :
    rankLabel I (orderRank o) i = rankLabel I (orderRank o) j ↔ label I q i = label I q j := by
  rw [rankLabel_eq,label_eq]
  constructor
  · rintro ⟨hd,he⟩
    refine ⟨hd,?_⟩
    let d := display (tag I i).2
    rw [← hd] at he
    by_cases hz : d = 0
    · simpa [orderRank,show display (tag I i).2 = 0 from hz] using he
    · have hia := active_tag I (tag I i) (tag_mem I i) hz
      have hja := active_tag I (tag I j) (tag_mem I j) (fun h => hz (hd.trans h))
      rw [← hd] at hja
      have hv := ho d (display_of_active I d _ hia)
      exact position_inj hv.1 ((hv.2 _).mpr hia) ((hv.2 _).mpr hja)
        (by simpa [orderRank,show display (tag I i).2 ≠ 0 from hz] using he)
  · rintro ⟨hd,hc⟩
    exact ⟨hd,by rw [hd,hc]⟩

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (P : Packet A) (hv : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)

include hv hc he hs in
/-- Reading a native placed order gives exactly the abstract assembly's
    strict comparisons at all its represented displays. -/
theorem realizes_of_order (o : Nat → List Nat) (ho : (assembly H p ls I).Valid o)
    (g : Values X) (hbase : Base H p ls I g)
    (hw : ∀ k : Component H p, ∀ i j : Sigma (RowVar I),
      H.Together (atRank H p k) (values I g i.1 i.2) (values I g j.1 j.2) →
      rankLabel I (orderRank o) i < rankLabel I (orderRank o) j →
      H.Oriented (atRank H p k) (values I g i.1 i.2) (values I g j.1 j.2)) :
    (assembly H p ls I).Realizes g o := by
  intro d hd x y hxy
  have hvalid := ho d hd
  have hx : x ∈ active I d := (hvalid.2 x).mp hxy.members.1
  have hy : y ∈ active I d := (hvalid.2 y).mp hxy.members.2
  obtain ⟨hd0,a,ha,had,hax⟩ := (active_iff I d x).mp hx
  obtain ⟨_,b,hbm,hbd,hby⟩ := (active_iff I d y).mp hy
  obtain ⟨R,hR⟩ := base_read H p ls I P hv extra hc he hs g hbase d x hx
  let i := varOf (I.1 ++ I.2) a.1 a.2 ha
  let j := varOf (I.1 ++ I.2) b.1 b.2 hbm
  have hlt : rankLabel I (orderRank o) ⟨a.1,i⟩ < rankLabel I (orderRank o) ⟨b.1,j⟩ := by
    apply rankLabel_lt I (orderRank o)
    · exact had.trans hbd.symm
    · change orderRank o (display a.2) (child a.2) < orderRank o (display b.2) (child b.2)
      rw [had,hbd,hax,hby]
      simpa only [orderRank,ite_eq_right hd0] using position_before hvalid.1 hxy
  have hTogether := (together_iff H p R.k (g a.1 a.2) (g b.1 b.2)).mp
    ⟨R.q,R.domain a ha had,R.domain b hbm hbd⟩
  have hor := hw R.k ⟨a.1,i⟩ ⟨b.1,j⟩ hTogether hlt
  change signAt H p I g d x y = .lt
  simpa only [hax,hby] using (signAt_lt H p I g d R hR a b ha hbm had hbd).mpr hor

variable (done : List (Level (A := A))) (hb : ∀ r ∈ done, Before r p) (hprefix : ∀ i, ls i ∈ done)
variable (hP : Protected (done.map (config H)) P)
variable (hpE : ∀ b ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) b)

include hv hc he hs hb hprefix hP hpE in
/-- Any base witness can be placed in any valid strict order of the
    represented child labels. -/
theorem base_placement : (assembly H p ls I).BasePlacement := by
  intro o ho hn
  obtain ⟨g,hg⟩ := hn
  change Base H p ls I g at hg
  let l := rankLabel I (orderRank o)
  have hc' (i : Sigma (RowVar I)) : centreLabel I baseRow = some (label I baseRow i) →
      (none : Option (Fin ((rankTags I (orderRank o)).length+1))) = some (l i) := by
    intro hi
    have h := (centre_label_iff I baseRow i).mp hi
    simp [centre,inDisplay,baseRow] at h
  have ht' (i : Sigma (RowVar I)) : testedLabel I baseRow (label I baseRow i) → False := by
    intro hi
    have h := (tested_label_iff I baseRow i).mp hi
    simp [target,inDisplay,baseRow] at h
  obtain ⟨z,_,hz,_,hw⟩ := place_with_labels H p ls I P hv done hb hprefix extra hs hP hpE
    baseRow l none (fun _ => False) (orderLabel_eq H p ls I o ho baseRow) hc' ht' g hg hg.2.2
    (fun _ _ _ _ h => by contradiction)
  exact ⟨z,hz,realizes_of_order H p ls I P hv extra hc he hs o ho z hz hw⟩

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
/-- The selected source lists of a literal strict row are exactly its spokes. -/
theorem rowLists_spokes (d x : Nat) (T : List Nat) (g : Values X) :
    RowLists I (d,x,true,T) g ↔ RowLists I baseRow g ∧ ∀ y ∈ T, SpokeLists I d x y g := by
  have sel (a b : Name) : selected (d,x,true,T) a b = true ↔
      ∃ y ∈ T, selected (d,x,true,[y]) a b = true := by
    simp only [selected_iff,List.mem_singleton]
    constructor
    · rintro ⟨hp,ha,hb,hc⟩
      rcases hc with ⟨hc,hm⟩ | ⟨hc,hm⟩
      · exact ⟨child b,hm,hp,ha,hb,Or.inl ⟨hc,rfl⟩⟩
      · exact ⟨child a,hm,hp,ha,hb,Or.inr ⟨hc,rfl⟩⟩
    · rintro ⟨y,hm,hp,ha,hb,hc⟩
      rcases hc with ⟨hc,hy⟩ | ⟨hc,hy⟩
      · exact ⟨hp,ha,hb,Or.inl ⟨hc,hy.symm ▸ hm⟩⟩
      · exact ⟨hp,ha,hb,Or.inr ⟨hc,hy.symm ▸ hm⟩⟩
  constructor
  · intro h
    refine ⟨rowLists_base I _ g h,?_⟩
    intro y hy b hb hsel
    exact (h.1 b hb).resolve_left (fun hop => by
      have hs := ((opened_iff _ _ _).mp hop).2
      rw [(sel _ _).mpr ⟨y,hy,hsel⟩] at hs
      contradiction)
  · rintro ⟨hbase,hsp⟩
    refine ⟨?_,hbase.2⟩
    intro b hb
    rcases hbase.1 b hb with hopen | hholds
    · rw [base_opened] at hopen
      by_cases hsel : selected (d,x,true,T) (b.scope.headD (0,[])) (b.scope.tail.headD (0,[])) = true
      · obtain ⟨y,hy,hy'⟩ := (sel _ _).mp hsel
        exact Or.inr (hsp y hy b hb hy')
      · exact Or.inl ((opened_iff _ _ _).mpr ⟨hopen,Bool.eq_false_of_not_eq_true hsel⟩)
    · exact Or.inr hholds

include hv hc he hs hb hprefix hP hpE in
/-- A tested strict row can be placed in a valid total order retaining
    the witnessed directions on its tested spokes. -/
theorem place_tested_row (o : Nat → List Nat) (ho : (assembly H p ls I).Valid o)
    (d : Nat) (hd : d ∈ displays I) (x : Nat) (hx : x ∈ active I d) (T : List Nat)
    (g : Values X) (hg : Base H p ls I g) (hsp : ∀ y ∈ T, SpokeLists I d x y g)
    (hT : ∀ y ∈ T,
      (RowSearch.Before (o d) x y ∧ signAt H p I g d x y = .lt) ∨
      (RowSearch.Before (o d) y x ∧ signAt H p I g d y x = .lt)) :
    ∃ z, Base H p ls I z ∧ (assembly H p ls I).Realizes z o ∧ ∀ y ∈ T, SpokeLists I d x y z := by
  classical
  obtain ⟨hd0,a,ha,had,hax⟩ := (active_iff I d x).mp hx
  let q : Row := (d,x,true,T)
  let l := rankLabel I (orderRank o)
  let i₀ : Sigma (RowVar I) := ⟨a.1,varOf (I.1 ++ I.2) a.1 a.2 ha⟩
  let c : Option (Fin ((rankTags I (orderRank o)).length+1)) := some (l i₀)
  let t (j : Fin ((rankTags I (orderRank o)).length+1)) : Prop :=
    ∃ i : Sigma (RowVar I), l i = j ∧ target q (tag I i).2 = true
  have hci₀ : centre q (tag I i₀).2 = true := by
    change centre q a.2 = true
    simp [q,centre,inDisplay,hd0,had,hax]
  have heq := orderLabel_eq H p ls I o ho q
  have hcent (i : Sigma (RowVar I)) (hi : centreLabel I q = some (label I q i)) : c = some (l i) :=
    congrArg some ((heq i₀ i).mpr (Option.some.inj (((centre_label_iff I q i₀).mpr hci₀).symm.trans hi)))
  have htarg (i : Sigma (RowVar I)) (hi : testedLabel I q (label I q i)) : t (l i) :=
    ⟨i,rfl,(tested_label_iff I q i).mp hi⟩
  have hl : RowLists I q g := (rowLists_spokes I d x T g).mpr ⟨hg.2.2,hsp⟩
  obtain ⟨R,hR⟩ := base_read H p ls I P hv extra hc he hs g hg d x hx
  obtain ⟨z,_,hz,hzlists,hw⟩ := place_with_labels H p ls I P hv done hb hprefix extra hs hP hpE
    q l c t heq hcent htarg g hg hl (by
      intro k i j ht hcen htar _
      have hce := (centre_agree I q i₀ i ((heq i₀ i).mp (Option.some.inj hcen))) ▸ hci₀
      obtain ⟨j',hj',hjtest⟩ := htar
      have htj := (target_agree I q j' j ((heq j' j).mp hj')) ▸ hjtest
      have hi' : display (tag I i).2 = d ∧ child (tag I i).2 = x := by
        simpa [q,centre,inDisplay,hd0] using hce
      have hj' : display (tag I j).2 = d ∧ child (tag I j).2 ∈ T := by
        simpa [q,target,inDisplay,hd0,List.any_eq_true] using htj
      obtain ⟨r,hri,_⟩ := (together_iff H p k _ _).mpr ht
      have hk := ((orderedAtlas H p).same_chart hri (R.domain (tag I i) (tag_mem I i) hi'.1)).1
      change k = R.k at hk
      subst k
      have label_lt (u v : Sigma (RowVar I)) (hu : display (tag I u).2 = d) (hv : display (tag I v).2 = d)
          (hb : RowSearch.Before (o d) (child (tag I u).2) (child (tag I v).2)) : l u < l v := by
        apply rankLabel_lt I (orderRank o) u v (hu.trans hv.symm)
        rw [hu,hv]
        simpa only [orderRank,ite_eq_right hd0] using position_before (ho d hd).1 hb
      rcases hT _ hj'.2 with ⟨hbefore,hsign⟩ | ⟨hbefore,hsign⟩
      · rw [← hi'.2] at hbefore hsign
        have hlt := label_lt i j hi'.1 hj'.1 hbefore
        have hor := (signAt_lt H p I g d R hR (tag I i) (tag I j) (tag_mem I i) (tag_mem I j) hi'.1 hj'.1).mp hsign
        exact ⟨fun _ => hor,fun h => (lt_asymm hlt h).elim⟩
      · rw [← hi'.2] at hbefore hsign
        have hlt := label_lt j i hj'.1 hi'.1 hbefore
        have hor := (signAt_lt H p I g d R hR (tag I j) (tag I i) (tag_mem I j) (tag_mem I i) hj'.1 hi'.1).mp hsign
        exact ⟨fun h => (lt_asymm hlt h).elim,fun _ => hor⟩)
  exact ⟨z,hz,realizes_of_order H p ls I P hv extra hc he hs o ho z hz hw,
    ((rowLists_spokes I d x T z).mp hzlists).2⟩

include hv hc he hs hb hprefix hP hpE in
/-- A tested forward row can be placed in any valid order in which its
    tested targets follow the centre. -/
theorem row_placement : (assembly H p ls I).RowPlacement := by
  intro o ho d hd x hx T ht hn
  obtain ⟨g,hg,hsp⟩ := hn
  exact place_tested_row H p ls I P hv extra hc he hs done hb hprefix hP hpE o ho d hd x hx T
    g hg (fun y hy => (hsp y hy).1) (fun y hy => Or.inl ⟨ht y hy,(hsp y hy).2⟩)

end Orders

end NspFormalization.StandardNativeRowOrderPlacement
