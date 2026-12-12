import NspFormalization.StandardNativeFinalSemantics
import NspFormalization.StandardNativeOrientedQueries
import NspFormalization.StandardNativeOrientedAssembly
import NspFormalization.StandardNativePrepend
import NspFormalization.StandardNativeReflectedMembership

namespace NspFormalization.StandardNativeOrientedFinalSemantics

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowSemantics (childHeader_display name_ne_nil)
open StandardChildRound (orderAt mem_orderAt)
open StandardRowOrder (Order blockKey finalName finalIndex completeOrder)
open StandardNativeDisplayUniformOrientation (sortDirection displayDirection)
open StandardRowStateSize (ChildState)
open HierarchicalProjectionReadout BinaryExtraction Cslib.Complexity

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)

open StandardNativeOrientedAssembly (rawOrders)

/-- Present the raw component orders as one trial list. The runtime
    continues to use the reflected query and never constructs this list. -/
noncomputable def rawTrial (os : Order) : Order :=
  (os.map Prod.fst).eraseDups.flatMap fun d => (rawOrders H p I (orderAt os) d).map (fun c => (d,c))

private theorem orderAt_group (xs : List Nat) (d k : Nat) :
    orderAt (xs.map (fun x => (d,x))) k = if d = k then xs else [] := by
  by_cases he : d = k
  · subst k
    simp [orderAt,List.filter_map,Function.comp_def,List.map_map]
  · simp [orderAt,List.filter_map,Function.comp_def,he]

private theorem orderAt_groups (ds : List Nat) (hs : ds.Nodup) (f : Nat → List Nat) (d : Nat) :
    orderAt (ds.flatMap (fun k => (f k).map (fun x => (k,x)))) d = if d ∈ ds then f d else [] := by
  induction ds with
  | nil => simp [orderAt]
  | cons k ks ih =>
    rw [List.nodup_cons] at hs
    rw [List.flatMap_cons, StandardChildRound.orderAt_append,orderAt_group,ih hs.2]
    by_cases h : k = d
    · subst k
      simp [hs.1]
    · simp [h,Ne.symm h]

theorem orderAt_rawTrial (os : Order) (d : Nat) :
    orderAt (rawTrial H p I os) d = rawOrders H p I (orderAt os) d := by
  rw [rawTrial,orderAt_groups _ (List.nodup_eraseDups _) _ d]
  split
  · rfl
  · rename_i h
    have hz : orderAt os d = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hc
      exact h (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨(d,c),(mem_orderAt os d c).mp hc,rfl⟩))
    simp [rawOrders,hz]

private theorem mem_rawTrial (os : Order) (d c : Nat) :
    (d,c) ∈ rawTrial H p I os ↔ (d,c) ∈ os := by
  rw [← mem_orderAt,orderAt_rawTrial,rawOrders]
  split <;> simp only [List.mem_reverse,mem_orderAt]

private theorem guard_rawTrial (os : Order) (hg : StandardRowOrder.guard I os = true) :
    StandardRowOrder.guard I (rawTrial H p I os) = true := by
  apply (StandardRowOrder.guard_iff I _).mpr
  rintro ⟨d,c⟩
  exact (mem_rawTrial H p I os d c).trans ((StandardRowOrder.guard_iff I os).mp hg (d,c))

private theorem before_index {os : Order} {d x y : Nat}
    (hn : (orderAt os d).Nodup) (h : RowSearch.Before (orderAt os d) x y) :
    os.idxOf (d,x) < os.idxOf (d,y) := by
  induction os with
  | nil => simp [orderAt] at h
  | cons k ks ih =>
    obtain ⟨e,z⟩ := k
    rw [← List.singleton_append,StandardChildRound.orderAt_append, StandardChildRound.orderAt_single] at hn h
    by_cases hd : e = d
    · subst e
      simp only [ite_true,List.singleton_append,List.nodup_cons] at hn
      simp only [ite_true,List.singleton_append,RowSearch.Before.cons_iff] at h
      rcases h with ⟨rfl,hy⟩ | h
      · have hy' : (d,x) ≠ (d,y) := by
          intro he
          have he' : x = y := congrArg Prod.snd he
          exact hn.1 (he'.symm ▸ hy)
        simp [List.idxOf_cons_ne _ hy']
      · have hx : (d,z) ≠ (d,x) := by
          intro hzx
          have he : z = x := congrArg Prod.snd hzx
          exact hn.1 (he.symm ▸ h.members.1)
        have hy : (d,z) ≠ (d,y) := by
          intro hzy
          have he : z = y := congrArg Prod.snd hzy
          exact hn.1 (he.symm ▸ h.members.2)
        simpa only [List.idxOf_cons_ne _ hx,List.idxOf_cons_ne _ hy,Nat.succ_lt_succ_iff] using ih hn.2 h
    · simp only [hd,ite_false,List.nil_append] at hn h
      have hx : (e,z) ≠ (d,x) := fun he => hd (congrArg Prod.fst he)
      have hy : (e,z) ≠ (d,y) := fun he => hd (congrArg Prod.fst he)
      simpa only [List.idxOf_cons_ne _ hx,List.idxOf_cons_ne _ hy,Nat.succ_lt_succ_iff] using ih hn h

private theorem index_before_iff {os : Order} {d x y : Nat}
    (hn : (orderAt os d).Nodup) (hx : x ∈ orderAt os d) (hy : y ∈ orderAt os d) :
    os.idxOf (d,x) < os.idxOf (d,y) ↔ RowSearch.Before (orderAt os d) x y := by
  refine ⟨?_,before_index hn⟩
  intro hlt
  have hne : x ≠ y := fun he => (Nat.lt_irrefl _) (he ▸ hlt)
  rcases RowSearch.Before.total hx hy hne with h | h
  · exact h
  · exact (Nat.not_lt_of_ge (before_index hn h).le hlt).elim

private theorem read_order {os : Order} (hv : valid (n+2) (I.1 ++ I.2) = true)
    (hg : StandardRowOrder.guard I os = true) (ho : (StandardNativeRowFamily.assembly H p ls I).Valid (orderAt os))
    (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (hd : display a.2 = display b.2) (hp : display a.2 ≠ 0) :
    finalIndex (os,I) a.2 < finalIndex (os,I) b.2 ↔
      RowSearch.Before (orderAt os (display a.2)) (child a.2) (child b.2) := by
  let d := display a.2
  have hx : child a.2 ∈ StandardNativeRowFamily.active I d :=
    (StandardNativeRowFamily.active_iff I _ _).mpr ⟨hp,a,ha,rfl,rfl⟩
  have hy : child b.2 ∈ StandardNativeRowFamily.active I d :=
    (StandardNativeRowFamily.active_iff I _ _).mpr ⟨hp,b,hb,hd.symm,rfl⟩
  have h := ho d (StandardNativeRowFamily.display_of_active I _ _ hx)
  rw [StandardRowOrder.finalIndex_order n (os,I) hg hv a b ha hb hd hp]
  change os.idxOf (d,child a.2) < os.idxOf (display b.2,child b.2) ↔ _
  rw [← hd]
  exact index_before_iff h.1 ((h.2 _).mpr hx) ((h.2 _).mpr hy)

omit [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
private theorem inactive_index {os : Order} (hI : valid (n+2) (I.1 ++ I.2) = true)
    (hg : StandardRowOrder.guard I os = true)
    (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (ha0 : display a.2 = 0) (hb0 : display b.2 = 0) :
    finalIndex (os,I) a.2 < finalIndex (os,I) b.2 ↔
      ((StandardRowState.keys I).filter fun k => decide (k.1 = 0)).idxOf (blockKey a.2) <
      ((StandardRowState.keys I).filter fun k => decide (k.1 = 0)).idxOf (blockKey b.2) := by
  have hwa := StandardRowOrder.ordered_mem (os,I) ((valid_iff _ _).mp hI).1 a ha
  have hwb := StandardRowOrder.ordered_mem (os,I) ((valid_iff _ _).mp hI).1 b hb
  have absent (x : Tag S) (hx : display x.2 = 0) : blockKey x.2 ∉ os := by
    intro hm
    exact (StandardRowOrder.mem_active I _ |>.mp ((StandardRowOrder.guard_iff _ _).mp hg _ |>.mp hm)).2 hx
  unfold finalIndex
  rw [index_lt_iff _ _ _ _ _ _ hwa hwb]
  simp only [keyLT_iff,key,centre,inDisplay,baseRow,decide_true,Bool.not_true,Bool.false_and,
    Bool.false_eq_true,ite_false,StandardRowOrder.orderName_display,ha0,hb0,true_and,Nat.lt_irrefl,false_or,
    StandardRowOrder.orderName_child _ _ (StandardRowState.tail_ne_nil_of_valid n _ hI a ha),
    StandardRowOrder.orderName_child _ _ (StandardRowState.tail_ne_nil_of_valid n _ hI b hb),
    StandardRowOrder.position_eq,completeOrder,List.idxOf_append_of_notMem (absent a ha0),
    List.idxOf_append_of_notMem (absent b hb0),Nat.add_lt_add_iff_left]

private theorem direction_eq (d : Nat) :
    StandardNativeOrientedQueries.direction (sortDirection H p) I d = displayDirection H p I d := by
  rw [StandardNativeOrientedQueries.direction_find]
  rfl

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (P : Packet A) (hv : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)

include hv hc he hs in
private theorem direction_zero : StandardNativeOrientedQueries.direction (sortDirection H p) I 0 = true := by
  rw [StandardNativeOrientedQueries.direction_find]
  split
  · rename_i a ha
    have ham := List.mem_of_find?_eq_some ha
    have ha0 := of_decide_eq_true (List.find?_some (p := fun b : Tag S => decide (display b.2 = 0)) ha)
    obtain ⟨f,_,horigin⟩ := StandardNativeRowCompleteness.child_origins H p I P extra hc he hs
    obtain ⟨b,hb,rfl⟩ := horigin a ham
    rw [childHeader_display H p P n hv f b hb] at ha0
    have hc0 := (StandardDisplayPacket.labelTag_zero _ _ _).mp ha0
    have hn : ¬ ∃ k, InComponent (levelAtlas H p) b.1 k := by
      intro hk
      exact (component_nonzero_iff (levelAtlas H p) b.1 |>.mpr hk) hc0
    simp [sortDirection,hn]
  · rfl

open StandardNativeOrientedQueries
open StandardParentQueries (Values)
open StandardProtectedLevelMotion (config)
open StandardWindowAudit (Protected ProtectedRel)
open Cslib.Logic.PL (Constraint)

local notation "saved" => StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra

omit [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
private theorem final_head (os : Order) (hI : valid (n+2) (I.1 ++ I.2) = true)
    (a : Tag S) (ha : a ∈ occurrences I) :
    display (finalName (os,I) a.2) = finalIndex (os,I) a.2 := by
  rw [StandardRowOrder.finalName_eq _ _ (name_ne_nil I n hI a ha)]
  rfl

omit [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
private theorem final_nonempty (os : Order) (hI : valid (n+2) (I.1 ++ I.2) = true)
    (a : Tag S) (ha : a ∈ occurrences I) : (finalName (os,I) a.2).2 ≠ [] := by
  rw [StandardRowOrder.finalName_eq _ _ (name_ne_nil I n hI a ha)]
  simp

private theorem display_getD (a : Name) : a.2.getD 0 0 = display a := by
  rcases a with ⟨i,ls⟩
  cases ls <;> rfl

private theorem cmp_congr {a b x y : Nat} (h : a < b ↔ x < y) (h' : b < a ↔ y < x) :
    StandardIndexEncoding.cmp a b = StandardIndexEncoding.cmp x y := by
  by_cases hab : a < b
  · simp [StandardIndexEncoding.cmp,hab,h.mp hab]
  · have hxy : ¬ x < y := fun hxy => hab (h.mpr hxy)
    by_cases hba : b < a
    · simp [StandardIndexEncoding.cmp,hab,hxy,hba,h'.mp hba]
    · have hyx : ¬ y < x := fun hyx => hba (h'.mpr hyx)
      simp [StandardIndexEncoding.cmp,hab,hxy,hba,hyx]

include hv hc he hs in
private theorem reflected_lt_raw (os : Order)
    (hI : valid (n+2) (I.1 ++ I.2) = true) (hg : StandardRowOrder.guard I os = true)
    (ho : (StandardNativeOrientedAssembly.assembly H p ls I).Valid (orderAt os))
    (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I) :
    display (reflectName (sortDirection H p) saved (StandardRowOrder.compiled (os,I)) (finalName (os,I) a.2)) <
    display (reflectName (sortDirection H p) saved (StandardRowOrder.compiled (os,I)) (finalName (os,I) b.2)) ↔
      finalIndex (rawTrial H p I os,I) a.2 < finalIndex (rawTrial H p I os,I) b.2 := by
  let r := rawTrial H p I os
  have hw := ((valid_iff _ _).mp hI).1
  have hJ := StandardDisplayPacket.compile_valid (levelScope H p) (levelComponent H p) n P extra hc
  have hcmp := (compiled_comparisons (sortDirection H p) (n+1) saved I
    (StandardRowOrder.compiled (os,I)) hJ hs _ (StandardRowOrder.finalName_id (os,I))
    (final_provenance (os,I) hw) a b ha hb (final_nonempty I os hI a ha) (final_nonempty I os hI b hb)).2
  rw [hcmp, final_head I os hI a ha,final_head I os hI b hb]
  rcases lt_trichotomy (display a.2) (display b.2) with hd | hd | hd
  · have hr := StandardRowOrder.finalIndex_window (r,I) hw a b ha hd
    exact iff_of_true (Or.inl hd) hr
  · have hgr := guard_rawTrial H p I os hg
    by_cases hz : display a.2 = 0
    · have hzb : display b.2 = 0 := hd.symm.trans hz
      have h := (inactive_index I hI hg a b ha hb hz hzb).trans
        (inactive_index I hI hgr a b ha hb hz hzb).symm
      simpa only [hz,hzb,direction_zero H p I P hv extra hc he hs, ite_true, Nat.lt_irrefl, false_or, true_and] using h
    · have ho' : (StandardNativeRowFamily.assembly H p ls I).Valid (orderAt os) := ho
      have hor : (StandardNativeRowFamily.assembly H p ls I).Valid (orderAt r) := by
        have horders : orderAt r = rawOrders H p I (orderAt os) := funext (orderAt_rawTrial H p I os)
        rw [horders]
        exact (StandardNativeOrientedAssembly.valid_iff H p ls I _).mp ho
      rw [read_order H p ls I hI hgr hor a b ha hb hd hz]
      change _ ↔ RowSearch.Before (orderAt (rawTrial H p I os) (display a.2)) (child a.2) (child b.2)
      rw [orderAt_rawTrial,rawOrders, direction_eq H p I]
      simp only [hd, Nat.lt_irrefl, false_or, true_and]
      split
      · simpa only [hd] using read_order H p ls I hI hg ho' a b ha hb hd hz
      · rw [RowSearch.Before.reverse_iff]
        simpa only [hd] using read_order H p ls I hI hg ho' b a hb ha hd.symm (hd ▸ hz)
  · have hr := StandardRowOrder.finalIndex_window (r,I) hw b a hb hd
    exact iff_of_false (by
      rintro (h | ⟨h,_⟩)
      · exact (Nat.not_lt_of_ge hd.le) h
      · exact (Nat.ne_of_lt hd) h.symm)
      (Nat.not_lt_of_ge hr.le)

include hv hc he hs in
/-- The runtime's reflected definitive query is equivalent to an ordinary
    definitive query where only the backward display subsequences are reversed. -/
theorem query_raw_iff [∀ s, Nonempty (X s)] (os : Order)
    (hI : valid (n+2) (I.1 ++ I.2) = true) (hg : StandardRowOrder.guard I os = true)
    (ho : (StandardNativeOrientedAssembly.assembly H p ls I).Valid (orderAt os)) :
    let K := reflectPacket (sortDirection H p) saved (StandardRowOrder.compiled (os,I))
    K.1 ++ K.2 ∈ StandardIndexedCertificate.problem (mask H (prepend p ls)) ↔
      StandardRowOrder.query (rawTrial H p I os,I) ∈ StandardIndexedCertificate.problem (mask H (prepend p ls)) := by
  let K := StandardRowOrder.compiled (os,I)
  let r := rawTrial H p I os
  let f := reflectName (sortDirection H p) saved K ∘ finalName (os,I)
  let e := finalName (r,I)
  have hc' : (reflectPacket (sortDirection H p) saved K).1 ++
      (reflectPacket (sortDirection H p) saved K).2 = (I.1 ++ I.2).map (Constraint.relabel f) := by
    unfold reflectPacket
    dsimp only [K]
    rw [StandardRowOrder.compiled_relabel]
    simp [StandardParentPartitionState.relabel, Constraint.relabel, List.map_append,List.map_map,f,K,StandardRowOrder.compiled_relabel,Function.comp_def]
    rfl
  have hr' : StandardRowOrder.query (r,I) = (I.1 ++ I.2).map (Constraint.relabel e) := by
    unfold StandardRowOrder.query
    rw [StandardRowOrder.compiled_relabel]
    exact List.map_append.symm
  have hfr : valid (n+1) ((reflectPacket (sortDirection H p) saved K).1 ++
    (reflectPacket (sortDirection H p) saved K).2) = true :=
    reflect_valid _ _ _ (n+1) (StandardRowOrder.query_valid n (os,I) hI)
  have her := StandardRowOrder.query_valid n (r,I) hI
  change _ ∈ _ ↔ StandardRowOrder.query (r,I) ∈ _
  rw [hc',hr']
  apply StandardNativeReflectedMembership.relabel_congr _ _ f e (fun a => by simp [f]) (StandardRowOrder.finalName_id (r,I))
    hI (hc' ▸ hfr) (hr' ▸ her)
  intro a ha b hb
  have hl := reflected_lt_raw H p ls I P hv extra hc he hs os hI hg ho a b ha hb
  have hl' := reflected_lt_raw H p ls I P hv extra hc he hs os hI hg ho b a hb ha
  have hda := final_head I r hI a ha
  have hdb := final_head I r hI b hb
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [compareIndices, Fin.val_zero, display_getD]
    have hc := cmp_congr hl hl'
    exact hda.symm ▸ hdb.symm ▸ hc
  · change compareIndices (n+1) (reflectName (sortDirection H p) saved K (finalName (os,I) a.2)).2
        (reflectName (sortDirection H p) saved K (finalName (os,I) b.2)).2 j.succ =
        compareIndices (n+1) (finalName (r,I) a.2).2 (finalName (r,I) b.2).2 j.succ
    rw [reflected_old]
    simp only [StandardRowOrder.finalName_eq _ _ (name_ne_nil I n hI a ha),
      StandardRowOrder.finalName_eq _ _ (name_ne_nil I n hI b hb),compareIndices,Fin.val_succ,List.getD_cons_succ]

include hv hc he hs in
/-- A reflected definitive query is exact for full witnesses realizing
    the trial order with the selected directions. -/
theorem query_full_iff [∀ s, Nonempty (X s)] (os : Order)
    (hI : valid (n+2) (I.1 ++ I.2) = true) (hg : StandardRowOrder.guard I os = true)
    (ho : (StandardNativeOrientedAssembly.assembly H p ls I).Valid (orderAt os))
    (done : List (Level (A := A))) (hb : ∀ q ∈ done, Before q p) (hprefix : ∀ i, ls i ∈ done)
    (hP : Protected (done.map (config H)) P)
    (hE : ∀ b ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) b) :
    let K := reflectPacket (sortDirection H p) saved (StandardRowOrder.compiled (os,I))
    K.1 ++ K.2 ∈ StandardIndexedCertificate.problem (mask H (prepend p ls)) ↔
      Nonempty (Sigma X) ∧ ∃ g, (StandardNativeOrientedAssembly.assembly H p ls I).Full g ∧
        (StandardNativeOrientedAssembly.assembly H p ls I).Realizes g (orderAt os) := by
  have hrw := query_raw_iff H p ls I P hv extra hc he hs os hI hg ho
  dsimp only at hrw ⊢
  rw [hrw]
  have horders : orderAt (rawTrial H p I os) = rawOrders H p I (orderAt os) :=
    funext (orderAt_rawTrial H p I os)
  have ho' : (StandardNativeRowFamily.assembly H p ls I).Valid (orderAt (rawTrial H p I os)) := by
    rw [horders]
    exact (StandardNativeOrientedAssembly.valid_iff H p ls I _).mp ho
  rw [StandardNativeFinalSemantics.query_full_iff H p ls I P hv extra hc he hs _
    hI (guard_rawTrial H p I os hg) ho' done hb hprefix hP hE,horders]
  simp only [← StandardNativeOrientedAssembly.full_iff H p ls I,
    ← StandardNativeOrientedAssembly.realizes_iff H p ls I]

include hv hc he hs in
/-- After the native row controller has certified strict rows, the guarded
    reflected query decides whether the oriented assembly has a full witness. -/
theorem final_exact [∀ s, Nonempty (X s)] [Nonempty (Sigma X)] (os : Order)
    (hI : valid (n+2) (I.1 ++ I.2) = true) (hg : StandardRowOrder.guard I os = true)
    (ho : (StandardNativeOrientedAssembly.assembly H p ls I).Valid (orderAt os))
    (done : List (Level (A := A))) (hb : ∀ q ∈ done, Before q p) (hprefix : ∀ i, ls i ∈ done)
    (hP : Protected (done.map (config H)) P)
    (hE : ∀ b ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) b)
    (next : Packet A → Bool)
    (hn : ∀ K, next K = true ↔ K.1 ++ K.2 ∈ StandardIndexedCertificate.problem (mask H (prepend p ls)))
    (hproduct : (∃ g, (StandardNativeRowFamily.assembly H p ls I).base g) →
      (StandardNativeRowFamily.assembly H p ls I).ProductRule (rawOrders H p I (orderAt os)))
    (hrows : ∀ d ∈ (StandardNativeOrientedAssembly.assembly H p ls I).displays,
      ((StandardNativeOrientedAssembly.assembly H p ls I).family d).StrictRows (orderAt os d)) :
    orientedNext (sortDirection H p) saved next (StandardRowOrder.compiled (os,I)) = true ↔
      ∃ g, (StandardNativeOrientedAssembly.assembly H p ls I).Full g := by
  have hquery := query_full_iff H p ls I P hv extra hc he hs os hI hg ho done hb hprefix hP hE
  dsimp only at hquery
  rw [orientedNext,hn,hquery]
  constructor
  · rintro ⟨_,g,hg,_⟩
    exact ⟨g,hg⟩
  · rintro ⟨g,hg⟩
    have hbase : ∃ w, (StandardNativeRowFamily.assembly H p ls I).base w := ⟨g,hg.1⟩
    exact ⟨inferInstance,StandardNativePrepend.assemble_of_product H p ls I P hv extra hc he hs hI
      done hb hprefix hP hE (orderAt os) ho hbase (hproduct hbase) hrows⟩

end NspFormalization.StandardNativeOrientedFinalSemantics
