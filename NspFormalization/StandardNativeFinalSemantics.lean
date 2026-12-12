import NspFormalization.StandardNativeRowSignWindow

namespace NspFormalization.StandardNativeFinalSemantics

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowReadout StandardNativeRowSemantics StandardNativeRowFamily
open StandardParentQueries (Values All Annotated native_iff)
open StandardRowOrder (Order finalIndex finalName)
open StandardRowStateSize (ChildState)
open StandardChildRound (orderAt mem_orderAt)
open HierarchicalProjectionReadout BinaryExtraction Cslib.Complexity
open SafeBandCorrespondence
open Cslib.Logic.PL hiding occurrences
attribute [local instance] Atlas.order

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)

/-- Native comparisons of the definitive indices on the original child occurrences. -/
def FinalFits (os : Order) (g : Values X) : Prop :=
  ∀ a ∈ occurrences I, ∀ b ∈ occurrences I,
    FitsLevel H p (StandardIndexEncoding.cmp (finalIndex (os,I) a.2) (finalIndex (os,I) b.2)) (g a.1 a.2) (g b.1 b.2)

private theorem annotation (os : Order) (hv : valid (n+2) (I.1 ++ I.2) = true)
    (g h : Values X) (ha : ∀ a ∈ occurrences I, h a.1 (finalName (os,I) a.2) = g a.1 a.2) :
    Annotated (mask H (prepend p ls)) h (StandardRowOrder.query (os,I)) ↔
      FinalFits H p I os g ∧ OldMask I (mask H ls) g := by
  let rename (a : Tag S) : Tag S := (a.1,finalName (os,I) a.2)
  have hw := ((valid_iff _ _).mp hv).1
  have htags : tags (StandardRowOrder.query (os,I)) = (occurrences I).map rename :=
    StandardRowOrder.tags_query (os,I) hw
  have each (a : Tag S) (ham : a ∈ occurrences I) (b : Tag S) (hbm : b ∈ occurrences I) :
      mask H (prepend p ls) (rename a).1 (rename b).1
        (compareIndices (n+1) (rename a).2.2 (rename b).2.2)
        (A.colour (rename a).1 (rename b).1 (h (rename a).1 (rename a).2) (h (rename b).1 (rename b).2)) ↔
      FitsLevel H p (StandardIndexEncoding.cmp (finalIndex (os,I) a.2) (finalIndex (os,I) b.2)) (g a.1 a.2) (g b.1 b.2) ∧
      mask H ls a.1 b.1 (compareIndices n (old a.2) (old b.2)) (A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2)) := by
    dsimp only [rename]
    rw [ha a ham,ha b hbm,StandardRowOrder.finalName_eq _ _ (name_ne_nil I n hv a ham),
      StandardRowOrder.finalName_eq _ _ (name_ne_nil I n hv b hbm)]
    exact mask_prepend H ls p _ _ _ _ _ _
  constructor
  · intro hm
    have hpair (a : Tag S) (ham : a ∈ occurrences I) (b : Tag S) (hbm : b ∈ occurrences I) :=
      (each a ham b hbm).mp (hm (rename a) (htags.symm ▸ List.mem_map.mpr ⟨a,ham,rfl⟩)
        (rename b) (htags.symm ▸ List.mem_map.mpr ⟨b,hbm,rfl⟩))
    exact ⟨fun a ham b hbm => (hpair a ham b hbm).1,fun a ham b hbm => (hpair a ham b hbm).2⟩
  · rintro ⟨hf,ho⟩ a ham b hbm
    rw [htags] at ham hbm
    obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ham
    obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hbm
    exact (each a' ha' b' hb').mpr ⟨hf a' ha' b' hb',ho a' ha' b' hb'⟩

/-- The definitive query keeps every list and fixes exactly the final-index comparisons. -/
theorem query_exact [∀ s, Nonempty (X s)] (os : Order) (hv : valid (n+2) (I.1 ++ I.2) = true) :
    StandardRowOrder.query (os,I) ∈ StandardIndexedCertificate.problem (mask H (prepend p ls)) ↔
      Nonempty (Sigma X) ∧ ∃ g : Values X, FinalFits H p I os g ∧ OldMask I (mask H ls) g ∧
        All g (I.1 ++ I.2) := by
  rw [native_iff _ _ (StandardRowOrder.query_valid n (os,I) hv)]
  let f := finalName (os,I)
  have hquery : StandardRowOrder.query (os,I) = (I.1 ++ I.2).map (Constraint.relabel f) := by
    unfold StandardRowOrder.query
    rw [StandardRowOrder.compiled_relabel]
    exact List.map_append.symm
  constructor
  · rintro ⟨hn,h,hm,hl⟩
    let g : Values X := fun s a => h s (f a)
    have ha : ∀ a ∈ occurrences I, h a.1 (f a.2) = g a.1 a.2 := fun _ _ => rfl
    obtain ⟨hf,ho⟩ := (annotation H p ls I os hv g h ha).mp hm
    rw [hquery] at hl
    exact ⟨hn,g,hf,ho,(all_relabel f g h _ ha).mp hl⟩
  · rintro ⟨hn,g,hf,ho,hl⟩
    let h : Values X := fun s a => g s (recover (I.1 ++ I.2) a)
    have ha (a : Tag S) (ham : a ∈ occurrences I) : h a.1 (f a.2) = g a.1 a.2 := by
      change g a.1 (recover (I.1 ++ I.2) (f a.2)) = g a.1 a.2
      rw [recover_relabel f (StandardRowOrder.finalName_id (os,I)) _ hv a ham]
    refine ⟨hn,h,(annotation H p ls I os hv g h ha).mpr ⟨hf,ho⟩,?_⟩
    rw [hquery]
    exact (all_relabel f g h _ ha).mpr hl

private theorem orderAt_cons (os : Order) (e z d : Nat) :
    orderAt ((e,z)::os) d = if e = d then z :: orderAt os d else orderAt os d := by
  by_cases h : e = d <;> simp [orderAt,h]

private theorem before_index {os : Order} {d x y : Nat}
    (hn : (orderAt os d).Nodup) (h : RowSearch.Before (orderAt os d) x y) :
    os.idxOf (d,x) < os.idxOf (d,y) := by
  induction os with
  | nil => simp [orderAt] at h
  | cons k ks ih =>
    obtain ⟨e,z⟩ := k
    rw [orderAt_cons] at hn h
    by_cases hd : e = d
    · subst e
      simp only [ite_true,List.nodup_cons] at hn
      simp only [ite_true,RowSearch.Before.cons_iff] at h
      rcases h with ⟨rfl,hy⟩ | h
      · have hy' : (d,x) ≠ (d,y) := by
          intro he
          have he' : x = y := congrArg Prod.snd he
          exact hn.1 (he'.symm ▸ hy)
        simp [List.idxOf_cons_ne _ hy']
      · have hx : (d,z) ≠ (d,x) := by
          intro he
          have he' : z = x := congrArg Prod.snd he
          exact hn.1 (he'.symm ▸ h.members.1)
        have hy : (d,z) ≠ (d,y) := by
          intro he
          have he' : z = y := congrArg Prod.snd he
          exact hn.1 (he'.symm ▸ h.members.2)
        simpa only [List.idxOf_cons_ne _ hx,List.idxOf_cons_ne _ hy,Nat.succ_lt_succ_iff] using ih hn.2 h
    · simp only [hd,ite_false] at hn h
      have hx : (e,z) ≠ (d,x) := fun he => hd (congrArg Prod.fst he)
      have hy : (e,z) ≠ (d,y) := fun he => hd (congrArg Prod.fst he)
      simpa only [List.idxOf_cons_ne _ hx,List.idxOf_cons_ne _ hy,Nat.succ_lt_succ_iff] using ih hn h

private theorem index_before {os : Order} {d x y : Nat}
    (hn : (orderAt os d).Nodup) (hx : x ∈ orderAt os d) (hy : y ∈ orderAt os d)
    (hlt : os.idxOf (d,x) < os.idxOf (d,y)) : RowSearch.Before (orderAt os d) x y := by
  have hne : x ≠ y := fun he => (Nat.lt_irrefl _) (he ▸ hlt)
  rcases RowSearch.Before.total hx hy hne with h | h
  · exact h
  · exact (Nat.not_lt_of_ge (before_index hn h).le hlt).elim

private theorem read_order {os : Order} (hv : valid (n+2) (I.1 ++ I.2) = true)
    (hg : StandardRowOrder.guard I os = true) (ho : (assembly H p ls I).Valid (orderAt os))
    (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (hd : display a.2 = display b.2) (hp : display a.2 ≠ 0) :
    finalIndex (os,I) a.2 < finalIndex (os,I) b.2 ↔
      RowSearch.Before (orderAt os (display a.2)) (child a.2) (child b.2) := by
  let d := display a.2
  have hx : child a.2 ∈ active I d := (active_iff I _ _).mpr ⟨hp,a,ha,rfl,rfl⟩
  have hy : child b.2 ∈ active I d := (active_iff I _ _).mpr ⟨hp,b,hb,hd.symm,rfl⟩
  have h := ho d (display_of_active I _ _ hx)
  rw [StandardRowOrder.finalIndex_order n (os,I) hg hv a b ha hb hd hp]
  change os.idxOf (d,child a.2) < os.idxOf (display b.2,child b.2) ↔ _
  rw [← hd]
  exact ⟨index_before h.1 ((h.2 _).mpr hx) ((h.2 _).mpr hy),before_index h.1⟩

private theorem cmp_eq (a b : Nat) (he : a = b) : StandardIndexEncoding.cmp a b = .eq := by
  rw [he,cmp_self]

private theorem cmp_lt (a b : Nat) (he : a < b) : StandardIndexEncoding.cmp a b = .lt := by
  simp [StandardIndexEncoding.cmp,he]

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (P : Packet A) (hv : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)

include hv hc he hs in
/-- A successful definitive query supplies a full witness of the trial order. -/
theorem full_of_query [∀ s, Nonempty (X s)] (os : Order) (hI : valid (n+2) (I.1 ++ I.2) = true)
    (hg : StandardRowOrder.guard I os = true) (ho : (assembly H p ls I).Valid (orderAt os))
    (hq : StandardRowOrder.query (os,I) ∈ StandardIndexedCertificate.problem (mask H (prepend p ls))) :
    Nonempty (Sigma X) ∧ ∃ g, (assembly H p ls I).Full g ∧ (assembly H p ls I).Realizes g (orderAt os) := by
  obtain ⟨hn,g,hf,hm,hl⟩ := (query_exact H p ls I os hI).mp hq
  have hsoft : All g I.1 := fun c h => hl c (List.mem_append_left _ h)
  have hbase : Base H p ls I g := by
    refine ⟨?_,hm,fun c h => Or.inr (hsoft c h),fun c h => hl c (List.mem_append_right _ h)⟩
    intro k a ha b hb hd heq hstrict
    have hindex := (StandardRowOrder.finalIndex_eq n (os,I) hg hI a b ha hb).mpr (Prod.ext hd heq)
    exact (hf a ha b hb (atRank H p k) (rankLevel_atRank H p k)).2.2 hstrict (cmp_eq _ _ hindex)
  refine ⟨hn,g,(full_iff H p ls I hI g).mpr ⟨hbase,hsoft⟩,?_⟩
  intro d hd x y hbefore
  obtain ⟨hmx,hmy⟩ := hbefore.members
  have hx := ((ho d hd).2 x).mp hmx
  have hy := ((ho d hd).2 y).mp hmy
  obtain ⟨hd0,a,ha,had,hax⟩ := (active_iff I d x).mp hx
  obtain ⟨_,b,hb,hbd,hby⟩ := (active_iff I d y).mp hy
  obtain ⟨R,hR⟩ := base_read H p ls I P hv extra hc he hs g hbase d x hx
  have hindex := (read_order H p ls I hI hg ho a b ha hb (had.trans hbd.symm) (had ▸ hd0)).mpr
    (by simpa only [had,hax,hby] using hbefore)
  have ht := (together_iff H p R.k _ _).mp ⟨R.q,R.domain a ha had,R.domain b hb hbd⟩
  have hor := (hf a ha b hb (atRank H p R.k) (rankLevel_atRank H p R.k)).1 ht (cmp_lt _ _ hindex)
  change signAt H p I g d x y = .lt
  simpa only [hax,hby] using (signAt_lt H p I g d R hR a b ha hb had hbd).mpr hor

include hv hc he hs in
private theorem display_nonzero (k : Component H p) (g : Values X)
    (a b : Tag S) (ha : a ∈ occurrences I)
    (ht : H.Together (atRank H p k) (g a.1 a.2) (g b.1 b.2)) : display a.2 ≠ 0 := by
  obtain ⟨f,_,horigin⟩ := StandardNativeRowCompleteness.child_origins H p I P extra hc he hs
  obtain ⟨a',ha',rfl⟩ := horigin a ha
  rw [childHeader_display H p P n hv f a' ha']
  intro hz
  exact ((levelTogether_iff H p _ _).mp ⟨atRank H p k,rankLevel_atRank H p k,ht⟩).2.1
    ((StandardDisplayPacket.labelTag_zero _ _ a').mp hz)

private theorem cmp_cases (a b : Nat) :
    (StandardIndexEncoding.cmp a b = .lt ↔ a < b) ∧
    (StandardIndexEncoding.cmp a b = .gt ↔ b < a) ∧
    (StandardIndexEncoding.cmp a b = .eq ↔ a = b) := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [StandardIndexEncoding.cmp,h,not_lt_of_ge h.le,ne_of_lt h]
  · simp
  · simp [StandardIndexEncoding.cmp,h,not_lt_of_ge h.le,ne_of_gt h]

open StandardProtectedLevelMotion (config)
open StandardWindowAudit (Protected ProtectedRel)
open StandardNativeRowSignWindow (displayLabel displayLabel_lt place_base_windows spokes_of_display)

include hv hc he hs in
/-- Placing a full trial-order witness in disjoint display windows gives a
    solution of the definitive query, with all source lists retained. -/
theorem query_of_full [∀ s, Nonempty (X s)] (os : Order) (hI : valid (n+2) (I.1 ++ I.2) = true)
    (hg : StandardRowOrder.guard I os = true) (ho : (assembly H p ls I).Valid (orderAt os))
    (done : List (Level (A := A))) (hb : ∀ r ∈ done, Before r p) (hprefix : ∀ i, ls i ∈ done)
    (hP : Protected (done.map (config H)) P)
    (hE : ∀ b ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) b)
    (hn : Nonempty (Sigma X)) (g : Values X) (hfull : (assembly H p ls I).Full g)
    (hr : (assembly H p ls I).Realizes g (orderAt os)) :
    StandardRowOrder.query (os,I) ∈ StandardIndexedCertificate.problem (mask H (prepend p ls)) := by
  have hbase := ((full_iff H p ls I hI g).mp hfull).1
  obtain ⟨z,hz,hkeep,_,hwin⟩ := place_base_windows H p ls I P hv done hb hprefix extra hs hP hE g hbase
  have hfull' : (assembly H p ls I).Full z := by
    refine ⟨hz,?_⟩
    intro d hd x hx y hy hne
    exact spokes_of_display I d x y g z hkeep (hfull.2 d hd x hx y hy hne)
  have horder (k : Component H p) (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
      (ht : H.Together (atRank H p k) (z a.1 a.2) (z b.1 b.2))
      (hlt : finalIndex (os,I) a.2 < finalIndex (os,I) b.2) :
      H.Oriented (atRank H p k) (z a.1 a.2) (z b.1 b.2) := by
    rcases lt_trichotomy (display a.2) (display b.2) with hd | hd | hd
    · obtain ⟨q,hax,hby⟩ := (together_iff H p k _ _).mpr ht
      let i : Sigma (RowVar I) := ⟨a.1,StandardIndexedCertificate.varOf _ a.1 a.2 ha⟩
      let j : Sigma (RowVar I) := ⟨b.1,StandardIndexedCertificate.varOf _ b.1 b.2 hb⟩
      exact (chart_oriented_iff H p hax hby).mpr ⟨rfl,hwin k q i j hax hby (displayLabel_lt I i j hd)⟩
    · have hp := display_nonzero H p I P hv extra hc he hs k z a b ha ht
      have hx : child a.2 ∈ active I (display a.2) := (active_iff I _ _).mpr ⟨hp,a,ha,rfl,rfl⟩
      have hbefore := (read_order H p ls I hI hg ho a b ha hb hd hp).mp hlt
      obtain ⟨R,hR⟩ := base_read H p ls I P hv extra hc he hs g hbase _ _ hx
      have hsign := hr (display a.2) (display_of_active I _ _ hx) _ _ hbefore
      have hor := (signAt_lt H p I g _ R hR a b ha hb rfl hd.symm).mp hsign
      have ht' := (H.together_fine (hkeep a ha b hb hd)).mp ht
      obtain ⟨q,hqa,_⟩ := (together_iff H p k _ _).mpr ht'
      obtain ⟨hk,_⟩ := (orderedAtlas H p).same_chart (R.domain a ha rfl) hqa
      change R.k = k at hk
      rw [← hk]
      exact (H.oriented_fine (hkeep a ha b hb hd)).mpr hor
    · exact (Nat.not_lt_of_ge (StandardRowOrder.finalIndex_window (os,I) ((valid_iff _ _).mp hI).1
        b a hb hd).le hlt).elim
  have hfit : FinalFits H p I os z := by
    intro a ha b hb r hrank
    obtain ⟨k,hk⟩ : ∃ k : Component H p, atRank H p k = r := by
      rw [← hrank]
      exact rankLevel_exists H r
    rw [← hk]
    obtain ⟨hcheckLt,hcheckGt,hcheckEq⟩ := cmp_cases (finalIndex (os,I) a.2) (finalIndex (os,I) b.2)
    refine ⟨fun ht h => horder k a b ha hb ht (hcheckLt.mp h),
      fun ht h => horder k b a hb ha ht (hcheckGt.mp h),?_⟩
    intro hstrict heq
    have hblocks := (StandardRowOrder.finalIndex_eq n (os,I) hg hI a b ha hb).mp (hcheckEq.mp heq)
    exact hz.1 k a ha b hb (congrArg Prod.fst hblocks) (congrArg Prod.snd hblocks) hstrict
  have hsoft := ((full_iff H p ls I hI z).mp hfull').2
  exact (query_exact H p ls I os hI).mpr ⟨hn,z,hfit,hz.2.1,fun c h =>
    (List.mem_append.mp h).elim (hsoft c) (hz.2.2.2 c)⟩

include hv hc he hs in
/-- The definitive query is exact for full witnesses realizing the valid trial order. -/
theorem query_full_iff [∀ s, Nonempty (X s)] (os : Order) (hI : valid (n+2) (I.1 ++ I.2) = true)
    (hg : StandardRowOrder.guard I os = true) (ho : (assembly H p ls I).Valid (orderAt os))
    (done : List (Level (A := A))) (hb : ∀ r ∈ done, Before r p) (hprefix : ∀ i, ls i ∈ done)
    (hP : Protected (done.map (config H)) P)
    (hE : ∀ b ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) b) :
    StandardRowOrder.query (os,I) ∈ StandardIndexedCertificate.problem (mask H (prepend p ls)) ↔
      Nonempty (Sigma X) ∧ ∃ g, (assembly H p ls I).Full g ∧ (assembly H p ls I).Realizes g (orderAt os) := by
  constructor
  · exact full_of_query H p ls I P hv extra hc he hs os hI hg ho
  · rintro ⟨hn,g,hfull,hr⟩
    exact query_of_full H p ls I P hv extra hc he hs os hI hg ho done hb hprefix hP hE hn g hfull hr

end NspFormalization.StandardNativeFinalSemantics
