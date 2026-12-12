import NspFormalization.StandardNativeOrientedStarSemantics

namespace NspFormalization.StandardNativeReflectedWeakStar

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowSemantics StandardNativeRowCompleteness StandardNativeRowFamily
open StandardNativeWeakRowSemantics (WeakTies)
open StandardNativeStarRowCompleteness (StarLists SpokeLists starLists_iff)
open StandardNativeOrientedStarSemantics (reflected_query_exact)
open StandardWeakRowQuery (Request group finalName guard)
open StandardWeakStarCompiler (starRow hardC)
open StandardNativeOrientedQueries
open StandardParentQueries (Values Holds All)
open StandardIndexedCertificate (varOf var_finite)
open StandardRowStateSize (ChildState)
open StandardProtectedLevelMotion (config)
open StandardWindowAudit (Protected ProtectedRel)
open HierarchicalProjectionReadout BinaryExtraction Cslib.Complexity
open Cslib.Logic.PL hiding occurrences

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable [∀ s, Nonempty (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (J : Packet A)
variable (D : S → Bool) (r : Request A)

private abbrev K : Packet A := StandardWeakStarCompiler.compiled r

private abbrev idx (a : Name) : Nat := reflectedIndex D J (K r) (finalName r a)

omit [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] [∀ s, Nonempty (X s)] in
private theorem lists_final (hI : valid (n+2) (r.2.1 ++ r.2.2) = true) (g h : Values X)
    (hm : ∀ a ∈ occurrences r.2, h a.1 (finalName r a.2) = g a.1 a.2) :
    All h ((K r).1 ++ (K r).2) ↔ StarLists r g := by
  change All h (StandardWeakStarCompiler.query r) ↔ _
  rw [StandardWeakStarCompiler.all_query r h ((valid_iff _ _).mp hI).1]
  have each (c : InConstraint A) (hc : c ∈ r.2.1 ++ r.2.2) :
      Holds h (hardC r c) ↔ Holds g c :=
    holds_relabel (finalName r) g h c (fun a ha => hm a (List.mem_flatMap.mpr ⟨c,hc,ha⟩))
  constructor <;> rintro ⟨hs,hh⟩
  · exact ⟨fun c hc => (hs c hc).imp_right ((each c (List.mem_append_left _ hc)).mp),
      fun c hc => (each c (List.mem_append_right _ hc)).mp (hh c hc)⟩
  · exact ⟨fun c hc => (hs c hc).imp_right ((each c (List.mem_append_left _ hc)).mpr),
      fun c hc => (each c (List.mem_append_right _ hc)).mpr (hh c hc)⟩

/-- Literal exactness of the reflected star query on its original child names. -/
theorem reflected_star_labels (hI : valid (n+2) (r.2.1 ++ r.2.2) = true) :
    ((reflectPacket D J (K r)).1 ++ (reflectPacket D J (K r)).2) ∈
        StandardIndexedCertificate.problem (mask H (prepend p ls)) ↔
      Nonempty (Sigma X) ∧ ∃ g : Values X,
        (∀ a ∈ occurrences r.2, ∀ b ∈ occurrences r.2,
          FitsLevel H p (StandardIndexEncoding.cmp (idx J D r a.2) (idx J D r b.2)) (g a.1 a.2) (g b.1 b.2)) ∧
        OldMask r.2 (mask H ls) g ∧ StarLists r g := by
  apply reflected_query_exact H p ls J r.2 (K r) D (finalName r) hI
    (StandardWeakStarCompiler.query_valid n r hI) (star_provenance r) (star_id r)
  · intro a ha
    rw [StandardWeakRowQuery.finalName_eq n r hI a ha]
    rfl
  · exact lists_final r hI

omit [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] [∀ s, Nonempty (X s)] in
private theorem idx_eq
    (hj : valid (n+1) (J.1 ++ J.2) = true) (hs : ChildState J r.2)
    (hI : valid (n+2) (r.2.1 ++ r.2.2) = true) (hg : guard r = true)
    (a : Tag S) (ha : a ∈ occurrences r.2) (b : Tag S) (hb : b ∈ occurrences r.2) :
    idx J D r a.2 = idx J D r b.2 ↔ display a.2 = display b.2 ∧
      (child a.2 = child b.2 ∨ (display a.2 = r.1.1.1 ∧ child a.2 ∈ group r ∧ child b.2 ∈ group r)) := by
  have hn (a : Tag S) (ha : a ∈ occurrences r.2) : (finalName r a.2).2 ≠ [] := by
    rw [StandardWeakRowQuery.finalName_eq n r hI a ha]; simp
  have h := (compiled_comparisons D _ J r.2 (K r) hj hs _ (star_id r) (star_provenance r)
    a b ha hb (hn a ha) (hn b hb)).1
  rw [reflectName_head _ _ _ _ (hn a ha),reflectName_head _ _ _ _ (hn b hb),
    StandardWeakRowQuery.finalName_eq n r hI a ha,StandardWeakRowQuery.finalName_eq n r hI b hb] at h
  change _ ↔ display a.2 = display b.2 ∧ (StandardWeakRowQuery.newIndex r a.2 = StandardWeakRowQuery.newIndex r b.2) at h
  rw [StandardWeakRowQuery.index_eq_iff n r hg hI a b ha hb, ← and_assoc, and_self] at h
  simpa only [idx,StandardWeakRowQuery.finalName_eq n r hI a ha,StandardWeakRowQuery.finalName_eq n r hI b hb] using h

omit [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] [∀ s, Nonempty (X s)] in
private theorem idx_lt
    (hj : valid (n+1) (J.1 ++ J.2) = true) (hs : ChildState J r.2)
    (hI : valid (n+2) (r.2.1 ++ r.2.2) = true) (hg : guard r = true) (hr : r.1.1.2.2.1 = true)
    (a : Tag S) (ha : a ∈ occurrences r.2) (b : Tag S) (hb : b ∈ occurrences r.2)
    (hda : display a.2 = r.1.1.1) (hdb : display b.2 = r.1.1.1)
    (hga : child a.2 ∈ group r) (htb : child b.2 ∈ r.1.1.2.2.2) :
    if direction D r.2 r.1.1.1 then idx J D r a.2 < idx J D r b.2
    else idx J D r b.2 < idx J D r a.2 := by
  have hn (a : Tag S) (ha : a ∈ occurrences r.2) : (finalName r a.2).2 ≠ [] := by
    rw [StandardWeakRowQuery.finalName_eq n r hI a ha]; simp
  simpa only [reflectName_head _ _ _ _ (hn a ha),reflectName_head _ _ _ _ (hn b hb)] using
    oriented_star_strict D n J r hj hs hI hg hr a b ha hb hda hdb hga htb

/-- Strict spokes use the direction chosen by the executable display lookup. -/
def StarTests (g : Values X) : Prop :=
  ∀ k : Component H p, ∀ a ∈ occurrences r.2, ∀ b ∈ occurrences r.2,
    H.Together (atRank H p k) (g a.1 a.2) (g b.1 b.2) →
    display a.2 = r.1.1.1 → display b.2 = r.1.1.1 →
    child a.2 ∈ group r → child b.2 ∈ r.1.1.2.2.2 →
    if direction D r.2 r.1.1.1 then H.Oriented (atRank H p k) (g a.1 a.2) (g b.1 b.2)
    else H.Oriented (atRank H p k) (g b.1 b.2) (g a.1 a.2)

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (P : Packet A) (hv : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) r.2)
variable (hI : valid (n+2) (r.2.1 ++ r.2.2) = true) (hg : guard r = true) (hr : r.1.1.2.2.1 = true)
variable (done : List (Level (A := A))) (hb : ∀ t ∈ done, Before t p) (hprefix : ∀ i, ls i ∈ done)
variable (hP : Protected (done.map (config H)) P)
variable (hE : ∀ c ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) c)

include hv hc hs hI hg hr hb hprefix hP hE in
/-- The actual reflected weak-star query tests the contracted centre and
    oriented strict spokes while retaining the original lists. -/
theorem reflected_star_exact :
    let J := StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra
    ((reflectPacket D J (K r)).1 ++ (reflectPacket D J (K r)).2) ∈
        StandardIndexedCertificate.problem (mask H (prepend p ls)) ↔
      Nonempty (Sigma X) ∧ ∃ g : Values X, WeakTies H p r g ∧ StarTests H p D r g ∧
        OldMask r.2 (mask H ls) g ∧ StarLists r g := by
  dsimp only
  let J := StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra
  let I := r.2
  let q := starRow r
  have hj : valid (n+1) (J.1 ++ J.2) = true :=
    StandardDisplayPacket.compile_valid (levelScope H p) (levelComponent H p) n P extra hc
  rw [reflected_star_labels H p ls J D r hI]
  have eq := idx_eq J D r hj hs hI hg
  have strict := idx_lt J D r hj hs hI hg hr
  constructor
  · rintro ⟨hn,g,hf,ho,hlist⟩
    refine ⟨hn,g,?_,?_,ho,hlist⟩
    · intro k a ha b hb hd ht hs
      have hh := hf a ha b hb (atRank H p k) (rankLevel_atRank H p k)
      rw [(eq a ha b hb).mpr ⟨hd,ht⟩,cmp_self] at hh
      exact hh.2.2 hs rfl
    · intro k a ha b hb ht hda hdb hga htb
      have h := strict a ha b hb hda hdb hga htb
      cases hd : direction D r.2 r.1.1.1
      · simp [hd] at h
        simp only [Bool.false_eq_true,ite_false]
        have hcmp : StandardIndexEncoding.cmp (idx J D r b.2) (idx J D r a.2) = .lt := by simp [StandardIndexEncoding.cmp,h]
        obtain ⟨v,hva,hvb⟩ := (StandardNativeRowReadout.together_iff H p k _ _).mpr ht
        exact (hf b hb a ha (atRank H p k) (rankLevel_atRank H p k)).1
          ((StandardNativeRowReadout.together_iff H p k _ _).mp ⟨v,hvb,hva⟩) hcmp
      · simp [hd] at h
        simp only [ite_true]
        exact (hf a ha b hb (atRank H p k) (rankLevel_atRank H p k)).1 ht (by simp [StandardIndexEncoding.cmp,h])
  · rintro ⟨hn,g,ht,htest,ho,hlist⟩
    let l (i : Sigma (RowVar I)) : Fin ((occurrences (K r)).length+1) :=
      ⟨idx J D r (tag I i).2,Nat.lt_succ_of_le (reflectedIndex_bound _ _ _ _)⟩
    have labEq (i j : Sigma (RowVar I)) : l i = l j ↔
        display (tag I i).2 = display (tag I j).2 ∧
        (child (tag I i).2 = child (tag I j).2 ∨
          (display (tag I i).2 = r.1.1.1 ∧ child (tag I i).2 ∈ group r ∧ child (tag I j).2 ∈ group r)) :=
      Fin.ext_iff.trans (eq _ (tag_mem I i) _ (tag_mem I j))
    have ha := ((StandardWeakRowQuery.guard_iff r).mp hg).1 r.1.1.2.1 (by simp [group])
    obtain ⟨hd0,a,ham,had,hac⟩ :
        r.1.1.1 ≠ 0 ∧ ∃ a ∈ occurrences I, display a.2 = r.1.1.1 ∧ child a.2 = r.1.1.2.1 := by
      simpa [StandardRowState.available,List.any_eq_true] using ha
    let i₀ : Sigma (RowVar I) := ⟨a.1,varOf (I.1 ++ I.2) a.1 a.2 ham⟩
    let cen : Option (Fin ((occurrences (K r)).length+1)) := some (l i₀)
    let t (j : Fin ((occurrences (K r)).length+1)) : Prop :=
      ∃ i : Sigma (RowVar I), l i = j ∧ target q (tag I i).2 = true
    have hci₀ : centre q (tag I i₀).2 = true := by
      change centre (starRow r) a.2 = true
      simp [centre,inDisplay,hd0,had,hac]
    have heq (i j : Sigma (RowVar I)) (hh : label I q i = label I q j) : l i = l j := by
      obtain ⟨hdd,hxx⟩ := (label_eq I q i j).mp hh
      exact (labEq i j).mpr ⟨hdd,Or.inl hxx⟩
    have hcent (i : Sigma (RowVar I)) (hi : centreLabel I q = some (label I q i)) : cen = some (l i) :=
      congrArg some (heq i₀ i (Option.some.inj (((centre_label_iff I q i₀).mpr hci₀).symm.trans hi)))
    have htarg (i : Sigma (RowVar I)) (hi : testedLabel I q (label I q i)) : t (l i) :=
      ⟨i,rfl,(tested_label_iff I q i).mp hi⟩
    have group_cen (i : Sigma (RowVar I)) (hi : cen = some (l i)) :
        display (tag I i).2 = r.1.1.1 ∧ child (tag I i).2 ∈ group r := by
      have hh := (labEq i₀ i).mp (Option.some.inj hi)
      change display a.2 = _ ∧ (child a.2 = _ ∨ _) at hh
      refine ⟨hh.1.symm.trans had,?_⟩
      rcases hh.2 with he | he
      · rw [← he,hac]; simp [group]
      · exact he.2.2
    have htied (k : Component H p) (i j : Sigma (RowVar I)) (hh : l i = l j) :
        ¬ H.Strict (atRank H p k) (values I g i.1 i.2) (values I g j.1 j.2) := by
      obtain ⟨hdd,hxx⟩ := (labEq i j).mp hh
      exact ht k (tag I i) (tag_mem I i) (tag I j) (tag_mem I j) hdd hxx
    obtain ⟨z,hm,hz,hw⟩ := StandardNativeRowAtlas.native_place H l cen t p
      (var_finite (I.1 ++ I.2)) (values I g) htied (by
      intro k i j hTogether hi hj hne
      have hgi := group_cen i hi
      obtain ⟨j',hjj,hjt⟩ := hj
      have hj' : display (tag I j').2 = r.1.1.1 ∧ child (tag I j').2 ∈ r.1.2 ++ r.1.1.2.2.2 := by
        have hh := Bool.and_eq_true_iff.mp hjt
        obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hh.2
        exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hh.1).2,of_decide_eq_true he ▸ hx⟩
      have hsame := (labEq j' j).mp hjj
      have hjd : display (tag I j).2 = r.1.1.1 := hsame.1.symm.trans hj'.1
      have hng : child (tag I j).2 ∉ group r := by
        intro h
        exact hne ((labEq i j).mpr ⟨hgi.1.trans hjd.symm,Or.inr ⟨hgi.1,hgi.2,h⟩⟩)
      have hjT : child (tag I j).2 ∈ r.1.1.2.2.2 := by
        rcases hsame.2 with hh | hh
        · rcases List.mem_append.mp hj'.2 with hC | hT
          · exact (hng (hh ▸ (List.mem_cons_of_mem _ hC))).elim
          · exact hh ▸ hT
        · exact (hng hh.2.2).elim
      have hs := htest k (tag I i) (tag_mem I i) (tag I j) (tag_mem I j) hTogether hgi.1 hjd hgi.2 hjT
      have hl := strict (tag I i) (tag_mem I i) (tag I j) (tag_mem I j) hgi.1 hjd hgi.2 hjT
      by_cases hdir : direction D r.2 r.1.1.1 = true
      · simp only [hdir,ite_true] at hs hl
        have hl' : l i < l j := hl
        exact ⟨fun _ => hs,fun h => (lt_asymm hl' h).elim⟩
      · simp [hdir] at hs hl
        have hl' : l j < l i := hl
        exact ⟨fun h => (lt_asymm hl' h).elim,fun _ => hs⟩)
    let w := reassemble I g z
    have hmove := StandardNativeRowOrderPlacement.adapt_move H p I q l cen t heq hcent htarg hm
    have hwithin := within_reassemble H p I q hmove
    have hl := lists_kept H p I q P hv done hb extra hs hP hE hmove hlist
    have hvz : values I w = z := StandardNativeRowOrderPlacement.reassemble_values I g z
    refine ⟨hn,w,?_,(oldMask_kept H p I ls (fun i => hb _ (hprefix i)) hwithin).mp ho,hl⟩
    intro a ha b hb
    let i : Sigma (RowVar I) := ⟨a.1,varOf (I.1 ++ I.2) a.1 a.2 ha⟩
    let j : Sigma (RowVar I) := ⟨b.1,varOf (I.1 ++ I.2) b.1 b.2 hb⟩
    have hf := StandardNativeRowAtlas.fits_of_orders H l p z hz hw i j
    rw [← hvz] at hf
    exact hf

section NativeFamily

open StandardNativeRowReadout
open StandardNativeDisplayUniformOrientation (sortDirection displayDirection)
open StandardNativeOrientedAssembly (sign)
open SafeBandCorrespondence
attribute [local instance] Atlas.order

variable (I : Packet A)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs' : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)

include hv hc he hs' in
omit [∀ s, Nonempty (X s)] in
/-- The geometric witness of the reflected query is the oriented row-family test. -/
theorem witness_test (d c : Nat) (C T : List Nat) (ha : c ∈ active I d)
    (hC : C ⊆ active I d) (hT : T ⊆ active I d) (g : Values X) :
    let r : Request A := (((d,c,true,T),C),I)
    (WeakTies H p r g ∧ StarTests H p (sortDirection H p) r g ∧ OldMask I (mask H ls) g ∧ StarLists r g) ↔
      ((StandardNativeOrientedAssembly.family H p ls I d).row c).Test C T g := by
  dsimp only
  let r : Request A := (((d,c,true,T),C),I)
  change (WeakTies H p r g ∧ StarTests H p (sortDirection H p) r g ∧ OldMask I (mask H ls) g ∧ StarLists r g) ↔
    Base H p ls I g ∧ (∀ x ∈ C, SpokeLists I d c x g ∧ sign H p I g d c x = .eq) ∧
      (∀ x ∈ T, SpokeLists I d c x g ∧ sign H p I g d c x = .lt)
  rw [starLists_iff]
  change (_ ∧ _ ∧ _ ∧ RowLists I baseRow g ∧ (∀ x ∈ C, SpokeLists I d c x g) ∧
    (∀ x ∈ T, SpokeLists I d c x g)) ↔ _
  have dir : direction (sortDirection H p) r.2 r.1.1.1 = displayDirection H p I d := by
    rw [direction_find]
    rfl
  have rep (x : Nat) (hx : x ∈ active I d) : ∃ a ∈ occurrences I, display a.2 = d ∧ child a.2 = x :=
    ((active_iff I d x).mp hx).2
  obtain ⟨a,ham,had,hac⟩ := rep c ha
  constructor
  · rintro ⟨ht,htest,ho,hl,hCL,hTL⟩
    have hb : Base H p ls I g := ⟨fun k x hx y hy hd heq => ht k x hx y hy hd (Or.inl heq),ho,hl⟩
    obtain ⟨R,hR⟩ := base_read H p ls I P hv extra hc he hs' g hb d c ha
    refine ⟨hb,?_,?_⟩
    · intro x hx
      obtain ⟨b,hbm,hbd,hbc⟩ := rep x (hC hx)
      refine ⟨hCL x hx,?_⟩
      have ht' : ∀ k : Component H p, ¬ H.Strict (atRank H p k) (g a.1 a.2) (g b.1 b.2) := by
        intro k
        apply ht k a ham b hbm (had.trans hbd.symm)
        exact Or.inr ⟨had,by simp [group,r,hac],by simp [group,r,hbc,hx]⟩
      have heq := (R.read_eq_iff H p a b ham hbm had hbd).mpr ht'
      rw [hac,hbc] at heq
      unfold sign
      split
      · simp only [signAt,hR]
        exact (R.sign_eq H p c x).mpr heq
      · simp only [signAt,hR]
        exact (R.sign_eq H p x c).mpr heq.symm
    · intro x hx
      obtain ⟨b,hbm,hbd,hbc⟩ := rep x (hT hx)
      refine ⟨hTL x hx,?_⟩
      have htogether : H.Together (atRank H p R.k) (g a.1 a.2) (g b.1 b.2) :=
        (together_iff H p R.k _ _).mp ⟨R.q,R.domain a ham had,R.domain b hbm hbd⟩
      have hor := htest R.k a ham b hbm htogether had hbd
        (by simp [group,r,hac]) (by simpa only [r,hbc] using hx)
      rw [dir] at hor
      by_cases hdir : displayDirection H p I d = true
      · simp [hdir] at hor
        simpa [sign,hdir,hac,hbc] using (signAt_lt H p I g d R hR a b ham hbm had hbd).mpr hor
      · simp [hdir] at hor
        simpa [sign,hdir,hac,hbc] using (signAt_lt H p I g d R hR b a hbm ham hbd had).mpr hor
  · rintro ⟨hb,hCs,hTs⟩
    obtain ⟨R,hR⟩ := base_read H p ls I P hv extra hc he hs' g hb d c ha
    have read_group (x : Nat) (hx : x ∈ group r) : R.read x = R.read c := by
      change x ∈ c :: C at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · have ht := (hCs x hx).2
        unfold sign at ht
        split at ht
        · simp only [signAt,hR] at ht
          exact ((R.sign_eq H p c x).mp ht).symm
        · simp only [signAt,hR] at ht
          exact (R.sign_eq H p x c).mp ht
    refine ⟨?_,?_,hb.2.1,hb.2.2,fun x hx => (hCs x hx).1,fun x hx => (hTs x hx).1⟩
    · intro k x hxm y hym hd h
      rcases h with heq | ⟨hxd,hx,hy⟩
      · exact hb.1 k x hxm y hym hd heq
      · have hyd : display y.2 = d := hd.symm.trans hxd
        exact (R.read_eq_iff H p x y hxm hym hxd hyd).mp
          ((read_group _ hx).trans (read_group _ hy).symm) k
    · intro k x hxm y hym hTogether hxd hyd hx hy
      rw [dir]
      obtain ⟨q,hx',hy'⟩ := (StandardNativeRowReadout.together_iff H p k _ _).mpr hTogether
      have ht := (hTs (child y.2) hy).2
      by_cases hdir : displayDirection H p I d = true
      · simp [sign,hdir,signAt,hR] at ht
        simp [hdir]
        obtain ⟨hk,_⟩ := (orderedAtlas H p).same_chart hx' (R.domain x hxm hxd)
        apply (chart_oriented_iff H p (R.domain x hxm hxd) (R.domain y hym hyd)).mpr
        refine ⟨hk,?_⟩
        rw [← R.agrees x hxm hxd,← R.agrees y hym hyd,read_group _ hx]
        exact (R.sign_lt H p c _).mp ht
      · simp [sign,hdir,signAt,hR] at ht
        simp [hdir]
        obtain ⟨hk,_⟩ := (orderedAtlas H p).same_chart hy' (R.domain y hym hyd)
        apply (chart_oriented_iff H p (R.domain y hym hyd) (R.domain x hxm hxd)).mpr
        refine ⟨hk,?_⟩
        rw [← R.agrees x hxm hxd,← R.agrees y hym hyd,read_group _ hx]
        exact (R.sign_lt H p _ c).mp ht

variable [Nonempty (Sigma X)]
variable (hI' : valid (n+2) (I.1 ++ I.2) = true)
variable (next : Packet A → Bool)
variable (hn : ∀ J : Packet A, next J = true ↔
  J.1 ++ J.2 ∈ StandardIndexedCertificate.problem (mask H (prepend p ls)))

local notation "queryNext" =>
  orientedNext (sortDirection H p)
    (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) next

include hv hc he hs' hI' hb hprefix hP hE hn in
/-- The guarded call accepts exactly the realizable oriented row test. -/
theorem star_solve_exact (d c : Nat) (C T : List Nat) (ha : c ∈ active I d)
    (hC : C ⊆ active I d) (hT : T ⊆ active I d)
    (hg : guard (((d,c,true,T),C),I) = true) :
    StandardWeakStarCompiler.solve n queryNext (((d,c,true,T),C),I) = true ↔
      ∃ g : Values X, ((StandardNativeOrientedAssembly.family H p ls I d).row c).Test C T g := by
  let r : Request A := (((d,c,true,T),C),I)
  have hi : valid (n+2) (r.2.1 ++ r.2.2) = true := hI'
  have hg' : guard r = true := hg
  change StandardWeakStarCompiler.solve n queryNext r = true ↔ _
  rw [StandardWeakStarCompiler.solve,hi,hg']
  simp only [Bool.true_and,orientedNext,hn]
  have hex := reflected_star_exact H p ls (sortDirection H p) r P hv extra hc hs' hi hg' rfl done hb hprefix hP hE
  dsimp only at hex
  rw [hex]
  constructor
  · rintro ⟨_,g,hg⟩
    exact ⟨g,(witness_test H p ls P hv extra hc I he hs' d c C T ha hC hT g).mp hg⟩
  · rintro ⟨g,hg⟩
    exact ⟨inferInstance,g,(witness_test H p ls P hv extra hc I he hs' d c C T ha hC hT g).mpr hg⟩

omit [Finite H.RootType] [∀ k, Finite (H.ProperType k)] [∀ s, Nonempty (X s)] [Nonempty (Sigma X)] in
theorem assembly_matches : StandardChildRound.Matches (StandardNativeOrientedAssembly.assembly H p ls I) I :=
  StandardNativeRowFamily.assembly_matches H p ls I

include hv hc he hs' hI' hb hprefix hP hE hn in
/-- Every legal deletion-scan test, including after a trial-order prefix,
    is exact on the oriented child witness space. -/
theorem legal_exact :
    StandardChildController.LegalExact (StandardNativeOrientedAssembly.assembly H p ls I) I n queryNext
      (assembly_matches H p ls I) := by
  intro s hbound hp c hcentre
  let d := (StandardChildRound.rowInput s).1
  let xs := StandardRowTable.centres (StandardChildRound.rowInput s)
  let sub := StandardChildRound.restricted_subset (StandardNativeOrientedAssembly.assembly H p ls I) I s
    (assembly_matches H p ls I) hbound.1 hp
  let F := (StandardNativeOrientedAssembly.family H p ls I d).restrict xs sub
  change StandardWeakRowRestart.Exact (F.row c) n queryNext (StandardRowTable.request (StandardChildRound.rowInput s) c)
  intro C T hC hT
  have ha : c ∈ active I d := sub hcentre
  have hC' : C ⊆ active I d := fun x hx => sub ((RowSearch.mem_drop c x xs).mp (hC hx)).1
  have hpend (x : Nat) (hx : x ∈ T) := ((F.row c).mem_pending C x).mp (hT hx)
  have hT' : T ⊆ active I d := fun x hx => sub ((RowSearch.mem_drop c x xs).mp (hpend x hx).1).1
  have hCn : c ∉ C := fun hx => ((RowSearch.mem_drop c c xs).mp (hC hx)).2 rfl
  have hTn (x : Nat) (hx : x ∈ T) : x ∉ c :: C := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact ((RowSearch.mem_drop c x xs).mp (hpend x hx).1).2 h
    · exact (hpend x hx).2 h
  have hg : guard (((d,c,true,T),C),I) = true := by
    apply (StandardWeakRowQuery.guard_iff _).mpr
    refine ⟨?_,hCn,fun x hx => active_available I d x (hT' hx),hTn⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact active_available I d _ ha
    · exact active_available I d _ (hC' hx)
  have hlegal : (F.row c).Legal C T := ⟨hC,fun x hx => (hpend x hx).1,fun x hx => (hpend x hx).2⟩
  change StandardWeakStarCompiler.solve n queryNext (((d,c,true,T),C),s.1) = true ↔ (F.row c).Sat C T
  rw [hbound.1,star_solve_exact H p ls P hv extra hc done hb hprefix hP hE I he hs' hI' next hn d c C T ha hC' hT' hg]
  exact ⟨fun h => ⟨hlegal,h⟩,fun h => h.2⟩

include hv hc hs' hI' hb hprefix hP hE hn in
/-- Base feasibility for the same reflected solver used by the row tests. -/
theorem base_exact :
    StandardChildController.baseTest n queryNext I = true ↔
      ∃ g, (StandardNativeOrientedAssembly.assembly H p ls I).base g := by
  rw [StandardChildController.baseTest,hI']
  simp only [Bool.true_and,orientedNext,hn]
  have hex := StandardNativeOrientedStarSemantics.reflected_base_exact H p ls I (sortDirection H p) P hv extra hc
    hs' hI' done hb hprefix hP hE
  dsimp only at hex
  rw [hex]
  exact ⟨And.right,fun h => ⟨inferInstance,h⟩⟩

end NativeFamily

end NspFormalization.StandardNativeReflectedWeakStar
