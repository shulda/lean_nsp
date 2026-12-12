import NspFormalization.StandardNativeWeakPlacement
import NspFormalization.StandardNativeReflectedWeakStar
import NspFormalization.StandardNativeOrientedRows

namespace NspFormalization.StandardNativeOrientedWeakPlacement

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowReadout StandardNativeRowSemantics StandardNativeRowCompleteness
open StandardNativeRowFamily hiding family
open StandardNativeRowAtlas StandardNativeRowOrderPlacement
open StandardNativeOrientedAssembly (family sign)
open StandardNativeDisplayUniformOrientation (sortDirection displayDirection)
open StandardNativeOrientedQueries (direction direction_find)
open StandardNativeReflectedWeakStar (StarTests witness_test)
open StandardNativeWeakPlacement (weakRank weakRank_eq weakRank_group weakRank_later weakRank_first)
open StandardNativeWeakRowSemantics
open StandardNativeStarRowCompleteness (SpokeLists StarLists starLists_iff)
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

section Native
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)
variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (P : Packet A) (hv : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)
variable (done : List (Level (A := A))) (hb : ∀ r ∈ done, Before r p) (hprefix : ∀ i, ls i ∈ done)
variable (hP : Protected (done.map (config H)) P)
variable (hpE : ∀ b ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) b)

include hv hc he hs hb hprefix hP hpE in
/-- Place the untested target before the centre in the selected display direction. -/
theorem weak_placement (d c : Nat) (ha : c ∈ active I d) :
    ((family H p ls I d).row c).Placement := by
  classical
  by_cases hdir : displayDirection H p I d = true
  · simpa only [family,StandardNativeRowFamily.family,sign,hdir,ite_true] using
      StandardNativeWeakPlacement.weak_placement H p ls I P hv extra hc he hs done hb hprefix hP hpE d c ha
  · intro C T g hlegal htest y hy hyC hyT
    let r : StandardWeakRowQuery.Request A := (((d,c,true,T),C),I)
    have dir : direction (sortDirection H p) r.2 r.1.1.1 = displayDirection H p I d := by
      rw [direction_find]
      rfl
    let q : Row := (d,c,true,C++T)
    let G := c :: C
    have hC : C ⊆ active I d := fun x hx => ((RowSearch.mem_drop c x _).mp (hlegal.1 hx)).1
    have hT : T ⊆ active I d := fun x hx => ((RowSearch.mem_drop c x _).mp (hlegal.2.1 hx)).1
    have hy' := (RowSearch.mem_drop c y (active I d)).mp hy
    have hyG : y ∉ G := by simpa [G,hyC] using hy'.2
    have hTG (x : Nat) (hx : x ∈ T) : x ∉ G := by
      have hne := ((RowSearch.mem_drop c x _).mp (hlegal.2.1 hx)).2
      simp [G,hne,hlegal.2.2 x hx]
    have hTy (x : Nat) (hx : x ∈ T) : x ≠ y := fun h => hyT (h ▸ hx)
    have hstar : WeakTies H p r g ∧ StarTests H p (sortDirection H p) r g ∧
        OldMask I (mask H ls) g ∧ StarLists r g :=
      (witness_test H p ls P hv extra hc I he hs d c C T ha hC hT g).mpr htest
    obtain ⟨hd0,a,ham,had,hac⟩ := (active_iff I d c).mp ha
    let f := weakRank d G y
    let l (i : Sigma (RowVar I)) := (rankLabel I f i).rev
    let i₀ : Sigma (RowVar I) := ⟨a.1,varOf (I.1 ++ I.2) a.1 a.2 ham⟩
    let cen : Option (Fin ((rankTags I f).length+1)) := some (l i₀)
    let t (j : Fin ((rankTags I f).length+1)) : Prop :=
      ∃ i : Sigma (RowVar I), l i = j ∧ target q (tag I i).2 = true
    have hci₀ : centre q (tag I i₀).2 = true := by
      change centre q a.2 = true
      simp [q,centre,inDisplay,hd0,had,hac]
    have heq (i j : Sigma (RowVar I)) (hh : label I q i = label I q j) : l i = l j := by
      obtain ⟨hdd,hxx⟩ := (label_eq I q i j).mp hh
      apply Fin.rev_inj.mpr
      exact (rankLabel_eq I f i j).mpr ⟨hdd,by rw [hdd,hxx]⟩
    have hcent (i : Sigma (RowVar I)) (hi : centreLabel I q = some (label I q i)) : cen = some (l i) :=
      congrArg some (heq i₀ i (Option.some.inj (((centre_label_iff I q i₀).mpr hci₀).symm.trans hi)))
    have htarg (i : Sigma (RowVar I)) (hi : testedLabel I q (label I q i)) : t (l i) :=
      ⟨i,rfl,(tested_label_iff I q i).mp hi⟩
    have labEq (i j : Sigma (RowVar I)) : l i = l j ↔
        display (tag I i).2 = display (tag I j).2 ∧
        (child (tag I i).2 = child (tag I j).2 ∨
          (display (tag I i).2 = d ∧ child (tag I i).2 ∈ G ∧ child (tag I j).2 ∈ G)) := by
      change (rankLabel I f i).rev = (rankLabel I f j).rev ↔ _
      rw [Fin.rev_inj,rankLabel_eq]
      constructor
      · rintro ⟨hdd,hh⟩
        rw [← hdd] at hh
        exact ⟨hdd,(weakRank_eq d G y _ _ _).mp hh⟩
      · rintro ⟨hdd,hh⟩
        refine ⟨hdd,?_⟩
        rw [← hdd]
        exact (weakRank_eq d G y _ _ _).mpr hh
    have group_cen (i : Sigma (RowVar I)) (hi : cen = some (l i)) :
        display (tag I i).2 = d ∧ child (tag I i).2 ∈ G := by
      have hh := (labEq i₀ i).mp (Option.some.inj hi)
      change display a.2 = display (tag I i).2 ∧
        (child a.2 = child (tag I i).2 ∨ (display a.2 = d ∧ child a.2 ∈ G ∧ child (tag I i).2 ∈ G)) at hh
      refine ⟨hh.1.symm.trans had,?_⟩
      rcases hh.2 with h | h
      · rw [← h,hac]; simp [G]
      · exact h.2.2
    have labLt (i j : Sigma (RowVar I)) (hi : display (tag I i).2 = d ∧ child (tag I i).2 ∈ G)
        (hj : display (tag I j).2 = d ∧ child (tag I j).2 ∈ T) : l j < l i := by
      apply Fin.rev_lt_rev.mpr
      apply rankLabel_lt I f i j (hi.1.trans hj.1.symm)
      rw [hi.1,hj.1]
      change weakRank d G y d (child (tag I i).2) < weakRank d G y d (child (tag I j).2)
      rw [weakRank_group _ _ _ _ hi.2]
      exact weakRank_later _ _ _ _ (hTG _ hj.2) (hTy _ hj.2)
    have htied : ∀ k : Component H p, ∀ i j : Sigma (RowVar I), l i = l j →
        ¬ H.Strict (atRank H p k) (values I g i.1 i.2) (values I g j.1 j.2) := by
      intro k i j hh
      obtain ⟨hdd,hxx⟩ := (labEq i j).mp hh
      exact hstar.1 k (tag I i) (tag_mem I i) (tag I j) (tag_mem I j) hdd hxx
    obtain ⟨z,hm,hz,hw⟩ := native_place H l cen t p (var_finite (I.1 ++ I.2)) (values I g) htied (by
      intro k i j ht hi hj hne
      have hgi := group_cen i hi
      obtain ⟨j',hjj,hjt⟩ := hj
      have hj' : display (tag I j').2 = d ∧ child (tag I j').2 ∈ C ++ T := by
        simpa [q,target,inDisplay,hd0,List.any_eq_true] using hjt
      have hsame := (labEq j' j).mp hjj
      have hjd : display (tag I j).2 = d := hsame.1.symm.trans hj'.1
      have hng : child (tag I j).2 ∉ G := by
        intro h
        apply hne
        exact (labEq i j).mpr ⟨hgi.1.trans hjd.symm,Or.inr ⟨hgi.1,hgi.2,h⟩⟩
      have hjT : child (tag I j).2 ∈ T := by
        rcases hsame.2 with hh | hh
        · rcases List.mem_append.mp hj'.2 with hC' | hT'
          · exact (hng (hh ▸ (List.mem_cons_of_mem c hC'))).elim
          · exact hh ▸ hT'
        · exact (hng hh.2.2).elim
      have hlt := labLt i j hgi ⟨hjd,hjT⟩
      refine ⟨fun h => (lt_asymm hlt h).elim,fun _ => ?_⟩
      have hor := hstar.2.1 k (tag I i) (tag_mem I i) (tag I j) (tag_mem I j) ht hgi.1 hjd hgi.2 hjT
      simpa only [dir,ite_eq_right hdir,tag,values] using hor)
    let h := reassemble I g z
    have hmove := adapt_move H p I q l cen t heq hcent htarg hm
    have hwithin := within_reassemble H p I q hmove
    have hlist : RowLists I q g := (rowLists_spokes I d c (C++T) g).mpr ⟨htest.1.2.2,by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (htest.2.1 x hx).1
      · exact (htest.2.2 x hx).1⟩
    have hl := lists_kept H p I q P hv done hb extra hs hP hpE hmove hlist
    have hsp := (rowLists_spokes I d c (C++T) h).mp hl
    have hvz : values I h = z := reassemble_values I g z
    have ht' : WeakTies H p r h := by
      intro k a ha b hb' hd hh
      let i : Sigma (RowVar I) := ⟨a.1,varOf (I.1 ++ I.2) a.1 a.2 ha⟩
      let j : Sigma (RowVar I) := ⟨b.1,varOf (I.1 ++ I.2) b.1 b.2 hb'⟩
      change ¬ H.Strict (atRank H p k) (values I h i.1 i.2) (values I h j.1 j.2)
      rw [hvz]
      exact hz k i j ((labEq i j).mpr ⟨hd,hh⟩)
    have ho : OldMask I (mask H ls) h := (oldMask_kept H p I ls (fun i => hb _ (hprefix i)) hwithin).mp hstar.2.2.1
    have hs' : WeakTies H p r h ∧ StarTests H p (sortDirection H p) r h ∧
        OldMask I (mask H ls) h ∧ StarLists r h := by
      refine ⟨ht',?_,ho,(starLists_iff r h).mpr
        ⟨hsp.1,fun x hx => hsp.2 x (List.mem_append_left _ hx),fun x hx => hsp.2 x (List.mem_append_right _ hx)⟩⟩
      intro k a ha b hb' ht hda hdb hga htb
      let i : Sigma (RowVar I) := ⟨a.1,varOf (I.1 ++ I.2) a.1 a.2 ha⟩
      let j : Sigma (RowVar I) := ⟨b.1,varOf (I.1 ++ I.2) b.1 b.2 hb'⟩
      have hTogether : H.Together (atRank H p k) (h b.1 b.2) (h a.1 a.2) := by
        obtain ⟨q,hqa,hqb⟩ := (together_iff H p k _ _).mpr ht
        exact (together_iff H p k _ _).mp ⟨q,hqb,hqa⟩
      change H.Together (atRank H p k) (values I h j.1 j.2) (values I h i.1 i.2) at hTogether
      rw [hvz] at hTogether
      rw [dir,ite_eq_right hdir]
      change H.Oriented (atRank H p k) (values I h j.1 j.2) (values I h i.1 i.2)
      rw [hvz]
      exact hw k j i hTogether (labLt i j ⟨hda,hga⟩ ⟨hdb,htb⟩)
    have htest' := (witness_test H p ls P hv extra hc I he hs d c C T ha hC hT h).mp hs'
    refine ⟨h,htest',?_⟩
    obtain ⟨R,hR⟩ := base_read H p ls I P hv extra hc he hs h htest'.1 d c ha
    obtain ⟨_,b,hbm,hbd,hby⟩ := (active_iff I d y).mp hy'.1
    let j : Sigma (RowVar I) := ⟨b.1,varOf (I.1 ++ I.2) b.1 b.2 hbm⟩
    have hlt : l i₀ < l j := by
      apply Fin.rev_lt_rev.mpr
      apply rankLabel_lt I f j i₀ (hbd.trans had.symm)
      change f (display b.2) (child b.2) < f (display a.2) (child a.2)
      rw [hbd,had,hby,hac]
      change weakRank d G y d y < weakRank d G y d c
      rw [weakRank_first _ _ _ hyG,weakRank_group _ _ _ _ (List.mem_cons_self)]
      decide
    have ht := (together_iff H p R.k (h a.1 a.2) (h b.1 b.2)).mp
      ⟨R.q,R.domain a ham had,R.domain b hbm hbd⟩
    change H.Together (atRank H p R.k) (values I h i₀.1 i₀.2) (values I h j.1 j.2) at ht
    rw [hvz] at ht
    have hor := hw R.k i₀ j ht hlt
    rw [← hvz] at hor
    have hsign : signAt H p I h d c y = .lt := by
      simpa only [hac,hby] using (signAt_lt H p I h d R hR a b ham hbm had hbd).mpr hor
    change sign H p I h d c y = .gt
    rw [sign,ite_eq_right hdir,StandardNativeOrientedRows.signAt_swap H p I h d c y,hsign]
    rfl

end Native

end NspFormalization.StandardNativeOrientedWeakPlacement
