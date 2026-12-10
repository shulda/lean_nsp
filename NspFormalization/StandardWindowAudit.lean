import NspFormalization.StandardSearchRecursion
import NspFormalization.StandardHierarchyPrefix

namespace NspFormalization.StandardWindowAudit
open StandardIndexEncoding
open StandardIndexedCertificate (Mask problem)
open StandardParentQueries (Packet Values Holds All Annotated)
open StandardSearchRecursion
open Cslib.Logic.PL hiding occurrences

universe v p
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [DecidableEq S]

/-- The base query is a necessary consequence of the display contract. -/
theorem base_necessary {n : Nat} {M : Mask A n} {N : Mask A (n+1)}
    {J : Packet A} {F : Input A} (hg : DisplayGeometry n M N J F)
    (hv : valid (n+1) (flat J) = true) (hF : F ∈ problem M) :
    StandardRowQueries.query StandardRowQueries.baseRow (StandardRowState.initial J) ∈ problem N := by
  obtain ⟨G,hG,hF'⟩ := hg
  obtain ⟨a,ha⟩ := hF'.mpr hF
  have h := hG _ (StandardRowStateSize.initial_state J) (StandardRowState.initial_valid n J hv)
  have hb := h.base.mpr ⟨a,ha.1⟩
  exact ((StandardChildController.baseTest_correct N _ (semanticOracle_correct N) _).mp hb).2

/-- A literal protected binary list survives both header insertions and
    the compilation of the base row. -/
def hardPair (s : S) (L : A.Colour s s → Bool) : InConstraint A :=
  ⟨.inr ⟨s,s,L⟩,[(0,[0]),(1,[1])]⟩

def hardPacket (s : S) (L : A.Colour s s → Bool) : Packet A :=
  ([],[hardPair s L])

omit [DecidableEq S] in
@[simp] theorem hard_tags (s : S) (L : A.Colour s s → Bool) :
    StandardParentQueries.occurrences (hardPacket s L) = [(s,(0,[0])),(s,(1,[1]))] := rfl

omit [DecidableEq S] in
@[simp] theorem hard_original (s : S) (L : A.Colour s s → Bool) :
    StandardParentQueries.original (hardPacket s L) = [⟨.inr ⟨s,s,L⟩,[(0,[]),(1,[])]⟩] := rfl

theorem hard_valid (s : S) (L : A.Colour s s → Bool) :
    valid 1 (flat (hardPacket s L)) = true := by
  simp [flat,hardPacket,hardPair,valid,agree,compatible,tags,tagsC,StandardNetwork.arity,StandardCertificateTime.slots]

section Failure
variable [∀ s, Nonempty (X s)]
variable (r : RankConfig.{v,p} A) (s : S) (L : A.Colour s s → Bool)

/-- The original two-variable relaxation is feasible even when its two
    provisional parent blocks subsequently have to merge. -/
theorem hard_relaxed_sat (M : Mask A 0)
    (hM : ∀ t u (x : X t) (y : X u) (p : Pattern 0), M t u p (A.colour t u x y))
    (x y : X s) (hxy : L (A.colour s s x y) = true) :
    StandardParentQueries.relaxed r.scope (hardPacket s L) ∈ problem M := by
  classical
  let g : Values X := fun t a => if ht : t = s then
    ht.symm ▸ (if a.1 = 0 then x else y) else Classical.choice inferInstance
  have gx : g s (0,[]) = x := by simp [g]
  have gy : g s (1,[]) = y := by simp [g]
  apply (StandardParentQueries.relaxed_native_iff r.scope M _ (hard_valid s L)).mpr
  refine ⟨⟨⟨s,x⟩⟩,g,?_,?_,?_,?_⟩
  · intro a ha b hb
    exact hM _ _ _ _ _
  · simp [hardPacket]
  · intro c hc
    have he : c = hardPair s L := by simpa [hardPacket] using hc
    subst c
    change L (A.colour s s (g s (0,[])) (g s (1,[]))) = true
    rwa [gx,gy]
  · intro a ha b hb hsa hsb he
    rw [hard_tags] at ha hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp_all [StandardParentQueries.block]

/-- The two original endpoint names of the protected list in the initial
    child packet. -/
noncomputable def childName (a : Name) : Name :=
  StandardRowState.initName (StandardDisplayPacket.addHeader
    (StandardDisplayPacket.table r.component (StandardParentQueries.occurrences (hardPacket s L)))
    (StandardParentQueries.strip a))

noncomputable def childPacket : Packet A :=
  StandardRowState.initial (StandardDisplayPacket.base r.scope r.component (hardPacket s L))

omit [DecidableEq S] [∀ s, Nonempty (X s)] in
theorem child_hard_mem :
    (⟨.inr ⟨s,s,L⟩,[childName r s L (0,[0]),childName r s L (1,[1]) ]⟩ : InConstraint A) ∈
      (childPacket r s L).2 := by
  have h : (hardPair s L) ∈ (hardPacket s L).2 := by simp [hardPacket]
  have hc : StandardParentQueries.stripC (hardPair s L) ∈
      (hardPacket s L).2.map StandardParentQueries.stripC ++ StandardParentQueries.equalities r.scope (hardPacket s L) ++ [] := by
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,h,rfl⟩))
  have hm := StandardDisplayPacket.hard_contains r.scope r.component (hardPacket s L) [] _ hc
  change _ ∈ (StandardDisplayPacket.base r.scope r.component (hardPacket s L)).2 at hm
  exact List.mem_map.mpr ⟨_,hm,rfl⟩

omit [∀ s, Nonempty (X s)] in
/-- On positive displays the first singleton parent block precedes the second. -/
theorem child_display_lt (hcomp : r.component s ≠ 0) :
    StandardRowQueries.display (childName r s L (0,[0])) <
      StandardRowQueries.display (childName r s L (1,[1])) := by
  let I := hardPacket s L
  have ha : (s,(0,[0])) ∈ StandardParentQueries.occurrences I := by simp [I]
  have hb : (s,(1,[1])) ∈ StandardParentQueries.occurrences I := by simp [I]
  have ha' := StandardDisplayPacket.header_of_occurrence r.component 0 I (hard_valid s L) _ ha
  have hb' := StandardDisplayPacket.header_of_occurrence r.component 0 I (hard_valid s L) _ hb
  simp only [childName,StandardRowState.initName_display]
  rw [ha',hb']
  apply (StandardDisplayPacket.labelTag_window r.component _ _ _ ha hb hcomp hcomp).mpr
  exact Or.inl (show (0 : Nat) < 1 from Nat.zero_lt_succ _)

noncomputable def finalName (a : Name) : Name :=
  StandardRowQueries.rename StandardRowQueries.baseRow
    (StandardRowQueries.occurrences (childPacket r s L)) (childName r s L a)

omit [DecidableEq S] [∀ s, Nonempty (X s)] in
theorem final_hard_mem :
    (⟨.inr ⟨s,s,L⟩,[finalName r s L (0,[0]),finalName r s L (1,[1])]⟩ : InConstraint A) ∈
      StandardRowQueries.query StandardRowQueries.baseRow (childPacket r s L) := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨_,child_hard_mem r s L,rfl⟩

omit [∀ s, Nonempty (X s)] in
theorem final_pattern (hcomp : r.component s ≠ 0) :
    compareIndices 1 (finalName r s L (0,[0])).2 (finalName r s L (1,[1])).2 = fun _ => .lt := by
  let I := childPacket r s L
  let a := childName r s L (0,[0])
  let b := childName r s L (1,[1])
  have hc := child_hard_mem r s L
  have hm : (⟨.inr ⟨s,s,L⟩,[a,b]⟩ : InConstraint A) ∈ I.1 ++ I.2 := List.mem_append_right _ hc
  have ha : (s,a) ∈ StandardRowQueries.occurrences I := StandardIndexedCertificate.left_mem hm
  have hi := StandardRowQueries.index_window StandardRowQueries.baseRow _ a b s ha (child_display_lt r s L hcomp)
  have hna : a.2 ≠ [] := by simp [a,childName,StandardRowState.initName,StandardDisplayPacket.addHeader]
  have hnb : b.2 ≠ [] := by simp [b,childName,StandardRowState.initName,StandardDisplayPacket.addHeader]
  change compareIndices 1 (StandardRowQueries.rename StandardRowQueries.baseRow (StandardRowQueries.occurrences I) a).2
    (StandardRowQueries.rename StandardRowQueries.baseRow (StandardRowQueries.occurrences I) b).2 = _
  rw [StandardRowQueries.rename_nonempty _ _ _ hna,StandardRowQueries.rename_nonempty _ _ _ hnb]
  funext k
  have hk : k = 0 := Fin.eq_zero k
  subst k
  simp [compareIndices,StandardIndexEncoding.cmp,hi]

omit [∀ s, Nonempty (X s)] in
/-- A protected list which excludes the first prescribed window comparison
    forces the initial base test to fail. -/
theorem hard_base_unsat (N : Mask A 1) (hcomp : r.component s ≠ 0)
    (hbad : ∀ c : A.Colour s s, L c = true → ¬ N s s (fun _ => .lt) c) :
    StandardRowQueries.query StandardRowQueries.baseRow (childPacket r s L) ∉ problem N := by
  intro h
  have hm := final_hard_mem r s L
  obtain ⟨_,_,w,hmask,hl⟩ := h
  let a := finalName r s L (0,[0])
  let b := finalName r s L (1,[1])
  have ha := StandardIndexedCertificate.left_mem hm
  have hb := StandardIndexedCertificate.right_mem hm
  let u := StandardIndexedCertificate.varOf _ s a ha
  let v := StandardIndexedCertificate.varOf _ s b hb
  have hL : L (A.colour s s (w s u) (w s v)) = true := hl s s L a b hm
  have hh := hmask s s u v
  change N s s (compareIndices 1 a.2 b.2) (A.colour s s (w s u) (w s v)) at hh
  rw [final_pattern r s L hcomp] at hh
  exact hbad _ hL hh

/-- The current contract cannot hold on arbitrary valid protected packets. -/
theorem hard_rank_failure (M : Mask A 0) (N : Mask A 1)
    (hM : ∀ t u (x : X t) (y : X u) (p : Pattern 0), M t u p (A.colour t u x y))
    (hcomp : r.component s ≠ 0) (x y : X s) (hxy : L (A.colour s s x y) = true)
    (hbad : ∀ c : A.Colour s s, L c = true → ¬ N s s (fun _ => .lt) c) :
    ¬ RankGeometry r 0 M N := by
  intro h
  have hv := hard_valid s L
  have hg := h.base (hardPacket s L) hv
  have hsat := hard_relaxed_sat r s L M hM x y hxy
  exact hard_base_unsat r s L N hcomp hbad
    (base_necessary hg (StandardDisplayPacket.base_valid r.scope r.component 0 _ hv) hsat)

end Failure
section Actual
open StandardHierarchyPrefix HierarchicalProjectionReadout SafeBandProjectedAP
open SafeBandCorrespondence SafeBandGeometry Cslib.Complexity
attribute [local instance] Atlas.order
variable [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable [∀ s, Nonempty (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]

noncomputable def rootConfig : RankConfig.{v,v} A where
  Parent := Option (Parent H none)
  scope := levelScope H none
  component := levelComponent H none

/-- The unrestricted native root contract fails at any realized reverse
    strict pair in a root component. -/
theorem root_rank_failure (k : H.RootType) {s : S} (x y : X s)
    (hyx : H.Oriented (.inl k) y x) :
    ¬ RankGeometry (rootConfig H) 0 (mask H (fun i : Fin 0 => Fin.elim0 i))
      (mask H (prepend none (fun i : Fin 0 => Fin.elim0 i))) := by
  classical
  let L : A.Colour s s → Bool := fun c => decide (c = A.colour s s x y)
  have ht : H.Together (.inl k) x y := by
    obtain ⟨q,hq₁,hq₂,_⟩ := hyx
    exact (coherent_togetherAt H.rootAtlas H.rootBase (root_trans A) k x y).mp ⟨q,hq₂,hq₁⟩
  have hnot : ¬ H.Oriented (.inl k) x y := by
    intro h
    obtain ⟨q,_,_,hq⟩ := hyx
    obtain ⟨r,_,_,hr⟩ := h
    have he : r = q := Subsingleton.elim _ _
    subst r
    exact lt_asymm hr hq
  refine hard_rank_failure (rootConfig H) s L _ _ ?_ ?_ x y (by simp [L]) ?_
  · intro t u a b p
    exact (mask_iff H _ p a b).mpr (fun i => Fin.elim0 i)
  · exact ((levelTogether_iff H none x y).mp ⟨.inl k,rfl,ht⟩).2.1
  · intro c hc hmask
    have he : c = A.colour s s x y := of_decide_eq_true hc
    rw [he] at hmask
    have hf := (mask_iff H _ (fun _ => .lt) x y).mp hmask
    exact hnot ((hf 0 (.inl k) rfl).1 ht rfl)

end Actual

section Protection

/-- The protected half of a packet consists only of tests at levels that
    have already been processed. The original source lists remain separate. -/
def ProtectedRel (rs : List (RankConfig.{v,p} A)) (rel : StandardNetwork.Rel A) : Prop :=
  ∃ r ∈ rs, ∃ (same : Bool) (s t : S), rel = StandardParentQueries.eqRel r.scope same s t

def Protected (rs : List (RankConfig.{v,p} A)) (I : Packet A) : Prop :=
  ∀ c ∈ I.2.map Constraint.rel, ProtectedRel rs c

omit [DecidableEq S] in
theorem protected_mono {rs ts : List (RankConfig.{v,p} A)} (h : ∀ r ∈ rs, r ∈ ts)
    {I : Packet A} (hI : Protected rs I) : Protected ts I := by
  intro c hc
  obtain ⟨r,hr,b,s,t,he⟩ := hI c hc
  exact ⟨r,h r hr,b,s,t,he⟩

omit [DecidableEq S] in
theorem protected_initial (F : Input A) : Protected ([] : List (RankConfig.{v,p} A)) (inputPacket F) := by
  simp [Protected,inputPacket]

omit [DecidableEq S] in
theorem protected_relabel (rs : List (RankConfig.{v,p} A)) (I : Packet A) (f : Name → Name) :
    Protected rs (StandardParentPartitionState.relabel f I) ↔ Protected rs I := by
  simp [Protected,StandardParentPartitionState.relabel,Constraint.relabel,List.map_map,Function.comp_def]

omit [DecidableEq S] in
theorem protected_parent_restart (rs : List (RankConfig.{v,p} A)) (r : RankConfig.{v,p} A)
    (sep : StandardParentOracle.Request A → Bool) (I : Packet A) :
    Protected rs (StandardParentOracle.packetNext r.scope sep I) ↔ Protected rs I :=
  protected_relabel _ _ _

omit [DecidableEq S] in
theorem protected_child_restart (rs : List (RankConfig.{v,p} A)) (I : Packet A) (d : Nat) (cs : List Nat) :
    Protected rs (StandardRowState.merge I d cs) ↔ Protected rs I :=
  protected_relabel _ _ _

omit [DecidableEq S] in
theorem protected_row (rs : List (RankConfig.{v,p} A)) (I : Packet A) (q : StandardRowQueries.Row) :
    Protected rs (StandardRowQueries.compiled q I) ↔ Protected rs I := by
  simp [Protected,StandardRowQueries.compiled,StandardRowQueries.keepC,Constraint.relabel,List.map_map,Function.comp_def]

omit [DecidableEq S] in
theorem protected_weak (rs : List (RankConfig.{v,p} A)) (q : StandardWeakRowQuery.Request A) :
    Protected rs (StandardWeakStarCompiler.compiled q) ↔ Protected rs q.2 := by
  unfold Protected
  rw [StandardWeakStarCompiler.hard_relations]

omit [DecidableEq S] in
theorem protected_final (rs : List (RankConfig.{v,p} A)) (q : StandardRowOrder.Request A) :
    Protected rs (StandardRowOrder.compiled q) ↔ Protected rs q.2 := by
  unfold Protected
  rw [(StandardRowOrder.compiled_relations q).2]

omit [DecidableEq S] in
theorem protected_compile (rs : List (RankConfig.{v,p} A)) (r : RankConfig.{v,p} A)
    (I : Packet A) (extra : Input A) (hI : Protected rs I)
    (he : ∀ c ∈ extra.map Constraint.rel, ProtectedRel (r::rs) c) :
    Protected (r::rs) (StandardDisplayPacket.compile r.scope r.component I extra) := by
  rw [StandardDisplayPacket.compile,protected_relabel]
  intro c hc
  change c ∈ ((I.2.map StandardParentQueries.stripC ++ StandardParentQueries.equalities r.scope I ++ extra).map Constraint.rel) at hc
  simp only [List.map_append,List.mem_append] at hc
  rcases hc with (h | h) | h
  · have hh : c ∈ I.2.map Constraint.rel := by
      simpa [List.map_map,Function.comp_def,StandardParentQueries.stripC,Constraint.relabel] using h
    exact protected_mono (fun r hr => List.mem_cons_of_mem _ hr) hI c hh
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,_,b,_,_,rfl⟩ := (StandardParentQueries.equalities_mem r.scope I e).mp he
    exact ⟨r,List.mem_cons_self,true,a.1,b.1,rfl⟩
  · exact he c h

omit [DecidableEq S] in
theorem protected_base (rs : List (RankConfig.{v,p} A)) (r : RankConfig.{v,p} A) (I : Packet A)
    (hI : Protected rs I) : Protected (r::rs) (StandardDisplayPacket.base r.scope r.component I) :=
  protected_compile rs r I [] hI (by simp)

omit [DecidableEq S] in
theorem protected_separation (rs : List (RankConfig.{v,p} A)) (r : RankConfig.{v,p} A) (I : Packet A)
    (a b : Tag S) (hI : Protected rs I) : Protected (r::rs) (StandardDisplayPacket.separation r.scope r.component I a b) := by
  apply protected_compile rs r I _ hI
  intro c hc
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hc
  exact ⟨r,List.mem_cons_self,false,a.1,b.1,hc⟩

/-- Equality and disequality tests are unchanged by preserving actual
    parent readouts. -/
def KeepsParents (rs : List (RankConfig.{v,p} A)) (g h : Values X) : Prop :=
  ∀ r ∈ rs, ∀ s a (hs : r.scope.active s = true), r.scope.value s hs (g s a) = r.scope.value s hs (h s a)

omit [DecidableEq S] in
theorem eqMask_kept (r : RankConfig.{v,p} A) {g h : Values X}
    (hg : KeepsParents [r] g h) (s t : S) (a b : Name) :
    StandardParentQueries.eqMask r.scope s t (A.colour s t (g s a) (g t b)) =
      StandardParentQueries.eqMask r.scope s t (A.colour s t (h s a) (h t b)) := by
  classical
  by_cases hs : r.scope.active s = true
  · by_cases ht : r.scope.active t = true
    · apply Bool.eq_iff_iff.mpr
      rw [StandardParentQueries.eqMask_iff _ _ _ hs ht,StandardParentQueries.eqMask_iff _ _ _ hs ht]
      rw [hg r (by simp) s a hs,hg r (by simp) t b ht]
    · simp [StandardParentQueries.eqMask,hs,ht]
  · simp [StandardParentQueries.eqMask,hs]

omit [DecidableEq S] in
theorem protected_holds (rs : List (RankConfig.{v,p} A)) {g h : Values X}
    (hg : KeepsParents rs g h) (c : InConstraint A) (hc : ProtectedRel rs c.rel) :
    Holds g c ↔ Holds h c := by
  obtain ⟨r,hr,b,s,t,he⟩ := hc
  rcases c with ⟨rel,names⟩
  change rel = _ at he
  subst rel
  have hp : KeepsParents [r] g h := by
    intro u hu
    have he : u = r := List.mem_singleton.mp hu
    subst u
    exact hg r hr
  rcases names with _ | ⟨a,_ | ⟨a',_ | ⟨z,zs⟩⟩⟩
  · rfl
  · rfl
  · change ((if b then StandardParentQueries.eqMask r.scope s t (A.colour s t (g s a) (g t a'))
      else !(StandardParentQueries.eqMask r.scope s t (A.colour s t (g s a) (g t a')))) = true) ↔ _
    unfold Holds StandardParentQueries.eqRel
    rw [eqMask_kept r hp s t a a']
  · rfl

omit [DecidableEq S] in
theorem protected_all (rs : List (RankConfig.{v,p} A)) {g h : Values X}
    (hg : KeepsParents rs g h) (I : Packet A) (hI : Protected rs I) :
    All g I.2 ↔ All h I.2 := by
  constructor <;> intro H c hc
  · exact (protected_holds rs hg c (hI _ (List.mem_map.mpr ⟨c,hc,rfl⟩))).mp (H c hc)
  · exact (protected_holds rs hg c (hI _ (List.mem_map.mpr ⟨c,hc,rfl⟩))).mpr (H c hc)

end Protection

end NspFormalization.StandardWindowAudit
