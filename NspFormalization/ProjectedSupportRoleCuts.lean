import NspFormalization.ProjectedSupportFreshParent

set_option maxHeartbeats 3000000

namespace NspFormalization.ProjectedSupportRoleCuts
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge HierarchicalProjectionMatch
open ProjectedComparisonMasks ProjectedComparisonLimit ProjectedComparisonCuts
open ProjectedSupportPlacement ProjectedSupportComparisonWitness ProjectedSupportDescent
open ProjectedSupportCutRepresentatives ProjectedSupportFreshParent ProjectedSupportProduct
open SafeBandCorrespondence SiteCyclicDiagram NativeSiteRecurrence ProjectedOwnerReadout
open CutGeometry TopCuts RankTransversal CoordinateForest SafeBandCharts SafeBandGeometry
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n) {c e : Copy P} (p : ProjectedComparisonMasks.Site H P c e)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)
variable {u : SiteCyclicDiagram.Site M.Point (roles H P c e)}

include ha in
/-- The two roles of a site share its actual child at each tied rank. -/
theorem site_tie (hp : Read M.palette u u false true = p.label) (x : FixedSite M.palette u)
    {k : H.Rank} (hk : Tied H P p k) : TieRead H P M k (x.val false) (x.val true) := by
  obtain ⟨a,b,_,_,he⟩ := actual_pair H P M ha (x.val false) (x.val true)
  have he' : pairProject H (copyLabels P c) (copyLabels P e) a b = p.label :=
    he.trans ((x.property false true).trans hp)
  have ht := pairProject_status H (he'.trans (pairProject_visible H p.visible).symm) k
  exact ⟨a,b,he,ht.1.mpr hk.2,fun hs => tied_not_strict H P p hk (ht.2.mp hs)⟩

include ha in
/-- A conflict between any two formal roles separates every pair of roles,
    including both self pairs. No identification of copied sorts is used. -/
theorem conflict_all_roles (hp : Read M.palette u u false true = p.label)
    (x y : FixedSite M.palette u) {k : H.Rank} (hk : Tied H P p k)
    (hc : ProjectedSupportFirst.Conflict H P M k x y) (i j : Bool) :
    StrictRead H P M k (x.val i) (y.val j) := by
  have moveX (b : Bool) : StrictRead H P M k (x.val false) (y.val b) ↔
      StrictRead H P M k (x.val true) (y.val b) :=
    tieRead_strict H P M ha _ _ _ (site_tie H P p M ha hp x hk)
  have moveY (b : Bool) : StrictRead H P M k (x.val b) (y.val false) ↔
      StrictRead H P M k (x.val b) (y.val true) :=
    (strictRead_swap H P M ha _ _).trans
      ((tieRead_strict H P M ha _ _ _ (site_tie H P p M ha hp y hk)).trans
        (strictRead_swap H P M ha _ _))
  obtain ⟨a,b,hs⟩ := (conflict_iff H P M k x y).mp hc
  have h0 : StrictRead H P M k (x.val false) (y.val b) := by
    cases a
    · exact hs
    · exact (moveX b).mpr hs
  have h00 : StrictRead H P M k (x.val false) (y.val false) := by
    cases b
    · exact h0
    · exact (moveY false).mpr h0
  have hi : StrictRead H P M k (x.val i) (y.val false) := by
    cases i
    · exact h00
    · exact (moveX false).mp h00
  cases j
  · exact hi
  · exact (moveY i).mp hi

include hom in
omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
/-- Kernel inclusion induces an actual equivariant ancestor map. -/
theorem kernel_refines_ancestor {b d : CutIndex A} {s : S}
    (F : SafeParentChart.ParentMap b.invariant s) (G : SafeParentChart.ParentMap d.invariant s)
    (x : X s) (h : Refines (Hom.kernel F) (Hom.kernel G)) : CutIndex.Ancestor b d :=
  ⟨Hom.factor F G (F.surjective (b.transitive (full_edge_transitive hom)) x) h⟩

include hom nonhard in
omit [∀ s, Countable (X s)] in
theorem ancestor_refines_kernel {b d : CutIndex A} {s : S}
    (F : SafeParentChart.ParentMap b.invariant s) (G : SafeParentChart.ParentMap d.invariant s)
    (h : CutIndex.Ancestor b d) : Refines (Hom.kernel F) (Hom.kernel G) :=
  fun _ _ he => HierarchicalCoordinateStatus.agrees_up (full_edge_transitive hom)
    (StandardNonhard.obstructionFree nonhard hom) b d h.some F F G G he

include hom nonhard in
omit [∀ s, Countable (X s)] in
/-- Common owner maps have the same kernel order on both participating sorts. -/
theorem common_kernel_order {b d : CutIndex A} {s t : S}
    (F : SafeParentChart.ParentMap b.invariant s) (G : SafeParentChart.ParentMap d.invariant s)
    (F' : SafeParentChart.ParentMap b.invariant t) (G' : SafeParentChart.ParentMap d.invariant t)
    (x : X s) (y : X t) : Refines (Hom.kernel F) (Hom.kernel G) ↔ Refines (Hom.kernel F') (Hom.kernel G') :=
  ⟨fun h => ancestor_refines_kernel (hom := hom) (nonhard := nonhard) F' G'
    (kernel_refines_ancestor (hom := hom) F G x h),
   fun h => ancestor_refines_kernel (hom := hom) (nonhard := nonhard) F G
    (kernel_refines_ancestor (hom := hom) F' G' y h)⟩

/-- Actual fine representative of the role's site. -/
def rolePoint (i : Bool) : X (roles H P c e i).1 := by
  cases i
  · exact p.left
  · exact p.right

noncomputable def roleChild (k : H.Rank) (hk : Tied H P p k) (i : Bool) :
    SafeParentChart.ParentMap (tiedChild H P p k hk).cut.invariant (roles H P c e i).1 := by
  cases i
  · exact (tiedChild H P p k hk).left
  · exact (tiedChild H P p k hk).right

theorem roleChild_iff (k : H.Rank) (hk : Tied H P p k) (i : Bool) (a b : X (roles H P c e i).1) :
    FineTie H k a b ↔ roleChild H P p k hk i a = roleChild H P p k hk i b := by
  cases i
  · exact (tiedChild H P p k hk).leftSelf a b
  · exact (tiedChild H P p k hk).rightSelf a b

noncomputable def roleLower (k : H.Rank) (hk : Tied H P p k) (i : Bool) : Cut (A := A) (roles H P c e i).1 :=
  ⟨Hom.kernel (roleChild H P p k hk i), real_kernel_invariant _ _ (full_edge_transitive hom)⟩

noncomputable def roleUpper (k : H.Rank) (hk : Tied H P p k) (i : Bool) : Cut (A := A) (roles H P c e i).1 :=
  match k with
  | .inl _ => top A (roles H P c e i).1
  | .inr ⟨_,_⟩ => ⟨Hom.kernel (parentPart H P hk.1 i).some,
      real_kernel_invariant _ _ (full_edge_transitive hom)⟩

theorem left_lower (k : H.Rank) (hk : Tied H P p k) : roleLower H P p k hk false = tiedLower H P p k hk := rfl

theorem left_upper (k : H.Rank) (hk : Tied H P p k) : roleUpper H P p k hk false = tiedUpper H P p k hk := by
  cases k <;> rfl

attribute [local instance] Atlas.order

theorem role_adjacent (k : H.Rank) (hk : Tied H P p k) (i : Bool) :
    Adjacent (A := A) (roleLower H P p k hk i).val (roleUpper H P p k hk i).val := by
  cases i
  · exact tied_adjacent H P p k hk
  · let D := tiedChild H P p k hk
    cases k with
    | inl t =>
      obtain ⟨q,_,hx,_⟩ := tied_root H P p hk
      have hadj := native_tie_cut (hom := hom) (normal := normal) (nonhard := nonhard)
        H.rootRanks (root_trans A) H.rootDistinct t q e.1 p.right hx D.right D.rightSelf
      have he : (rootChart A).kernel e.1 = (top A e.1).val := by
        apply Setoid.ext
        intro a b
        exact ⟨fun _ => trivial,fun _ => rfl⟩
      change Adjacent (A := A) (Hom.kernel D.right) (top A e.1).val
      exact he ▸ hadj
    | inr t =>
      obtain ⟨f,t⟩ := t
      obtain ⟨q,_,hx,_⟩ := tied_proper H P p hk
      let F := (relevant_maps H P hk.1).2.some
      have hadj := native_tie_cut (hom := hom) (normal := normal) (nonhard := nonhard)
        (H.properRanks f) (parentTrans (H.rep f) hom) (H.properDistinct f) t q e.1 p.right hx D.right D.rightSelf
      have he : (SafeParentChart.chart (H.rep f).invariant).kernel e.1 = Hom.kernel F := by
        apply Setoid.ext
        intro a b
        change (SafeParentChart.chart (H.rep f).invariant).value e.1 a =
          (SafeParentChart.chart (H.rep f).invariant).value e.1 b ↔ F a = F b
        rw [SafeParentChart.chart_value (H.rep f).invariant (full_edge_transitive hom)
          (StandardNonhard.obstructionFree nonhard hom) (H.rep f).floor F a,
          SafeParentChart.chart_value (H.rep f).invariant (full_edge_transitive hom)
          (StandardNonhard.obstructionFree nonhard hom) (H.rep f).floor F b]
        exact ⟨Option.some.inj,congrArg some⟩
      change Adjacent (A := A) (Hom.kernel D.right) (Hom.kernel F)
      exact he ▸ hadj

theorem role_together_iff (k : H.Rank) (hk : Tied H P p k) (i : Bool) (a b : X (roles H P c e i).1) :
    H.Together k a b ↔ (roleUpper H P p k hk i).val.r a b := by
  cases k with
  | inl t =>
    have ex : ∃ q, (H.rootAtlas.chart t q).Domain (roles H P c e i).1 (rolePoint H P p i) := by
      obtain ⟨q,hx,hy,_⟩ := tied_root H P p hk
      cases i
      · exact ⟨q,hx⟩
      · exact ⟨q,hy⟩
    obtain ⟨q,hx⟩ := ex
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨r,ha,ha'⟩ := H.rootAtlas.domain_of_sort (full_edge_transitive hom) hx a
      obtain ⟨z,hb,hb'⟩ := H.rootAtlas.domain_of_sort (full_edge_transitive hom) hx b
      have eq : z = r := Subsingleton.elim _ _
      exact ⟨r,ha',eq ▸ hb'⟩
  | inr t =>
    obtain ⟨f,t⟩ := t
    exact (relevant_parent H P hk.1 (role_mem H P i) (role_mem H P i) a b).trans
      (same_parent_iff H P (H.rep f) (parentPart H P hk.1 i) (parentPart H P hk.1 i) a b)

theorem role_strict_iff (k : H.Rank) (hk : Tied H P p k) (i : Bool) (a b : X (roles H P c e i).1) :
    H.Strict k a b ↔ (roleUpper H P p k hk i).val.r a b ∧ ¬ (roleLower H P p k hk i).val.r a b := by
  have hU := role_together_iff H P p k hk i a b
  have hL : FineTie H k a b ↔ (roleLower H P p k hk i).val.r a b := roleChild_iff H P p k hk i a b
  exact ⟨fun hs => ⟨hU.mp (strict_together_rank H hs),fun he => (hL.mpr he).2 hs⟩,
    fun ⟨hu,hn⟩ => by by_contra hs; exact hn (hL.mp ⟨hU.mpr hu,hs⟩)⟩

variable (N : Model.{0,v,0} (copyLanguage P A)) (haN : ExactComparisonAge H P p N)

theorem role_read_eq (k : H.Rank) (hk : Tied H P p k) (i : Bool) :
    read H P p M N ha haN (roles H P c e i) (roleLower H P p k hk i) =
      read H P p M N ha haN (roles H P c e i) (roleUpper H P p k hk i) :=
  (adjacent_collapse_iff H P p M N _ ha haN (role_mem H P i) (role_adjacent H P p k hk i)).mpr
    ⟨k,hk,role_strict_iff H P p k hk i⟩


/-- The order on the two actual parent-cut chains is precisely the order
    on the common parent kinds, including the universal endpoint. -/
theorem role_upper_order (k l : H.Rank) (hk : Tied H P p k) (hl : Tied H P p l) (i : Bool) :
    Refines (roleUpper H P p k hk i).val (roleUpper H P p l hl i).val ↔ ParentLE H k l := by
  cases l with
  | inl l => exact ⟨fun _ => trivial,fun _ _ _ _ => trivial⟩
  | inr l =>
    obtain ⟨d,l⟩ := l
    cases k with
    | inl k =>
      have hn := proper_parent_kernel (hom := hom) (parentPart H P hl.1 i).some (rolePoint H P p i)
      obtain ⟨a,b,he⟩ := hn
      exact ⟨fun h => he (h a b trivial),False.elim⟩
    | inr k =>
      obtain ⟨f,k⟩ := k
      let F := (parentPart H P hk.1 i).some
      let G := (parentPart H P hl.1 i).some
      have he : CutIndex.Ancestor (H.rep f) (H.rep d) ↔ f ≤ d := by
        change (H.rep f).kind ≤ (H.rep d).kind ↔ f ≤ d
        rw [H.repKind,H.repKind]
      exact ⟨fun h => he.mp (kernel_refines_ancestor (hom := hom) F G (rolePoint H P p i) h),
        fun h => ancestor_refines_kernel (hom := hom) (nonhard := nonhard) F G (he.mpr h)⟩

/-- Equality of actual parent cuts on one role is equality on both. -/
theorem role_upper_eq (k l : H.Rank) (hk : Tied H P p k) (hl : Tied H P p l)
    (i j : Bool) (he : roleUpper H P p k hk i = roleUpper H P p l hl i) :
    roleUpper H P p k hk j = roleUpper H P p l hl j := by
  have hkl := (role_upper_order H P p k l hk hl i).mp (by rw [he]; exact fun _ _ h => h)
  have hlk := (role_upper_order H P p l k hl hk i).mp (by rw [he]; exact fun _ _ h => h)
  exact Subtype.ext (ProjectedSupportCutRepresentatives.antisymm
    ((role_upper_order H P p k l hk hl j).mpr hkl) ((role_upper_order H P p l k hl hk j).mpr hlk))

/-- Whenever one deleted rank ends at the child of another, the same
    equality of adjacent endpoints holds on the other role. -/
theorem role_upper_lower_eq (k l : H.Rank) (hk : Tied H P p k) (hl : Tied H P p l)
    (i j : Bool) (he : roleUpper H P p k hk i = roleLower H P p l hl i) :
    roleUpper H P p k hk j = roleLower H P p l hl j := by
  cases k with
  | inl k =>
    exfalso
    apply (role_adjacent H P p l hl i).strict
    rw [← he]
    exact fun _ _ _ => trivial
  | inr k =>
    obtain ⟨d,k⟩ := k
    let F := (parentPart H P hk.1 i).some
    let G := roleChild H P p l hl i
    let F' := (parentPart H P hk.1 j).some
    let G' := roleChild H P p l hl j
    have e : Hom.kernel F = Hom.kernel G := congrArg Subtype.val he
    have hFG : Refines (Hom.kernel F) (Hom.kernel G) := by rw [e]; exact fun _ _ h => h
    have hGF : Refines (Hom.kernel G) (Hom.kernel F) := by rw [e]; exact fun _ _ h => h
    exact Subtype.ext (ProjectedSupportCutRepresentatives.antisymm
      ((common_kernel_order (hom := hom) (nonhard := nonhard) F G F' G' (rolePoint H P p i) (rolePoint H P p j)).mp hFG)
      ((common_kernel_order (hom := hom) (nonhard := nonhard) G F G' F' (rolePoint H P p i) (rolePoint H P p j)).mp hGF))

include ha in
/-- A fixed pair of tied sites has at most one conflicting rank. -/
theorem conflict_unique (hp : Read M.palette u u false true = p.label) (x y : FixedSite M.palette u)
    {k l : H.Rank} (hk : Tied H P p k) (hl : Tied H P p l)
    (hc : ProjectedSupportFirst.Conflict H P M k x y)
    (hd : ProjectedSupportFirst.Conflict H P M l x y) : k = l := by
  obtain ⟨a,b,_,_,he⟩ := actual_pair H P M ha (x.val false) (y.val false)
  exact H.strict_unique ((strictRead_iff H P M he).mp (conflict_all_roles H P p M ha hp x y hk hc false false))
    ((strictRead_iff H P M he).mp (conflict_all_roles H P p M ha hp x y hl hd false false))

section FiniteChain
variable {s : S}

include hom nonhard in
omit [∀ s, Countable (X s)] in
/-- The next cut above a given one exists inside any strictly larger cut. -/
theorem next_adjacent (D U : Cut (A := A) s) (hDU : Refines D.val U.val) (hn : ¬ Refines U.val D.val) :
    ∃ B : Cut (A := A) s, Adjacent (A := A) D.val B.val ∧ Refines B.val U.val := by
  obtain ⟨B,_,hB,_,hb⟩ := extrema (hom := hom) (nonhard := nonhard)
    (fun B : Cut (A := A) s => Refines D.val B.val ∧ ¬ Refines B.val D.val ∧ Refines B.val U.val)
    ⟨U,hDU,hn,fun _ _ h => h⟩
  refine ⟨B,⟨D.property,B.property,hB.1,hB.2.1,?_⟩,hB.2.2⟩
  intro F hF hFB hnBF
  rcases comparable (hom := hom) (nonhard := nonhard) ⟨F,hF⟩ D with h | h
  · exact h
  · by_contra hnFD
    exact hnBF ((hb ⟨F,hF⟩ ⟨h,hnFD,fun a b he => hB.2.2 a b (hFB a b he)⟩).1)

include hom nonhard in
omit [∀ s, Countable (X s)] in
/-- The previous cut below a given one exists above any strictly finer cut. -/
theorem previous_adjacent (D U : Cut (A := A) s) (hDU : Refines D.val U.val) (hn : ¬ Refines U.val D.val) :
    ∃ B : Cut (A := A) s, Adjacent (A := A) B.val U.val ∧ Refines D.val B.val := by
  obtain ⟨_,B,_,hB,hb⟩ := extrema (hom := hom) (nonhard := nonhard)
    (fun B : Cut (A := A) s => Refines D.val B.val ∧ Refines B.val U.val ∧ ¬ Refines U.val B.val)
    ⟨D,fun _ _ h => h,hDU,hn⟩
  refine ⟨B,⟨B.property,U.property,hB.2.1,hB.2.2,?_⟩,hB.1⟩
  intro F hF hFU hnUF
  rcases comparable (hom := hom) (nonhard := nonhard) ⟨F,hF⟩ D with h | h
  · exact fun a b he => hB.1 a b (h a b he)
  · exact (hb ⟨F,hF⟩ ⟨h,hFU,hnUF⟩).2
end FiniteChain

/-- A deleted adjacent interval is exactly the two endpoints of an actual
    tied rank, on whichever original role is being inspected. -/
theorem deleted_rank (i : Bool) (D U : Cut (A := A) (roles H P c e i).1)
    (hDU : Adjacent (A := A) D.val U.val) (hd : Deleted H P p (roles H P c e i) D.val U.val) :
    ∃ k, ∃ hk : Tied H P p k, D = roleLower H P p k hk i ∧ U = roleUpper H P p k hk i := by
  classical
  obtain ⟨k,hk,hstrict⟩ := hd
  obtain ⟨a,b,hab,hn⟩ : ∃ a b, U.val.r a b ∧ ¬ D.val.r a b := by
    rcases (show ∃ a b, ∃ (_ : U.val.r a b), ¬ D.val.r a b from by
      simpa only [Refines,not_forall,not_imp] using hDU.strict) with ⟨a,b,he,hn⟩
    exact ⟨a,b,he,hn⟩
  have hs := (role_strict_iff H P p k hk i a b).mp ((hstrict a b).mpr ⟨hab,hn⟩)
  obtain ⟨hD,hU⟩ := HierarchicalRankReadout.interval_unique (StandardNonhard.obstructionFree nonhard hom)
    (BinarySections.pointAlign_of_homogeneous hom _) hDU (role_adjacent H P p k hk i) ⟨hab,hn⟩ hs
  exact ⟨k,hk,Subtype.ext hD,Subtype.ext hU⟩

include ha haN in
/-- Equality of inherited parent cuts across a collapsed interval on one
    role implies equality on the other. The finite chain is traversed by
    actual deleted adjacent ranks, whose endpoints are shared owners. -/
theorem role_read_sync (k l : H.Rank) (hk : Tied H P p k) (hl : Tied H P p l)
    (i j : Bool) (hle : ParentLE H k l)
    (he : read H P p M N ha haN (roles H P c e i) (roleUpper H P p k hk i) =
      read H P p M N ha haN (roles H P c e i) (roleUpper H P p l hl i)) :
    read H P p M N ha haN (roles H P c e j) (roleUpper H P p k hk j) =
      read H P p M N ha haN (roles H P c e j) (roleUpper H P p l hl j) := by
  let D := roleUpper H P p k hk i
  let U := roleUpper H P p l hl i
  let Q := read H P p M N ha haN (roles H P c e j) (roleUpper H P p k hk j)
  let Good (B : Cut (A := A) (roles H P c e i).1) := Refines D.val B.val ∧ Refines B.val U.val ∧
    ∃ r, ∃ hr : Tied H P p r, B = roleUpper H P p r hr i ∧
      read H P p M N ha haN (roles H P c e j) (roleUpper H P p r hr j) = Q
  have hDU : Refines D.val U.val := (role_upper_order H P p k l hk hl i).mpr hle
  obtain ⟨_,B,_,hB,hmax⟩ := extrema (hom := hom) (nonhard := nonhard) Good
    ⟨D,fun _ _ h => h,hDU,k,hk,rfl,rfl⟩
  obtain ⟨hDB,hBU,r,hr,hrB,hrQ⟩ := hB
  have hEq : B = U := by
    by_contra hn
    have hn' : ¬ Refines U.val B.val := fun h => hn (Subtype.ext (ProjectedSupportCutRepresentatives.antisymm hBU h))
    obtain ⟨C,hBC,hCU⟩ := next_adjacent (hom := hom) (nonhard := nonhard) B U hBU hn'
    have hdel : Deleted H P p (roles H P c e i) B.val C.val :=
      (interval_collapse_iff H P p M N _ ha haN (role_mem H P i) D.property U.property hDU).mp he
        B.val C.val hBC hDB hCU
    obtain ⟨t,ht,htB,htC⟩ := deleted_rank H P p i B C hBC hdel
    have he' : roleUpper H P p r hr j = roleLower H P p t ht j :=
      role_upper_lower_eq H P p r t hr ht i j (hrB.symm.trans htB)
    have htQ : read H P p M N ha haN (roles H P c e j) (roleUpper H P p t ht j) = Q := by
      rw [← role_read_eq H P p M ha N haN t ht j,← he']
      exact hrQ
    have hgood : Good C := ⟨fun a b h => hBC.refines a b (hDB a b h),hCU,t,ht,htC,htQ⟩
    exact hBC.strict ((hmax C hgood).2)
  have he' : roleUpper H P p r hr j = roleUpper H P p l hl j :=
    role_upper_eq H P p r l hr hl i j (hrB.symm.trans hEq)
  rw [← he']
  exact hrQ.symm


include ha haN in
/-- The upper end of a merged interval containing a tied rank is itself
    the parent of an actual tied rank, on either role (possibly at root). -/
theorem maximal_tied_above (k : H.Rank) (hk : Tied H P p k) (i : Bool) :
    ∃ l, ∃ hl : Tied H P p l, ParentLE H k l ∧
      read H P p M N ha haN (roles H P c e i) (roleUpper H P p k hk i) =
        read H P p M N ha haN (roles H P c e i) (roleUpper H P p l hl i) ∧
      ∀ D : Cut (A := A) (roles H P c e i).1,
        read H P p M N ha haN (roles H P c e i) D =
          read H P p M N ha haN (roles H P c e i) (roleUpper H P p l hl i) →
        Refines D.val (roleUpper H P p l hl i).val := by
  let D := roleUpper H P p k hk i
  let R := read H P p M N ha haN (roles H P c e i) D
  obtain ⟨_,U,_,hU,hmax⟩ := extrema (hom := hom) (nonhard := nonhard)
    (fun B : Cut (A := A) (roles H P c e i).1 => read H P p M N ha haN (roles H P c e i) B = R)
    ⟨D,rfl⟩
  have hDU : Refines D.val U.val := (hmax D rfl).2
  have hread : read H P p M N ha haN (roles H P c e i) D =
      read H P p M N ha haN (roles H P c e i) U := hU.symm
  by_cases hn : Refines U.val D.val
  · have eq : U = D := Subtype.ext (ProjectedSupportCutRepresentatives.antisymm hn hDU)
    subst U
    exact ⟨k,hk,(role_upper_order H P p k k hk hk i).mp (fun _ _ h => h),rfl,fun B h => (hmax B h).2⟩
  · obtain ⟨T,hTU,hDT⟩ := previous_adjacent (hom := hom) (nonhard := nonhard) D U hDU hn
    have hdel : Deleted H P p (roles H P c e i) T.val U.val :=
      (interval_collapse_iff H P p M N _ ha haN (role_mem H P i) D.property U.property hDU).mp hread
        T.val U.val hTU hDT (fun _ _ h => h)
    obtain ⟨l,hl,_,hUl⟩ := deleted_rank H P p i T U hTU hdel
    refine ⟨l,hl,(role_upper_order H P p k l hk hl i).mp (hUl ▸ hDU),hUl ▸ hread,?_⟩
    intro B h
    rw [← hUl] at h ⊢
    exact (hmax B (h.trans hU)).2

section Selected
variable {k l : H.Rank} (hk : Tied H P p k) (hl : Tied H P p l)
variable (hroot : Finite H.RootType) (hproper : ∀ b, Finite (H.ProperType b))
variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
variable (hp : Read M.palette u u false true = p.label)
variable (x y : FixedSite M.palette u)
variable (F : ∀ i : Bool, Cut (A := A) (roles H P c e i).1)
variable (Q : ∀ i : Bool, Setoid (N.Point (roles H P c e i)))
variable (I : ∀ i : Bool, Interval H P p M N ha haN (roles H P c e i) (F i) (Q i))
variable (R : ∀ i : Bool, Represented H P p M N ha haN (roles H P c e i) (I i).fine)

/-- The lower bound is inactive at the conflicting child, or the actual
    comparison descent is strict. These are exactly the cases in which
    the chosen finest representative must leave the entire merged interval. -/
def ActiveBound (i : Bool) : Prop :=
  Refines (F i).val (roleLower H P p k hk i).val ∨
    ¬ Refines (Q i) (read H P p M N ha haN (roles H P c e i) (F i))

include hp in
theorem conflict_bound (hc : ProjectedSupportFirst.Conflict H P M k x y)
    (i : Bool) (hb : ActiveBound H P p M ha N haN hk F Q i)
    (hr : agrees H P M ha (R i).slot (x.val i) (y.val i))
    (he : read H P p M N ha haN (roles H P c e i) (roleUpper H P p l hl i) =
      read H P p M N ha haN (roles H P c e i) (roleUpper H P p k hk i)) :
    ¬ Refines (I i).fine.val (roleUpper H P p l hl i).val := by
  obtain ⟨a,b,_,_,hab⟩ := actual_pair H P M ha (x.val i) (y.val i)
  have hs := (role_strict_iff H P p k hk i a b).mp
    ((strictRead_iff H P M hab).mp (conflict_all_roles H P p M ha hp x y hk hc i i))
  exact (agreement_above_merged H P p M N ha haN (roles H P c e i) (role_mem H P i)
    (role_adjacent H P p k hk i) ⟨k,hk,role_strict_iff H P p k hk i⟩ (I i) hb hs.2
    ((R i).ambient hab |>.mp hr) (roleUpper H P p l hl i) he).2

variable {w : SiteCyclicDiagram.Site N.Point (roles H P c e)}
variable (E : Setoid (FixedSite M.palette u))
variable (hE : ∀ g : Relabelling M.palette, ∀ a b, E.r a b → E.r (act g a) (act g b))
variable (hne : c ≠ e) (hw : ∀ a b, Read N.palette w w a b = Read M.palette u u a b)

include hp hroot hproper homM hne in
/-- The fresh parent and higher-conflict exclusion are derived from the
    actual merged interval. The root endpoint is impossible when at least
    one slot has the active-bound property. Omitted slots need no bound. -/
theorem transfer_conflicting (hc : ProjectedSupportFirst.Conflict H P M k x y)
    (r : Reads H P (roles H P c e))
    (hsat : ∀ a b : FixedSite M.palette u, same H P M ha r a.val b.val → E.r a b)
    (hs : ∀ i, agrees H P M ha (R i).slot (x.val i) (y.val i))
    (hunchanged : ∃ i, r i = (R i).slot)
    (hcomp : ∀ a b : FixedSite N.palette w, compSame H P p N haN (fun i => (R i).slot) a.val b.val →
      (comparisonSetoid H P p M N ha haN E homM hE hw).r a b)
    (hbound : ∀ i, (I i).fine = top A (roles H P c e i).1 ∨ ActiveBound H P p M ha N haN hk F Q i)
    (hactive : ∃ i, ActiveBound H P p M ha N haN hk F Q i) : E.r x y := by
  obtain ⟨l,hl,hle,he,hmax⟩ := maximal_tied_above H P p M ha N haN k hk false
  have eq (i : Bool) : read H P p M N ha haN (roles H P c e i) (roleUpper H P p l hl i) =
      read H P p M N ha haN (roles H P c e i) (roleUpper H P p k hk i) :=
    (role_read_sync H P p M ha N haN k l hk hl false i hle he).symm
  have hstrict (i : Bool) (hb : ActiveBound H P p M ha N haN hk F Q i) :
      ¬ Refines (I i).fine.val (roleUpper H P p l hl i).val :=
    conflict_bound H P p M ha N haN hk hl hp x y F Q I R hc i hb (hs i) (eq i)
  cases l with
  | inl l =>
    obtain ⟨i,hi⟩ := hactive
    exact (hstrict i hi (fun _ _ _ => trivial)).elim
  | inr l =>
    obtain ⟨d,l⟩ := l
    apply transfer_fresh_descent H P p M ha homM hroot hproper N haN E hE hp hne hw hl r
      (fun i => (R i).slot) hsat hcomp x y hs hunchanged
    · intro i
      apply represented_free H P p M ha N haN (I i).fine (R i) (H.rep d) (parentPart H P hl.1 i).some
      rcases hbound i with h | h
      · rw [h]
        obtain ⟨a,b,hn⟩ := proper_parent_kernel (hom := hom) (parentPart H P hl.1 i).some (rolePoint H P p i)
        exact fun hr => hn (hr a b trivial)
      · exact hstrict i h
    · apply higher_child_of_maximal H P p M ha N haN hl
      exact hmax
    · intro t ht hn hc'
      have eq' := conflict_unique H P p M ha hp x y hk ht hc hc'
      exact hn (eq' ▸ hle)

end Selected


section InitialFloors
variable (F : ∀ i : Bool, Cut (A := A) (roles H P c e i).1)

/-- The actual initial choices are: retain the two real roles, retain only
    one common parent on the left, or drop both roles at the root. -/
def InitialFloors : Prop :=
    (∀ i, F i = bottom A (roles H P c e i).1) ∨
    (∀ i, F i = top A (roles H P c e i).1) ∨
    ∃ k, ∃ hk : Tied H P p k,
      F false = roleUpper H P p k hk false ∧ F true = top A e.1

variable (Q : ∀ i : Bool, Setoid (N.Point (roles H P c e i)))
variable (I : ∀ i : Bool, Interval H P p M N ha haN (roles H P c e i) (F i) (Q i))
variable (R : ∀ i : Bool, Represented H P p M N ha haN (roles H P c e i) (I i).fine)
variable (R₀ : ∀ i : Bool, Represented H P p M N ha haN (roles H P c e i) (F i))
variable (E : Setoid (FixedSite M.palette u))
variable (hp : Read M.palette u u false true = p.label)
variable (hsat₀ : ∀ a b : FixedSite M.palette u,
  (∀ i, agrees H P M ha (R₀ i).slot (a.val i) (b.val i)) → E.r a b)

/-- A universal lower bound forces the finest representative to remain
    universal; no choice of owner names is involved. -/
theorem fine_eq_top (i : Bool) (hf : F i = top A (roles H P c e i).1) :
    (I i).fine = top A (roles H P c e i).1 := by
  exact Subtype.ext (ProjectedSupportCutRepresentatives.antisymm
    (fun _ _ _ => trivial) (fun a b _ => (I i).above a b (by rw [hf]; trivial)))

include hp R₀ hsat₀ in
/-- The actual first-parent saturation handles all conflicts below that
    parent. Otherwise the first floor is below the conflicting child. -/
theorem initial_conflict_bounds (shape : InitialFloors H P p F)
    {k : H.Rank} (hk : Tied H P p k) (x y : FixedSite M.palette u)
    (hc : ProjectedSupportFirst.Conflict H P M k x y) :
    E.r x y ∨
      ((∀ i, (I i).fine = top A (roles H P c e i).1 ∨ ActiveBound H P p M ha N haN hk F Q i) ∧
        ∃ i, ActiveBound H P p M ha N haN hk F Q i) := by
  have all_top (i : Bool) (h : F i = top A (roles H P c e i).1) :
      agrees H P M ha (R₀ i).slot (x.val i) (y.val i) := by
    obtain ⟨a,b,_,_,he⟩ := actual_pair H P M ha (x.val i) (y.val i)
    apply (R₀ i).ambient he |>.mpr
    rw [h]; trivial
  rcases shape with hbot | htop | ⟨l,hl,hleft,hright⟩
  · have hb (i : Bool) : ActiveBound H P p M ha N haN hk F Q i := by
      left
      rw [hbot i]
      exact bottom_refines H P (roles H P c e i) (roleLower H P p k hk i)
    exact Or.inr ⟨fun i => Or.inr (hb i),false,hb false⟩
  · exact Or.inl (hsat₀ x y (fun i => all_top i (htop i)))
  · by_cases hle : ParentLE H k l
    · left
      apply hsat₀ x y
      intro i
      cases i
      · obtain ⟨a,b,_,_,he⟩ := actual_pair H P M ha (x.val false) (y.val false)
        apply (R₀ false).ambient he |>.mpr
        rw [hleft]
        exact (role_upper_order H P p k l hk hl false).mpr hle a b
          ((role_strict_iff H P p k hk false a b).mp
            ((strictRead_iff H P M he).mp (conflict_all_roles H P p M ha hp x y hk hc false false))).1
      · exact all_top true hright
    · have hnot : ¬ Refines (roleUpper H P p k hk false).val (roleUpper H P p l hl false).val :=
        fun h => hle ((role_upper_order H P p k l hk hl false).mp h)
      have href : Refines (roleUpper H P p l hl false).val (roleUpper H P p k hk false).val :=
        (comparable (hom := hom) (nonhard := nonhard) _ _).resolve_right hnot
      have hb : ActiveBound H P p M ha N haN hk F Q false := by
        left
        rw [hleft]
        exact (role_adjacent H P p k hk false).maximal _ (roleUpper H P p l hl false).property href hnot
      refine Or.inr ⟨?_,false,hb⟩
      intro i
      cases i
      · exact Or.inr hb
      · exact Or.inl (fine_eq_top H P p M ha N haN F Q I true hright)

variable {w : SiteCyclicDiagram.Site N.Point (roles H P c e)}
variable (hroot : Finite H.RootType) (hproper : ∀ b, Finite (H.ProperType b))
variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
variable (hE : ∀ g : Relabelling M.palette, ∀ a b, E.r a b → E.r (act g a) (act g b))
variable (hne : c ≠ e) (hw : ∀ a b, Read N.palette w w a b = Read M.palette u u a b)

include hp hroot hproper homM hne R₀ hsat₀ in
/-- Transfer a proposed one-role descent with finest representatives over
    the initial floors. Both the no-conflict and conflict cases use actual
    comparison sites; no fresh-parent premise is needed. -/
theorem transfer_initial_descent (shape : InitialFloors H P p F)
    (r : Reads H P (roles H P c e))
    (hsat : ∀ a b : FixedSite M.palette u, same H P M ha r a.val b.val → E.r a b)
    (x y : FixedSite M.palette u)
    (hs : ∀ i, agrees H P M ha (R i).slot (x.val i) (y.val i))
    (hunchanged : ∃ i, r i = (R i).slot)
    (hcomp : ∀ a b : FixedSite N.palette w, compSame H P p N haN (fun i => (R i).slot) a.val b.val →
      (comparisonSetoid H P p M N ha haN E homM hE hw).r a b) : E.r x y := by
  classical
  by_cases hn : ∀ k, Tied H P p k → ¬ ProjectedSupportFirst.Conflict H P M k x y
  · obtain ⟨i,hi⟩ := hunchanged
    exact transfer_descent H P p M N ha haN E hroot hproper homM hE hp hne hw r
      (fun i => (R i).slot) hsat hcomp x y hs ⟨i,hi.symm ▸ hs i⟩ (by
        intro k hk hc
        obtain ⟨a,b,he⟩ := (conflict_iff H P M k y x).mp hc
        exact hn k hk ((conflict_iff H P M k x y).mpr ⟨b,a,(strictRead_swap H P M ha _ _).mp he⟩))
  · obtain ⟨k,hk,hc⟩ : ∃ k, ∃ (_ : Tied H P p k), ProjectedSupportFirst.Conflict H P M k x y := by
      simpa only [not_forall,not_imp,not_not] using hn
    rcases initial_conflict_bounds H P p M ha N haN F Q I R₀ E hp hsat₀ shape hk x y hc with hr | ⟨hb,ha'⟩
    · exact hr
    · exact transfer_conflicting H P p M ha N haN hk hroot hproper homM hp x y F Q I R E hE hne hw hc r hsat hs hunchanged hcomp hb ha'

end InitialFloors

end NspFormalization.ProjectedSupportRoleCuts
