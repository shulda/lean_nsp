import NspFormalization.StandardNativeRowReadout
import NspFormalization.StandardNativeStarRowCompleteness
import NspFormalization.StandardChildController

namespace NspFormalization.StandardNativeRowFamily

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowReadout StandardNativeRowSemantics
open StandardNativeStarRowCompleteness (SpokeLists StarWitness starLists_iff star_query_exact)
open StandardParentQueries (Values Holds All)
open StandardRowStateSize (ChildState)
open StandardIndexedCertificate (left_mem right_mem)
open StandardWindowAudit (Protected ProtectedRel)
open StandardProtectedLevelMotion (config)
open HierarchicalProjectionReadout SafeBandCorrespondence BinaryExtraction Cslib.Complexity
open Cslib.Logic.PL hiding occurrences
attribute [local instance] Atlas.order

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)

/-- The common witness type is independent of the child packet. -/
def Base (g : Values X) : Prop := ChildTies H p I g ∧ OldMask I (mask H ls) g ∧ RowLists I baseRow g

def Full (g : Values X) : Prop := Base H p ls I g ∧ All g I.1

/-- Outside a represented common chart the auxiliary comparison is constant.
    Exact geometric uses below always supply a realized display. -/
noncomputable def chosenRead (g : Values X) (d : Nat) : Option (DisplayRead H p I g d) := by
  classical
  exact if h : Nonempty (DisplayRead H p I g d) then some (Classical.choice h) else none

noncomputable def leAt (g : Values X) (d x y : Nat) : Prop :=
  match chosenRead H p I g d with
  | some R => R.read x ≤ R.read y
  | none => True

noncomputable def signAt (g : Values X) (d x y : Nat) : Ordering :=
  match chosenRead H p I g d with
  | some R => R.sign H p x y
  | none => .eq

theorem le_refl (g : Values X) (d x : Nat) : leAt H p I g d x x := by
  unfold leAt
  cases chosenRead H p I g d <;> simp

theorem le_trans (g : Values X) (d x y z : Nat) : leAt H p I g d x y → leAt H p I g d y z → leAt H p I g d x z := by
  unfold leAt
  cases chosenRead H p I g d with
  | none => simp
  | some R => exact fun hx hy => Preorder.le_trans _ _ _ hx hy

theorem le_total (g : Values X) (d x y : Nat) : leAt H p I g d x y ∨ leAt H p I g d y x := by
  unfold leAt
  cases chosenRead H p I g d with
  | none => simp
  | some R => exact LinearOrder.le_total _ _

theorem sign_weak (g : Values X) (d x y : Nat) : signAt H p I g d x y ≠ .gt ↔ leAt H p I g d x y := by
  unfold signAt leAt
  cases chosenRead H p I g d with
  | none => simp
  | some R => exact R.sign_weak H p x y

theorem sign_tie (g : Values X) (d x y : Nat) : signAt H p I g d x y = .eq ↔ leAt H p I g d x y ∧ leAt H p I g d y x := by
  unfold signAt leAt
  cases chosenRead H p I g d with
  | none => simp
  | some R =>
    change R.sign H p x y = .eq ↔ R.read x ≤ R.read y ∧ R.read y ≤ R.read x
    rw [R.sign_eq H p x y]
    exact ⟨fun h => ⟨h.le,h.ge⟩,fun h => le_antisymm h.1 h.2⟩

def displays : List Nat := (StandardRowOrder.active I).map Prod.fst

def active (d : Nat) : List Nat := StandardRowTable.centres (d,[],I)

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem active_iff (d x : Nat) : x ∈ active I d ↔ d ≠ 0 ∧ ∃ a ∈ occurrences I, display a.2 = d ∧ child a.2 = x := by
  rw [active,StandardChildRound.centres_initial,StandardRowOrder.mem_active,StandardRowOrder.mem_keys]
  simp only [StandardRowOrder.blockKey,Prod.mk.injEq]
  tauto

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem display_of_active (d x : Nat) (hx : x ∈ active I d) : d ∈ displays I :=
  List.mem_map.mpr ⟨(d,x),(StandardChildRound.centres_initial I d x).mp hx,rfl⟩

noncomputable def family (d : Nat) : RowSearch.Family Nat (Values X) where
  active := active I d
  row x := ⟨RowSearch.drop x (active I d),Base H p ls I,fun y g => SpokeLists I d x y g,fun g y => signAt H p I g d x y⟩
  full := Full H p ls I
  le g x y := leAt H p I g d x y
  le_refl g x := le_refl H p I g d x
  le_trans g x y z := le_trans H p I g d x y z
  le_total g x y := le_total H p I g d x y
  targets_iff x _ y := RowSearch.mem_drop x y _
  sign_weak x g y := sign_weak H p I g d x y
  sign_tie x g y := sign_tie H p I g d x y
  full_base _ hg _ _ := hg.1
  full_list _ hg _ _ _ _ := fun b hb _ => hg.2 b hb

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem spoke_symm (d x y : Nat) (g : Values X) : SpokeLists I d x y g ↔ SpokeLists I d y x g := by
  have he (a b : Name) : selected (d,x,true,[y]) a b = true ↔ selected (d,y,true,[x]) a b = true := by
    simp only [selected_iff,List.mem_singleton]
    tauto
  constructor <;> intro h b hb hs
  · exact h b hb ((he _ _).mpr hs)
  · exact h b hb ((he _ _).mp hs)

noncomputable def assembly : RowSearch.Assembly Nat Nat (Values X) where
  displays := displays I
  family := family H p ls I
  base := Base H p ls I
  base_eq _ _ _ _ := rfl
  lists_symm d _ x _ y _ g := spoke_symm I d x y g

theorem assembly_matches : StandardChildRound.Matches (assembly H p ls I) I := by
  refine ⟨fun k hk => List.mem_map.mpr ⟨k,hk,rfl⟩,fun _ _ => rfl⟩

/-- No source constraint is omitted from the assembly's full witness. -/
theorem full_iff (hv : valid (n+2) (I.1 ++ I.2) = true) (g : Values X) :
    (assembly H p ls I).Full g ↔ Full H p ls I g := by
  change (Base H p ls I g ∧ ∀ d ∈ displays I, ∀ x ∈ active I d, ∀ y ∈ active I d,
    x ≠ y → SpokeLists I d x y g) ↔ Base H p ls I g ∧ All g I.1
  constructor
  · rintro ⟨hb,ha⟩
    refine ⟨hb,?_⟩
    intro b hb'
    have hl := hb.2.2.1 b hb'
    rcases hl with ho | h
    · rw [base_opened] at ho
      have hw := ((valid_iff _ _).mp hv).1 b (List.mem_append_left _ hb')
      rcases b with ⟨rel,names⟩
      cases rel with
      | inl s =>
        rcases names with _ | ⟨a,_ | ⟨b,bs⟩⟩
        · simp [StandardNetwork.arity] at hw
        · simp [inter,display] at ho
        · simp [StandardNetwork.arity] at hw
      | inr rel =>
        obtain ⟨s,t,L⟩ := rel
        rcases names with _ | ⟨a,_ | ⟨b,_ | ⟨z,zs⟩⟩⟩
        · simp [StandardNetwork.arity] at hw
        · simp [StandardNetwork.arity] at hw
        · change inter a b = true at ho
          obtain ⟨hd,he,hn⟩ := (inter_iff a b).mp ho
          have hx : child a ∈ active I (display a) := (active_iff I _ _).mpr
            ⟨hd,(s,a),left_mem (List.mem_append_left I.2 hb'),rfl,rfl⟩
          have hy : child b ∈ active I (display a) := (active_iff I _ _).mpr
            ⟨hd,(t,b),right_mem (List.mem_append_left I.2 hb'),he.symm,rfl⟩
          have hs := ha (display a) (display_of_active I _ _ hx) (child a) hx (child b) hy hn
          exact hs _ hb' ((selected_iff _ _ _).mpr ⟨hd,rfl,he.symm,Or.inl ⟨rfl,by simp⟩⟩)
        · simp [StandardNetwork.arity] at hw
    · exact h
  · rintro ⟨hb,ha⟩
    exact ⟨hb,fun _ _ _ _ _ _ _ b hm _ => ha b hm⟩

theorem assembly_scoped (hv : valid (n+2) (I.1 ++ I.2) = true) : (assembly H p ls I).Scoped :=
  fun _ _ g => (full_iff H p ls I hv g).symm


section ActualRead
variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (P : Packet A) (hv : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)

include hv hc he hs in
/-- The selected common readout exists on every base witness at an active centre. -/
theorem base_read (g : Values X) (hb : Base H p ls I g) (d c : Nat) (ha : c ∈ active I d) :
    ∃ R : DisplayRead H p I g d, chosenRead H p I g d = some R := by
  classical
  obtain ⟨hd,a,ham,had,_⟩ := (active_iff I d c).mp ha
  have h := display_read H p P I hv extra hc he hs g hb.2.2.2 hb.1 d hd a ham had
  refine ⟨Classical.choice h,?_⟩
  simp [chosenRead,h]

omit [Finite H.RootType] [∀ k, Finite (H.ProperType k)] in
/-- On represented labels, the auxiliary sign is exactly the geometric tie. -/
theorem signAt_eq (g : Values X) (d : Nat) (R : DisplayRead H p I g d)
    (hr : chosenRead H p I g d = some R) (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (had : display a.2 = d) (hbd : display b.2 = d) :
    signAt H p I g d (child a.2) (child b.2) = .eq ↔
    ∀ k : Component H p, ¬ H.Strict (atRank H p k) (g a.1 a.2) (g b.1 b.2) := by
  simp only [signAt,hr]
  exact (R.sign_eq H p _ _).trans (R.read_eq_iff H p a b ha hb had hbd)

omit [Finite H.RootType] [∀ k, Finite (H.ProperType k)] in
theorem signAt_lt (g : Values X) (d : Nat) (R : DisplayRead H p I g d)
    (hr : chosenRead H p I g d = some R) (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (had : display a.2 = d) (hbd : display b.2 = d) :
    signAt H p I g d (child a.2) (child b.2) = .lt ↔
    H.Oriented (atRank H p R.k) (g a.1 a.2) (g b.1 b.2) := by
  simp only [signAt,hr]
  rw [R.sign_lt H p _ _,R.agrees a ha had,R.agrees b hb hbd,chart_oriented_iff H p (R.domain a ha had) (R.domain b hb hbd)]
  simp

include hv hc he hs in
/-- The literal corrected weak-star witness is exactly a test in the actual
    row family, on every represented target subset. -/
theorem starWitness_test (d c : Nat) (C T : List Nat) (ha : c ∈ active I d)
    (hC : C ⊆ active I d) (hT : T ⊆ active I d) (g : Values X) :
    StarWitness H p (((d,c,true,T),C),I) ls g ↔ ((family H p ls I d).row c).Test C T g := by
  classical
  let r : StandardWeakRowQuery.Request A := (((d,c,true,T),C),I)
  change (StandardNativeWeakRowSemantics.WeakTies H p r g ∧
    StandardNativeWeakRowSemantics.WeakTests H p r g ∧ OldMask I (mask H ls) g ∧
    StandardNativeStarRowCompleteness.StarLists r g) ↔
    Base H p ls I g ∧ (∀ x ∈ C, SpokeLists I d c x g ∧ signAt H p I g d c x = .eq) ∧
      (∀ x ∈ T, SpokeLists I d c x g ∧ signAt H p I g d c x = .lt)
  rw [starLists_iff]
  change (_ ∧ _ ∧ _ ∧ RowLists I baseRow g ∧ (∀ x ∈ C, SpokeLists I d c x g) ∧
    (∀ x ∈ T, SpokeLists I d c x g)) ↔ _
  have rep (x : Nat) (hx : x ∈ active I d) : ∃ a ∈ occurrences I, display a.2 = d ∧ child a.2 = x :=
    ((active_iff I d x).mp hx).2
  obtain ⟨a,ham,had,hac⟩ := rep c ha
  constructor
  · rintro ⟨ht,htest,ho,hl,hCL,hTL⟩
    have hb : Base H p ls I g := ⟨fun k x hx y hy hd heq => ht k x hx y hy hd (Or.inl heq),ho,hl⟩
    obtain ⟨R,hR⟩ := base_read H p ls I P hv extra hc he hs g hb d c ha
    refine ⟨hb,?_,?_⟩
    · intro x hx
      obtain ⟨b,hbm,hbd,hbc⟩ := rep x (hC hx)
      refine ⟨hCL x hx,?_⟩
      have ht' : ∀ k : Component H p, ¬ H.Strict (atRank H p k) (g a.1 a.2) (g b.1 b.2) := by
        intro k
        apply ht k a ham b hbm (had.trans hbd.symm)
        exact Or.inr ⟨had,by simp [StandardWeakRowQuery.group,r,hac],by simp [StandardWeakRowQuery.group,r,hbc,hx]⟩
      simpa only [hac,hbc] using (signAt_eq H p I g d R hR a b ham hbm had hbd).mpr ht'
    · intro x hx
      obtain ⟨b,hbm,hbd,hbc⟩ := rep x (hT hx)
      refine ⟨hTL x hx,?_⟩
      have htogether : H.Together (atRank H p R.k) (g a.1 a.2) (g b.1 b.2) :=
        (together_iff H p R.k _ _).mp ⟨R.q,R.domain a ham had,R.domain b hbm hbd⟩
      have hor := htest R.k a ham b hbm htogether had hbd (by simp [StandardWeakRowQuery.group,r,hac]) (by simpa only [r,hbc] using hx)
      have hor' : H.Oriented (atRank H p R.k) (g a.1 a.2) (g b.1 b.2) := hor
      simpa only [hac,hbc] using (signAt_lt H p I g d R hR a b ham hbm had hbd).mpr hor'
  · rintro ⟨hb,hCs,hTs⟩
    obtain ⟨R,hR⟩ := base_read H p ls I P hv extra hc he hs g hb d c ha
    have read_group (x : Nat) (hx : x ∈ StandardWeakRowQuery.group r) : R.read x = R.read c := by
      change x ∈ c :: C at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · have ht := (hCs x hx).2
        simp only [signAt,hR] at ht
        exact ((R.sign_eq H p c x).mp ht).symm
    have read_target (x : Nat) (hx : x ∈ T) : R.read c < R.read x := by
      have ht := (hTs x hx).2
      simp only [signAt,hR] at ht
      exact (R.sign_lt H p c x).mp ht
    refine ⟨?_,?_,hb.2.1,hb.2.2,fun x hx => (hCs x hx).1,fun x hx => (hTs x hx).1⟩
    · intro k x hxm y hym hd h
      rcases h with heq | ⟨hxd,hx,hy⟩
      · exact hb.1 k x hxm y hym hd heq
      · have hyd : display y.2 = d := hd.symm.trans hxd
        exact (R.read_eq_iff H p x y hxm hym hxd hyd).mp
          ((read_group _ hx).trans (read_group _ hy).symm) k
    · intro k x hxm y hym hTogether hxd hyd hx hy
      change H.Oriented (atRank H p k) (g x.1 x.2) (g y.1 y.2)
      obtain ⟨q,hx',_⟩ := (together_iff H p k _ _).mpr hTogether
      obtain ⟨hk,_⟩ := (orderedAtlas H p).same_chart hx' (R.domain x hxm hxd)
      apply (chart_oriented_iff H p (R.domain x hxm hxd) (R.domain y hym hyd)).mpr
      refine ⟨hk,?_⟩
      rw [← R.agrees x hxm hxd,← R.agrees y hym hyd,read_group _ hx]
      exact read_target _ hy

end ActualRead


section QueryExact
variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable [∀ s, Nonempty (X s)] [Nonempty (Sigma X)]
variable (P : Packet A) (hv : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)
variable (hI : valid (n+2) (I.1 ++ I.2) = true)
variable (done : List (Level (A := A))) (hb : ∀ t ∈ done, Before t p) (hprefix : ∀ i, ls i ∈ done)
variable (hP : Protected (done.map (config H)) P)
variable (hpE : ∀ b ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) b)
variable (next : Packet A → Bool)
variable (hn : ∀ J : Packet A, next J = true ↔ J.1 ++ J.2 ∈ StandardIndexedCertificate.problem (mask H (prepend p ls)))

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
  [Finite H.RootType] [∀ k, Finite (H.ProperType k)] [∀ s, Nonempty (X s)] [Nonempty (Sigma X)] in
theorem active_available (d x : Nat) (hx : x ∈ active I d) : StandardRowState.available I d x = true := by
  obtain ⟨hd,a,ham,had,hac⟩ := (active_iff I d x).mp hx
  simp only [StandardRowState.available,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    List.any_eq_true,decide_eq_true_eq]
  exact ⟨hd,a,ham,had,hac⟩

include hv hc he hs hI hb hprefix hP hpE hn in
/-- The guarded compiler accepts exactly the realizable semantic test. -/
theorem star_solve_exact (d c : Nat) (C T : List Nat) (ha : c ∈ active I d)
    (hC : C ⊆ active I d) (hT : T ⊆ active I d)
    (hguard : StandardWeakRowQuery.guard (((d,c,true,T),C),I) = true) :
    StandardWeakStarCompiler.solve n next (((d,c,true,T),C),I) = true ↔
      ∃ g : Values X, ((family H p ls I d).row c).Test C T g := by
  let r : StandardWeakRowQuery.Request A := (((d,c,true,T),C),I)
  change StandardWeakStarCompiler.solve n next r = true ↔ _
  have hv' : valid (n+2) (r.2.1 ++ r.2.2) = true := hI
  have hg' : StandardWeakRowQuery.guard r = true := hguard
  rw [StandardWeakStarCompiler.solve,hv',hg']
  simp only [Bool.true_and,hn]
  change StandardWeakStarCompiler.query r ∈ _ ↔ _
  rw [star_query_exact H p r ls P hv hI hguard done hb hprefix extra hs hP hpE]
  constructor
  · rintro ⟨_,g,hg⟩
    exact ⟨g,(starWitness_test H p ls I P hv extra hc he hs d c C T ha hC hT g).mp hg⟩
  · rintro ⟨g,hg⟩
    exact ⟨inferInstance,g,(starWitness_test H p ls I P hv extra hc he hs d c C T ha hC hT g).mpr hg⟩

include hv hc he hs hI hb hprefix hP hpE hn in
/-- Every legal deletion-scan test, including after a trial-order prefix,
    is exact on the same global child witness space. -/
theorem legal_exact : StandardChildController.LegalExact (assembly H p ls I) I n next (assembly_matches H p ls I) := by
  intro s hbound hp c hcentre
  let d := (StandardChildRound.rowInput s).1
  let xs := StandardRowTable.centres (StandardChildRound.rowInput s)
  let sub := StandardChildRound.restricted_subset (assembly H p ls I) I s (assembly_matches H p ls I) hbound.1 hp
  let F := (family H p ls I d).restrict xs sub
  change StandardWeakRowRestart.Exact (F.row c) n next (StandardRowTable.request (StandardChildRound.rowInput s) c)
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
  have hg : StandardWeakRowQuery.guard (((d,c,true,T),C),I) = true := by
    apply (StandardWeakRowQuery.guard_iff _).mpr
    refine ⟨?_,hCn,fun x hx => active_available I d x (hT' hx),hTn⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact active_available I d _ ha
    · exact active_available I d x (hC' hx)
  have hlegal : (F.row c).Legal C T := ⟨hC,fun x hx => (hpend x hx).1,fun x hx => (hpend x hx).2⟩
  change StandardWeakStarCompiler.solve n next (((d,c,true,T),C),s.1) = true ↔ (F.row c).Sat C T
  rw [hbound.1,star_solve_exact H p ls I P hv extra hc he hs hI done hb hprefix hP hpE next hn d c C T ha hC' hT' hg]
  exact ⟨fun h => ⟨hlegal,h⟩,fun h => h.2⟩

omit [Finite H.RootType] [∀ k, Finite (H.ProperType k)] [∀ s, Nonempty (X s)] [Nonempty (Sigma X)] in
/-- The base query ties exactly the current literal child blocks. -/
theorem base_ties (g : Values X) :
    StandardNativeRowCompleteness.RowTies H p I baseRow g ↔ ChildTies H p I g := by
  constructor
  · intro ht k a ha b hb' hd heq
    let i : Sigma (RowVar I) := ⟨a.1,StandardIndexedCertificate.varOf _ a.1 a.2 ha⟩
    let j : Sigma (RowVar I) := ⟨b.1,StandardIndexedCertificate.varOf _ b.1 b.2 hb'⟩
    exact ht k i j ((label_eq I baseRow i j).mpr ⟨hd,heq⟩)
  · intro ht k i j heq
    obtain ⟨hd,hc'⟩ := (label_eq I baseRow i j).mp heq
    exact ht k (tag I i) (tag_mem I i) (tag I j) (tag_mem I j) hd hc'

omit [Finite H.RootType] [∀ k, Finite (H.ProperType k)] [∀ s, Nonempty (X s)] [Nonempty (Sigma X)] in
theorem base_tests (g : Values X) : StandardNativeRowCompleteness.RowTests H p I baseRow g := by
  intro k i j ht hcen _ _
  have heq := (centre_label_iff I baseRow i).mp hcen
  simp [centre,inDisplay,baseRow] at heq

include hv hs hI hb hprefix hP hpE hn in
/-- Base feasibility is exact, even if the set of positive displays is empty. -/
theorem base_exact : StandardChildController.baseTest n next I = true ↔ ∃ g, (assembly H p ls I).base g := by
  rw [StandardChildController.baseTest,hI]
  simp only [Bool.true_and,hn]
  change query baseRow I ∈ StandardIndexedCertificate.problem (mask H (prepend p ls)) ↔ ∃ g, Base H p ls I g
  rw [StandardNativeRowCompleteness.row_query_exact H p I baseRow P ls hv hI done hb hprefix extra hs hP hpE]
  constructor
  · rintro ⟨_,g,ht,_,ho,hl⟩
    exact ⟨g,(base_ties H p I g).mp ht,ho,hl⟩
  · rintro ⟨g,ht,ho,hl⟩
    exact ⟨inferInstance,g,(base_ties H p I g).mpr ht,base_tests H p I g,ho,hl⟩

end QueryExact

end NspFormalization.StandardNativeRowFamily
