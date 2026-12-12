import NspFormalization.StandardNativeRowFamily
import NspFormalization.FinitePower
import NspFormalization.StandardNativeRowSignWindow

namespace NspFormalization.StandardNativeAssemblyJ

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowReadout StandardNativeRowSemantics StandardNativeRowFamily
open StandardParentQueries (Values All Holds)
open StandardIndexedCertificate (varOf var_finite left_mem right_mem)
open StandardRowStateSize (ChildState)
open HierarchicalProjectionReadout BinaryExtraction Cslib.Complexity
open Cslib.Logic.PL hiding occurrences

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)

private def pair (o : Nat → List Nat) (i j : Sigma (RowVar I)) : BinaryConstraint A (RowVar I) where
  s := i.1
  t := j.1
  left := i.2
  right := j.2
  allowed c := ∃ g, (assembly H p ls I).J o g ∧ A.colour i.1 j.1 (values I g i.1 i.2) (values I g j.1 j.2) = c

/-- One finite colour list per pair of actual occurrences. -/
noncomputable def constraints (o : Nat → List Nat) : List (BinaryConstraint A (RowVar I)) :=
  let vs := Classical.choose (var_finite (I.1 ++ I.2))
  vs.flatMap fun i => vs.map (pair H p ls I o i)

private theorem pair_mem (o : Nat → List Nat) (i j : Sigma (RowVar I)) :
    pair H p ls I o i j ∈ constraints H p ls I o := by
  have covers := Classical.choose_spec (var_finite (I.1 ++ I.2))
  exact List.mem_flatMap.mpr ⟨i,covers i,List.mem_map.mpr ⟨j,covers j,rfl⟩⟩

omit [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
private theorem holds_of_pairs (g : Values X) (c : InConstraint A)
    (hw : c.scope.length = StandardNetwork.arity A c.rel)
    (h : ∀ s t L a b, c = (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A) →
      ∃ z : Values X, A.colour s t (g s a) (g t b) = A.colour s t (z s a) (z t b) ∧ Holds z c) : Holds g c := by
  rcases c with ⟨r,l⟩
  cases r with
  | inl s =>
    rcases l with _ | ⟨a,_ | ⟨b,l⟩⟩
    · simp [StandardNetwork.arity] at hw
    · trivial
    · simp [StandardNetwork.arity] at hw
  | inr r =>
    obtain ⟨s,t,L⟩ := r
    rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨x,l⟩⟩⟩
    · simp [StandardNetwork.arity] at hw
    · simp [StandardNetwork.arity] at hw
    · obtain ⟨z,hc,hz⟩ := h s t L a b rfl
      simpa only [Holds,hc] using hz
    · simp [StandardNetwork.arity] at hw

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (P : Packet A) (hp : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)

include hp hc he hs in
private theorem signs_of_colour (d : Nat) (g z : Values X) (hg : Base H p ls I g) (hz : Base H p ls I z)
    (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (hd : d ≠ 0) (had : display a.2 = d) (hbd : display b.2 = d)
    (h : A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2) = A.colour a.1 b.1 (z a.1 a.2) (z b.1 b.2)) :
    (signAt H p I g d (child a.2) (child b.2) = .eq ↔ signAt H p I z d (child a.2) (child b.2) = .eq) ∧
    (signAt H p I g d (child a.2) (child b.2) = .lt → signAt H p I z d (child a.2) (child b.2) = .lt) := by
  have hx : child a.2 ∈ active I d := (active_iff I _ _).mpr ⟨hd,a,ha,had,rfl⟩
  obtain ⟨R,hR⟩ := base_read H p ls I P hp extra hc he hs g hg d (child a.2) hx
  obtain ⟨T,hT⟩ := base_read H p ls I P hp extra hc he hs z hz d (child a.2) hx
  constructor
  · rw [signAt_eq H p I g d R hR a b ha hb had hbd,signAt_eq H p I z d T hT a b ha hb had hbd]
    exact ⟨fun hnot k hstrict => hnot k ((H.strict_fine h).mpr hstrict),
      fun hnot k hstrict => hnot k ((H.strict_fine h).mp hstrict)⟩
  · intro hlt
    have hlt' := (H.oriented_fine h).mp ((signAt_lt H p I g d R hR a b ha hb had hbd).mp hlt)
    have hk := ((chart_oriented_iff H p (T.domain a ha had) (T.domain b hb hbd)).mp hlt').1
    exact (signAt_lt H p I z d T hT a b ha hb had hbd).mpr (hk ▸ hlt')

include hp hc he hs in
/-- The finite list network expresses exactly the native intermediate instance. -/
theorem exact (o : Nat → List Nat) (hv : valid (n+2) (I.1 ++ I.2) = true)
    (g : Values X) : (∀ c ∈ constraints H p ls I o, c.Holds (values I g)) ↔ (assembly H p ls I).J o g := by
  constructor
  · intro hnetwork
    have pairwise (a : Tag S) (ha : a ∈ occurrences I) (b : Tag S) (hb : b ∈ occurrences I) :
        ∃ z, (assembly H p ls I).J o z ∧
          A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2) = A.colour a.1 b.1 (z a.1 a.2) (z b.1 b.2) := by
      let i : Sigma (RowVar I) := ⟨a.1,varOf _ a.1 a.2 ha⟩
      let j : Sigma (RowVar I) := ⟨b.1,varOf _ b.1 b.2 hb⟩
      obtain ⟨z,hz,hcol⟩ := hnetwork _ (pair_mem H p ls I o i j)
      exact ⟨z,hz,hcol.symm⟩
    have hw := ((valid_iff _ _).mp hv).1
    have hbase : Base H p ls I g := by
      refine ⟨?_,?_,?_,?_⟩
      · intro k a ha b hb hd heq hstrict
        obtain ⟨z,hz,hcol⟩ := pairwise a ha b hb
        have hzb : Base H p ls I z := hz.1
        exact hzb.1 k a ha b hb hd heq ((H.strict_fine hcol).mp hstrict)
      · intro a ha b hb
        obtain ⟨z,hz,hcol⟩ := pairwise a ha b hb
        have hzb : Base H p ls I z := hz.1
        rw [hcol]
        exact hzb.2.1 a ha b hb
      · intro c hm
        by_cases hopen : opened baseRow (c.scope.headD (0,[])) (c.scope.tail.headD (0,[])) = true
        · exact Or.inl hopen
        · refine Or.inr (holds_of_pairs g c (hw c (List.mem_append_left _ hm)) ?_)
          rintro s t L a b rfl
          have hmem := List.mem_append_left I.2 hm
          obtain ⟨z,hz,hcol⟩ := pairwise (s,a) (left_mem hmem) (t,b) (right_mem hmem)
          have hzb : Base H p ls I z := hz.1
          exact ⟨z,hcol,(hzb.2.2.1 _ hm).resolve_left hopen⟩
      · intro c hm
        refine holds_of_pairs g c (hw c (List.mem_append_right _ hm)) ?_
        rintro s t L a b rfl
        have hmem := List.mem_append_right I.1 hm
        obtain ⟨z,hz,hcol⟩ := pairwise (s,a) (left_mem hmem) (t,b) (right_mem hmem)
        have hzb : Base H p ls I z := hz.1
        exact ⟨z,hcol,hzb.2.2.2 _ hm⟩
    refine ⟨hbase,?_,?_⟩
    · intro d hd x hx y hy hne hsign
      change signAt H p I g d x y = .eq at hsign
      obtain ⟨hd0,a,ha,had,hax⟩ := (active_iff I d x).mp hx
      obtain ⟨_,b,hb,hbd,hby⟩ := (active_iff I d y).mp hy
      obtain ⟨z,hz,hcol⟩ := pairwise a ha b hb
      have h := (signs_of_colour H p ls I P hp extra hc he hs d g z hbase hz.1 a b ha hb hd0 had hbd hcol).1
      apply hz.2.1 d hd x hx y hy hne
      change signAt H p I z d x y = .eq
      simpa only [hax,hby] using h.mp (by simpa only [hax,hby] using hsign)
    · intro d hd x y hbefore hlt c hm hselected
      change signAt H p I g d x y = .lt at hlt
      refine holds_of_pairs g c (hw c (List.mem_append_left _ hm)) ?_
      rintro s t L a b rfl
      have hmem := List.mem_append_left I.2 hm
      have ha := left_mem hmem
      have hb := right_mem hmem
      obtain ⟨hD,had,hbd,hlabels⟩ := (selected_iff (d,x,true,[y]) a b).mp hselected
      obtain ⟨z,hz,hcol⟩ := pairwise (s,a) ha (t,b) hb
      refine ⟨z,hcol,?_⟩
      have hsign : signAt H p I z d x y = .lt := by
        simp only [List.mem_singleton] at hlabels
        rcases hlabels with ⟨hax,hby⟩ | ⟨hbx,hay⟩
        · have hs' := (signs_of_colour H p ls I P hp extra hc he hs d g z hbase hz.1
            (s,a) (t,b) ha hb hD had hbd hcol).2
          simpa only [hax,hby] using hs' (by simpa only [hax,hby] using hlt)
        · have hrev : A.colour t s (g t b) (g s a) = A.colour t s (z t b) (z s a) := by
            rw [A.colour_converse s t,A.colour_converse s t]
            exact congrArg (A.converse s t) hcol
          have hs' := (signs_of_colour H p ls I P hp extra hc he hs d g z hbase hz.1
            (t,b) (s,a) hb ha hD hbd had hrev).2
          simpa only [hbx,hay] using hs' (by simpa only [hbx,hay] using hlt)
      exact hz.2.2 d hd x y hbefore hsign _ hm hselected
  · intro hg c hmem
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hmem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact ⟨g,hg,rfl⟩

include hp hc he hs in
/-- Moving a base witness with its internal display diagrams fixed
    preserves the intermediate instance and all its strict comparisons. -/
theorem kept_by_display_colours (o : Nat → List Nat) (ho : (assembly H p ls I).Valid o)
    (g z : Values X) (hg : (assembly H p ls I).J o g) (hz : Base H p ls I z)
    (hkeep : ∀ a ∈ occurrences I, ∀ b ∈ occurrences I, display a.2 = display b.2 →
      A.colour a.1 b.1 (z a.1 a.2) (z b.1 b.2) = A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2)) :
    (assembly H p ls I).J o z ∧
      ∀ d, ∀ x ∈ active I d, ∀ y ∈ active I d,
        (signAt H p I z d x y = .lt ↔ signAt H p I g d x y = .lt) := by
  have signs (d : Nat) (x : Nat) (hx : x ∈ active I d) (y : Nat) (hy : y ∈ active I d) :
      (signAt H p I z d x y = .eq → signAt H p I g d x y = .eq) ∧
      (signAt H p I z d x y = .lt ↔ signAt H p I g d x y = .lt) := by
    obtain ⟨hd,a,ha,had,hax⟩ := (active_iff I d x).mp hx
    obtain ⟨_,b,hb,hbd,hby⟩ := (active_iff I d y).mp hy
    have hc' := hkeep a ha b hb (had.trans hbd.symm)
    have hzg := signs_of_colour H p ls I P hp extra hc he hs d z g hz hg.1 a b ha hb hd had hbd hc'
    have hgz := signs_of_colour H p ls I P hp extra hc he hs d g z hg.1 hz a b ha hb hd had hbd hc'.symm
    rw [hax,hby] at hzg hgz
    exact ⟨hzg.1.mp,hzg.2,hgz.2⟩
  refine ⟨⟨hz,?_,?_⟩,fun d x hx y hy => (signs d x hx y hy).2⟩
  · intro d hd x hx y hy hn h
    exact hg.2.1 d hd x hx y hy hn ((signs d x hx y hy).1 h)
  · intro d hd x y before h
    obtain ⟨hx,hy⟩ := before.members
    have hx' := ((ho d hd).2 x).mp hx
    have hy' := ((ho d hd).2 y).mp hy
    exact StandardNativeRowSignWindow.spokes_of_display I d x y g z hkeep
      (hg.2.2 d hd x y before ((signs d x hx' y hy').2.mp h))

open StandardNativeRowSignWindow (displayLabel ordered_domain base_of_window_motion)
open StandardNativeRowCompleteness (reassemble)
open StandardNativeDisplayWindows (LevelMove)
open StandardProtectedLevelMotion (config)
open StandardWindowAudit (Protected ProtectedRel)

include hp hc he hs in
/-- The window motion used for fixed-terminal guards preserves the actual
    intermediate network and each of its additional in-display comparisons. -/
theorem kept_by_native_window_motion (o : Nat → List Nat) (ho : (assembly H p ls I).Valid o)
    (done : List (Level (A := A))) (hb : ∀ q ∈ done, StandardHierarchyPrefix.Before q p)
    (hprefix : ∀ i, ls i ∈ done)
    (hP : Protected (done.map (config H)) P)
    (hE : ∀ b ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) b)
    (g : Values X) (hg : (assembly H p ls I).J o g) (z : Assignment (RowVar I) X)
    (hmove : LevelMove (orderedAtlas H p) (displayLabel I) (values I g) z) :
    let w := reassemble I g z
    (assembly H p ls I).J o w ∧
      ∀ d, ∀ x ∈ active I d, ∀ y ∈ active I d,
        (signAt H p I w d x y = .lt ↔ signAt H p I g d x y = .lt) := by
  have move : LevelMove (levelAtlas H p) (displayLabel I) (values I g) z := by
    refine ⟨?_,hmove.parent,hmove.absent,?_⟩
    · intro k q s i
      exact (ordered_domain H p k q s _).symm.trans
        ((hmove.domain k q s i).trans (ordered_domain H p k q s _))
    · intro i j h
      apply hmove.colour i j
      refine h.imp_right ?_
      rintro hn ⟨k,q,hi,hj⟩
      exact hn ⟨k,q,(ordered_domain H p k q i.1 _).mp hi,(ordered_domain H p k q j.1 _).mp hj⟩
  obtain ⟨hw,hcol⟩ := base_of_window_motion H p ls I P hp done hb hprefix extra hs hP hE g hg.1 z move
  exact kept_by_display_colours H p ls I P hp extra hc he hs o ho g _ hg hw hcol

end NspFormalization.StandardNativeAssemblyJ
