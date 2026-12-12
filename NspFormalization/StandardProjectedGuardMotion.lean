import NspFormalization.StandardNativeGuardPlacement
import NspFormalization.PrefixProjectedAge
import NspFormalization.StandardProtectedLevelMotion

namespace NspFormalization.StandardProjectedGuardMotion
open Cslib.Complexity BinaryExtraction ActualCutForest SafeBandGeometry TopSlice
open HierarchicalProjectionReadout HierarchicalCoordinateStatus HierarchicalRankReadout SafeBandCorrespondence
open StandardHierarchyPrefix StandardProtectedLevelMotion
open PrefixProjectedAge HierarchicalCopiedAge AgeExtensionSchedule
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Lift Grouped groupAssign grouped_finite)
attribute [local instance] SafeBandCorrespondence.Atlas.order

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))

/-- A common current parent rules out strictness at every processed rank,
    including an ordered root rank. The endpoints may have different sorts. -/
theorem no_earlier_strict (k : H.Rank) (hb : Before (rankLevel H k) p)
    {s t : S} {x : X s} {y : X t} (h : SameParent (levelChart H p) x y) :
    ¬ H.Strict k x y := by
  intro hs
  cases p with
  | none => cases k <;> contradiction
  | some p =>
    let d := H.rep p
    have hh := full_edge_transitive hom
    have hn := StandardNonhard.obstructionFree nonhard hom
    obtain ⟨parent,hx,hy⟩ := h
    let f := (parent_map_exists d s x parent hx).some
    let g := (parent_map_exists d t y parent hy).some
    change (SafeParentChart.chart d.invariant).value s x = some parent at hx
    change (SafeParentChart.chart d.invariant).value t y = some parent at hy
    rw [SafeParentChart.chart_value d.invariant hh hn d.floor f x] at hx
    rw [SafeParentChart.chart_value d.invariant hh hn d.floor g y] at hy
    have he := Option.some.inj (hx.trans hy.symm)
    cases k with
    | inl r =>
      obtain ⟨q,hx',hy',hn',_⟩ := hs
      exact root_status hom normal nonhard (H.rootRanks r) q s t x y hx' hy' hn' d f g he
    | inr r =>
      obtain ⟨q,r⟩ := r
      obtain ⟨u,hx',hy',hn',_⟩ := hs
      exact before_rep H hb
        ((canonical_status hom normal nonhard (H.rep q) (H.properRanks q r) u s t x y hx' hy' hn' d f g).mp he)

variable (keep : Level (A := A) → Prop)
local notation "R" => restrict H keep

/-- Edges within a current parent are visible in the actual earlier
    projection, regardless of the endpoints' choices of copies. -/
theorem current_parent_visible (hb : ∀ q, keep q → Before q p)
    {s t : S} (l m : (R).Rank → Nat) {x : X s} {y : X t}
    (h : SameParent (levelChart H p) x y) :
    pairProject R l m x y = .inl (A.colour s t x y) := by
  apply pairProject_visible
  rintro ⟨k,hk⟩
  exact no_earlier_strict H p (rankIn H keep k)
    (hb _ (rankIn_kept H keep k)) h ((strict_in H keep k x y).mp hk.1)

/-- A strict comparison at the current, unprocessed level is a relation
    of the projected labels. It can therefore be used in a fixed projected
    guard list independently of the choice of real lift. -/
theorem current_orientation_fine (hb : ∀ q, keep q → Before q p) (k : Component H p)
    {s t : S} {l m l' m' : (R).Rank → Nat} {x z : X s} {y w : X t}
    (he : pairProject R l m x y = pairProject R l' m' z w) :
    H.Oriented (atRank H p k) x y ↔ H.Oriented (atRank H p k) z w := by
  have move {a b : (R).Rank → Nat} {a' b' : (R).Rank → Nat}
      {x z : X s} {y w : X t}
      (he : pairProject R a b x y = pairProject R a' b' z w)
      (hx : H.Oriented (atRank H p k) x y) : H.Oriented (atRank H p k) z w := by
    have hv : pairProject R a b x y = .inl (A.colour s t x y) := by
      apply pairProject_visible
      rintro ⟨j,hj⟩
      have hj' := (strict_in H keep j x y).mp hj.1
      have h := H.strict_unique hj' (H.oriented_strict hx)
      have hp := (congrArg (rankLevel H) h).trans (rankLevel_atRank H p k)
      exact (before_ne (hb _ (rankIn_kept H keep j))) hp
    have hc := (HierarchicalSelfRecurrence.visible_read R (he.symm.trans hv)).2
    exact (H.oriented_fine hc).mpr hx
  exact ⟨move he,move he.symm⟩

/-- A current-parent move may edit visible colours within a common current
    parent. Exact retention on the other pairs suffices to retain the
    validity and maximality of the lift in the earlier projection. -/
theorem pairGood_of_motion (hb : ∀ q, keep q → Before q p)
    {s t : S} (l m : (R).Rank → Nat) {x z : X s} {y w : X t}
    (hx : Within H p x z) (hy : Within H p y w)
    (hc : A.colour s t x y = A.colour s t z w ∨ SameParent (levelChart H p) x y)
    (h : PairGood R l m x y) : PairGood R l m z w := by
  rcases hc with hcol | ⟨q,hx',hy'⟩
  · exact (pairGood_fine R l m hcol).mp h
  · refine ⟨?_,?_⟩
    · intro k ht he
      have hh := earlier_pair H (rankIn H keep k) (hb _ (rankIn_kept H keep k)) hx hy
      exact (oriented_in H keep k z w).mpr (hh.2.2.mp ((oriented_in H keep k x y).mp
        (h.1 k ((together_in H keep k x y).mpr (hh.1.mpr ((together_in H keep k z w).mp ht))) he)))
    · intro k hk
      have hp : SameParent (levelChart H p) z w :=
        ⟨q,(within_parent H hx).symm.trans hx',(within_parent H hy).symm.trans hy'⟩
      exact (no_earlier_strict H p (rankIn H keep k) (hb _ (rankIn_kept H keep k)) hp
        ((strict_in H keep k z w).mp hk.1)).elim

section Projection
variable {bands : (restrict H keep).Rank → Nat} (P : Scheme S bands)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable {E W : Copy P → Type v}

/-- A valid maximal finite lift embeds into the actual projected model over
    the prescribed terminal frame as soon as the terminal colours agree. -/
theorem realize_over_terminals (ha : ExactAge R P M)
    (homM : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette F)
    (hE : FiniteFamily E) (hW : FiniteFamily W)
    (f : Lift (X := X) P (fun c => E c ⊕ W c))
    (hv : Valid R P f) (hm : Maximal R P f) (term : Assignment E M.Point)
    (hagree : ∀ c d i j, pairProject R (copyLabels P c) (copyLabels P d)
      (f c (.inl i)) (f d (.inl j)) = M.colour c d (term c i) (term d j)) :
    ∃ g : Assignment (fun c => E c ⊕ W c) M.Point, (∀ c i, g c (.inl i) = term c i) ∧
      ∀ c d i j, M.colour c d (g c i) (g d j) =
        pairProject R (copyLabels P c) (copyLabels P d) (f c i) (f d j) := by
  obtain ⟨g,hg⟩ := realize_assignment R P M ha (hE.sum hW) f hv hm
  obtain ⟨a,halign⟩ := relocates_of_homogeneous homM hE (fun c i => g c (.inl i)) term
    (fun c d i j => (hg c d (.inl i) (.inl j)).trans (hagree c d i j))
  exact ⟨fun c i => a.forward c (g c i),halign,fun c d i j =>
    (a.preserves c d (g c i) (g d j)).trans (hg c d i j)⟩

end Projection

section Actual
open StandardNativeGuardPlacement StandardNativeRowReadout
open StandardNativeDisplayWindows HierarchicalPlacementMotion

variable {d : Nat} (ls : Fin d → Level (A := A))
variable {bands : (restrict H (fun q => ∃ i, ls i = q)).Rank → Nat} (P : Scheme S bands)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable {E W : Copy P → Type v} {m : Nat} (label : Sigma (Grouped P W) → Fin m)
variable (lo hi : ∀ (k : Component H p) (q : Parent H p),
  Fin m → (orderedAtlas H p).Value k q → (orderedAtlas H p).Value k q)
local notation "Rls" => restrict H (fun q => ∃ i, ls i = q)
local notation "B" => orderedAtlas H p

/-- Prescribed macro placement of a simultaneous fine lift re-embeds into
    the actual prefix projection over the original terminal values. Shared
    charts, hidden exterior spokes and repeated terminal values are allowed. -/
theorem place_in_projection (ha : ExactAge Rls P M)
    (homM : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette F)
    (hE : FiniteFamily E) (hW : FiniteFamily W) (hb : ∀ i, Before (ls i) p)
    (ks : List (Keys H p)) (hnd : ks.Nodup)
    (f : Lift (X := X) P (fun c => E c ⊕ W c))
    (hv : Valid Rls P f) (hm : Maximal Rls P f) (term : Assignment E M.Point)
    (hagree : ∀ c e i j, pairProject Rls (copyLabels P c) (copyLabels P e)
      (f c (.inl i)) (f e (.inl j)) = M.colour c e (term c i) (term e j))
    (hfit : ∀ k ∈ ks, BoundsFit H p label lo hi
      (groupAssign P (fun c (i : W c) => f c (.inr i))) k) :
    let w := groupAssign P (fun c (i : W c) => f c (.inr i))
    let base := groupAssign P (fun c (i : E c) => f c (.inl i))
    ∃ z : Assignment (Grouped P W) X,
      LevelMove B label w z ∧ TerminalSpokes H p base w z ∧
      (∀ k ∈ ks, InBounds H p label lo hi w z k) ∧
      (∀ k ∉ ks, ∀ i : InChart ((B).chart k.1 k.2) w, z i.val.1 i.val.2 = w i.val.1 i.val.2) ∧
      (∀ s i, Within H p (w s i) (z s i)) ∧
      let f' : Lift (X := X) P (fun c => E c ⊕ W c) :=
        fun c => Sum.elim (fun i => f c (.inl i)) (fun i => z c.1 ⟨c.2,i⟩)
      ∃ g : Assignment (fun c => E c ⊕ W c) M.Point, (∀ c i, g c (.inl i) = term c i) ∧
        ∀ c e i j, M.colour c e (g c i) (g e j) =
          pairProject Rls (copyLabels P c) (copyLabels P e) (f' c i) (f' e j) := by
  dsimp only
  let w := groupAssign P (fun c (i : W c) => f c (.inr i))
  let base := groupAssign P (fun c (i : E c) => f c (.inl i))
  obtain ⟨z,hz,hsp,hbds,hu,hw,_⟩ := native_place H p label base lo hi (grouped_finite P hW)
    (grouped_finite P hE) ks hnd w hfit ls hb
  refine ⟨z,hz,hsp,hbds,hu,hw,?_⟩
  let f' : Lift (X := X) P (fun c => E c ⊕ W c) :=
    fun c => Sum.elim (fun i => f c (.inl i)) (fun i => z c.1 ⟨c.2,i⟩)
  have preserves_parent (c : Copy P) (i : E c ⊕ W c) : Within H p (f c i) (f' c i) := by
    cases i with
    | inl i => exact within_refl H p _
    | inr i => exact hw c.1 ⟨c.2,i⟩
  have within_chart {s t : S} {x : X s} {y : X t} {k q}
      (hx : ((B).chart k q).Domain s x) (hy : ((B).chart k q).Domain t y) :
      SameParent (levelChart H p) x y :=
    ⟨q,(B).parent k q s x hx,(B).parent k q t y hy⟩
  have terminal (c e : Copy P) (i : W c) (j : E e) :
      A.colour c.1 e.1 (f c (.inr i)) (f e (.inl j)) =
        A.colour c.1 e.1 (f' c (.inr i)) (f' e (.inl j)) ∨
      SameParent (levelChart H p) (f c (.inr i)) (f e (.inl j)) := by
    by_cases h : ∃ k q, ((B).chart k q).Domain c.1 (f c (.inr i)) ∧
        ((B).chart k q).Domain e.1 (f e (.inl j))
    · obtain ⟨k,q,hx,hy⟩ := h
      exact Or.inr (within_chart hx hy)
    · exact Or.inl (hsp ⟨c.1,⟨c.2,i⟩⟩ e.1 ⟨e.2,j⟩ h).symm
  have preserve_good (c e : Copy P) (i : E c ⊕ W c) (j : E e ⊕ W e) :
      A.colour c.1 e.1 (f c i) (f e j) = A.colour c.1 e.1 (f' c i) (f' e j) ∨
      SameParent (levelChart H p) (f c i) (f e j) := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact Or.inl rfl
      | inr j =>
        rcases terminal e c j i with he | ⟨q,hx,hy⟩
        · left
          rw [A.colour_converse e.1 c.1,A.colour_converse e.1 c.1,he]
        · exact Or.inr ⟨q,hy,hx⟩
    | inr i =>
      cases j with
      | inl j => exact terminal c e i j
      | inr j =>
        by_cases h : ∃ k q, ((B).chart k q).Domain c.1 (f c (.inr i)) ∧
            ((B).chart k q).Domain e.1 (f e (.inr j))
        · obtain ⟨k,q,hx,hy⟩ := h
          exact Or.inr (within_chart hx hy)
        · exact Or.inl (hz.colour ⟨c.1,⟨c.2,i⟩⟩ ⟨e.1,⟨e.2,j⟩⟩ (Or.inr h)).symm
  have hg (c e : Copy P) (i : E c ⊕ W c) (j : E e ⊕ W e) :
      PairGood Rls (copyLabels P c) (copyLabels P e) (f' c i) (f' e j) :=
    pairGood_of_motion H p (fun q => ∃ i, ls i = q)
      (by rintro _ ⟨i,rfl⟩; exact hb i) _ _ (preserves_parent c i) (preserves_parent e j)
      (preserve_good c e i j) ((good_iff Rls P f).mp ⟨hv,hm⟩ c e i j)
  obtain ⟨hv',hm'⟩ := (good_iff Rls P f').mpr hg
  exact realize_over_terminals H _ P M ha homM hE hW f' hv' hm' term hagree

variable (f : Lift (X := X) P (fun c => E c ⊕ W c))

abbrev witnessAssignment : Assignment (Grouped P W) X := groupAssign P (fun c i => f c (.inr i))
abbrev terminalAssignment : Assignment (Grouped P E) X := groupAssign P (fun c i => f c (.inl i))

noncomputable def chartRead (k : Keys H p) {V : S → Type v} (a : Assignment V X)
    (i : InChart ((B).chart k.1 k.2) a) : (B).Value k.1 k.2 :=
  ((B).chart k.1 k.2).value i.val.1 (a i.val.1 i.val.2)

/-- A guarded comparison names two actual witness variables and two
    prescribed terminal variables in the same actual chart. -/
structure GuardAt (k : Keys H p) (i : Fin m) where
  left : InChart ((B).chart k.1 k.2) (witnessAssignment H ls P f)
  right : InChart ((B).chart k.1 k.2) (witnessAssignment H ls P f)
  first : InChart ((B).chart k.1 k.2) (terminalAssignment H ls P f)
  second : InChart ((B).chart k.1 k.2) (terminalAssignment H ls P f)
  left_label : label left.val = i
  right_label : label right.val = i
  terminal_ne : chartRead H p k (terminalAssignment H ls P f) first ≠ chartRead H p k (terminalAssignment H ls P f) second
  corner : chartRead H p k (terminalAssignment H ls P f) second < chartRead H p k (terminalAssignment H ls P f) first ∨
    chartRead H p k (witnessAssignment H ls P f) left < chartRead H p k (witnessAssignment H ls P f) right

/-- All the specified local guard corners can be placed simultaneously in the
    ordered windows of a finite prefix lift. The resulting projected witness
    extends the fixed terminal points and has the exact new pair labels. -/
theorem place_guard_corners (ha : ExactAge Rls P M)
    (homM : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette F)
    (hE : FiniteFamily E) (hW : FiniteFamily W) (hb : ∀ i, Before (ls i) p)
    (ks : List (Keys H p)) (hnd : ks.Nodup)
    (hv : Valid Rls P f) (hm : Maximal Rls P f) (term : Assignment E M.Point)
    (hagree : ∀ c e i j, pairProject Rls (copyLabels P c) (copyLabels P e)
      (f c (.inl i)) (f e (.inl j)) = M.colour c e (term c i) (term e j))
    (low high : (k : Keys H p) → Fin m → (B).Value k.1 k.2)
    (guards : (k : Keys H p) → (i : Fin m) → Option (GuardAt H p ls P label f k i))
    (hwindow : ∀ k ∈ ks, ∀ i, low k i < high k i)
    (hsep : ∀ k ∈ ks, ∀ i j, i < j → high k i ≤ low k j)
    (hterminals : ∀ k ∈ ks, ∀ i g, guards k i = some g →
      (low k i < chartRead H p k (terminalAssignment H ls P f) g.first ∧
        chartRead H p k (terminalAssignment H ls P f) g.first < high k i) ∧
      (low k i < chartRead H p k (terminalAssignment H ls P f) g.second ∧
        chartRead H p k (terminalAssignment H ls P f) g.second < high k i)) :
    ∃ z : Assignment (Grouped P W) X,
      LevelMove B label (witnessAssignment H ls P f) z ∧ TerminalSpokes H p (terminalAssignment H ls P f) (witnessAssignment H ls P f) z ∧
      (∀ k ∈ ks, Windows ((B).chart k.1 k.2) label z) ∧
      (∀ k ∈ ks, ∀ i g, guards k i = some g →
        ((B).chart k.1 k.2).value g.left.val.1 (z g.left.val.1 g.left.val.2) <
          chartRead H p k (terminalAssignment H ls P f) g.first ∧
        chartRead H p k (terminalAssignment H ls P f) g.second <
          ((B).chart k.1 k.2).value g.right.val.1 (z g.right.val.1 g.right.val.2)) ∧
      let f' : Lift (X := X) P (fun c => E c ⊕ W c) :=
        fun c => Sum.elim (fun i => f c (.inl i)) (fun i => z c.1 ⟨c.2,i⟩)
      ∃ g : Assignment (fun c => E c ⊕ W c) M.Point, (∀ c i, g c (.inl i) = term c i) ∧
        ∀ c e i j, M.colour c e (g c i) (g e j) =
          pairProject Rls (copyLabels P c) (copyLabels P e) (f' c i) (f' e j) := by
  classical
  have macros (k : Keys H p) (i : Fin m) :
      ∃ lo hi : (B).Value k.1 k.2 → (B).Value k.1 k.2,
        (k ∈ ks → ∀ a, low k i ≤ lo a ∧ lo a < hi a ∧ hi a ≤ high k i) ∧
        Monotone hi ∧
        (k ∈ ks → ∀ g, guards k i = some g →
          hi (chartRead H p k (witnessAssignment H ls P f) g.left) ≤ chartRead H p k (terminalAssignment H ls P f) g.first ∧
          chartRead H p k (terminalAssignment H ls P f) g.second ≤ lo (chartRead H p k (witnessAssignment H ls P f) g.right)) := by
    by_cases hk : k ∈ ks
    · cases h : guards k i with
      | none =>
        exact ⟨fun _ => low k i,fun _ => high k i,fun _ _ => ⟨le_rfl,hwindow k hk i,le_rfl⟩,
          fun _ _ _ => le_rfl,fun _ g h' => by cases h'⟩
      | some g =>
        obtain ⟨⟨hlf,hfr⟩,⟨hls,hsr⟩⟩ := hterminals k hk i g h
        obtain ⟨lo,hi,hbds,hm,hfirst,hsecond⟩ := guard_bounds _ _ _ _ _ hlf hls hfr hsr g.terminal_ne
        refine ⟨lo,hi,fun _ => hbds,hm,fun _ g' h' => ?_⟩
        have hg : g = g' := Option.some.inj h'
        subst g'
        exact ⟨hfirst,hsecond _ g.corner⟩
    · exact ⟨fun _ => low k i,fun _ => high k i,fun h => (hk h).elim,fun _ _ _ => le_rfl,
        fun h => (hk h).elim⟩
  choose l r hrange hord hguard using macros
  let lower (k : Component H p) (q : Parent H p) := l (k,q)
  let upper (k : Component H p) (q : Parent H p) := r (k,q)
  have hfit : ∀ k ∈ ks, BoundsFit H p label lower upper (witnessAssignment H ls P f) k := by
    intro k hk
    refine ⟨fun i => (hrange k (label i.val) hk _).2.1,?_⟩
    intro i j he hij
    change r k (label i.val) _ ≤ r k (label j.val) _
    rw [he]
    exact hord k (label j.val) hij.le
  obtain ⟨z,hz,hsp,hbds,_,_,hp⟩ :=
    place_in_projection H p ls P M label lower upper ha homM hE hW hb ks hnd f hv hm term hagree hfit
  refine ⟨z,hz,hsp,?_,?_,hp⟩
  · intro k hk
    apply windows_of_bounds H p label lower upper k hz (hbds k hk)
    intro i j hij
    exact (hrange k (label i.val) hk _).2.2.trans ((hsep k hk _ _ hij).trans (hrange k (label j.val) hk _).1)
  · intro k hk i g hg
    have hl := (hbds k hk g.left).2
    have hr := (hbds k hk g.right).1
    change _ < r k (label g.left.val) _ at hl
    change l k (label g.right.val) _ < _ at hr
    rw [g.left_label] at hl
    rw [g.right_label] at hr
    have hh := hguard k i hk g hg
    exact ⟨hl.trans_le hh.1,hh.2.trans_lt hr⟩

end Actual

end NspFormalization.StandardProjectedGuardMotion
