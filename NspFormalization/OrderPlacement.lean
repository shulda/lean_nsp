import NspFormalization.StrictAssembly

namespace NspFormalization.OrderPlacement
open RowSearch
universe b a w
variable {B : Type b} {α : Type a} [LinearOrder α]

private theorem pairwise_before {r : B → B → Prop} {xs : List B}
    (h : xs.Pairwise r) {i j : B} (hb : Before xs i j) : r i j := by
  induction hb with
  | here hm => exact (List.pairwise_cons.mp h).1 _ hm
  | later _ ih => exact ih (List.pairwise_cons.mp h).2

/-- A finite family of intervals with monotone upper endpoints can be
    refined to successively disjoint subintervals. Lower endpoints need not
    be monotone. This is what permits macro-intervals for whole groups. -/
theorem refine_intervals [DenselyOrdered α] [DecidableEq B]
    (xs : List B) (hn : xs.Nodup) (lo hi : B → α)
    (hne : ∀ x ∈ xs, lo x < hi x) (hmono : xs.Pairwise (fun x y => hi x ≤ hi y)) :
    ∃ l r : B → α, (∀ x ∈ xs, lo x < l x ∧ l x < r x ∧ r x < hi x) ∧
      xs.Pairwise (fun x y => r x ≤ l y) := by
  induction xs generalizing lo hi with
  | nil => exact ⟨lo,hi,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨hnot,hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨hm,hm'⟩ := List.pairwise_cons.mp hmono
    obtain ⟨lx,hlx,hxhi⟩ := exists_between (hne x (by simp))
    obtain ⟨rx,hrx,hrhi⟩ := exists_between hxhi
    obtain ⟨l,r,hbounds,hord⟩ := ih hn' (fun y => max (lo y) rx) hi
      (fun y hy => (max_lt_iff).mpr ⟨hne y (by simp [hy]),lt_of_lt_of_le hrhi (hm y hy)⟩) hm'
    let L (y : B) := if y = x then lx else l y
    let R (y : B) := if y = x then rx else r y
    have hne' (y : B) (hy : y ∈ xs) : y ≠ x := fun h => hnot (h ▸ hy)
    refine ⟨L,R,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · simp [L,R,hlx,hrx,hrhi]
      · have hb := hbounds y hy
        simpa [L,R,hne' y hy] using And.intro (lt_of_le_of_lt (le_max_left (lo y) rx) hb.1) hb.2
    · apply List.pairwise_cons.mpr
      constructor
      · intro y hy
        have hb := hbounds y hy
        simpa [L,R,hne' y hy] using le_of_lt (lt_of_le_of_lt (le_max_right (lo y) rx) hb.1)
      · 
          -- Membership follows from the covering list, so replacing the
          -- value at the excluded head does not affect a tail comparison.
          apply List.Pairwise.imp_of_mem (R := fun i j => r i ≤ l j) (S := fun i j => R i ≤ L j) _ hord
          intro i j hi' hj' h
          simpa [R,L,hne' i hi',hne' j hj'] using h

/-- A display is a finite family of distinct order values in a space of
    witnesses. Placement is stated for arbitrary disjoint open intervals. -/
structure DisplayTest (B : Type b) (α : Type a) [LinearOrder α] (W : Type w) where
  valid : W → Prop
  pos : W → B → α
  distinct : ∀ w, valid w → Function.Injective (pos w)
  place : ∀ w, valid w → ∀ lo hi : B → α, (∀ i, lo i < hi i) →
    (∀ i j, pos w i < pos w j → hi i ≤ lo j) →
    ∃ w', valid w' ∧ ∀ i, lo i < pos w' i ∧ pos w' i < hi i

namespace DisplayTest
variable {W : Type w} (J : DisplayTest B α W)

/-- The weaker macro-interval version is a consequence of true disjoint
    interval placement; no extra geometric assumption is introduced. -/
theorem macro_place [Finite B] [DenselyOrdered α] (w : W) (hw : J.valid w)
    (lo hi : B → α) (hne : ∀ i, lo i < hi i)
    (hmono : ∀ i j, J.pos w i < J.pos w j → hi i ≤ hi j) :
    ∃ w', J.valid w' ∧ ∀ i, lo i < J.pos w' i ∧ J.pos w' i < hi i := by
  classical
  let : Fintype B := Fintype.ofFinite B
  let xs := (Finset.univ : Finset B).toList
  let ys := xs.mergeSort (fun i j => decide (J.pos w i ≤ J.pos w j))
  have perm : ys.Perm xs := List.mergeSort_perm _ _
  have cover (i : B) : i ∈ ys := perm.mem_iff.mpr (by simp [xs])
  have hn : ys.Nodup := perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hp : ys.Pairwise (fun i j => J.pos w i ≤ J.pos w j) := by
    have h := List.pairwise_mergeSort (le := fun i j => decide (J.pos w i ≤ J.pos w j))
      (fun i j k h h' => decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true h')))
      (fun i j => by simp [le_total]) xs
    simpa [ys] using h
  have hm : ys.Pairwise (fun i j => hi i ≤ hi j) := by
    apply List.Pairwise.imp _ hp
    intro i j h
    rcases lt_or_eq_of_le h with h | h
    · exact hmono i j h
    · rw [J.distinct w hw h]
  obtain ⟨l,r,hbound,hsep⟩ := refine_intervals ys hn lo hi (fun x _ => hne x) hm
  obtain ⟨w',hw',h⟩ := J.place w hw l r (fun i => (hbound i (cover i)).2.1) (by
    intro i j hij
    rcases Before.total (cover i) (cover j) (fun h => (lt_irrefl _) (h ▸ hij)) with hb | hb
    · exact pairwise_before hsep hb
    · exact (not_lt_of_ge (pairwise_before hp hb) hij).elim)
  exact ⟨w',hw',fun i => ⟨lt_trans (hbound i (cover i)).1 (h i).1,
    lt_trans (h i).2 (hbound i (cover i)).2.2⟩⟩

def First (w : W) (x : B) : Prop := ∀ y, y ≠ x → J.pos w x < J.pos w y

def Comparison (w : W) (c : B × B) : Prop := J.pos w c.1 < J.pos w c.2

/-- Additional comparisons can be imposed without losing the placement
    hypothesis, because the prescribed disjoint intervals retain the order. -/
def restrict (cs : List (B × B)) : DisplayTest B α W where
  valid w := J.valid w ∧ ∀ c ∈ cs, J.Comparison w c
  pos := J.pos
  distinct w hw := J.distinct w hw.1
  place w hw lo hi hn hs := by
    obtain ⟨w',hw',h⟩ := J.place w hw.1 lo hi hn hs
    exact ⟨w',⟨hw',fun c hc => lt_of_lt_of_le (h c.1).2 (le_trans (hs _ _ (hw.2 c hc)) (le_of_lt (h c.2).1))⟩,h⟩

/-- If prepending fails, one comparison can be isolated after imposing a
    finite prefix of the desired comparisons. The original first witness and
    the separately attainable order are both used; no failed test is assumed
    to be individually impossible. -/
theorem isolate_failure (x : B) (cs : List (B × B))
    (hfirst : ∃ w, J.valid w ∧ J.First w x)
    (horder : ∃ w, (J.restrict cs).valid w)
    (hfail : ¬ ∃ w, (J.restrict cs).valid w ∧ J.First w x) :
    ∃ pre : List (B × B), ∃ c ∈ cs,
      (∃ w, (J.restrict pre).valid w ∧ J.First w x) ∧
      (∃ w, (J.restrict pre).valid w ∧ J.Comparison w c) ∧
      (∀ w, (J.restrict pre).valid w → J.First w x → ¬ J.Comparison w c) := by
  classical
  let good (pre : List (B × B)) : Prop := ∃ w, (J.restrict pre).valid w ∧ J.First w x
  have go (pre rest : List (B × B)) (hg : good pre)
      (ho : ∃ w, (J.restrict (pre++rest)).valid w)
      (hf : ¬ good (pre++rest)) :
      ∃ pre' : List (B × B), ∃ c ∈ rest,
        good pre' ∧ (∃ w, (J.restrict pre').valid w ∧ J.Comparison w c) ∧
          (∀ w, (J.restrict pre').valid w → J.First w x → ¬ J.Comparison w c) := by
    induction rest generalizing pre with
    | nil => exact (hf (by simpa using hg)).elim
    | cons c rest ih =>
      by_cases h : good (pre++[c])
      · obtain ⟨pre',a,ha,hg',ho',hf'⟩ := ih (pre++[c]) h (by simpa using ho) (by simpa using hf)
        exact ⟨pre',a,List.mem_cons_of_mem _ ha,hg',ho',hf'⟩
      · obtain ⟨w,hw,hws⟩ := ho
        refine ⟨pre,c,by simp,hg,⟨w,⟨hw,fun a ha => hws a (by simp [ha])⟩,hws c (by simp)⟩,?_⟩
        intro a ha hx hc
        exact h ⟨a,⟨ha.1,fun b hb => (List.mem_append.mp hb).elim (ha.2 b) (fun hb => by simpa using (List.mem_singleton.mp hb) ▸ hc)⟩,hx⟩
  exact go [] cs (by simpa [good,restrict] using hfirst) (by simpa using horder) hfail

end DisplayTest
end NspFormalization.OrderPlacement
