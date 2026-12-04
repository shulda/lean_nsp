import NspFormalization.FiniteDiagrams
import NspFormalization.FiniteInverseLimit
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Countable.Basic

namespace NspFormalization

universe u v w i j k
variable {S : Type u} {X : S → Type v} {I : S → Type i}

namespace FiniteFamily

theorem of_finite [Finite (Sigma I)] : FiniteFamily I := by
  classical
  let : Fintype (Sigma I) := Fintype.ofFinite _
  exact ⟨Finset.univ.toList, fun x => by simp⟩

theorem to_finite (h : FiniteFamily I) : Finite (Sigma I) := by
  classical
  obtain ⟨xs, hx⟩ := h
  let : Fintype (Sigma I) := Fintype.ofList xs hx
  exact Finite.of_fintype _

end FiniteFamily

/-- The complete colour diagram of an assignment. -/
def diagram (A : Palette S X) (f : Assignment I X) : Labels A I :=
  fun s t x y => A.colour s t (f s x) (f t y)

/-- Restrict or reindex a labelled diagram along sorted maps. -/
def pullbackLabels {A : Palette S X} {J : S → Type j} (d : Labels A I)
    (idx : ∀ s, J s → I s) : Labels A J := fun s t x y => d s t (idx s x) (idx t y)

/-- Finite palettes give finitely many possible labels on a finite index family. -/
theorem labels_finite (A : Palette S X) [∀ s t, Finite (A.Colour s t)]
    (hf : FiniteFamily I) : Finite (Labels A I) := by
  classical
  let : Finite (Sigma I) := hf.to_finite
  let : Fintype (Sigma I) := Fintype.ofFinite _
  let : ∀ p : Sigma I × Sigma I, Fintype (A.Colour p.1.1 p.2.1) :=
    fun p => Fintype.ofFinite _
  let encode (d : Labels A I) (p : Sigma I × Sigma I) : A.Colour p.1.1 p.2.1 :=
    d p.1.1 p.2.1 p.1.2 p.2.2
  exact Finite.of_injective encode (by
    intro d e h
    funext s t x y
    exact congrFun h (⟨s, x⟩, ⟨t, y⟩))

/-- A finite support and a test whose truth depends only on its full diagram. -/
structure FiniteCondition (A : Palette S X) (I : S → Type i) where
  support : List (Sigma I)
  test : Assignment I X → Prop
  invariant : ∀ f g, (∀ s t x y, Sigma.mk s x ∈ support → Sigma.mk t y ∈ support →
    A.colour s t (f s x) (f t y) = A.colour s t (g s x) (g t y)) → test f → test g

/-- Fix the values of a finite, possibly repeated, frame. -/
def FixesFrame {J : S → Type j} (idx : ∀ s, J s → I s) (g : Assignment J X)
    (f : Assignment I X) : Prop := ∀ s x, f s (idx s x) = g s x

namespace Compactness

/-- Any finite support has a strict bound on its ranks. -/
theorem list_rank_bound {α : Type k} (rank : α → Nat) (xs : List α) :
    ∃ b, ∀ x ∈ xs, rank x < b := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons a xs ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max (rank a + 1) b, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact lt_of_lt_of_le (hb x hx) (Nat.le_max_right _ _)

/-- A finite stage of a ranked family. The rank may skip natural numbers. -/
def Stage (rank : Sigma I → Nat) (n : Nat) (s : S) := {x : I s // rank ⟨s, x⟩ < n}

def stageIncl {rank : Sigma I → Nat} {n m : Nat} (h : n ≤ m) (s : S)
    (x : Stage rank n s) : Stage rank m s := ⟨x.val, lt_of_lt_of_le x.property h⟩

theorem stage_finite {rank : Sigma I → Nat} (hr : Function.Injective rank) (n : Nat) :
    FiniteFamily (Stage rank n) := by
  have : Finite (Sigma (Stage rank n)) := Finite.of_injective
    (fun p : Sigma (Stage rank n) => (⟨rank ⟨p.1, p.2.val⟩, p.2.property⟩ : Fin n)) (by
      intro ⟨s, x⟩ ⟨t, y⟩ h
      have he : (⟨s, x.val⟩ : Sigma I) = ⟨t, y.val⟩ := hr (congrArg Fin.val h)
      obtain ⟨hst, hxy⟩ := Sigma.mk.inj he
      subst t
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq hxy))))
  exact FiniteFamily.of_finite

def stageDiagram (A : Palette S X) (rank : Sigma I → Nat) (n : Nat)
    (f : Assignment I X) : Labels A (Stage rank n) :=
  pullbackLabels (diagram A f) (fun _ x => x.val)

variable {A : Palette S X} {J : S → Type j} {K : Type k}

/-- A node is a finite actual diagram with a total witness for the tests so far.
    Keeping a witness outside the stage is harmless: restrictions only lose tests. -/
def Node (rank : Sigma I → Nat) (b : Nat) (testRank : K → Nat)
    (C : K → FiniteCondition A I) (idx : ∀ s, J s → I s) (g : Assignment J X) (n : Nat) :=
  {d : Labels A (Stage rank (b+n)) // ∃ f : Assignment I X,
    FixesFrame idx g f ∧ (∀ q, testRank q < n → (C q).test f) ∧ stageDiagram A rank (b+n) f = d}

def system (rank : Sigma I → Nat) (b : Nat) (testRank : K → Nat)
    (C : K → FiniteCondition A I) (idx : ∀ s, J s → I s) (g : Assignment J X) :
    InverseSystem where
  Node := Node rank b testRank C idx g
  restrict := fun {n m} h d =>
    ⟨pullbackLabels d.val (stageIncl (rank := rank) (show b+n ≤ b+m by omega)), by
      obtain ⟨f, hf, hc, hd⟩ := d.property
      refine ⟨f, hf, fun q hq => hc q (lt_of_lt_of_le hq h), ?_⟩
      rw [← hd]
      rfl⟩
  restrict_self := fun _ _ => Subtype.ext rfl
  restrict_trans := fun _ _ _ => Subtype.ext rfl

/-- Compactness with an explicit ranking of the variables and of the tests.
    Homogeneity is enough; no triangle assumption is used. -/
theorem ranked_compactness [∀ s t, Finite (A.Colour s t)]
    (rank : Sigma I → Nat) (hr : Function.Injective rank) (testRank : K → Nat)
    (C : K → FiniteCondition A I) (idx : ∀ s, J s → I s) (g : Assignment J X)
    (hf : FiniteFamily J) (hh : ∀ L : S → Type i, Relocates A L)
    (hsat : ∀ n, ∃ f : Assignment I X, FixesFrame idx g f ∧
      ∀ q, testRank q < n → (C q).test f) :
    ∃ f : Assignment I X, FixesFrame idx g f ∧ ∀ q, (C q).test f := by
  classical
  obtain ⟨frame, hframe⟩ := hf
  obtain ⟨b, hb⟩ := list_rank_bound (fun p : Sigma J => rank ⟨p.1, idx p.1 p.2⟩) frame
  have frameBound (s : S) (x : J s) : rank ⟨s, idx s x⟩ < b := hb ⟨s, x⟩ (hframe _)
  let T := system rank b testRank C idx g
  let : ∀ n, Finite (T.Node n) := fun n => by
    change Finite (Node rank b testRank C idx g n)
    have : Finite (Labels A (Stage rank (b+n))) := labels_finite A (stage_finite hr _)
    exact Finite.of_injective Subtype.val Subtype.val_injective
  have nonempty (n : Nat) : Nonempty (T.Node n) := by
    obtain ⟨f, hpin, htest⟩ := hsat n
    exact ⟨⟨stageDiagram A rank (b+n) f, f, hpin, htest, rfl⟩⟩
  obtain ⟨branch, hbranch⟩ := T.exists_branch nonempty
  let Good (n : Nat) (f : Assignment I X) : Prop :=
    FixesFrame idx g f ∧ stageDiagram A rank (b+n) f = (branch n).val
  have good_exists (n : Nat) : ∃ f, Good n f := by
    obtain ⟨f, hpin, _, hd⟩ := (branch n).property
    exact ⟨f, hpin, hd⟩
  have next (n : Nat) (f : Assignment I X) (hgood : Good n f) :
      ∃ f' : Assignment I X, Good (n+1) f' ∧
        ∀ s x, rank ⟨s, x⟩ < b+n → f' s x = f s x := by
    obtain ⟨z, hzpin, hzdiag⟩ := good_exists (n+1)
    have hlabels : stageDiagram A rank (b+n) z = stageDiagram A rank (b+n) f := by
      have h := congrArg Subtype.val (hbranch n (n+1) (Nat.le_succ n))
      change pullbackLabels (branch (n+1)).val (stageIncl (rank := rank) _) = (branch n).val at h
      rw [← hzdiag, ← hgood.2] at h
      exact h
    obtain ⟨a, ha⟩ := hh (Stage rank (b+n)) (stage_finite hr _)
      (fun s x => z s x.val) (fun s x => f s x.val)
      (fun s t x y => congrFun (congrFun (congrFun (congrFun hlabels s) t) x) y)
    let new : Assignment I X := fun s x => a.forward s (z s x)
    refine ⟨new, ⟨?_, ?_⟩, ?_⟩
    · intro s x
      exact (ha s ⟨idx s x, by have := frameBound s x; omega⟩).trans (hgood.1 s x)
    · rw [← hzdiag]
      funext s t x y
      exact a.preserves s t (z s x.val) (z t y.val)
    · intro s x hx
      exact ha s ⟨x, hx⟩
  let start : {f : Assignment I X // Good 0 f} :=
    ⟨Classical.choose (good_exists 0), Classical.choose_spec (good_exists 0)⟩
  let step (n : Nat) (f : {f : Assignment I X // Good n f}) : {f : Assignment I X // Good (n+1) f} :=
    ⟨Classical.choose (next n f.val f.property), (Classical.choose_spec (next n f.val f.property)).1⟩
  let seq : ∀ n, {f : Assignment I X // Good n f} := Nat.rec start step
  have step_eq (n : Nat) (s : S) (x : I s) (hx : rank ⟨s, x⟩ < b+n) :
      (seq (n+1)).val s x = (seq n).val s x :=
    (Classical.choose_spec (next n (seq n).val (seq n).property)).2 s x hx
  have later (n m : Nat) (h : n ≤ m) (s : S) (x : I s) (hx : rank ⟨s, x⟩ < b+n) :
      (seq m).val s x = (seq n).val s x := by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (step_eq m s x (by omega)).trans ih
  let limit : Assignment I X := fun s x => (seq (rank ⟨s,x⟩+1)).val s x
  have limit_eq (n : Nat) (s : S) (x : I s) (hx : rank ⟨s,x⟩ < b+n) :
      limit s x = (seq n).val s x := by
    dsimp only [limit]
    rcases Nat.le_total n (rank ⟨s,x⟩+1) with h | h
    · exact later n _ h s x hx
    · exact (later _ n h s x (by omega)).symm
  refine ⟨limit, fun s x => (seq (rank ⟨s,idx s x⟩+1)).property.1 s x, ?_⟩
  intro q
  obtain ⟨c, hc⟩ := list_rank_bound rank (C q).support
  let n := max c (testRank q+1)
  obtain ⟨f, _, hf, hd⟩ := (branch n).property
  apply (C q).invariant f limit _ (hf q (by dsimp [n]; omega))
  intro s t x y hx hy
  have hxn : rank ⟨s,x⟩ < b+n := by have := hc _ hx; dsimp [n]; omega
  have hyn : rank ⟨t,y⟩ < b+n := by have := hc _ hy; dsimp [n]; omega
  have hagree := hd.trans (seq n).property.2.symm
  have hxy := congrFun (congrFun (congrFun (congrFun hagree s) t) ⟨x,hxn⟩) ⟨y,hyn⟩
  rw [limit_eq n s x hxn, limit_eq n t y hyn]
  exact hxy

/-- Countable finite-diagram compactness over a prescribed finite real frame. -/
theorem finite_test_compactness [Countable (Sigma I)] [Countable K]
    [∀ s t, Finite (A.Colour s t)]
    (C : K → FiniteCondition A I) (idx : ∀ s, J s → I s) (g : Assignment J X)
    (hf : FiniteFamily J) (hh : ∀ L : S → Type i, ExtendsFiniteIsomorphisms A L)
    (hsat : ∀ qs : List K, ∃ f : Assignment I X, FixesFrame idx g f ∧ ∀ q ∈ qs, (C q).test f) :
    ∃ f : Assignment I X, FixesFrame idx g f ∧ ∀ q, (C q).test f := by
  classical
  obtain ⟨rank, hr⟩ := Countable.exists_injective_nat (Sigma I)
  obtain ⟨testRank, htr⟩ := Countable.exists_injective_nat K
  apply ranked_compactness rank hr testRank C idx g hf (fun _ => relocates_of_homogeneous hh)
  intro n
  have : Finite {q : K // testRank q < n} := Finite.of_injective
    (fun q : {q : K // testRank q < n} => (⟨testRank q.val, q.property⟩ : Fin n))
    (fun _ _ h => Subtype.ext (htr (congrArg Fin.val h)))
  let : Fintype {q : K // testRank q < n} := Fintype.ofFinite _
  let qs := (Finset.univ : Finset {q : K // testRank q < n}).toList.map Subtype.val
  obtain ⟨f, hp, hq⟩ := hsat qs
  exact ⟨f, hp, fun q hqn => hq q (List.mem_map.mpr ⟨⟨q,hqn⟩, by simp, rfl⟩)⟩

end Compactness
end NspFormalization
