import NspFormalization.ChildRestart

namespace NspFormalization.RowSearch

universe b d w

/-- The selected variables at a child step, their displays, the saved lists,
    and the protected conditions. Every remaining variable/constraint can be
    incorporated in the protected part of the full witness space. -/
structure ChildData (B : Type b) (D : Type d) (W : Type w) where
  vars : List B
  covers : ∀ x, x ∈ vars
  displays : List D
  display_covers : ∀ d, d ∈ displays
  display : B → D
  background : W → Prop
  source : B → B → W → Prop
  le : W → B → B → Prop
  le_refl : ∀ a x, le a x x
  le_trans : ∀ a x y z, le a x y → le a y z → le a x z
  le_total : ∀ a x y, le a x y ∨ le a y x
  sign : W → B → B → Ordering
  sign_weak : ∀ a x y, sign a x y ≠ .gt ↔ le a x y
  sign_tie : ∀ a x y, sign a x y = .eq ↔ le a x y ∧ le a y x

namespace ChildData
variable {B : Type b} {D : Type d} {W : Type w} (G : ChildData B D W)

/-- Blocks are represented by a retraction on the original variables.
    Representatives never leave their original display. -/
structure Partition where
  rep : B → B
  idem : ∀ x, rep (rep x) = rep x
  sameDisplay : ∀ x, G.display (rep x) = G.display x

def singleton : G.Partition := ⟨id,fun _ => rfl,fun _ => rfl⟩

variable [DecidableEq B] [DecidableEq D]

def active (p : G.Partition) (d : D) : List B :=
  G.vars.filter fun x => decide (G.display x = d ∧ p.rep x = x)

theorem mem_active (p : G.Partition) (d : D) (x : B) :
    x ∈ G.active p d ↔ G.display x = d ∧ p.rep x = x := by
  simp [active,G.covers]

def base (p : G.Partition) (a : W) : Prop := G.background a ∧
  (∀ x y, p.rep x = p.rep y → G.sign a x y = .eq) ∧
  ∀ x y, G.display x ≠ G.display y ∨ p.rep x = p.rep y → G.source x y a

def full (p : G.Partition) (a : W) : Prop := G.background a ∧
  (∀ x y, p.rep x = p.rep y → G.sign a x y = .eq) ∧ ∀ x y, G.source x y a

def rowList (p : G.Partition) (x y : B) (a : W) : Prop :=
  ∀ u v, (p.rep u = x ∧ p.rep v = y) ∨ (p.rep u = y ∧ p.rep v = x) → G.source u v a

omit [DecidableEq B] [DecidableEq D] in
theorem rowList_symm (p : G.Partition) (x y : B) (a : W) :
    G.rowList p x y a ↔ G.rowList p y x a := by
  unfold rowList
  constructor <;> intro h u v hu <;> exact h u v (Or.comm.mp hu)

def row (p : G.Partition) (d : D) (x : B) : Row B W where
  targets := drop x (G.active p d)
  base := G.base p
  rowList := G.rowList p x
  sign a y := G.sign a x y

def family (p : G.Partition) (d : D) : Family B W where
  active := G.active p d
  row := G.row p d
  full := G.full p
  le := G.le
  le_refl := G.le_refl
  le_trans := G.le_trans
  le_total := G.le_total
  targets_iff := fun x _ y => mem_drop x y _
  sign_weak := fun x a y => G.sign_weak a x y
  sign_tie := fun x a y => G.sign_tie a x y
  full_base := fun _ ha _ _ => ⟨ha.1,ha.2.1,fun x y _ => ha.2.2 x y⟩
  full_list := fun _ ha _ _ _ _ u v _ => ha.2.2 u v

def assembly (p : G.Partition) : Assembly D B W where
  displays := G.displays
  family := G.family p
  base := G.base p
  base_eq := fun _ _ _ _ => rfl
  lists_symm := fun _ _ x _ y _ a => G.rowList_symm p x y a

theorem assembly_full (p : G.Partition) (a : W) : (G.assembly p).Full a ↔ G.full p a := by
  constructor
  · intro h
    refine ⟨h.1.1,h.1.2.1,?_⟩
    intro u v
    by_cases hsame : G.display u = G.display v
    · by_cases hr : p.rep u = p.rep v
      · exact h.1.2.2 u v (Or.inr hr)
      · let d := G.display u
        have hu : p.rep u ∈ G.active p d := (G.mem_active p d _).mpr ⟨p.sameDisplay u,p.idem u⟩
        have hv : p.rep v ∈ G.active p d := (G.mem_active p d _).mpr ⟨(p.sameDisplay v).trans hsame.symm,p.idem v⟩
        exact h.2 d (G.display_covers d) (p.rep u) hu (p.rep v) hv hr u v (Or.inl ⟨rfl,rfl⟩)
    · exact h.1.2.2 u v (Or.inl hsame)
  · intro h
    exact ⟨⟨h.1,h.2.1,fun x y _ => h.2.2 x y⟩,fun _ _ _ _ _ _ _ u v _ => h.2.2 u v⟩

theorem scoped_ok (p : G.Partition) : (G.assembly p).Scoped :=
  fun _ _ a => (G.assembly_full p a).symm

omit [DecidableEq B] [DecidableEq D] in
theorem singleton_full (a : W) : G.full G.singleton a ↔ G.background a ∧ ∀ x y, G.source x y a := by
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · rintro ⟨hp,hs⟩
    refine ⟨hp,?_,hs⟩
    intro x y he
    change x = y at he
    subst y
    exact (G.sign_tie _ _ _).mpr ⟨G.le_refl _ _,G.le_refl _ _⟩

/-- Only legal, active representatives participate in a merge, even if a
    caller supplies a malformed list. The total transition always produces
    a retraction and preserves display membership. -/
def mergeCandidates (p : G.Partition) (d : D) (C : List B) : List B :=
  C.filter fun x => decide (G.display x = d ∧ p.rep x = x)

def redirect (p : G.Partition) (d : D) (C : List B) (x : B) : B :=
  match G.mergeCandidates p d C with
  | [] => x
  | r::rs => if x ∈ r::rs then r else x

theorem redirect_fixed (p : G.Partition) (d : D) (C : List B) (x : B) :
    p.rep x = x → p.rep (G.redirect p d C x) = G.redirect p d C x := by
  intro hx
  unfold redirect
  split
  · exact hx
  · rename_i r rs h
    split
    · have hr : r ∈ G.mergeCandidates p d C := by rw [h]; simp
      exact (of_decide_eq_true (List.mem_filter.mp hr).2).2
    · exact hx

theorem redirect_idem (p : G.Partition) (d : D) (C : List B) (x : B) :
    G.redirect p d C (G.redirect p d C x) = G.redirect p d C x := by
  unfold redirect
  split
  · rfl
  · rename_i r rs h
    by_cases hx : x ∈ r::rs <;> simp [hx]

theorem redirect_display (p : G.Partition) (d : D) (C : List B) (x : B) :
    G.display (G.redirect p d C x) = G.display x := by
  unfold redirect
  split
  · rfl
  · rename_i r rs h
    split
    · rename_i hx
      have hr : r ∈ G.mergeCandidates p d C := by rw [h]; simp
      have hx' : x ∈ G.mergeCandidates p d C := by rw [h]; exact hx
      exact (of_decide_eq_true (List.mem_filter.mp hr).2).1.trans
        (of_decide_eq_true (List.mem_filter.mp hx').2).1.symm
    · rfl

def merge (p : G.Partition) (d : D) (C : List B) : G.Partition where
  rep x := G.redirect p d C (p.rep x)
  idem x := by
    rw [G.redirect_fixed p d C _ (p.idem x),G.redirect_idem]
  sameDisplay x := (G.redirect_display p d C _).trans (p.sameDisplay x)

theorem merge_candidates_eq (p : G.Partition) (d : D) (C : List B) (hC : C ⊆ G.active p d) :
    G.mergeCandidates p d C = C := by
  apply List.filter_eq_self.mpr
  intro x hx
  exact decide_eq_true ((G.mem_active p d x).mp (hC hx))

theorem merged_eq_cases (p : G.Partition) (d : D) (C : List B) (x y : B)
    (he : (G.merge p d C).rep x = (G.merge p d C).rep y) :
    p.rep x = p.rep y ∨ (p.rep x ∈ C ∧ p.rep y ∈ C) := by
  change G.redirect p d C (p.rep x) = G.redirect p d C (p.rep y) at he
  unfold redirect at he
  split at he
  · exact Or.inl he
  · rename_i r rs hr
    by_cases hx : p.rep x ∈ r::rs <;> by_cases hy : p.rep y ∈ r::rs
    · exact Or.inr ⟨(List.mem_filter.mp (hr.symm ▸ hx)).1,(List.mem_filter.mp (hr.symm ▸ hy)).1⟩
    · simp [hx,hy] at he
      exact (hy (he ▸ List.mem_cons_self)).elim
    · simp [hx,hy] at he
      exact (hx (he.symm ▸ List.mem_cons_self)).elim
    · exact Or.inl (by simpa [hx,hy] using he)

omit [DecidableEq B] [DecidableEq D] in
theorem tie_trans (a : W) (x y z : B) (hxy : G.sign a x y = .eq) (hyz : G.sign a y z = .eq) :
    G.sign a x z = .eq := by
  obtain ⟨h₁,h₂⟩ := (G.sign_tie _ _ _).mp hxy
  obtain ⟨h₃,h₄⟩ := (G.sign_tie _ _ _).mp hyz
  exact (G.sign_tie _ _ _).mpr ⟨G.le_trans _ _ _ _ h₁ h₃,G.le_trans _ _ _ _ h₄ h₂⟩

omit [DecidableEq B] [DecidableEq D] in
theorem tie_symm (a : W) (x y : B) (h : G.sign a x y = .eq) : G.sign a y x = .eq := by
  exact (G.sign_tie _ _ _).mpr ((G.sign_tie _ _ _).mp h).symm

/-- The merger is sound for the *full* problem, not the current trial order. -/
theorem merge_full (p : G.Partition) (d : D) (C : List B)
    (hC : (G.assembly p).MergeCertificate d C) (a : W) :
    (G.assembly p).Full a ↔ (G.assembly (G.merge p d C)).Full a := by
  rw [G.assembly_full,G.assembly_full]
  constructor
  · intro h
    refine ⟨h.1,?_,h.2.2⟩
    intro x y he
    rcases G.merged_eq_cases p d C x y he with hsame | ⟨hx,hy⟩
    · exact h.2.1 x y hsame
    · have ht := hC.2.2 a ((G.assembly_full p a).mpr h) (p.rep x) hx (p.rep y) hy
      exact G.tie_trans a x (p.rep x) y (h.2.1 _ _ (p.idem x).symm)
        (G.tie_trans a (p.rep x) (p.rep y) y ht (h.2.1 _ _ (p.idem y)))
  · intro h
    refine ⟨h.1,?_,h.2.2⟩
    intro x y hxy
    exact h.2.1 x y (congrArg (G.redirect p d C) hxy)

/-- A new representative is also an old representative. -/
theorem merge_fixed_old (p : G.Partition) (d : D) (C : List B) (x : B)
    (h : (G.merge p d C).rep x = x) : p.rep x = x := by
  have h' := G.redirect_fixed p d C (p.rep x) (p.idem x)
  change G.redirect p d C (p.rep x) = x at h
  rw [h] at h'
  exact h'

theorem active_merge (p : G.Partition) (d e : D) (C : List B) :
    G.active (G.merge p d C) e = (G.active p e).filter fun x => decide ((G.merge p d C).rep x = x) := by
  unfold active
  rw [List.filter_filter]
  congr 1
  funext x
  by_cases hd : G.display x = e
  · by_cases hm : (G.merge p d C).rep x = x
    · simp [hd,hm,G.merge_fixed_old p d C x hm]
    · simp [hd,hm]
  · simp [hd]

theorem active_merge_le (p : G.Partition) (d e : D) (C : List B) :
    (G.active (G.merge p d C) e).length ≤ (G.active p e).length := by
  rw [G.active_merge]
  exact List.length_filter_le _ _

theorem active_merge_lt (p : G.Partition) (d : D) (C : List B)
    (hC : C ⊆ G.active p d) (hne : ∃ x ∈ C, ∃ y ∈ C, x ≠ y) :
    (G.active (G.merge p d C) d).length < (G.active p d).length := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hne
  have hc : C ≠ [] := by intro h; simp [h] at hx
  cases h : C with
  | nil => exact (hc h).elim
  | cons r rs =>
    have he : G.mergeCandidates p d C = r::rs := (G.merge_candidates_eq p d C hC).trans h
    have hz : ∃ z ∈ C, z ≠ r := by
      by_cases hxr : x = r
      · exact ⟨y,hy,fun hyr => hxy (hxr.trans hyr.symm)⟩
      · exact ⟨x,hx,hxr⟩
    obtain ⟨z,hz,hzr⟩ := hz
    have ha := hC hz
    have hfixed := ((G.mem_active p d z).mp ha).2
    have hnew : (G.merge p d C).rep z = r := by
      change G.redirect p d C (p.rep z) = r
      rw [hfixed]
      simp [redirect,he,h ▸ hz]
    rw [G.active_merge]
    apply lt_of_le_of_ne (List.length_filter_le _ _)
    intro hl
    have hf := List.length_filter_eq_length_iff.mp hl z ha
    exact hzr ((of_decide_eq_true hf).symm.trans (by simpa only [h] using hnew))

def size (p : G.Partition) : Nat := (G.assembly p).blockCount G.displays

theorem merge_size_lt (p : G.Partition) (d : D) (C : List B)
    (hC : (G.assembly p).MergeCertificate d C) : G.size (G.merge p d C) < G.size p := by
  have hlt := G.active_merge_lt p d C hC.1 hC.2.1
  have sum_le (ds : List D) : ((ds.map fun e => (G.active (G.merge p d C) e).length).sum) ≤
      ((ds.map fun e => (G.active p e).length).sum) := by
    induction ds with
    | nil => simp
    | cons e ds ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (G.active_merge_le p d e C) ih
  have sum_lt (ds : List D) (hd : d ∈ ds) : ((ds.map fun e => (G.active (G.merge p d C) e).length).sum) <
      ((ds.map fun e => (G.active p e).length).sum) := by
    induction ds with
    | nil => simp at hd
    | cons e ds ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp hd with h | h
      · subst e
        exact Nat.add_lt_add_of_lt_of_le hlt (sum_le ds)
      · exact Nat.add_lt_add_of_le_of_lt (G.active_merge_le p d e C) (ih h)
  exact sum_lt G.displays (G.display_covers d)

/-- The state transition and all its invariants are implemented, rather than
    assumed as an abstract merge contract. -/
def system : System G.Partition D B W where
  problem := G.assembly
  merge := G.merge

theorem merge_correct : G.system.MergeCorrect := by
  intro p d C _ hC
  exact ⟨G.merge_size_lt p d C hC,G.merge_full p d C hC⟩

theorem singleton_solve (baseOracle : System.BaseOracle G.Partition)
    (rows : System.RowOracles G.Partition D B) (hc : G.system.Contracts baseOracle rows) :
    (G.system.solve baseOracle rows G.singleton).answer = true ↔ ∃ a : W, G.background a ∧ ∀ x y, G.source x y a := by
  rw [G.system.solve_correct baseOracle rows hc G.merge_correct]
  exact ⟨fun ⟨a,ha⟩ => ⟨a,(G.singleton_full a).mp ((G.assembly_full _ a).mp ha)⟩,
    fun ⟨a,ha⟩ => ⟨a,(G.assembly_full _ a).mpr ((G.singleton_full a).mpr ha)⟩⟩

end ChildData
end NspFormalization.RowSearch
