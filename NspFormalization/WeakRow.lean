import NspFormalization.MinimalFailedTest

namespace NspFormalization.RowSearch

universe b w

/-- The witness space of one fixed global child partition and one original
    centre. Its source-list lookup never changes during temporary contractions. -/
structure Row (B : Type b) (W : Type w) where
  targets : List B
  base : W → Prop
  rowList : B → W → Prop
  sign : W → B → Ordering

namespace Row
variable {B : Type b} {W : Type w} (R : Row B W)

def Weak (a : W) : Prop := R.base a ∧ ∀ x ∈ R.targets, R.rowList x a ∧ R.sign a x ≠ .gt

def Test (C S : List B) (a : W) : Prop := R.base a ∧
  (∀ x ∈ C, R.rowList x a ∧ R.sign a x = .eq) ∧
  (∀ x ∈ S, R.rowList x a ∧ R.sign a x = .lt)

def Legal (C S : List B) : Prop := C ⊆ R.targets ∧ S ⊆ R.targets ∧ ∀ x ∈ S, x ∉ C

def Sat (C S : List B) : Prop := R.Legal C S ∧ ∃ a : W, R.Test C S a

def Forced (C : List B) : Prop := ∀ a : W, R.Weak a → ∀ x ∈ C, R.sign a x = .eq

def Certified (C : List B) : Prop := C ⊆ R.targets ∧ R.Forced C ∧
  ∃ a : W, R.Weak a ∧ ∀ x ∈ R.targets, R.sign a x = .eq ↔ x ∈ C

/-- Every legal strict query with an untested target can put that target
    strictly before the centre without changing the query's constraints. -/
def Placement : Prop := ∀ C S a, R.Legal C S → R.Test C S a →
  ∀ y ∈ R.targets, y ∉ C → y ∉ S → ∃ d : W, R.Test C S d ∧ R.sign d y = .gt

/-- The sign combination at the original centre. The two list guarantees
    distinguish common lists from a strict first input against the opposite
    strict sign in the second input. -/
def Combination : Prop := ∀ a d : W, R.base a → R.base d → ∃ z : W, R.base z ∧
  ∀ y ∈ R.targets,
    R.sign z y = (if R.sign a y = .eq then R.sign d y else R.sign a y) ∧
    ((R.rowList y a ∧ R.rowList y d) ∨
      (R.sign a y = .lt ∧ R.sign d y = .gt ∧ R.rowList y a) → R.rowList y z)

theorem sat_mono {C S T : List B} (h : S ⊆ T) (ht : R.Sat C T) : R.Sat C S := by
  obtain ⟨⟨hc,ht,hd⟩,a,hbase,hC,hT⟩ := ht
  exact ⟨⟨hc,fun _ hx => ht (h hx),fun _ hx => hd _ (h hx)⟩,a,hbase,hC,fun _ hx => hT _ (h hx)⟩

variable [DecidableEq B]

def pending (C : List B) : List B := R.targets.filter fun x => decide (x ∉ C)

theorem mem_pending (C : List B) (x : B) : x ∈ R.pending C ↔ x ∈ R.targets ∧ x ∉ C := by
  simp [pending,List.mem_filter]

theorem pending_legal (C : List B) (hc : C ⊆ R.targets) : R.Legal C (R.pending C) :=
  ⟨hc,fun x hx => ((R.mem_pending C x).mp hx).1,fun x hx => ((R.mem_pending C x).mp hx).2⟩

omit [DecidableEq B] in
theorem weak_test_empty (C : List B) (hc : C ⊆ R.targets) (hf : R.Forced C) {a : W} (ha : R.Weak a) :
    R.Sat C [] := by
  exact ⟨⟨hc,by simp,by simp⟩,a,ha.1,fun x hx => ⟨(ha.2 x (hc hx)).1,hf a ha x hx⟩,by simp⟩

theorem certified_of_pending (C : List B) (hf : R.Forced C) (h : R.Sat C (R.pending C)) : R.Certified C := by
  obtain ⟨⟨hc,_,_⟩,a,hbase,hC,hS⟩ := h
  refine ⟨hc,hf,a,⟨hbase,?_⟩,?_⟩
  · intro x hx
    by_cases h : x ∈ C
    · exact ⟨(hC x h).1,by rw [(hC x h).2]; decide⟩
    · have h' := hS x ((R.mem_pending C x).mpr ⟨hx,h⟩)
      exact ⟨h'.1,by rw [h'.2]; decide⟩
  · intro x hx
    constructor
    · intro he
      by_contra hn
      have h' := (hS x ((R.mem_pending C x).mpr ⟨hx,hn⟩)).2
      rw [he] at h'
      contradiction
    · exact fun h => (hC x h).2

/-- Every member of a minimally failed strict test is a forced tie in the
    weak query. This derives the contraction rule from placement and the
    exact two sign/list guarantees, rather than assuming it. -/
theorem minimal_forces_ties (place : R.Placement) (combine : R.Combination)
    (C S : List B) (hl : R.Legal C S) (hf : R.Forced C) (hfail : ¬ R.Sat C S)
    (hmin : ∀ y ∈ S, R.Sat C (drop y S)) : R.Forced S := by
  intro a ha y hy
  by_contra hne
  have hylt : R.sign a y = .lt := by
    have hng := (ha.2 y (hl.2.1 hy)).2
    cases h : R.sign a y <;> simp_all
  obtain ⟨hlegal,d,hd⟩ := hmin y hy
  obtain ⟨d',hd',hgt⟩ := place C (drop y S) d hlegal hd y (hl.2.1 hy) (hl.2.2 y hy)
    (fun h => ((mem_drop y y S).mp h).2 rfl)
  obtain ⟨z,hz,hcombine⟩ := combine a d' ha.1 hd'.1
  apply hfail
  refine ⟨hl,z,hz,?_,?_⟩
  · intro x hx
    have h := hcombine x (hl.1 hx)
    refine ⟨h.2 (Or.inl ⟨(ha.2 x (hl.1 hx)).1,(hd'.2.1 x hx).1⟩),?_⟩
    rw [h.1,hf a ha x hx]
    exact (hd'.2.1 x hx).2
  · intro x hx
    have h := hcombine x (hl.2.1 hx)
    by_cases he : x = y
    · subst x
      refine ⟨h.2 (Or.inr ⟨hylt,hgt,(ha.2 y (hl.2.1 hy)).1⟩),?_⟩
      rw [h.1,hylt]
      rfl
    · have hdlt := hd'.2.2 x ((mem_drop y x S).mpr ⟨hx,he⟩)
      refine ⟨h.2 (Or.inl ⟨(ha.2 x (hl.2.1 hx)).1,hdlt.1⟩),?_⟩
      have hn := (ha.2 x (hl.2.1 hx)).2
      rw [h.1]
      cases hs : R.sign a x <;> simp_all

end Row
end NspFormalization.RowSearch
