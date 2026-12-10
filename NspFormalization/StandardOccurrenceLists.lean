import NspFormalization.StandardPrefixCopyScheme
import NspFormalization.StandardIndexedCertificate

namespace NspFormalization.StandardOccurrenceLists

open StandardIndexEncoding StandardIndexedCertificate

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable (F : Input A)

/-- The actual binary constraints have endpoints in the native finite
    occurrence family. No value is needed for an absent variable. -/
def binary (s t : S) (L : A.Colour s t → Bool) (a b : Name)
    (h : (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A) ∈ F) : BinaryConstraint A (Var F) where
  s := s
  t := t
  left := varOf F s a (left_mem h)
  right := varOf F t b (right_mem h)
  allowed := fun z => L z = true

def one (p : {c // c ∈ F}) : Option (BinaryConstraint A (Var F)) :=
  match p with
  | ⟨⟨.inr ⟨s,t,L⟩,[a,b]⟩,h⟩ => some (binary F s t L a b h)
  | _ => none

def lists : List (BinaryConstraint A (Var F)) := F.attach.filterMap (one F)

theorem binary_mem (s t : S) (L : A.Colour s t → Bool) (a b : Name)
    (h : (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A) ∈ F) : binary F s t L a b h ∈ lists F := by
  apply List.mem_filterMap.mpr
  exact ⟨⟨_,h⟩,List.mem_attach _ _,rfl⟩

theorem mem_lists (c : BinaryConstraint A (Var F)) (hc : c ∈ lists F) :
    ∃ s t L a b, ∃ h : (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A) ∈ F, c = binary F s t L a b h := by
  obtain ⟨⟨⟨r,l⟩,h⟩,_,he⟩ := List.mem_filterMap.mp hc
  cases r with
  | inl s => simp [one] at he
  | inr r =>
    rcases r with ⟨s,t,L⟩
    cases l with
    | nil => simp [one] at he
    | cons a l =>
      cases l with
      | nil => simp [one] at he
      | cons b l =>
        cases l with
        | nil => exact ⟨s,t,L,a,b,h,Option.some.inj he |>.symm⟩
        | cons z l => simp [one] at he

theorem lists_iff (g : Assignment (Var F) X) :
    (∀ c ∈ lists F, c.Holds g) ↔
    ∀ s t L a b (h : (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : InConstraint A) ∈ F),
      L (A.colour s t (g s (varOf F s a (left_mem h))) (g t (varOf F t b (right_mem h)))) = true := by
  constructor
  · intro h s t L a b he
    exact h _ (binary_mem F s t L a b he)
  · intro h c hc
    obtain ⟨s,t,L,a,b,he,rfl⟩ := mem_lists F c hc
    exact h s t L a b he

section Reindex
variable {W : S → Type v} (e : ∀ s, Var F s ≃ W s)

def reindex (c : BinaryConstraint A (Var F)) : BinaryConstraint A W where
  s := c.s
  t := c.t
  left := e c.s c.left
  right := e c.t c.right
  allowed := c.allowed

def pull (g : Assignment W X) : Assignment (Var F) X := fun s x => g s (e s x)

def push (g : Assignment (Var F) X) : Assignment W X := fun s x => g s ((e s).symm x)

@[simp] theorem pull_push (g : Assignment (Var F) X) : pull F e (push F e g) = g := by
  funext s x
  simp [pull,push]

@[simp] theorem push_pull (g : Assignment W X) : push F e (pull F e g) = g := by
  funext s x
  simp [pull,push]

theorem holds_reindex (g : Assignment W X) (c : BinaryConstraint A (Var F)) :
    (reindex F e c).Holds g ↔ c.Holds (pull F e g) := Iff.rfl

theorem lists_reindex (g : Assignment W X) :
    (∀ c ∈ (lists F).map (reindex F e), c.Holds g) ↔ ∀ c ∈ lists F, c.Holds (pull F e g) := by
  constructor
  · intro h c hc
    exact (holds_reindex F e g c).mp (h _ (List.mem_map_of_mem hc))
  · intro h c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    exact (holds_reindex F e g b).mpr (h b hb)

end Reindex

section CopiedGrouping
open ActualCutForest HierarchicalProjectionReadout Cslib.Complexity
open StandardHierarchyPrefix StandardPrefixCopyScheme
open SafeBandProjectedAge (Scheme Copy copyLabels Grouped Lift groupAssign)

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) {d : Nat} (ls : Fin d → Level (A := A))

abbrev G := Grouped (scheme H ls F) (Vars H ls F)

noncomputable def group {s : S} (x : Var F s) : G F H ls s :=
  ⟨(copied H ls F s x.down.val x.down.property).2,
    occurrence H ls F s x.down.val x.down.property⟩

def ungroup {s : S} (x : G F H ls s) : Var F s :=
  varOf F s (name H ls x.2) (name_mem H ls x.2)

theorem group_ext {s : S} (x y : G F H ls s)
    (he : name H ls x.2 = name H ls y.2) : x = y := by
  rcases x with ⟨i,u⟩
  rcases y with ⟨j,w⟩
  change u.down.val = w.down.val at he
  have hij : i = j := by
    apply (annotationEquiv F).symm.injective
    apply Subtype.ext
    exact u.down.property.2.symm.trans ((congrArg Prod.snd he).trans w.down.property.2)
  subst j
  exact congrArg (Sigma.mk i) (ULift.down_injective (Subtype.ext he))

@[simp] theorem ungroup_group {s : S} (x : Var F s) : ungroup F H ls (group F H ls x) = x := by
  rcases x with ⟨⟨a,ha⟩⟩
  rfl

@[simp] theorem group_ungroup {s : S} (x : G F H ls s) : group F H ls (ungroup F H ls x) = x := by
  apply group_ext F H ls
  rfl

noncomputable def grouping (s : S) : Var F s ≃ G F H ls s where
  toFun := group F H ls
  invFun := ungroup F H ls
  left_inv := ungroup_group F H ls
  right_inv := group_ungroup F H ls

noncomputable def flatten (p : Sigma (Var F)) : Sigma (Vars H ls F) :=
  let q := group F H ls p.2
  ⟨⟨p.1,q.1⟩,q.2⟩

theorem flatten_surjective : Function.Surjective (flatten F H ls) := by
  rintro ⟨⟨s,b⟩,x⟩
  refine ⟨⟨s,ungroup F H ls ⟨b,x⟩⟩,?_⟩
  exact congrArg (fun q : G F H ls s => (⟨⟨s,q.1⟩,q.2⟩ : Sigma (Vars H ls F)))
    (group_ungroup F H ls ⟨b,x⟩)

theorem vars_finite : FiniteFamily (Vars H ls F) := by
  obtain ⟨E,cover⟩ := var_finite F
  refine ⟨E.map (flatten F H ls),?_⟩
  intro x
  obtain ⟨p,rfl⟩ := flatten_surjective F H ls x
  exact List.mem_map_of_mem (cover p)

noncomputable def copiedLists : List (BinaryConstraint A (G F H ls)) :=
  (lists F).map (reindex F (grouping F H ls))

noncomputable def fromLift (f : Lift (X := X) (scheme H ls F) (Vars H ls F)) : Assignment (Var F) X :=
  pull F (grouping F H ls) (groupAssign (scheme H ls F) f)

def toLift (g : Assignment (Var F) X) : Lift (X := X) (scheme H ls F) (Vars H ls F) :=
  fun c x => g c.1 (ungroup F H ls ⟨c.2,x⟩)

@[simp] theorem from_to (g : Assignment (Var F) X) : fromLift F H ls (toLift F H ls g) = g := by
  exact pull_push F (grouping F H ls) g

@[simp] theorem to_from (f : Lift (X := X) (scheme H ls F) (Vars H ls F)) :
    toLift F H ls (fromLift F H ls f) = f := by
  funext c x
  rcases c with ⟨s,b⟩
  exact congrFun (congrFun (push_pull F (grouping F H ls) (groupAssign (scheme H ls F) f)) s) ⟨b,x⟩

theorem read_group (f : Lift (X := X) (scheme H ls F) (Vars H ls F))
    (c : Copy (scheme H ls F)) (x : Vars H ls F c) :
    fromLift F H ls f c.1 (ungroup F H ls ⟨c.2,x⟩) = f c x := by
  exact congrFun (congrFun (to_from F H ls f) c) x


section Witness
variable (hinj : Function.Injective ls)
include hinj

/-- The selected projection imposes exactly the native all-pairs mask and
    every binary list, with no total-assignment/default-point hypothesis. -/
theorem witness_iff (f : Lift (X := X) (scheme H ls F) (Vars H ls F)) :
    PrefixProjectedAge.FineWitness (Selected H ls) (scheme H ls F) (copiedLists F H ls) f ↔
    (∀ s t (x : Var F s) (y : Var F t),
      mask H ls s t (compareIndices d x.down.val.2 y.down.val.2)
        (A.colour s t (fromLift F H ls f s x) (fromLift F H ls f t y))) ∧
    (∀ c ∈ lists F, c.Holds (fromLift F H ls f)) := by
  constructor
  · rintro ⟨he,hn,hl⟩
    refine ⟨?_,(lists_reindex F (grouping F H ls) (groupAssign (scheme H ls F) f)).mp hl⟩
    intro s t x y
    let a := group F H ls x
    let b := group F H ls y
    exact (mask_iff_copy H ls hinj F ⟨s,a.1⟩ ⟨t,b.1⟩ a.2 b.2 (f ⟨s,a.1⟩ a.2) (f ⟨t,b.1⟩ b.2)).mpr
      ⟨he _ _ _ _,he _ _ _ _,hn _ _ _ _⟩
  · rintro ⟨hm,hl⟩
    have hp (c e : Copy (scheme H ls F)) (x : Vars H ls F c) (y : Vars H ls F e) := by
      have h := hm c.1 e.1 (ungroup F H ls ⟨c.2,x⟩) (ungroup F H ls ⟨e.2,y⟩)
      rw [read_group F H ls f c x,read_group F H ls f e y] at h
      exact (mask_iff_copy H ls hinj F c e x y (f c x) (f e y)).mp h
    exact ⟨fun c e x y => (hp c e x y).1,fun c e x y => (hp c e x y).2.2,
      (lists_reindex F (grouping F H ls) (groupAssign (scheme H ls F) f)).mpr hl⟩

theorem fineSat_iff : FineSat (mask H ls) F ↔
    ∃ f : Lift (X := X) (scheme H ls F) (Vars H ls F),
      PrefixProjectedAge.FineWitness (Selected H ls) (scheme H ls F) (copiedLists F H ls) f := by
  constructor
  · rintro ⟨g,hm,hl⟩
    refine ⟨toLift F H ls g,(witness_iff F H ls hinj _).mpr ?_⟩
    rw [from_to]
    exact ⟨hm,(lists_iff F g).mpr hl⟩
  · rintro ⟨f,hf⟩
    obtain ⟨hm,hl⟩ := (witness_iff F H ls hinj f).mp hf
    exact ⟨fromLift F H ls f,hm,(lists_iff F _).mp hl⟩

end Witness

end CopiedGrouping

end NspFormalization.StandardOccurrenceLists
