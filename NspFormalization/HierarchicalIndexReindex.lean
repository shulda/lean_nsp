import NspFormalization.HierarchicalIndexTable

namespace NspFormalization.HierarchicalIndexReindex

open HierarchicalProjectionReadout HierarchicalCopiedAge SafeBandProjectedAge HierarchicalProjectionMatch
open BinaryExtraction Cslib.Complexity PairTerms
open AgeExtensionSchedule
open HierarchicalIndexTable (IndexLaws RawIndexOp RawPlaceOp PlaceLaws CopyLaws RawCopyOp)
open FineTableWNUBridge (tuple3)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)

/-- Use a fixed small type of index coordinates, even when the hierarchy's
    rank type lives in a larger universe. -/
theorem exists_coordinates [Finite H.Rank] : ∃ d : Nat, Nonempty (Fin d ≃ H.Rank) := by
  classical
  let : Fintype H.Rank := Fintype.ofFinite _
  exact ⟨Fintype.card H.Rank,⟨(Fintype.equivFin H.Rank).symm⟩⟩

variable {d : Nat} (e : Fin d ≃ H.Rank)

abbrev Pattern (d : Nat) := Fin d → Ordering
abbrev PairSort (S : Type) (d : Nat) := S × S × Pattern d

def liftPattern (p : Pattern d) : HierarchicalIndexTable.Pattern H.Rank := p ∘ e.symm

def lowerPattern (p : HierarchicalIndexTable.Pattern H.Rank) : Pattern d := p ∘ e

@[simp] theorem lift_lower (p : HierarchicalIndexTable.Pattern H.Rank) :
    liftPattern H e (lowerPattern H e p) = p := by
  funext k; simp [liftPattern,lowerPattern]

@[simp] theorem lower_lift (p : Pattern d) :
    lowerPattern H e (liftPattern H e p) = p := by
  funext k; simp [liftPattern,lowerPattern]

def compare (a b : Fin d → Nat) : Pattern d := fun k => HierarchicalIndexTable.cmp (a k) (b k)

@[simp] theorem lift_compare (a b : Fin d → Nat) :
    liftPattern H e (compare a b) = fun k => HierarchicalIndexTable.cmp (a (e.symm k)) (b (e.symm k)) := rfl

@[simp] theorem lift_swap (p : Pattern d) :
    liftPattern H e (fun k => (p k).swap) = fun k => (liftPattern H e p k).swap := rfl

@[simp] theorem compare_swap (a b : Fin d → Nat) : compare b a = fun k => (compare a b k).swap := by
  funext k; exact HierarchicalIndexTable.cmp_swap _ _

abbrev Colour (p : PairSort S d) := HierarchicalIndexTable.Colour H p.1 p.2.1 (liftPattern H e p.2.2)

/-- This predicate is on actual fine colours, not the entire formal palette. -/
def mask (s t : S) (p : Pattern d) (c : A.Colour s t) : Prop :=
  HierarchicalIndexTable.Allowed H s t (liftPattern H e p) c

theorem mask_iff {s t : S} {p : Pattern d} (x : X s) (y : X t) :
    mask H e s t p (A.colour s t x y) ↔ HierarchicalIndexTable.Fits H (liftPattern H e p) x y := by
  constructor
  · rintro ⟨a,b,he,hf⟩
    exact (HierarchicalIndexTable.fits_fine H he).mp hf
  · intro hf; exact ⟨x,y,rfl,hf⟩

theorem mask_realized {s t : S} {p : Pattern d} {c : A.Colour s t}
    (h : mask H e s t p c) : ∃ x : X s, ∃ y : X t, A.colour s t x y = c := by
  obtain ⟨x,y,he,_⟩ := h
  exact ⟨x,y,he⟩

/-- Relabel the sorted operation without any independent choice of operations
    on different sorts. -/
noncomputable def op {f : RawIndexOp H} (hf : IndexLaws H f) : Op3 (Colour H e) :=
  fun p => HierarchicalIndexTable.indexOp H hf (p.1,p.2.1,liftPattern H e p.2.2)

theorem op_conservative {f : RawIndexOp H} (hf : IndexLaws H f) : Conservative (op H e hf) := by
  intro p
  exact HierarchicalIndexTable.indexOp_conservative H hf (p.1,p.2.1,liftPattern H e p.2.2)

theorem op_wnu {f : RawIndexOp H} (hf : IndexLaws H f) : WNU (op H e hf) := by
  intro p
  exact HierarchicalIndexTable.indexOp_wnu H hf (p.1,p.2.1,liftPattern H e p.2.2)

theorem op_reverse {f : RawIndexOp H} (hf : IndexLaws H f) (s t : S) (p : Pattern d)
    (x : Fin 3 → Colour H e (s,t,p)) (y : Fin 3 → Colour H e (t,s,fun k => (p k).swap))
    (h : ∀ i, (y i).val = A.converse s t (x i).val) :
    (op H e hf (t,s,fun k => (p k).swap) (y 0) (y 1) (y 2)).val =
      A.converse s t (op H e hf (s,t,p) (x 0) (x 1) (x 2)).val := by
  apply hf.reverse s t (liftPattern H e p)
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · exact ⟨(x 0).property,(y 0).property,h 0⟩
  · exact ⟨(x 1).property,(y 1).property,h 1⟩
  · exact ⟨(x 2).property,(y 2).property,h 2⟩

theorem op_triangle {f : RawIndexOp H} (hf : IndexLaws H f) (s t u : S) (a b c : Fin d → Nat)
    (x : Fin 3 → Colour H e (s,t,compare a b))
    (y : Fin 3 → Colour H e (t,u,compare b c))
    (z : Fin 3 → Colour H e (s,u,compare a c))
    (h : ∀ i, Triangle A s t u (x i).val (y i).val (z i).val) :
    Triangle A s t u (op H e hf (s,t,compare a b) (x 0) (x 1) (x 2)).val
      (op H e hf (t,u,compare b c) (y 0) (y 1) (y 2)).val
      (op H e hf (s,u,compare a c) (z 0) (z 1) (z 2)).val := by
  apply hf.triangle s t u (a ∘ e.symm) (b ∘ e.symm) (c ∘ e.symm)
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · exact ⟨(x 0).property,(y 0).property,(z 0).property,h 0⟩
  · exact ⟨(x 1).property,(y 1).property,(z 1).property,h 1⟩
  · exact ⟨(x 2).property,(y 2).property,(z 2).property,h 2⟩

/-- Add one harmless default element so the total certificate domain is
    inhabited even when all original colour fibres are empty. -/
abbrev Fibre : Option (PairSort S d) → Type
  | none => Unit
  | some p => Colour H e p

abbrev Tagged := Sigma (Fibre H e)

def tag (p : PairSort S d) (a : Colour H e p) : Tagged H e := ⟨some p,a⟩

def dummy : Tagged H e := ⟨none,()⟩
instance : Inhabited (Tagged H e) := ⟨dummy H e⟩

instance : Finite (Tagged H e) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let (s t : S) : Fintype (A.Colour s t) := Fintype.ofFinite _
  let (p : Option (PairSort S d)) : Fintype (Fibre H e p) := by
    cases p with
    | none => exact inferInstanceAs (Fintype Unit)
    | some p => exact Fintype.ofFinite _
  exact Finite.of_fintype _

noncomputable def withDummy (f : Op3 (Colour H e)) : Op3 (Fibre H e)
  | none => fun _ _ _ => ()
  | some p => f p

theorem withDummy_conservative {f : Op3 (Colour H e)} (hf : Conservative f) : Conservative (withDummy H e f) := by
  intro p a b c
  cases p with
  | none => cases a; exact Or.inl rfl
  | some p => exact hf p a b c

theorem withDummy_wnu {f : Op3 (Colour H e)} (hf : WNU f) : WNU (withDummy H e f) := by
  intro p a b
  cases p with
  | none => cases a; cases b; exact ⟨rfl,rfl,rfl⟩
  | some p => exact hf p a b

noncomputable def taggedOp {f : RawIndexOp H} (hf : IndexLaws H f) :
    Tagged H e → Tagged H e → Tagged H e → Tagged H e :=
  StandardLeafTable.extend (withDummy H e (op H e hf))

@[simp] theorem taggedOp_tag {f : RawIndexOp H} (hf : IndexLaws H f) (p : PairSort S d)
    (a b c : Colour H e p) :
    taggedOp H e hf (tag H e p a) (tag H e p b) (tag H e p c) = tag H e p (op H e hf p a b c) := by
  simp [taggedOp,tag,withDummy]

theorem taggedOp_conservative {f : RawIndexOp H} (hf : IndexLaws H f) (a b c : Tagged H e) :
    taggedOp H e hf a b c = a ∨ taggedOp H e hf a b c = b ∨ taggedOp H e hf a b c = c :=
  StandardLeafTable.extend_conservative (withDummy_conservative H e (op_conservative H e hf)) a b c

theorem taggedOp_wnu {f : RawIndexOp H} (hf : IndexLaws H f) : StandardLeafTable.WNU3 (taggedOp H e hf) :=
  StandardLeafTable.extend_wnu (withDummy_wnu H e (op_wnu H e hf))

/-- Relations on the total domain read their colour tags explicitly. -/
def Reverse (s t : S) (p : Pattern d) (x y : Tagged H e) : Prop :=
  ∃ a : Colour H e (s,t,p), ∃ b : Colour H e (t,s,fun k => (p k).swap),
    x = tag H e (s,t,p) a ∧ y = tag H e (t,s,fun k => (p k).swap) b ∧
      b.val = A.converse s t a.val

def Tri (s t u : S) (p q r : Pattern d) (x y z : Tagged H e) : Prop :=
  (∃ a b c : Fin d → Nat, compare a b = p ∧ compare b c = q ∧ compare a c = r) ∧
  ∃ a : Colour H e (s,t,p), ∃ b : Colour H e (t,u,q), ∃ c : Colour H e (s,u,r),
    x = tag H e (s,t,p) a ∧ y = tag H e (t,u,q) b ∧ z = tag H e (s,u,r) c ∧
      Triangle A s t u a.val b.val c.val

theorem taggedOp_unary {f : RawIndexOp H} (hf : IndexLaws H f) (L : Tagged H e → Prop)
    (x : Fin 3 → Tagged H e) (h : ∀ i, L (x i)) : L (taggedOp H e hf (x 0) (x 1) (x 2)) := by
  rcases taggedOp_conservative H e hf (x 0) (x 1) (x 2) with he | he | he
  · rw [he]; exact h 0
  · rw [he]; exact h 1
  · rw [he]; exact h 2

theorem taggedOp_reverse {f : RawIndexOp H} (hf : IndexLaws H f) (s t : S) (p : Pattern d)
    (x y : Fin 3 → Tagged H e) (h : ∀ i, Reverse H e s t p (x i) (y i)) :
    Reverse H e s t p (taggedOp H e hf (x 0) (x 1) (x 2)) (taggedOp H e hf (y 0) (y 1) (y 2)) := by
  classical
  choose a b ha hb he using h
  refine ⟨op H e hf (s,t,p) (a 0) (a 1) (a 2),
    op H e hf (t,s,fun k => (p k).swap) (b 0) (b 1) (b 2),?_,?_,op_reverse H e hf s t p a b he⟩
  · simp only [ha,taggedOp_tag]
  · simp only [hb,taggedOp_tag]

theorem taggedOp_triangle {f : RawIndexOp H} (hf : IndexLaws H f) (s t u : S) (p q r : Pattern d)
    (x y z : Fin 3 → Tagged H e) (h : ∀ i, Tri H e s t u p q r (x i) (y i) (z i)) :
    Tri H e s t u p q r (taggedOp H e hf (x 0) (x 1) (x 2))
      (taggedOp H e hf (y 0) (y 1) (y 2)) (taggedOp H e hf (z 0) (z 1) (z 2)) := by
  classical
  obtain ⟨l,m,n,hl,hm,hn⟩ := (h 0).1
  subst p; subst q; subst r
  refine ⟨⟨l,m,n,rfl,rfl,rfl⟩,?_⟩
  choose a b c ha hb hc he using fun i => (h i).2
  refine ⟨op H e hf (s,t,compare l m) (a 0) (a 1) (a 2),
    op H e hf (t,u,compare m n) (b 0) (b 1) (b 2),
    op H e hf (s,u,compare l n) (c 0) (c 1) (c 2),?_,?_,?_,op_triangle H e hf s t u l m n a b c he⟩
  · simp only [ha,taggedOp_tag]
  · simp only [hb,taggedOp_tag]
  · simp only [hc,taggedOp_tag]

/-- The actual native copies supply the raw operation with all comparison
    laws, not just an unrelated operation on a finite set. -/
theorem native_indexLaws [Finite H.Rank]
    (available : ∀ n : H.Rank → Nat, (∀ k, 3 ≤ n k) →
      ∃ N : Model.{0,v,0} (copyLanguage (nativeScheme H n) A),
        ExactAge H (nativeScheme H n) N ∧
          ∃ f : RawCopyOp (A := A) H (nativeScheme H n), CopyLaws H N f) :
    ∃ f : RawIndexOp H, IndexLaws H f := by
  apply HierarchicalIndexTable.extract H
  intro n hn
  obtain ⟨N,ha,f,hf⟩ := available n hn
  let positive : ∀ k, 0 < n k := fun k => by have := hn k; omega
  exact ⟨_,HierarchicalIndexTable.place_laws H positive N ha hf⟩

end NspFormalization.HierarchicalIndexReindex
