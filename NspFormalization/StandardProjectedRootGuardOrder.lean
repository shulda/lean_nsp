import NspFormalization.StandardProjectedGuardOrder

namespace NspFormalization.StandardProjectedRootGuardOrder

open AgeExtensionSchedule HierarchicalProjectionReadout SafeBandCorrespondence
open StandardHierarchyPrefix StandardNativeRowReadout StandardNativeRowDisplayAlign
open HierarchicalCopiedAge ProjectedOwnerReadout PrefixProjectedAge
open StandardProjectedGuardMotion StandardProjectedGuardCorners StandardProjectedGuardOrder
open ProjectedGuardObstruction OrderPlacement OrderPlacement.LocalOrder Cslib.Complexity
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Lift)

attribute [local instance] Atlas.order

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}

variable (H : Hierarchy hom normal nonhard) {n : Nat} (ls : Fin n → Level (A := A))
variable (hb : ∀ i, Before (ls i) none)
variable {bands : (restrict H (fun q => ∃ i, ls i = q)).Rank → Nat} (P : Scheme S bands)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable (ha : ExactAge (restrict H (fun q => ∃ i, ls i = q)) P M)
variable (k : Component H none) (c : Copy P)

local notation "R" => restrict H (fun q => ∃ i, ls i = q)
local notation "B" => orderedAtlas H none

include hb in
private theorem no_prefix_rank (r : (R).Rank) : False := by
  obtain ⟨i,hi⟩ := rankIn_kept H (fun q => ∃ i, ls i = q) r
  have h := hb i
  cases he : ls i <;> rw [he] at h <;> exact h

/-- At the root, the parent-equality list accepts every colour. The strict
    list still reads the actual current component. -/
def parentOrder : ParentOrder M.palette c Unit where
  parent _ := ()
  sameList _ := True
  same_iff _ _ := ⟨fun _ => rfl,fun _ => trivial⟩
  lessList := lessList H none ls P M k c c
  less_parent _ _ _ := rfl
  irrefl x := projected_less_irrefl H none ls hb P M ha k ⟨c,x⟩
  trans x y z := projected_less_trans H none ls hb P M ha k (u := ⟨c,x⟩) (v' := ⟨c,y⟩) (w := ⟨c,z⟩)

local notation "D" => parentOrder H ls hb P M ha k c

/-- The empty prefix permits a single real extension by three reference
    points above all fixed terminals in the selected root chart. -/
theorem reference_triple_after
    (homM : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette F)
    (cs : c.1 = StandardNativeDisplayUniformOrientation.refSort H none k)
    (L : List (Sigma M.Point)) :
    ∃ x y z : M.Point c, (D).Less x y ∧ (D).Less y z ∧
      ∀ u ∈ L, ∀ w : M.Point c, (w = x ∨ w = y ∨ w = z) →
        Together H none ls P M k u ⟨c,w⟩ → Less H none ls P M k u ⟨c,w⟩ := by
  classical
  let E := Frame R P M L
  let term : Assignment E M.Point := fun _ x => x.val
  have hE : FiniteFamily E := frame_finite R P M L
  obtain ⟨f,_,_,hf⟩ := lift_assignment R P M ha hE term
  let q : Parent H none := ⟨()⟩
  let G := chartData H none k q
  let : LinearOrder ((B).Value k q) := (B).order k q
  let : NoMinOrder ((B).Value k q) := G.noMin
  let : NoMaxOrder ((B).Value k q) := G.noMax
  let : Nonempty ((B).Value k q) := G.nonempty
  let C := (B).chart k q
  have hdense : ∀ a b, a < b → ∃ x : X c.1, C.Domain c.1 x ∧ a < C.value c.1 x ∧ C.value c.1 x < b :=
    cs.symm ▸ (StandardNativeDisplayUniformOrientation.geometry H none k q).dense
  let ref := C.reference c.1 hdense
  let read (u : Sigma E) := C.value u.1.1 (f u.1 u.2)
  have hlisted := hE
  obtain ⟨slots,hslots⟩ := hlisted
  obtain ⟨_,top,_,hmax⟩ := SafeBandIntervals.envelope_list (slots.map read)
  obtain ⟨x,hx⟩ := ref.point_above top
  obtain ⟨y,hxy⟩ := ref.point_above (ref.val x)
  obtain ⟨z,hyz⟩ := ref.point_above (ref.val y)
  let row (i : Fin 3) : ref.Point := if i = 0 then x else if i = 1 then y else z
  have habove (i : Fin 3) : top < ref.val (row i) := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · exact hx
    · exact hx.trans hxy
    · exact hx.trans (hxy.trans hyz)
  let W := BooleanCode.Copies (RefSlot.{0,v} c) 3
  have hW : FiniteFamily W := BooleanCode.copies_finite (refSlot_finite c) 3
  let F : Lift (X := X) P (fun e => E e ⊕ W e) := fun e =>
    Sum.elim (f e) (fun i => unaryAssignment (X := fun e : Copy P => X e.1) (row i.1).val e i.2)
  have hGood : Valid R P F ∧ Maximal R P F :=
    (good_iff R P F).mpr fun _ _ _ _ =>
      ⟨fun r _ _ => (no_prefix_rank H ls hb r).elim,fun r _ => (no_prefix_rank H ls hb r).elim⟩
  obtain ⟨g,hg,hread⟩ := realize_over_terminals H (fun q => ∃ i, ls i = q) P M ha homM hE hW F
    hGood.1 hGood.2 term hf
  let slot (i : Fin 3) : E c ⊕ W c := .inr (i,⟨⟨rfl⟩⟩)
  let point (i : Fin 3) := g c (slot i)
  have hFixed (u : Sigma M.Point) (hu : u ∈ L) (i : Fin 3)
      (ht : Together H none ls P M k u ⟨c,point i⟩) : Less H none ls P M k u ⟨c,point i⟩ := by
    let a : E u.1 := ⟨u.2,hu⟩
    have he := (hread u.1 c (.inl a) (slot i)).symm
    rw [hg u.1 a] at he
    have hh := (together_lift_iff H none ls P M hb k (u := u) (v := ⟨c,point i⟩) he).mp ht
    obtain ⟨r,hu',_⟩ := (together_iff H none k _ _).mpr hh
    have hr : r = q := by
      change @Eq (ULift.{v} Unit) r q
      exact Subsingleton.elim _ _
    subst r
    have hn := ((hmax _ (List.mem_map.mpr ⟨⟨u.1,a⟩,hslots _,rfl⟩)).2).trans (habove i)
    exact ⟨f u.1 a,(row i).val,he,(oriented_iff H none k _ _).mp ⟨q,hu',(row i).property,hn⟩⟩
  refine ⟨point 0,point 1,point 2,?_,?_,?_⟩
  · exact ⟨x.val,y.val,(hread c c (slot 0) (slot 1)).symm,
      (oriented_iff H none k _ _).mp ⟨q,x.property,y.property,hxy⟩⟩
  · exact ⟨y.val,z.val,(hread c c (slot 1) (slot 2)).symm,
      (oriented_iff H none k _ _).mp ⟨q,y.property,z.property,hyz⟩⟩
  · rintro u hu w (rfl | rfl | rfl) h
    · exact hFixed u hu 0 h
    · exact hFixed u hu 1 h
    · exact hFixed u hu 2 h

theorem reference_triple
    (homM : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette F)
    (cs : c.1 = StandardNativeDisplayUniformOrientation.refSort H none k) (o : M.Point c) :
    ∃ x y z : M.Point c, (D).parent x = (D).parent o ∧ (D).Less x y ∧ (D).Less y z := by
  obtain ⟨x,y,z,hxy,hyz,_⟩ := reference_triple_after H ls hb P M ha k c homM cs []
  exact ⟨x,y,z,rfl,hxy,hyz⟩

theorem reference_pair_after
    (homM : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette F)
    (cs : c.1 = StandardNativeDisplayUniformOrientation.refSort H none k)
    (L : List (Sigma M.Point)) (bit : Bool) :
    ∃ a : (D).Pair, (D).terminals.bit a = bit ∧
      ∀ u ∈ L, ∀ x : M.Point c, (x = a.val.1 ∨ x = a.val.2) →
        Together H none ls P M k u ⟨c,x⟩ → Less H none ls P M k u ⟨c,x⟩ := by
  obtain ⟨x,y,z,hxy,_,ht⟩ := reference_triple_after H ls hb P M ha k c homM cs L
  let a : (D).Pair := ⟨(x,y),Or.inl hxy⟩
  have hbit := ((D).bit_true a).mpr hxy
  cases bit
  · refine ⟨(D).terminals.swap a,((D).terminals.swap_bit a).trans (congrArg Bool.not hbit),?_⟩
    exact fun u hu w hw => ht u hu w (hw.symm.imp id Or.inl)
  · exact ⟨a,hbit,fun u hu w hw => ht u hu w (hw.imp id Or.inl)⟩

end NspFormalization.StandardProjectedRootGuardOrder
