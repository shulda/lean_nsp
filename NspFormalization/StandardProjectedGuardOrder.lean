import NspFormalization.ProjectedGuardObstruction
import NspFormalization.StandardProjectedGuardCorners
import NspFormalization.StandardNativeDisplayUniformOrientation

namespace NspFormalization.StandardProjectedGuardOrder

open ActualCutForest AgeExtensionSchedule HierarchicalProjectionReadout SafeBandCorrespondence SafeBandGeometry
open StandardHierarchyPrefix StandardNativeRowReadout StandardNativeRowDisplayAlign
open HierarchicalCopiedAge HierarchicalRankCoverage ProjectedOwnerReadout PrefixParentOrbitalReturn PrefixProjectedAge
open StandardProjectedGuardMotion StandardProjectedGuardCorners
open ProjectedGuardObstruction OrderPlacement Cslib.Complexity
open OrderPlacement.LocalOrder
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Lift)

attribute [local instance] Atlas.order

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}

section Strict

variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (hb : ∀ i, Before (ls i) p)
variable {bands : (restrict H (fun q => ∃ i, ls i = q)).Rank → Nat} (P : Scheme S bands)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable (ha : ExactAge (restrict H (fun q => ∃ i, ls i = q)) P M)
variable (k : Component H p)

local notation "R" => restrict H (fun q => ∃ i, ls i = q)

include hb ha in
theorem projected_less_irrefl (u : Sigma M.Point) : ¬ Less H p ls P M k u u := by
  obtain ⟨f,_,_,hf⟩ := lift_frame R P M ha [u]
  let U : Frame R P M [u] u.1 := ⟨u.2,by simp⟩
  let x := f u.1 U
  intro h
  have ho := (less_lift_iff H p ls P M hb k (u := u) (v := u) (hf u.1 u.1 U U)).mp h
  obtain ⟨q,_,_,hn⟩ := (oriented_iff H p k x x).mpr ho
  exact lt_irrefl _ hn

include hb ha in
/-- A joint real lift proves transitivity even when the three points use
    distinct copied sorts. -/
theorem projected_less_trans {u v' w : Sigma M.Point} (huv : Less H p ls P M k u v')
    (hvw : Less H p ls P M k v' w) : Less H p ls P M k u w := by
  obtain ⟨f,_,_,hf⟩ := lift_frame R P M ha [u,v',w]
  let U : Frame R P M [u,v',w] u.1 := ⟨u.2,by simp⟩
  let V : Frame R P M [u,v',w] v'.1 := ⟨v'.2,by simp⟩
  let W : Frame R P M [u,v',w] w.1 := ⟨w.2,by simp⟩
  have hxy := (less_lift_iff H p ls P M hb k (u := u) (v := v') (hf u.1 v'.1 U V)).mp huv
  have hyz := (less_lift_iff H p ls P M hb k (u := v') (v := w) (hf v'.1 w.1 V W)).mp hvw
  obtain ⟨q,hx,hy,hl⟩ := (oriented_iff H p k (f u.1 U) (f v'.1 V)).mpr hxy
  obtain ⟨r,hy',hz,hm⟩ := (oriented_iff H p k (f v'.1 V) (f w.1 W)).mpr hyz
  have he := ((orderedAtlas H p).same_chart hy' hy).2
  subst r
  exact ⟨f u.1 U,f w.1 W,hf u.1 w.1 U W,(oriented_iff H p k _ _).mp ⟨q,hx,hz,hl.trans hm⟩⟩

end Strict

variable (idx : CutIndex.Kind A)
variable {n : Nat} (ls : Fin n → Level (A := A))
variable (hb : ∀ i, Before (ls i) (some idx))
variable {bands : (restrict (allHierarchy hom normal nonhard) (fun q => ∃ i, ls i = q)).Rank → Nat}
  (P : Scheme S bands)
variable (M : Model.{0,v,0} (copyLanguage P A))
  (ha : ExactAge (restrict (allHierarchy hom normal nonhard) (fun q => ∃ i, ls i = q)) P M)
variable (k : Component (allHierarchy hom normal nonhard) (some idx)) (c : Copy P)
variable (hc : Nonempty (SafeParentChart.ParentMap ((allHierarchy hom normal nonhard).rep idx).invariant c.1))

local notation "H" => allHierarchy hom normal nonhard
local notation "p" => (some idx : Level (A := A))
local notation "d" => Hierarchy.rep H idx
local notation "keep" => (fun q => ∃ i, ls i = q)
local notation "R" => restrict H keep
local notation "B" => orderedAtlas H p

private def sameList (l : M.palette.Colour c c) : Prop :=
  ∃ x y : X c.1, pairProject R (copyLabels P c) (copyLabels P c) x y = l ∧
    SameParent (SafeParentChart.chart (d).invariant) x y

private theorem sameList_iff (x y : M.Point c) :
    sameList idx ls P M c (M.colour c c x y) ↔
      ofPoint keep P M ha d c hc x = ofPoint keep P M ha d c hc y := by
  change Read R P M d ⟨c,x⟩ ⟨c,y⟩ ↔ _
  rw [← owner_eq R P M ha d ⟨⟨c,x⟩,hc⟩ ⟨⟨c,y⟩,hc⟩]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

private theorem less_parent (u v' : M.Point c)
    (h : lessList H p ls P M k c c (M.colour c c u v')) :
    ofPoint keep P M ha d c hc u = ofPoint keep P M ha d c hc v' := by
  obtain ⟨x,y,hxy,ho⟩ := h
  obtain ⟨q,hx,hy,_⟩ := (oriented_iff H p k x y).mpr ho
  exact (sameList_iff idx ls P M ha c hc _ _).mp
    ⟨x,y,hxy,q,(B).parent k q _ _ hx,(B).parent k q _ _ hy⟩

include hb in
/-- The two comparison lists in the actual copied palette use the same parent
    image as `PrefixParentOrbitalReturn.alternating_return`. -/
noncomputable def parentOrder : ParentOrder M.palette c (ParentImage keep P M ha d c hc) where
  parent := ofPoint keep P M ha d c hc
  sameList := sameList idx ls P M c
  same_iff := sameList_iff idx ls P M ha c hc
  lessList := lessList H p ls P M k c c
  less_parent := less_parent idx ls P M ha k c hc
  irrefl x := projected_less_irrefl H p ls hb P M ha k ⟨c,x⟩
  trans x y z := projected_less_trans H p ls hb P M ha k (u := ⟨c,x⟩) (v' := ⟨c,y⟩) (w := ⟨c,z⟩)

local notation "D" => parentOrder idx ls hb P M ha k c hc

/-- Three increasing real comparison points can be placed over any fixed
    projected point of the selected reference copy. -/
theorem reference_triple
    (homM : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette F)
    (cs : c.1 = StandardNativeDisplayUniformOrientation.refSort H p k) (o : M.Point c) :
    ∃ x y z : M.Point c, (D).parent x = (D).parent o ∧ (D).Less x y ∧ (D).Less y z := by
  classical
  let E := RefSlot.{0,v} c
  let term : Assignment E M.Point := unaryAssignment o
  have hE : FiniteFamily E := refSlot_finite c
  obtain ⟨f,_,_,hf⟩ := lift_assignment R P M ha hE term
  let u := f c ⟨⟨rfl⟩⟩
  let q := ownerValue R P d hc u
  let T := chartData H p k q
  let : LinearOrder ((B).Value k q) := (B).order k q
  let C := (B).chart k q
  have hdense : ∀ a b, a < b → ∃ x : X c.1, C.Domain c.1 x ∧ a < C.value c.1 x ∧ C.value c.1 x < b :=
    cs.symm ▸ (StandardNativeDisplayUniformOrientation.geometry H p k q).dense
  let ref := C.reference c.1 hdense
  let : NoMaxOrder ((B).Value k q) := T.noMax
  let : Nonempty ((B).Value k q) := T.nonempty
  obtain ⟨x,_⟩ := ref.point_above (Classical.choice T.nonempty)
  obtain ⟨y,hxy⟩ := ref.point_above (ref.val x)
  obtain ⟨z,hyz⟩ := ref.point_above (ref.val y)
  let row (i : Fin 3) : ref.Point := if i = 0 then x else if i = 1 then y else z
  let W := BooleanCode.Copies E 3
  have hW : FiniteFamily W := BooleanCode.copies_finite hE 3
  let F : Lift (X := X) P (fun e => E e ⊕ W e) := fun e =>
    Sum.elim (f e) (fun i => unaryAssignment (X := fun e : Copy P => X e.1) (row i.1).val e i.2)
  have sort_eq (e : Copy P) (i : E e ⊕ W e) : c = e := by
    rcases i with i | i
    · exact i.down.down
    · exact i.2.down.down
  have in_parent (e : Copy P) (i : E e ⊕ W e) : (levelChart H p).value e.1 (F e i) = some q := by
    rcases i with i | ⟨i,j⟩
    · have h := i.down.down
      subst e
      exact owner_value R P d hc u
    · have h := j.down.down
      subst e
      exact (B).parent k q _ _ (row i).property
  have hbefore : ∀ a, keep a → Before a p := by
    rintro a ⟨i,rfl⟩
    exact hb i
  have hgood : Valid R P F ∧ Maximal R P F := by
    apply (good_iff R P F).mpr
    intro e e' i j
    have he := (sort_eq e i).symm.trans (sort_eq e' j)
    subst e'
    refine ⟨fun _ _ h => (lt_irrefl _ h).elim,?_⟩
    intro t ht
    have hpar : SameParent (levelChart H p) (F e i) (F e j) := ⟨q,in_parent e i,in_parent e j⟩
    exact (no_earlier_strict H p (rankIn H keep t) (hbefore _ (rankIn_kept H keep t)) hpar
      ((strict_in H keep t _ _).mp ht.1)).elim
  obtain ⟨g,hg,hread⟩ := realize_over_terminals H keep P M ha homM hE hW F hgood.1 hgood.2 term hf
  let old : E c ⊕ W c := .inl ⟨⟨rfl⟩⟩
  let slot (i : Fin 3) : E c ⊕ W c := .inr (i,⟨⟨rfl⟩⟩)
  have hOld : g c old = o := hg c ⟨⟨rfl⟩⟩
  have hpar : (D).parent (g c (slot 0)) = (D).parent (g c old) := by
    apply (sameList_iff idx ls P M ha c hc _ _).mp
    exact ⟨F c (slot 0),F c old,(hread c c (slot 0) old).symm,q,in_parent c (slot 0),in_parent c old⟩
  refine ⟨g c (slot 0),g c (slot 1),g c (slot 2),hpar.trans (congrArg (D).parent hOld),?_,?_⟩
  · exact ⟨x.val,y.val,(hread c c (slot 0) (slot 1)).symm,
      (oriented_iff H p k _ _).mp ⟨q,x.property,y.property,hxy⟩⟩
  · exact ⟨y.val,z.val,(hread c c (slot 1) (slot 2)).symm,
      (oriented_iff H p k _ _).mp ⟨q,y.property,z.property,hyz⟩⟩

/-- Both terminal bits are available in each actual parent of the
    selected copied reference sort. -/
theorem reference_pair
    (homM : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette F)
    (cs : c.1 = StandardNativeDisplayUniformOrientation.refSort H p k)
    (q : ParentImage keep P M ha d c hc) (bit : Bool) :
    ∃ x : (D).Pair, (D).terminals.parent x = q ∧ (D).terminals.bit x = bit := by
  obtain ⟨o,ho⟩ := q.property
  have hq : (D).parent o = q := Subtype.ext ho
  obtain ⟨x,y,z,hx,hxy,_⟩ := reference_triple idx ls hb P M ha k c hc homM cs o
  let pair : (D).Pair := ⟨(x,y),Or.inl hxy⟩
  have hpair := ((D).bit_true pair).mpr hxy
  have hpar : (D).terminals.parent pair = q := hx.trans hq
  cases bit
  · exact ⟨(D).terminals.swap pair,((D).terminals.swap_parent pair).trans hpar,
      ((D).terminals.swap_bit pair).trans (congrArg Bool.not hpair)⟩
  · exact ⟨pair,hpar,hpair⟩

end NspFormalization.StandardProjectedGuardOrder
