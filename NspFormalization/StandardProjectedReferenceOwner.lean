import NspFormalization.StandardProjectedGuardMotion
import NspFormalization.StandardNativeDisplayUniformOrientation
import NspFormalization.StandardPrefixCopyScheme

namespace NspFormalization.StandardProjectedReferenceOwner

open AgeExtensionSchedule BinaryExtraction Cslib.Complexity CoordinateForest HierarchicalProjectionReadout
open StandardHierarchyPrefix StandardNativeRowReadout StandardNativeRowDisplayAlign StandardProjectedGuardMotion
open StandardNativeDisplayUniformOrientation
open HierarchicalCopiedAge PrefixProjectedAge ProjectedOwnerReadout SafeBandCorrespondence
open SafeBandProjectedAge (Scheme Copy Lift copyLanguage copyLabels)
open OrderPlacement StandardIndexEncoding

attribute [local instance] Atlas.order

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable (idx : ActualCutForest.CutIndex.Kind A)
variable (keep : Level (A := A) → Prop)
variable (hb : ∀ q, keep q → Before q (some idx))
variable {bands : (restrict H keep).Rank → Nat} (P : Scheme S bands)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge (restrict H keep) P M)
variable (homM : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette F)

local notation "p" => (some idx : Level (A := A))
local notation "R" => restrict H keep
local notation "B" => orderedAtlas H p

include hb ha homM in
/-- The owner of a participating point occurs in the selected reference copy
    whenever that copy has the same processed band labels. -/
theorem reference_owner (k : Component H p) (c e : Copy P)
    (hc : InComponent B c.1 k) (he : e.1 = refSort H p k)
    (hlabel : copyLabels P c = copyLabels P e) (u : M.Point c) :
    ∃ w : M.Point e, Read R P M (H.rep idx) ⟨c,u⟩ ⟨e,w⟩ := by
  classical
  obtain ⟨f,_,_,_⟩ := lift_assignment R P M ha (refSlot_finite c) (unaryAssignment u)
  let x := f c ⟨⟨rfl⟩⟩
  obtain ⟨r,z,hz⟩ := hc
  obtain ⟨q,hx,hdom⟩ := (B).domain_of_sort (full_edge_transitive hom) hz x
  let data := chartData H p k q
  let : Nonempty ((B).Value k q) := data.nonempty
  let : NoMaxOrder ((B).Value k q) := data.noMax
  obtain ⟨a⟩ := data.nonempty
  obtain ⟨b,hab⟩ := exists_gt a
  have hdense : ∀ a b, a < b → ∃ y : X e.1,
      ((B).chart k q).Domain e.1 y ∧ a < ((B).chart k q).value e.1 y ∧ ((B).chart k q).value e.1 y < b :=
    he.symm ▸ (geometry H p k q).dense
  obtain ⟨y,hy,_,_⟩ := hdense a b hab
  let V (t : Copy P) := RefSlot.{0,v} c t ⊕ RefSlot.{0,v} e t
  let F : Lift (X := X) P V := fun t i => i.elim
    (fun h : RefSlot c t => (congrArg Sigma.fst h.down.down) ▸ x)
    (fun h : RefSlot e t => (congrArg Sigma.fst h.down.down) ▸ y)
  have hV : FiniteFamily V := (refSlot_finite c).sum (refSlot_finite e)
  have hcoord (t : Copy P) (i : V t) :
      (levelChart H p).value t.1 (F t i) = some q ∧ copyLabels P t = copyLabels P c := by
    rcases i with i | i <;> rcases i with ⟨⟨h⟩⟩ <;> subst t
    · exact ⟨hx,rfl⟩
    · exact ⟨(B).parent k q e.1 y hy,hlabel.symm⟩
  have hgood : Valid R P F ∧ Maximal R P F := by
    apply (good_iff R P F).mpr
    intro t t' i j
    have hi := hcoord t i
    have hj := hcoord t' j
    have hpar : SameParent (levelChart H p) (F t i) (F t' j) := ⟨q,hi.1,hj.1⟩
    refine ⟨?_,?_⟩
    · rw [hi.2,hj.2]
      exact fun _ _ h => (lt_irrefl _ h).elim
    · intro l hl
      exact (no_earlier_strict H p (rankIn H keep l) (hb _ (rankIn_kept H keep l)) hpar
        ((strict_in H keep l _ _).mp hl.1)).elim
  obtain ⟨g,hg⟩ := realize_assignment R P M ha hV F hgood.1 hgood.2
  let i : V c := .inl ⟨⟨rfl⟩⟩
  let j : V e := .inr ⟨⟨rfl⟩⟩
  have hread : Read R P M (H.rep idx) ⟨c,g c i⟩ ⟨e,g e j⟩ :=
    ⟨x,y,(hg c e i j).symm,q,hx,(B).parent k q e.1 y hy⟩
  obtain ⟨move,hmove⟩ := sort_transitive (full_edge_transitive homM) c (g c i) u
  refine ⟨move.forward e (g e j),?_⟩
  have moved := (read_move R P M (H.rep idx) move ⟨c,g c i⟩ ⟨e,g e j⟩).mpr hread
  change Read R P M (H.rep idx) ⟨c,move.forward c (g c i)⟩ ⟨e,move.forward e (g e j)⟩ at moved
  change move.forward c (g c i) = u at hmove
  rwa [hmove] at moved

section Native

variable {n : Nat} (ls : Fin n → Level (A := A)) (F : Input A)
variable (k : Component H (some idx))

local notation "Q" => StandardPrefixCopyScheme.scheme H ls F

/-- The selected reference sort has the same copy index and therefore the
    same annotation vector as the original occurrence. -/
noncomputable def referenceCopy (c : Copy (StandardPrefixCopyScheme.scheme H ls F)) :
    Copy (StandardPrefixCopyScheme.scheme H ls F) :=
  ⟨refSort H p k,c.2⟩

@[simp] theorem referenceCopy_sort (c : Copy (StandardPrefixCopyScheme.scheme H ls F)) :
    (referenceCopy H idx ls F k c).1 = refSort H p k := rfl

@[simp] theorem referenceCopy_labels (c : Copy (StandardPrefixCopyScheme.scheme H ls F)) :
    copyLabels Q (referenceCopy H idx ls F k c) = copyLabels Q c := rfl

theorem native_reference_owner
    (hb' : ∀ i, Before (ls i) (some idx))
    (M' : Model.{0,v,0} (copyLanguage (StandardPrefixCopyScheme.scheme H ls F) A))
    (ha' : ExactAge (StandardPrefixCopyScheme.Selected H ls) Q M')
    (homM' : ∀ J : Copy Q → Type v, ExtendsFiniteIsomorphisms M'.palette J)
    (c : Copy Q) (hc : InComponent B c.1 k) (u : M'.Point c) :
    ∃ w : M'.Point (referenceCopy H idx ls F k c),
      Read (StandardPrefixCopyScheme.Selected H ls) Q M' (H.rep idx)
        ⟨c,u⟩ ⟨referenceCopy H idx ls F k c,w⟩ :=
  reference_owner H idx (StandardPrefixCopyScheme.keep ls) (fun _ ⟨i,hi⟩ => hi ▸ hb' i) Q M'
    ha' homM' k c (referenceCopy H idx ls F k c) hc (referenceCopy_sort H idx ls F k c)
    (referenceCopy_labels H idx ls F k c).symm u

end Native

end NspFormalization.StandardProjectedReferenceOwner
