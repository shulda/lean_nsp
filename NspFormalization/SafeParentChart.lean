import NspFormalization.SafeSpokeGeometry
import NspFormalization.ActualCutForest

namespace NspFormalization.SafeParentChart
open CutGeometry CoordinateForest OrbitAvoidance RootedMaps TopCuts TopSlice BinaryExtraction
open RankTransversal RankOrdered ExteriorSpokeExtrema SafeSpokeGeometry Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {F : Setoid (X s)} (hF : ColourInvariant (A.colour s s) F)

abbrev ParentMap (t : S) := Hom (sortAction A t) (cutAction F hF)

private theorem eqInvariant (t : S) : ColourInvariant (A.colour t t) (Setoid.ker (@id (X t))) := by
  intro a b c d he
  change a = b ↔ c = d
  rw [← A.identity_iff t a b,← A.identity_iff t c d,he]

private def liftReal {t : S} (f : ParentMap hF t) :
    Hom (cutAction (Setoid.ker (@id (X t))) (eqInvariant (A := A) t)) (cutAction F hF) where
  toFun := Quotient.lift (fun x => f x) (fun _ _ he => congrArg f he)
  equivariant g q := Quotient.inductionOn q (fun x => f.equivariant g x)

/-- The actual maps of real sorts into one above-floor parent are unique. -/
theorem real_map_unique [Finite (A.Colour s s)]
    (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    (floor : AboveFloor A s F) {t : S} (f g : ParentMap hF t) : f = g := by
  have he := quotient_map_unique hh hno (eqInvariant (A := A) t) hF floor (liftReal hF f) (liftReal hF g)
  apply Hom.ext
  intro x
  exact congrArg (fun k : Hom (cutAction (Setoid.ker (@id (X t))) (eqInvariant (A := A) t)) (cutAction F hF) => k (Quotient.mk _ x)) he

/-- All sorts carrying a parent coordinate, not just those whose maximal
    proper cut is the parent, participate in this chart. -/
noncomputable def chart : Chart A (Quotient F) := by
  classical
  exact {
    action := cutAction F hF
    value := fun t x => if h : Nonempty (ParentMap hF t) then some (h.some x) else none
    equivariant := by
      intro g t x
      split
      · rename_i h
        exact congrArg some (h.some.equivariant g x)
      · rfl }

theorem chart_value [Finite (A.Colour s s)]
    (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    (floor : AboveFloor A s F) {t : S} (f : ParentMap hF t) (x : X t) :
    (chart hF).value t x = some (f x) := by
  classical
  have he : Nonempty (ParentMap hF t) := ⟨f⟩
  simp only [chart,he,dite_true]
  rw [real_map_unique hF hh hno floor he.some f]

theorem chart_absent {t : S} (h : ¬ Nonempty (ParentMap hF t)) (x : X t) :
    (chart hF).value t x = none := by
  classical
  simp [chart,h]

theorem self_value [Finite (A.Colour s s)]
    (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    (floor : AboveFloor A s F) (x : X s) : (chart hF).value s x = some (Quotient.mk F x) :=
  chart_value hF hh hno floor (toCut F hF) x

theorem reference_fibre [Finite (A.Colour s s)]
    (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    (floor : AboveFloor A s F) (o x : X s) :
    (chart hF).value s x = some (Quotient.mk F o) ↔ F.r o x := by
  rw [self_value hF hh hno floor x]
  exact ⟨fun he => F.iseqv.symm (Quotient.exact (Option.some.inj he)),
    fun he => congrArg some (Quotient.sound (F.iseqv.symm he))⟩

theorem chart_transitive (hh : (full A).EdgeTransitive) : Hom.Transitive (chart hF).action :=
  quotient_transitive hh F hF

/-- If all witnesses of a fine spoke at each real anchor lie in a single
    parent, their parent is an actual equivariant map on the anchor sort. -/
theorem single_parent_map (hh : (full A).EdgeTransitive) {t : S} {p : A.Colour s t}
    {a : X s} {y : X t} (ha : A.colour s t a y = p)
    (single : ∀ (x x' : X s) (z : X t), A.colour s t x z = p → A.colour s t x' z = p → F.r x x') :
    ∃ f : ParentMap hF t, ∀ (x : X s) (z : X t), A.colour s t x z = p → f z = Quotient.mk F x := by
  classical
  have hex (z : X t) : ∃ x : X s, A.colour s t x z = p := by
    obtain ⟨g,hg⟩ := sort_transitive hh t y z
    change g.forward t y = z at hg
    refine ⟨g.forward s a,?_⟩
    rw [← hg,g.preserves,ha]
  let rep (z : X t) := Classical.choose (hex z)
  have hrep (z : X t) : A.colour s t (rep z) z = p := Classical.choose_spec (hex z)
  refine ⟨⟨fun z => Quotient.mk F (rep z),?_⟩,?_⟩
  · intro g z
    change Quotient.mk F (rep (g.forward t z)) = Quotient.mk F (g.forward s (rep z))
    apply Quotient.sound
    exact single _ _ _ (hrep _) ((g.preserves _ _ _ _).trans (hrep _))
  · intro x z hx
    exact Quotient.sound (single _ _ _ (hrep z) hx)

/-- An anchor outside the actual parent fibre forces every fine spoke
    that occurs in that fibre to meet distinct parents somewhere. -/
theorem outside_crossing [Finite (A.Colour s s)]
    (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    (floor : AboveFloor A s F) {t : S} {o a : X s} {y : X t}
    (ha : F.r o a) (outside : (chart hF).value t y ≠ some (Quotient.mk F o)) :
    ∃ x x' : X s, ∃ z : X t,
      A.colour s t x z = A.colour s t a y ∧ A.colour s t x' z = A.colour s t a y ∧ ¬ F.r x x' := by
  by_contra hn
  have single (x x' : X s) (z : X t) (hx : A.colour s t x z = A.colour s t a y)
      (hx' : A.colour s t x' z = A.colour s t a y) : F.r x x' := by
    by_contra he
    exact hn ⟨x,x',z,hx,hx',he⟩
  obtain ⟨f,hf⟩ := single_parent_map hF hh rfl single
  apply outside
  rw [chart_value hF hh hno floor f y,hf a y rfl]
  exact congrArg some (Quotient.sound (F.iseqv.symm ha))

/-- At the root all actual real sorts share one parent. -/
def rootChart (A : Palette.{0,v,0} S X) : Chart A Unit where
  action := ⟨fun _ _ => (),fun _ => rfl,fun _ _ _ => rfl⟩
  value := fun _ _ => some ()
  equivariant _ _ _ := rfl

theorem rootChart_transitive : Hom.Transitive (rootChart A).action := by
  rintro ⟨⟩ ⟨⟩
  exact ⟨1,rfl⟩

section Native
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] [Infinite (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (floorF : AboveFloor A s F)

include hh hno floorF in
noncomputable def referencePoint (o : X s) : (chart hF).Point (Quotient.mk F o) s :=
  ⟨o,self_value hF (full_edge_transitive hh) (StandardNonhard.obstructionFree hno hh) floorF o⟩

omit [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] [Infinite (X s)] in
include hn hh in
theorem slice_normal (q : Quotient F) (I : S → Type v) : TriangleNormal ((chart hF).palette q) I :=
  (chart hF).triangleNormal (chart_transitive hF (full_edge_transitive hh)) hn (full_edge_transitive hh) q I

omit [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] [Infinite (X s)] in
include hh in
theorem slice_homogeneous (q : Quotient F) (I : S → Type v) : ExtendsFiniteIsomorphisms ((chart hF).palette q) I :=
  (chart hF).homogeneous hh q I

omit [∀ t, Countable (X t)] [Infinite (X s)] in
include hh hno floorF in
theorem slice_nonhard (o : X s) : ¬ NPHard (StandardNetwork.encoding ((chart hF).palette (Quotient.mk F o)))
    (StandardNetwork.problem ((chart hF).palette (Quotient.mk F o))) :=
  StandardTopSlice.nonhard (chart hF) _ (referencePoint hF hh hno floorF o) (full_edge_transitive hh) hno

variable {E : Setoid (X s)} {h : Adjacent (A := A) E F} {o : X s}
variable (D : Data h o) (floorE : AboveFloor A s E)
include hn hh hno floorF floorE in
/-- Outside the selected real slice both directions are open in the
    ambient named parent; there is no crossing-square assumption. -/
theorem outside_ends {t : S} {a : X s} {y : X t}
    (ha : F.r o a) (outside : (chart hF).value t y ≠ some (Quotient.mk F o)) :
    HasEnd D (A.colour s t a y) y true ∧ HasEnd D (A.colour s t a y) y false := by
  apply crossing_ends D hn hh hno floorE (show Fibre (F := F) (o := o) (A.colour s t a y) y a from ⟨ha,rfl⟩)
  exact outside_crossing hF (full_edge_transitive hh) (StandardNonhard.obstructionFree hno hh) floorF ha outside

end Native
end NspFormalization.SafeParentChart
