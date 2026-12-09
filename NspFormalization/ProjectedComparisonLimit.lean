import NspFormalization.ProjectedComparisonAmalgamation
import NspFormalization.SafeBandComparisonLists
import NspFormalization.HierarchicalListReduction
import NspFormalization.HierarchicalRankCoverage
import NspFormalization.SafeBandComparisonReturns

set_option maxHeartbeats 2000000

namespace NspFormalization.ProjectedComparisonLimit
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge
open ProjectedComparisonMasks ProjectedComparisonAmalgamation
open SafeBandCorrespondence
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Lift read imagePoint copy_finite projected_finite converseLabel)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n) {c e : Copy P} (p : Site H P c e)
variable (M N : Model.{0,v,0} (copyLanguage P A))

def ExactComparisonAge : Prop :=
  ∀ B : Model.{0,v,0} (copyLanguage P A), FiniteFamily B.Point →
    (Nonempty (Emb B N) ↔ ∃ a : ComparisonIndex H P p,
      Nonempty (Iso B (comparisonModel H P p a)))

def comparisonMask : SafeBandComparisonLists.Mask (L := copyLanguage P A) :=
  fun i j a => (i = c ∨ i = e) ∧ (j = c ∨ j = e) ∧ Mask H P p i j a

theorem lift_comparison (ha : ExactComparisonAge H P p N) {V : Copy P → Type v}
    (hV : FiniteFamily V) (g : Assignment V N.Point) :
    ∃ f : Lift (X := X) P V, Valid H P f ∧ Maximal H P f ∧
      ProjectedComparisonAmalgamation.Allowed H P p f ∧
      ∀ i j x y, pairProject H (copyLabels P i) (copyLabels P j) (f i x) (f j y) =
        N.colour i j (g i x) (g j y) := by
  let R (i : Copy P) := {y : N.Point i // ∃ x : V i, g i x = y}
  let into (i : Copy P) (x : V i) : R i := ⟨g i x,⟨x,rfl⟩⟩
  have hR : FiniteFamily R := by
    let : Finite (Sigma V) := hV.to_finite
    let : Finite (Sigma R) := Finite.of_surjective (fun i : Sigma V => (⟨i.1,into i.1 i.2⟩ : Sigma R)) (by
      rintro ⟨i,⟨y,⟨x,hx⟩⟩⟩
      exact ⟨⟨i,x⟩,Sigma.ext rfl (heq_of_eq (Subtype.ext hx))⟩)
    exact FiniteFamily.of_finite
  let B := N.induced R (fun _ x => x.val) (fun _ _ _ h => Subtype.ext h)
  obtain ⟨F,⟨a⟩⟩ := (ha B hR).mp ⟨N.inducedEmb R _ _⟩
  let f : Lift (X := X) P V := fun i x => (a.emb.map i (into i x)).val
  have hv := valid_pull H P (read P F.val.val) f (fun i x => a.emb.map i (into i x)) (fun _ _ => rfl) F.val.property.1
  have hm := maximal_pull H P (read P F.val.val) f (fun i x => a.emb.map i (into i x)) (fun _ _ => rfl) F.val.property.2
  exact ⟨f,hv,hm,fun i j x y => F.property i j (a.emb.map i (into i x)) (a.emb.map j (into j y)),
    fun i j x y => a.emb.preserves i j (into i x) (into j y)⟩

theorem realize_comparison (ha : ExactComparisonAge H P p N) {V : Copy P → Type v}
    (hV : FiniteFamily V) (f : Lift (X := X) P V) (hv : Valid H P f) (hm : Maximal H P f)
    (hf : ProjectedComparisonAmalgamation.Allowed H P p f) :
    ∃ g : Assignment V N.Point, ∀ i j x y,
      N.colour i j (g i x) (g j y) =
        pairProject H (copyLabels P i) (copyLabels P j) (f i x) (f j y) := by
  let F := comparisonImage H P p f hV hv hm hf
  obtain ⟨a⟩ := (ha (comparisonModel H P p F) (comparison_finite H P p F)).mpr
    ⟨F,⟨⟨Emb.id _,fun _ => Function.surjective_id⟩⟩⟩
  exact ⟨fun i x => a.map i (imagePoint P f hV i x),fun i j x y => a.preserves i j _ _⟩

theorem exact_restriction (haM : ExactAge H P M) (haN : ExactComparisonAge H P p N) :
    SafeBandComparisonLists.ExactRestriction M N (comparisonMask H P p) := by
  intro V hV
  constructor
  · intro g
    obtain ⟨z,hv,hm,ha,hz⟩ := lift_comparison H P p N haN hV g
    obtain ⟨f,hf⟩ := realize_assignment H P M haM hV z hv hm
    refine ⟨f,?_,fun i j x y => (hf i j x y).trans (hz i j x y)⟩
    intro i j x y
    obtain ⟨hi,hj,hij⟩ := ha i j x y
    exact ⟨hi,hj,(mask_iff H P p (hf i j x y).symm).mpr hij⟩
  · intro f hf
    obtain ⟨z,hv,hm,hz⟩ := lift_assignment H P M haM hV f
    have ha : ProjectedComparisonAmalgamation.Allowed H P p z :=
      (admitted_iff H P p M f z hz).mp hf
    obtain ⟨g,hg⟩ := realize_comparison H P p N haN hV z hv hm ha
    exact ⟨g,fun i j x y => (hg i j x y).trans (hz i j x y)⟩

/-- Both the local triangle and all three pair masks transfer from the actual
    comparison limit to the original projected palette. -/
theorem triangle_transfer (haM : ExactAge H P M) (haN : ExactComparisonAge H P p N)
    {i j k : Copy P} {a : N.palette.Colour i j} {b : N.palette.Colour j k}
    {d : N.palette.Colour i k} (ht : Triangle N.palette i j k a b d) :
    Triangle M.palette i j k a b d ∧ comparisonMask H P p i j a := by
  classical
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := ht
  let F : RealAlgebraicity.Frame N.Point := {⟨i,x⟩,⟨j,y⟩,⟨k,z⟩}
  let u : RealAlgebraicity.Family F i := ⟨x,by simp [F]⟩
  let w : RealAlgebraicity.Family F j := ⟨y,by simp [F]⟩
  let q : RealAlgebraicity.Family F k := ⟨z,by simp [F]⟩
  obtain ⟨f,hf,hcol⟩ := (exact_restriction H P p M N haM haN _ (RealAlgebraicity.family_finite F)).1
    (RealAlgebraicity.assignment F)
  have he := (hcol i j u w).trans hxy
  exact ⟨⟨f i u,f j w,f k q,he,(hcol j k w q).trans hyz,(hcol i k u q).trans hxz⟩,
    he ▸ hf i j u w⟩

theorem limit_normal (haM : ExactAge H P M) (haN : ExactComparisonAge H P p N)
    (V : Copy P → Type v) : TriangleNormal N.palette V := by
  intro l hV hl _
  have ht (i j k : Copy P) (x : V i) (y : V j) (z : V k) :=
    triangle_transfer H P p M N haM haN (hl.triangles i j k x y z)
  have hm : Admissible M.palette l := ⟨hl.diagonal,hl.converse,fun i j k x y z => (ht i j k x y z).1⟩
  have hc : ProjectedComparisonNormality.ComparisonLabels H P p M l :=
    fun i j x y => (ht i j j x y y).2
  obtain ⟨f,hf,hcol⟩ := ProjectedComparisonNormality.comparison_normal H P p M l haM hV hm hc
  obtain ⟨g,hg⟩ := (exact_restriction H P p M N haM haN _ hV).2 f hf
  exact ⟨g,fun i j x y => (hg i j x y).trans (hcol i j x y)⟩

local instance copySortFinite : Finite (Copy P) := copy_finite P
local instance copyColourFinite (Q : Model.{0,v,0} (copyLanguage P A)) (i j : Copy P) :
    Finite (Q.palette.Colour i j) := projected_finite i.1 j.1
local instance languageColourFinite (i j : Copy P) : Finite ((copyLanguage P A).Colour i j) :=
  projected_finite i.1 j.1

theorem comparison_reducible (haM : ExactAge H P M) (haN : ExactComparisonAge H P p N) :
    PolyTimeReducible (StandardNetwork.encoding N.palette) (StandardNetwork.encoding M.palette)
      (StandardNetwork.problem N.palette) (StandardNetwork.problem M.palette) :=
  SafeBandComparisonLists.polyTimeReducible M N (comparisonMask H P p)
    (exact_restriction H P p M N haM haN)

theorem comparison_nonhard (haM : ExactAge H P M) (haN : ExactComparisonAge H P p N) :
    ¬ NPHard (StandardNetwork.encoding N.palette) (StandardNetwork.problem N.palette) :=
  fun h => (HierarchicalListReduction.projected_nonhard H P M haM)
    (h.trans (comparison_reducible H P p M N haM haN))


section Returns
open DirectedWalks TransversalRecurrence HierarchicalSelfRecurrence
open SafeBandRecurrence (Single single_finite display slot)

-- A finite fine display can retain every occurrence of an already visible colour.
theorem visible_display (ha : ExactAge H P M) (d : Copy P) {q : A.Colour d.1 d.1}
    {x y : X d.1} (hxy : pairProject H (copyLabels P d) (copyLabels P d) x y = Sum.inl q)
    (I : Type v) [Finite I] (f : I → X d.1) :
    ∃ g : I → M.Point d, ∀ i j, A.colour d.1 d.1 (f i) (f j) = q →
      M.colour d d (g i) (g j) = Sum.inl q := by
  obtain ⟨g,hg⟩ := normalize_single H P M ha d f
  refine ⟨g,fun i j he => ?_⟩
  have hp := (pairProject_fine H (copyLabels P d) (copyLabels P d)
    (he.trans (visible_read H hxy).2.symm)).trans hxy
  exact (hg i j (fun k hk => ((visible_read H hp).1 ⟨k,hk⟩).elim)).trans hp

/-- A realized recurrent projected self colour has a return on at most
    three vertices. This holds even when only some ranks are selected. -/
theorem short_projected_return (ha : ExactAge H P M) (d : Copy P) (q : M.palette.Colour d d)
    (hreal : ∃ x y : M.Point d, M.colour d d x y = q)
    (hr : Returns (fun x y : M.Point d => M.colour d d x y = q)) :
    (∃ x y : M.Point d, M.colour d d x y = q ∧ M.colour d d y x = q) ∨
    (∃ x y z : M.Point d, M.colour d d x y = q ∧ M.colour d d y z = q ∧ M.colour d d z x = q) := by
  cases q with
  | inr q =>
    exact Or.inr (hidden_triangle H P M ha d q hreal)
  | inl q =>
    obtain ⟨x,y,hxy⟩ := hreal
    let I := ULift.{v} Bool
    let f : Assignment (Single d I) M.Point := display (fun i => if i.down then x else y)
    obtain ⟨z,_,_,hz⟩ := lift_assignment H P M ha (single_finite d I) f
    let i := slot d (⟨true⟩ : I)
    let j := slot d (⟨false⟩ : I)
    have hcol : pairProject H (copyLabels P d) (copyLabels P d) (z d i) (z d j) = Sum.inl q := by
      rw [hz]; exact hxy
    have hr' := visible_return_lift H P M ha d q hr
    rcases SafeBandComparisonReturns.short_return normal hom nonhard (visible_read H hcol).2 hr' with
      ⟨u,v,hu,hv⟩ | ⟨u,v,w,hu,hv,hw⟩
    · let J := ULift.{v} (Fin 2)
      let f' (i : J) : X d.1 := if i.down = 0 then u else v
      obtain ⟨g,hg⟩ := visible_display H P M ha d hcol J f'
      exact Or.inl ⟨g ⟨0⟩,g ⟨1⟩,hg ⟨0⟩ ⟨1⟩ hu,hg ⟨1⟩ ⟨0⟩ hv⟩
    · let J := ULift.{v} (Fin 3)
      let f' (i : J) : X d.1 := if i.down = 0 then u else if i.down = 1 then v else w
      obtain ⟨g,hg⟩ := visible_display H P M ha d hcol J f'
      exact Or.inr ⟨g ⟨0⟩,g ⟨1⟩,g ⟨2⟩,hg ⟨0⟩ ⟨1⟩ hu,hg ⟨1⟩ ⟨2⟩ hv,hg ⟨2⟩ ⟨0⟩ hw⟩

/-- In a two- or three-vertex cycle, every pair is an edge, its
    reversal, or a diagonal. Thus a surviving self colour retains
    the whole short cycle, even at thinned levels. -/
theorem retain_cycle_display (haM : ExactAge H P M) (haN : ExactComparisonAge H P p N)
    (d : Copy P) (hd : d = c ∨ d = e) (q : M.palette.Colour d d)
    (hq : Mask H P p d d q) (I : Type v) [Finite I] (f : I → M.Point d)
    (hpair : ∀ i j, i = j ∨ M.colour d d (f i) (f j) = q ∨ M.colour d d (f j) (f i) = q) :
    ∃ g : I → N.Point d, ∀ i j, N.colour d d (g i) (g j) = M.colour d d (f i) (f j) := by
  have hdiag : Mask H P p d d (Sum.inl (A.identity d.1)) := by
    rcases hd with h | h <;> subst d
    · exact mask_diag H P p (i := c) p.left
    · exact mask_diag H P p (i := e) p.right
  let F : Assignment (Single d I) M.Point := display f
  have hm : SafeBandComparisonLists.Allowed M (comparisonMask H P p) F := by
    rintro a b ⟨i,⟨⟨ha⟩⟩⟩ ⟨j,⟨⟨hb⟩⟩⟩
    subst a; subst b
    refine ⟨hd,hd,?_⟩
    change Mask H P p d d (M.colour d d (f i) (f j))
    rcases hpair i j with rfl | he | he
    · have he : M.colour d d (f i) (f i) = Sum.inl (A.identity d.1) :=
        (M.palette.identity_iff d _ _).mpr rfl
      exact he.symm ▸ hdiag
    · exact he.symm ▸ hq
    · have hrev : M.colour d d (f i) (f j) = converseLabel d.1 d.1 q :=
        (M.palette.colour_converse d d (f j) (f i)).trans (congrArg (converseLabel d.1 d.1) he)
      exact hrev.symm ▸ mask_converse H P p hq
  obtain ⟨g,hg⟩ := (exact_restriction H P p M N haM haN _ (single_finite d I)).2 F hm
  exact ⟨fun i => g d (slot d i),fun i j => hg d d (slot d i) (slot d j)⟩


/-- A realized comparison self colour is recurrent whenever the projected
    self colour is recurrent. Short returns avoid any untested chords. -/
theorem comparison_self_returns (haM : ExactAge H P M) (haN : ExactComparisonAge H P p N)
    (hrec : ∀ d (q : M.palette.Colour d d), (∃ x y : M.Point d, M.colour d d x y = q) →
      Returns (fun x y : M.Point d => M.colour d d x y = q)) :
    ∀ d (q : N.palette.Colour d d), (∃ x y : N.Point d, N.colour d d x y = q) →
      Returns (fun x y : N.Point d => N.colour d d x y = q) := by
  intro d q ⟨x,y,hxy⟩
  let I := ULift.{v} Bool
  let F : Assignment (Single d I) N.Point := display (fun i => if i.down then x else y)
  obtain ⟨f,hf,hcol⟩ := (exact_restriction H P p M N haM haN _ (single_finite d I)).1 F
  let a := slot d (⟨true⟩ : I)
  let b := slot d (⟨false⟩ : I)
  have he : M.colour d d (f d a) (f d b) = q := (hcol d d a b).trans hxy
  have hm : comparisonMask H P p d d q := he ▸ hf d d a b
  rcases short_projected_return H P M haM d q ⟨f d a,f d b,he⟩
    (hrec d q ⟨f d a,f d b,he⟩) with ⟨u,v,hu,hv⟩ | ⟨u,v,w,hu,hv,hw⟩
  · let J := ULift.{v} (Fin 2)
    let g (i : J) : M.Point d := if i.down = 0 then u else v
    have hg (i j : J) : i = j ∨ M.colour d d (g i) (g j) = q ∨ M.colour d d (g j) (g i) = q := by
      rcases i with ⟨i⟩; rcases j with ⟨j⟩
      fin_cases i <;> fin_cases j <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl hu) | exact Or.inr (Or.inl hv)
    obtain ⟨z,hz⟩ := retain_cycle_display H P p M N haM haN d hm.1 q hm.2.2 J g hg
    have h₁ : N.colour d d (z ⟨0⟩) (z ⟨1⟩) = q := (hz ⟨0⟩ ⟨1⟩).trans hu
    have h₂ : N.colour d d (z ⟨1⟩) (z ⟨0⟩) = q := (hz ⟨1⟩ ⟨0⟩).trans hv
    exact ⟨z ⟨0⟩,2,by decide,Directed.cons h₁ (Directed.cons h₂ (.nil _))⟩
  · let J := ULift.{v} (Fin 3)
    let g (i : J) : M.Point d := if i.down = 0 then u else if i.down = 1 then v else w
    have hg (i j : J) : i = j ∨ M.colour d d (g i) (g j) = q ∨ M.colour d d (g j) (g i) = q := by
      rcases i with ⟨i⟩; rcases j with ⟨j⟩
      fin_cases i <;> fin_cases j <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl hu) | exact Or.inr (Or.inl hv) |
          exact Or.inr (Or.inl hw) | exact Or.inr (Or.inr hu) | exact Or.inr (Or.inr hv) |
          exact Or.inr (Or.inr hw)
    obtain ⟨z,hz⟩ := retain_cycle_display H P p M N haM haN d hm.1 q hm.2.2 J g hg
    have h₁ : N.colour d d (z ⟨0⟩) (z ⟨1⟩) = q := (hz ⟨0⟩ ⟨1⟩).trans hu
    have h₂ : N.colour d d (z ⟨1⟩) (z ⟨2⟩) = q := (hz ⟨1⟩ ⟨2⟩).trans hv
    have h₃ : N.colour d d (z ⟨2⟩) (z ⟨0⟩) = q := (hz ⟨2⟩ ⟨0⟩).trans hw
    exact ⟨z ⟨0⟩,3,by decide,Directed.cons h₁ (Directed.cons h₂ (Directed.cons h₃ (.nil _)))⟩


/-- Precisely the two selected copied types are occupied in the comparison. -/
theorem sort_support (haN : ExactComparisonAge H P p N) (d : Copy P) :
    Nonempty (N.Point d) ↔ d = c ∨ d = e := by
  constructor
  · rintro ⟨x⟩
    let I := ULift.{v} Unit
    let f : Assignment (Single d I) N.Point := display (fun _ => x)
    obtain ⟨_,_,_,hf,_⟩ := lift_comparison H P p N haN (single_finite d I) f
    exact (hf d d (slot d ⟨()⟩) (slot d ⟨()⟩)).1
  · intro hd
    obtain ⟨F,hc,he⟩ := site_index H P p
    obtain ⟨a⟩ := (haN (comparisonModel H P p F) (comparison_finite H P p F)).mpr
      ⟨F,⟨⟨Emb.id _,fun _ => Function.surjective_id⟩⟩⟩
    rcases hd with h | h <;> subst d
    · exact ⟨a.map c hc.some⟩
    · exact ⟨a.map e he.some⟩

end Returns

section Full
open HierarchicalRankCoverage TransversalRecurrence

/-- The actual comparison over the full selected hierarchy has all the
    normality, homogeneity, complexity and self recurrence properties. -/
theorem native_comparison_limit
    {m : (allHierarchy hom normal nonhard).Rank → Nat}
    (Q : Scheme S m) {i j : Copy Q}
    (r : Site (allHierarchy hom normal nonhard) Q i j)
    (B : Model.{0,v,0} (copyLanguage Q A))
    (haB : ExactAge (allHierarchy hom normal nonhard) Q B) :
    letI : Finite (Copy Q) := copy_finite Q
    ∃ C : Model.{0,v,0} (copyLanguage Q A),
      Countable (Sigma C.Point) ∧ C.FiniteExtension ∧
      (∀ J : Copy Q → Type v, ExtendsFiniteIsomorphisms C.palette J) ∧
      ExactComparisonAge (allHierarchy hom normal nonhard) Q r C ∧
      (∀ d, Nonempty (C.Point d) ↔ d = i ∨ d = j) ∧
      (∀ J : Copy Q → Type v, TriangleNormal C.palette J) ∧
      (letI : ∀ a b, Finite (C.palette.Colour a b) := fun a b => projected_finite a.1 b.1
       letI : ∀ a b, Finite (B.palette.Colour a b) := fun a b => projected_finite a.1 b.1
       PolyTimeReducible (StandardNetwork.encoding C.palette) (StandardNetwork.encoding B.palette)
         (StandardNetwork.problem C.palette) (StandardNetwork.problem B.palette) ∧
       ¬ NPHard (StandardNetwork.encoding C.palette) (StandardNetwork.problem C.palette)) ∧
      (∀ d (q : C.palette.Colour d d), (∃ x y : C.Point d, C.colour d d x y = q) →
        Returns (fun x y : C.Point d => C.colour d d x y = q)) := by
  let : Finite (Copy Q) := copy_finite Q
  let H' := allHierarchy hom normal nonhard
  obtain ⟨C,hcount,hext,hhom,ha⟩ := comparison_limit H' Q r
    (all_root_finite hom normal nonhard) (all_proper_finite hom normal nonhard)
  exact ⟨C,hcount,hext,hhom,ha,sort_support H' Q r C ha,
    fun J => limit_normal H' Q r B C haB ha J,
    ⟨comparison_reducible H' Q r B C haB ha,comparison_nonhard H' Q r B C haB ha⟩,
    comparison_self_returns H' Q r B C haB ha (all_recurrent hom normal nonhard Q B haB)⟩

end Full
end NspFormalization.ProjectedComparisonLimit
