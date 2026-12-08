import NspFormalization.SafeBandComparisonAges

set_option maxHeartbeats 1500000

namespace NspFormalization.SafeBandDisjointAge
open AgeExtensionSchedule SafeBandCorrespondence SafeBandProjectedAP SafeBandProjectedAge
open SafeBandListReduction SafeBandRecurrence SafeBandComparisonAges SafeBandAPAssembly
open SafeBandProfiles SafeBandUniform ExteriorProfiles ProfileNormalization TwoBlockRepair
open OrderPlacement OrderPlacement.LocalOrder SafeComponentIndependence TopSlice
open BinaryExtraction CoordinateForest Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y T : Type v} {C : Chart A Y} {n : T → Nat}
attribute [local instance] Atlas.order

section Normalize
open SafeBandCharts SafeBandFamily SafeBandAlignmentFamily
variable (H : Atlas C T) (G : AtlasGeometry H)
variable [Finite T] [Finite S] [DecidableEq S] [∀ s u, Finite (A.Colour s u)] [∀ s, Countable (X s)]
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include G normal hom nonhard in
/-- Normalize any finite indexed lift while keeping every visible edge exact.
    The initial strict order of the represented children is retained. -/
theorem normalize_preserving {V : S → Type v} (hV : FiniteFamily V)
    (lab : ∀ t : T, Sigma V → Fin (n t)) (f : Assignment V X)
    (hv : LiftValid H (fun t i => (lab t i).val) f) :
    ∃ z : Assignment V X, LiftValid H (fun t i => (lab t i).val) z ∧
      LiftMaximal H (fun t i => (lab t i).val) z ∧
      ∀ i j : Sigma V, PairMaximal H (fun t => (lab t i).val) (fun t => (lab t j).val)
        (f i.1 i.2) (f j.1 j.2) →
        H.project (fun t => (lab t i).val) (fun t => (lab t j).val) (z i.1 i.2) (z j.1 j.2) =
        H.project (fun t => (lab t i).val) (fun t => (lab t j).val) (f i.1 i.2) (f j.1 j.2) := by
  let w : ∀ d : Bool, Assignment V X := fun _ => f
  let lb (t : T) (_ : Bool) (i : Sigma V) : Fin (n t) := lab t i
  let K := Key (C := C) (T := T) w
  let ky := key (C := C) (T := T) w
  let L := FChart H w
  let D := FReader H w
  let tag := fun k : K => FTag H w k false
  let band := SafeBandPlacementFamily.natBands (FBand H w lb) false
  let : Finite K := finite_key w (fun _ => hV)
  let : ∀ k : K, DenselyOrdered (FValue H w k) := fun k => G.dense k.1 k.2.val
  let : ∀ k : K, NoMinOrder (FValue H w k) := fun k => G.noMin k.1 k.2.val
  let : ∀ k : K, NoMaxOrder (FValue H w k) := fun k => G.noMax k.1 k.2.val
  have hw : BandGood L tag band f := family_good H w lb (fun _ => hv) false
  have hl : LabelsAt (fun t i => (lab t i).val) ky tag band := family_labels H w lb (fun _ => hv) false
  have hc : Covered H ky f := covered H w false
  have hf : SafeBandFamily.Good L tag f := by
    intro k
    refine ⟨(hw k).1,Subtype.val,fun _ _ h => h,?_⟩
    intro s i b hb
    exact classified L w k false ⟨s,i⟩ b hb
  obtain ⟨z,hz,he,hm⟩ := normalize_family L D tag band (separated H w)
    (fun k => G.ref k.1) (fun k => G.geo k.1 k.2.val) normal hom nonhard
    (fun k => G.frameFinite k.1 k.2.val) hV (fun k b => represented_children L w k false b) f hf
  have hgood : BandGood L tag band z := by
    intro k
    obtain ⟨val,hmono,hread⟩ := (hz k).2
    refine ⟨(hz k).1,val,hmono.injective,?_,hread⟩
    intro b c hbc
    apply hmono
    obtain ⟨i,hi⟩ := represented_children L w k false b
    obtain ⟨j,hj⟩ := represented_children L w k false c
    have hb := classified L w k false i b hi
    have hc' := classified L w k false j c hj
    have hlt : (lab (ky k).1 i).val < (lab (ky k).1 j).val := by
      have hbi : band k b = (lab (ky k).1 i).val := hl k i b hi
      have hcj : band k c = (lab (ky k).1 j).val := hl k j c hj
      rwa [hbi,hcj] at hbc
    have h := hv (ky k) i j hb.1 hc'.1 hlt
    change (L k).value i.1 (f i.1 i.2) < (L k).value j.1 (f j.1 j.2) at h
    rw [hb.2,hc'.2] at h
    exact h
  have hcov := covered_after H ky tag band hw hgood (full_edge_transitive hom) hc
  refine ⟨z,valid_of_tags H _ ky tag band hgood hl hcov,normal_of_tags H _ ky tag band hgood hl hcov hm,?_⟩
  intro i j hmax
  let e : Edge V := (i,j)
  by_cases hk : ∃ k, Hidden (tag k) (band k) e
  · obtain ⟨k,hk⟩ := hk
    have ha := (tag_hidden H _ ky tag band hw hl k e).mp hk
    have hb := (tag_hidden H _ ky tag band hgood hl k e).mp hk
    have hext := he.2 k e hk
    have hback := hmax (ky k) ha (colour z e)
      ((strict_iff_sign (L k)).mp ⟨z i.1 i.2,z j.1 j.2,hb.1,hb.2.1,hb.2.2.1,rfl⟩) hext
    rw [H.project_hidden ha,H.project_hidden hb]
    apply congrArg Sum.inr
    ext x
    exact ⟨hback x,hext x⟩
  · have hnot : ¬ ∃ k, H.HiddenAt k (fun t => (lab t i).val) (fun t => (lab t j).val)
          (f i.1 i.2) (f j.1 j.2) := by
      rintro ⟨k,hk'⟩
      obtain ⟨l,hl'⟩ := hc k i hk'.1
      subst k
      exact hk ⟨l,(tag_hidden H _ ky tag band hw hl l e).mpr hk'⟩
    have hvis : ∀ k, ¬ Hidden (tag k) (band k) e := fun k h => hnot ⟨ky k,(tag_hidden H _ ky tag band hw hl k e).mp h⟩
    have hzvis : ¬ ∃ k, H.HiddenAt k (fun t => (lab t i).val) (fun t => (lab t j).val) (z i.1 i.2) (z j.1 j.2) := by
      rintro ⟨k,hk'⟩
      obtain ⟨l,hl'⟩ := hcov k i hk'.1
      subst k
      exact hvis l ((tag_hidden H _ ky tag band hgood hl l e).mpr hk')
    rw [H.project_visible hzvis,H.project_visible hnot]
    exact congrArg Sum.inl (he.1 e hvis)

end Normalize

section Disjoint
variable (P : Scheme S n) (H : Atlas C T)
variable {V U I : Copy P → Type v}

/-- Different displayed types do not use a common parent. -/
def DisjointParents (f : Lift (X := X) P V) : Prop :=
  ∀ c d x y, SameParent C (f c x) (f d y) → c = d

theorem disjoint_match (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {f z : Lift (X := X) P V} (hf : DisjointParents (C := C) P f)
    (he : ∀ c d x y, H.project (copyLabels P c) (copyLabels P d) (f c x) (f d y) =
      H.project (copyLabels P c) (copyLabels P d) (z c x) (z d y)) :
    DisjointParents (C := C) P z := by
  intro c d x y h
  exact hf c d x y ((H.match_parent (full_edge_transitive hom) (he c d x y)).mpr h)

theorem disjoint_move (f : Lift (X := X) P V) (a : Relabelling A)
    (hf : DisjointParents (C := C) P f) :
    DisjointParents (C := C) P (fun c x => a.forward c.1 (f c x)) := by
  rintro c d x y ⟨q,hx,hy⟩
  have hx' := C.backward_value a hx
  have hy' := C.backward_value a hy
  rw [a.backward_forward] at hx' hy'
  exact hf c d x y ⟨C.action.act a⁻¹ q,hx',hy'⟩

end Disjoint

section AlignCopied
open SafeBandFamily SafeBandCharts SafeBandUnion
variable (P : Scheme S n) (H : Atlas C T) (G : AtlasGeometry H)
variable [Finite T] [Finite S] [DecidableEq S] [∀ s u, Finite (A.Colour s u)] [∀ s, Countable (X s)]
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (trans : Hom.Transitive C.action)
variable {I V U : Copy P → Type v}

include G normal hom nonhard trans in
/-- Prepare one side of an arbitrary copied-sort amalgamation problem so
    that its real base agrees literally with the second side. -/
theorem align_copied (hc : OrderCoherent H) (hI : FiniteFamily I) (hV : FiniteFamily V) (hU : FiniteFamily U)
    (f : Lift (X := X) P V) (g : Lift (X := X) P U)
    (left : ∀ c, I c → V c) (right : ∀ c, I c → U c)
    (hv : Valid P H f) (hm : Maximal P H f) (gv : Valid P H g) (gm : Maximal P H g)
    (he : ∀ c d x y, H.project (copyLabels P c) (copyLabels P d) (f c (left c x)) (f d (left d y)) =
      H.project (copyLabels P c) (copyLabels P d) (g c (right c x)) (g d (right d y))) :
    ∃ z : Lift (X := X) P V, Valid P H z ∧ Maximal P H z ∧
      (∀ c x, z c (left c x) = g c (right c x)) ∧
      ∀ c d x y, H.project (copyLabels P c) (copyLabels P d) (f c x) (f d y) =
        H.project (copyLabels P c) (copyLabels P d) (z c x) (z d y) := by
  let E : Bool → Copy P → Type v := fun d => Bool.rec V U d
  let W (d : Bool) := Grouped P (E d)
  let lab (t : T) (d : Bool) (i : Sigma (W d)) : Fin (n t) := P.tag t i.1 i.2.1
  let w : ∀ d, Assignment (W d) X := fun d =>
    Bool.rec (motive := fun d => Assignment (W d) X) (groupAssign P f) (groupAssign P g) d
  let idx : ∀ d s, Grouped P I s → W d s := fun d =>
    Bool.rec (motive := fun d => ∀ s, Grouped P I s → W d s)
      (fun s i => ⟨i.1,left ⟨s,i.1⟩ i.2⟩) (fun s i => ⟨i.1,right ⟨s,i.1⟩ i.2⟩) d
  have hW : ∀ d, FiniteFamily (W d) := by
    intro d; cases d
    · exact grouped_finite P hV
    · exact grouped_finite P hU
  have hv' : ∀ d, LiftValid H (labels lab d) (w d) := by
    intro d; cases d
    · exact hv
    · exact gv
  have hm' : ∀ d, LiftMaximal H (labels lab d) (w d) := by
    intro d; cases d
    · exact hm
    · exact gm
  have hb : Match H (fun t (i : Sigma (Grouped P I)) => labels lab false t ⟨i.1,idx false i.1 i.2⟩)
      (base (idx false) (w false)) (base (idx true) (w true)) := by
    rintro ⟨s,b,x⟩ ⟨t,c,y⟩
    exact he ⟨s,b⟩ ⟨t,c⟩ x y
  obtain ⟨z,hz,hmz,hproj,hfine⟩ := align_first H w lab idx G hom normal nonhard trans hW (grouped_finite P hI) hv' hm' hb
  obtain ⟨a,ha⟩ := align_repeated (base (idx false) z) (base (idx true) (w true)) (grouped_finite P hI) hom hfine
  let zf : Lift (X := X) P V := fun c x => z c.1 ⟨c.2,x⟩
  let u : Lift (X := X) P V := fun c x => a.forward c.1 (zf c x)
  have hg := (good_iff P H zf).mp ⟨hz,hmz⟩
  have hu := (good_iff P H u).mpr (fun c d x y =>
    ⟨pair_valid_move H hc a (hg c d x y).1,pair_maximal_move H hom a (hg c d x y).2⟩)
  refine ⟨u,hu.1,hu.2,fun c x => ha c.1 ⟨c.2,x⟩,?_⟩
  intro c d x y
  exact (hproj ⟨c.1,⟨c.2,x⟩⟩ ⟨d.1,⟨d.2,y⟩⟩).trans
    (project_move H a hom (copyLabels P c) (copyLabels P d) (zf c x) (zf d y)).symm

end AlignCopied
section DisjointUnion
variable (P : Scheme S n) (H : Atlas C T) (B : OneBand P H)
variable {I V U : Copy P → Type v}
variable (f : Lift (X := X) P V) (g : Lift (X := X) P U)
variable (left : ∀ c, I c → V c) (right : ∀ c, I c → U c)

/-- The two actual sides use a common parent only if the corresponding
    copied types agree, after aligning their bases and avoiding new parents. -/
theorem separate_disjoint (avoid : ParentAvoidance C)
    (hI : FiniteFamily I) (hV : FiniteFamily V) (hU : FiniteFamily U)
    (hf : DisjointParents (C := C) P f) (hg : DisjointParents (C := C) P g)
    (he : ∀ c x, f c (left c x) = g c (right c x)) :
    ∃ a : Relabelling A, (∀ c x, f c (left c x) = a.forward c.1 (g c (right c x))) ∧
      ∀ c d x y, SameParent C (f c x) (a.forward d.1 (g d y)) → c = d := by
  let base : Lift (X := X) P I := fun c x => f c (left c x)
  obtain ⟨a,ha,hcross⟩ := separate_parents P avoid hI hV hU base f g
  have hbase (c : Copy P) (x : I c) : f c (left c x) = a.forward c.1 (g c (right c x)) := by
    rw [← he]
    exact (ha c x).symm
  have hgm := disjoint_move P g a hg
  refine ⟨a,hbase,?_⟩
  rintro c d x y ⟨q,hx,hy⟩
  obtain ⟨i,hi⟩ := hcross c d x y q hx hy
  have h₁ := hf c i.1 x (left i.1 i.2) ⟨q,hx,hi⟩
  have hi' : C.value i.1.1 (a.forward i.1.1 (g i.1 (right i.1 i.2))) = some q := by
    rw [← hbase]
    exact hi
  have h₂ := hgm i.1 d (right i.1 i.2) y ⟨q,hi',hy⟩
  exact h₁.trans h₂

/-- Different copied types have visible cross edges when their parents
    are disjoint, and hence those edges are already maximal. -/
theorem disjoint_pair_maximal (hf : DisjointParents (C := C) P f)
    {c d : Copy P} (hne : c ≠ d) (x : V c) (y : V d) :
    PairMaximal H (copyLabels P c) (copyLabels P d) (f c x) (f d y) := by
  intro k hk
  exact (hne (hf c d x y (H.hidden_parent hk))).elim

variable [Finite T] [Finite S] [DecidableEq S] [∀ s u, Finite (A.Colour s u)] [∀ s, Countable (X s)]
variable (G : AtlasGeometry H)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (trans : Hom.Transitive C.action)

include G normal hom nonhard trans in
/-- Actual amalgamation of two disjoint-parent charts. No restricted
    normality assumption or common-lift oracle is required. -/
theorem amalgam_disjoint (hc : OrderCoherent H) (avoid : ParentAvoidance C)
    (hI : FiniteFamily I) (hV : FiniteFamily V) (hU : FiniteFamily U)
    (hs : Supported P H B (V := V)) (ht : Supported P H B (V := U))
    (hf : DisjointParents (C := C) P f) (hg : DisjointParents (C := C) P g)
    (fv : Valid P H f) (fm : Maximal P H f) (gv : Valid P H g) (gm : Maximal P H g)
    (he : ∀ c d x y, H.project (copyLabels P c) (copyLabels P d) (f c (left c x)) (f d (left d y)) =
      H.project (copyLabels P c) (copyLabels P d) (g c (right c x)) (g d (right d y))) :
    ∃ z : Lift (X := X) P (FrameAnd V U), Valid P H z ∧ Maximal P H z ∧
      DisjointParents (C := C) P z ∧ (∀ c x, z c (.inl (left c x)) = z c (.inr (right c x))) ∧
      (∀ c d x y, H.project (copyLabels P c) (copyLabels P d) (z c (.inl x)) (z d (.inl y)) =
        H.project (copyLabels P c) (copyLabels P d) (f c x) (f d y)) ∧
      (∀ c d x y, H.project (copyLabels P c) (copyLabels P d) (z c (.inr x)) (z d (.inr y)) =
        H.project (copyLabels P c) (copyLabels P d) (g c x) (g d y)) := by
  obtain ⟨g',gv',gm',hbase,hproj⟩ := align_copied P H G normal hom nonhard trans hc hI hU hV
    g f right left gv gm fv fm (fun c d x y => (he c d x y).symm)
  have hg' := disjoint_match P H hom hg hproj
  obtain ⟨a,ha,hcross⟩ := separate_disjoint P f g' left right avoid hI hV hU hf hg' (fun c x => (hbase c x).symm)
  let u : Lift (X := X) P U := fun c x => a.forward c.1 (g' c x)
  have hu := disjoint_move P g' a hg'
  have hmu : Maximal P H u := ((good_iff P H u).mpr (fun c d x y =>
    let h := (good_iff P H g').mp ⟨gv',gm'⟩ c d x y
    ⟨pair_valid_move H hc a h.1,pair_maximal_move H hom a h.2⟩)).2
  let W := FrameAnd V U
  let w : Lift (X := X) P W := fun c x => match x with | .inl x => f c x | .inr y => u c y
  have hW : FiniteFamily W := hV.sum hU
  have hsup : Supported P H B (V := W) := by
    rintro c ⟨x|x⟩
    · exact hs c ⟨x⟩
    · exact ht c ⟨x⟩
  have hdis : DisjointParents (C := C) P w := by
    intro c d x y h
    rcases x with x|x <;> rcases y with y|y
    · exact hf c d x y h
    · exact hcross c d x y h
    · obtain ⟨q,hx,hy⟩ := h
      exact (hcross d c y x ⟨q,hy,hx⟩).symm
    · exact hu c d x y h
  have hwv : Valid P H w := by
    rintro k ⟨s,b,x⟩ ⟨t,c,y⟩
    exact supported_pair_valid P H B hom (hsup ⟨s,b⟩ ⟨x⟩) (hsup ⟨t,c⟩ ⟨y⟩) (w ⟨s,b⟩ x) (w ⟨t,c⟩ y) k
  let lab (t : T) (i : Sigma (Grouped P W)) : Fin (n t) := P.tag t i.1 i.2.1
  obtain ⟨z,zv,zm,hkeep⟩ := normalize_preserving H G normal hom nonhard (grouped_finite P hW) lab (groupAssign P w) hwv
  let out : Lift (X := X) P W := fun c x => z c.1 ⟨c.2,x⟩
  have keep (c d : Copy P) (x : W c) (y : W d)
      (hm : PairMaximal H (copyLabels P c) (copyLabels P d) (w c x) (w d y)) :
      H.project (copyLabels P c) (copyLabels P d) (out c x) (out d y) =
        H.project (copyLabels P c) (copyLabels P d) (w c x) (w d y) :=
    hkeep ⟨c.1,⟨c.2,x⟩⟩ ⟨d.1,⟨d.2,y⟩⟩ hm
  refine ⟨out,zv,zm,?_,?_,?_,?_⟩
  · intro c d x y hp
    by_contra hn
    have h := keep c d x y (disjoint_pair_maximal P H w hdis hn x y)
    exact hn (hdis c d x y ((H.match_parent (full_edge_transitive hom) h).mp hp))
  · intro c x
    have eqw : w c (.inl (left c x)) = w c (.inr (right c x)) := ha c x
    have hm : PairMaximal H (copyLabels P c) (copyLabels P c) (w c (.inl (left c x))) (w c (.inr (right c x))) := by
      intro k hk
      exact (hk.2.2.1 (congrArg ((H.chart k.1 k.2).value c.1) eqw)).elim
    have heq := keep c c (.inl (left c x)) (.inr (right c x)) hm
    rw [eqw,diagonal_visible] at heq
    exact (project_identity H _ _ _ _).mp heq
  · intro c d x y
    exact keep c d (.inl x) (.inl y) (((good_iff P H f).mp ⟨fv,fm⟩ c d x y).2)
  · intro c d x y
    exact (keep c d (.inr x) (.inr y) (fun k => hmu k (⟨c.1,⟨c.2,x⟩⟩,⟨d.1,⟨d.2,y⟩⟩))).trans
      ((project_move H a hom (copyLabels P c) (copyLabels P d) (g' c x) (g' d y)).trans (hproj c d x y).symm)

end DisjointUnion
section RestrictedAge
variable (P : Scheme S n) (H : Atlas C T) (B : OneBand P H)

abbrev DisjointIndex := {F : Index P H // Supported P H B (V := Point P F.val) ∧ DisjointParents (C := C) P (read P F.val)}

noncomputable def disjointModel (F : DisjointIndex P H B) : Model.{0,v,0} (copyLanguage P A) := model P H F.val

def disjointEmpty : DisjointIndex P H B := ⟨empty P H,by
  constructor
  · intro c ⟨x⟩
    exact (Finset.notMem_empty _ x.property).elim
  · intro c d x _ _
    exact (Finset.notMem_empty _ x.property).elim⟩

variable {V : Copy P → Type v}

noncomputable def disjointImage (hV : FiniteFamily V) (f : Lift (X := X) P V)
    (hs : Supported P H B (V := V)) (hv : Valid P H f) (hm : Maximal P H f)
    (hf : DisjointParents (C := C) P f) : DisjointIndex P H B :=
  ⟨imageIndex P H f hV hv hm,by
    constructor
    · intro c ⟨x⟩
      obtain ⟨i,_⟩ := image_surj P f hV c x
      exact hs c ⟨i⟩
    · intro c d x y h
      obtain ⟨i,hi⟩ := image_surj P f hV c x
      obtain ⟨j,hj⟩ := image_surj P f hV d y
      apply hf c d i j
      change SameParent C x.val y.val at h
      rwa [hi,hj]⟩

variable [Finite T] [Finite S] [DecidableEq S] [∀ s u, Finite (A.Colour s u)] [∀ s, Countable (X s)]
variable (G : AtlasGeometry H)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (trans : Hom.Transitive C.action)

include G normal hom nonhard trans in
/-- Actual AP of the finite disjoint-parent age. -/
theorem disjoint_amalgam (hc : OrderCoherent H) (avoid : ParentAvoidance C)
    (a b c : DisjointIndex P H B)
    (e : Emb (disjointModel P H B a) (disjointModel P H B b))
    (j : Emb (disjointModel P H B a) (disjointModel P H B c)) :
    ∃ d : DisjointIndex P H B, ∃ i : Emb (disjointModel P H B b) (disjointModel P H B d),
      ∃ k : Emb (disjointModel P H B c) (disjointModel P H B d), e.trans i = j.trans k := by
  let lf := read P b.val.val
  let rg := read P c.val.val
  have hI := model_finite P H a.val
  have hV := model_finite P H b.val
  have hU := model_finite P H c.val
  have he (r s : Copy P) (x : Point P a.val.val r) (y : Point P a.val.val s) :
      H.project (copyLabels P r) (copyLabels P s) (lf r (e.map r x)) (lf s (e.map s y)) =
        H.project (copyLabels P r) (copyLabels P s) (rg r (j.map r x)) (rg s (j.map s y)) :=
    (e.preserves r s x y).trans (j.preserves r s x y).symm
  obtain ⟨z,hv,hm,hd,hshared,hl,hr⟩ := amalgam_disjoint P H B lf rg e.map j.map G normal hom nonhard trans hc avoid hI hV hU
    b.property.1 c.property.1 b.property.2 c.property.2 b.val.property.1 b.val.property.2 c.val.property.1 c.val.property.2 he
  let W := FrameAnd (Point P b.val.val) (Point P c.val.val)
  have hs : Supported P H B (V := W) := by
    rintro r ⟨x|y⟩
    · exact b.property.1 r ⟨x⟩
    · exact c.property.1 r ⟨y⟩
  let hw := hV.sum hU
  let D := disjointImage P H B hw z hs hv hm hd
  let i : Emb (disjointModel P H B b) (disjointModel P H B D) :=
    embOfColours P (fun r x => imagePoint P z hw r (.inl x)) hl
  let k : Emb (disjointModel P H B c) (disjointModel P H B D) :=
    embOfColours P (fun r x => imagePoint P z hw r (.inr x)) hr
  exact ⟨D,i,k,Emb.ext (fun r x => Subtype.ext (hshared r x))⟩

noncomputable def disjointAge (hc : OrderCoherent H) (avoid : ParentAvoidance C) :
    Age.{0,v,0,v} (copyLanguage P A) (DisjointIndex P H B) where
  model := disjointModel P H B
  finite a := model_finite P H a.val
  inhabited := ⟨disjointEmpty P H B⟩
  joint b c := by
    obtain ⟨d,i,j,_⟩ := disjoint_amalgam P H B G normal hom nonhard trans hc avoid (disjointEmpty P H B) b c
      (emptyEmb P H b.val) (emptyEmb P H c.val)
    exact ⟨d,⟨i,j⟩⟩
  amalgam := disjoint_amalgam P H B G normal hom nonhard trans hc avoid

theorem disjointHereditary (hc : OrderCoherent H) (avoid : ParentAvoidance C) :
    (disjointAge P H B G normal hom nonhard trans hc avoid).Hereditary := by
  rintro M' hM ⟨F,⟨e⟩⟩
  let f : Lift (X := X) P M'.Point := fun c x => (e.map c x).val
  have hs : Supported P H B (V := M'.Point) := by
    intro c ⟨x⟩
    exact F.property.1 c ⟨e.map c x⟩
  have hd : DisjointParents (C := C) P f := fun c d x y h => F.property.2 c d (e.map c x) (e.map d y) h
  have hv : Valid P H f := valid_pull P H (read P F.val.val) f e.map (fun _ _ => rfl) F.val.property.1
  have hm : Maximal P H f := maximal_pull P H (read P F.val.val) f e.map (fun _ _ => rfl) F.val.property.2
  let D := disjointImage P H B hM f hs hv hm hd
  let i : Emb M' (disjointModel P H B D) :=
    embOfColours P (imagePoint P f hM) (fun c d x y => e.preserves c d x y)
  exact ⟨D,⟨⟨i,imagePoint_surj P f hM⟩⟩⟩

abbrev ExactDisjointAge (N : Model.{0,v,0} (copyLanguage P A)) : Prop :=
  ∀ D : Model.{0,v,0} (copyLanguage P A), FiniteFamily D.Point →
    (Nonempty (Emb D N) ↔ ∃ a : DisjointIndex P H B, Nonempty (Iso D (disjointModel P H B a)))

include G normal hom nonhard trans in
/-- The comparison has an actual homogeneous limit. Its normality requires
    a separate local-to-global refinement theorem. -/
theorem disjointLimit (hc : OrderCoherent H) (avoid : ParentAvoidance C) :
    ∃ N : Model.{0,v,0} (copyLanguage P A), Countable (Sigma N.Point) ∧ N.FiniteExtension ∧
      (∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette J) ∧ ExactDisjointAge P H B N := by
  let : Countable (Index P H) := index_countable P H
  exact HomogeneousLimit.exists_homogeneous_limit (disjointAge P H B G normal hom nonhard trans hc avoid)
    (disjointHereditary P H B G normal hom nonhard trans hc avoid)

end RestrictedAge

section ExactAge
variable (P : Scheme S n) (H : Atlas C T) (B : OneBand P H)
variable (N : Model.{0,v,0} (copyLanguage P A))
variable {V : Copy P → Type v}

/-- Lift finite assignments, including repeated points, into actual
    valid maximal disjoint-parent charts. -/
theorem disjoint_lift (ha : ExactDisjointAge P H B N) (hV : FiniteFamily V)
    (g : Assignment V N.Point) :
    ∃ f : Lift (X := X) P V, Supported P H B (V := V) ∧ Valid P H f ∧ Maximal P H f ∧
      DisjointParents (C := C) P f ∧
      ∀ c d x y, H.project (copyLabels P c) (copyLabels P d) (f c x) (f d y) =
        N.colour c d (g c x) (g d y) := by
  let R (c : Copy P) := {y : N.Point c // ∃ x : V c, g c x = y}
  let into (c : Copy P) (x : V c) : R c := ⟨g c x,⟨x,rfl⟩⟩
  have hR : FiniteFamily R := by
    let : Finite (Sigma V) := hV.to_finite
    let : Finite (Sigma R) := Finite.of_surjective (fun i : Sigma V => (⟨i.1,into i.1 i.2⟩ : Sigma R)) (by
      rintro ⟨c,⟨y,⟨x,hx⟩⟩⟩
      exact ⟨⟨c,x⟩,Sigma.ext rfl (heq_of_eq (Subtype.ext hx))⟩)
    exact FiniteFamily.of_finite
  let D := N.induced R (fun _ x => x.val) (fun _ _ _ h => Subtype.ext h)
  obtain ⟨F,⟨e⟩⟩ := (ha D hR).mp ⟨N.inducedEmb R _ _⟩
  let emb (c : Copy P) (x : V c) := e.emb.map c (into c x)
  let f : Lift (X := X) P V := fun c x => (emb c x).val
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · intro c ⟨x⟩
    exact F.property.1 c ⟨emb c x⟩
  · exact valid_pull P H (read P F.val.val) f emb (fun _ _ => rfl) F.val.property.1
  · exact maximal_pull P H (read P F.val.val) f emb (fun _ _ => rfl) F.val.property.2
  · exact fun c d x y h => F.property.2 c d (emb c x) (emb d y) h
  · exact fun c d x y => e.emb.preserves c d (into c x) (into d y)

theorem disjoint_realize (ha : ExactDisjointAge P H B N) (hV : FiniteFamily V)
    (f : Lift (X := X) P V) (hs : Supported P H B (V := V)) (hv : Valid P H f) (hm : Maximal P H f)
    (hd : DisjointParents (C := C) P f) :
    ∃ g : Assignment V N.Point, ∀ c d x y,
      N.colour c d (g c x) (g d y) = H.project (copyLabels P c) (copyLabels P d) (f c x) (f d y) := by
  let F := disjointImage P H B hV f hs hv hm hd
  obtain ⟨e⟩ := (ha (disjointModel P H B F) (model_finite P H F.val)).mpr
    ⟨F,⟨⟨Emb.id _,fun _ => Function.surjective_id⟩⟩⟩
  exact ⟨fun c x => e.map c (imagePoint P f hV c x),fun c d x y => e.preserves c d _ _⟩

end ExactAge

section Native
open ActualCutForest SafeBandCharts SafeBandGeometry
variable [Finite T] [Finite S] [DecidableEq S] [∀ s u, Finite (A.Colour s u)] [∀ s, Countable (X s)]
variable (P : Scheme S n)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include normal hom nonhard in
/-- Native disjoint-parent comparison limit at a canonical infinite cut. -/
theorem canonical_disjointLimit (c : CutIndex A) [Infinite c.Point] (q₀ : c.Point)
    (R : T → SelectedRank (SafeParentChart.chart c.invariant) q₀)
    (hd : DistinctTypes R hom (parentTrans c hom) normal nonhard) :
    let H := canonicalAtlas hom normal nonhard c q₀ R hd
    ∀ B : OneBand P H,
    ∃ N : Model.{0,v,0} (copyLanguage P A), Countable (Sigma N.Point) ∧ N.FiniteExtension ∧
      (∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette J) ∧ ExactDisjointAge P H B N := by
  intro H B
  let K := nativeAtlas R hom (parentTrans c hom) normal nonhard hd
  let G := coherentInputs K q₀ (parentTrans c hom) (canonicalInputs hom normal nonhard c R hd)
  exact disjointLimit P H B G normal hom nonhard (parentTrans c hom) (coherent_order K q₀ (parentTrans c hom))
    (native_avoidance normal hom nonhard c)

end Native

end NspFormalization.SafeBandDisjointAge
