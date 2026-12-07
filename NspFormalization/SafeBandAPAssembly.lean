import NspFormalization.SafeBandProjectedAP

set_option maxHeartbeats 1500000

namespace NspFormalization.SafeBandAPAssembly
open TopSlice OrbitAvoidance CoordinateForest ActualCutForest ReferenceRankPlacement
open OrderPlacement OrderPlacement.LocalOrder SafeNativeRowCompiler
open SafeBandCharts SafeBandUniform SafeBandProfiles ExteriorProfiles
open ProfileNormalization SafeBandFamily SafeBandAlignmentFamily SafeBandCorrespondence
open SafeBandGeometry SafeBandProjectedAP SafeComponentIndependence Cslib.Complexity BinaryExtraction

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y T : Type v} {C : Chart A Y}
attribute [local instance] Atlas.order

section Native
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

noncomputable def canonicalInputs (c : CutIndex A) {q₀ : c.Point}
    (R : T → SelectedRank (SafeParentChart.chart c.invariant) q₀)
    (hd : DistinctTypes R hom (parentTrans c hom) normal nonhard) :
    AtlasGeometry (nativeAtlas R hom (parentTrans c hom) normal nonhard hd) where
  ref t := (R t).ref
  geo t q := canonicalGeometry c (R t) hom normal nonhard q
  frameFinite t _ := refSlot_finite (R t).ref
  dense t q := completion_dense (R t) hom (parentTrans c hom) normal nonhard q
  noMin t q := completion_noMin (R t) hom (parentTrans c hom) normal nonhard q
  noMax t q := completion_noMax (R t) hom (parentTrans c hom) normal nonhard q
  nonempty t q := completion_nonempty (R t) hom (parentTrans c hom) normal nonhard q

noncomputable def rootInputs {q₀ : ULift.{v} Unit}
    (R : T → SelectedRank (rootChart A) q₀)
    (hd : DistinctTypes R hom (root_trans A) normal nonhard) :
    AtlasGeometry (nativeAtlas R hom (root_trans A) normal nonhard hd) where
  ref t := (R t).ref
  geo t q := rootGeometry (R t) hom normal nonhard q
  frameFinite t _ := refSlot_finite (R t).ref
  dense t q := completion_dense (R t) hom (root_trans A) normal nonhard q
  noMin t q := completion_noMin (R t) hom (root_trans A) normal nonhard q
  noMax t q := completion_noMax (R t) hom (root_trans A) normal nonhard q
  nonempty t q := completion_nonempty (R t) hom (root_trans A) normal nonhard q

end Native

section Union
open SafeBandUnion SafeBandPlacementFamily
variable (H : Atlas C T)
variable {W : Bool → S → Type v} (lab : ∀ (_ : T) (d : Bool), Sigma (W d) → Nat)
def unionLabel (t : T) (i : Sigma (Union W)) : Nat := lab t i.2.1 ⟨i.1,i.2.2⟩

variable {K : Type v} {B : K → Bool → Type v} {n : K → Nat}
variable (ky : K → T × Y)
abbrev L := sourceCharts H ky
abbrev D := sourceReaders H ky
variable (tags : ∀ k d, Sigma (W d) → Option (B k d))
variable (band : ∀ k d, B k d → Fin (n k))
variable (w : ∀ d, Assignment (W d) X)
variable (hp : ∀ k, PlacedAt (L H ky) tags band w k)
variable (hw : SafeBandPlacementFamily.Good (L H ky) tags band w)
variable (hl : ∀ d, LabelsAt (fun t => lab t d) ky (fun k => tags k d) (natBands band d))
variable (hc : ∀ d, Covered H ky (w d))

include hl hp in
theorem union_labels : LabelsAt (unionLabel lab) ky (unionTag (L H ky) tags w)
    (unionBands (L H ky) tags band w) := by
  rintro k ⟨s,⟨d,i⟩⟩ b hb
  cases h : tags k d ⟨s,i⟩ with
  | none =>
    have hh := tag_none (L H ky) tags w k d ⟨s,i⟩ h
    rw [hb] at hh
    cases hh
  | some c =>
    let j : Internal tags k d := ⟨⟨s,i⟩,⟨c,h⟩⟩
    have hh := tag_some (L H ky) tags w k d j
    change unionTag (L H ky) tags w k ⟨s,⟨d,i⟩⟩ = _ at hh
    have he := Option.some.inj (hh.symm.trans hb)
    have hblock : block tags k d j = c :=
      Option.some.inj ((block_tag tags k d j).symm.trans h)
    change (unionBand (L H ky) tags band w k b).val = lab (ky k).1 d ⟨s,i⟩
    rw [← he,band_of (L H ky) tags band w k (hp k) d j,hblock]
    exact hl d k ⟨s,i⟩ c h

include hc in
theorem union_covered : Covered H ky (unionAssignment w) := by
  rintro k ⟨s,⟨d,i⟩⟩ hi
  exact hc d k ⟨s,i⟩ hi


variable {z : Assignment (Union W) X}
variable (hz : BandGood (L H ky) (unionTag (L H ky) tags w)
  (unionBands (L H ky) tags band w) z)
variable (hcz : Covered H ky z)

include hp hw hl hc hz hcz in
/-- Each old projected diagram is retained by the normalized union,
    even if points of different sides now have a common child value. -/
theorem match_of_union (d : Bool)
    (he : ExtendsFamily (L H ky) (D H ky) (fun k => tags k d) (natBands band d)
      (w d) (restrict z d))
    (he' : ExtendsFamily (L H ky) (D H ky) (fun k => tags k d) (natBands band d)
      (restrict z d) (w d)) :
    Match H (fun t => lab t d) (w d) (restrict z d) := by
  intro i j
  let e : Edge (W d) := (i,j)
  let eu := edgeIn d e
  have hh (k : K) := tag_hidden H (fun t => lab t d) ky
    (fun k => tags k d) (natBands band d) (hw d) (hl d) k e
  have hu (k : K) := tag_hidden H (unionLabel lab) ky
    (unionTag (L H ky) tags w) (unionBands (L H ky) tags band w) hz
    (union_labels H lab ky tags band w hp hl) k eu
  have eqh (k : K) := hidden_in (L H ky) tags band w hw k (hp k) d e
  by_cases h : ∃ k, Hidden (tags k d) (natBands band d k) e
  · obtain ⟨k,hk⟩ := h
    have ha := (hh k).mp hk
    have hb := (hu k).mp ((eqh k).mpr hk)
    change H.HiddenAt (ky k) (fun t => lab t d i) (fun t => lab t d j)
      ((restrict z d) i.1 i.2) ((restrict z d) j.1 j.2) at hb
    rw [H.project_hidden ha,H.project_hidden hb]
    apply congrArg Sum.inr
    ext x
    exact ⟨he.2 k e hk x,he'.2 k e hk x⟩
  · have ha : ¬ ∃ k, H.HiddenAt k (fun t => lab t d i) (fun t => lab t d j)
        (w d i.1 i.2) (w d j.1 j.2) := by
      rintro ⟨k,hk⟩
      obtain ⟨l,hl'⟩ := hc d k i hk.1
      subst k
      exact h ⟨l,(hh l).mpr hk⟩
    have hb : ¬ ∃ k, H.HiddenAt k (fun t => lab t d i) (fun t => lab t d j)
        ((restrict z d) i.1 i.2) ((restrict z d) j.1 j.2) := by
      rintro ⟨k,hk⟩
      obtain ⟨l,hl'⟩ := hcz k eu.1 hk.1
      subst k
      exact h ⟨l,(eqh l).mp ((hu l).mpr hk)⟩
    rw [H.project_visible ha,H.project_visible hb]
    exact congrArg Sum.inl (he.1 e (fun k hk => h ⟨k,hk⟩)).symm

end Union

section Normalize
open SafeBandUnion SafeBandPlacementFamily
variable (H : Atlas C T) {W : Bool → S → Type v} {I : S → Type v}
variable (lab : ∀ (_ : T) (d : Bool), Sigma (W d) → Nat)
variable {K : Type v} {B : K → Bool → Type v} {n : K → Nat}
variable (ky : K → T × Y)
variable (tags : ∀ k d, Sigma (W d) → Option (B k d))
variable (band : ∀ k d, B k d → Fin (n k))
variable (w : ∀ d, Assignment (W d) X)
variable (idx : ∀ d s, I s → W d s)
variable (G : AtlasGeometry H)
variable [Finite K] [Finite S] [DecidableEq S]
variable [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ U : S → Type v, ExtendsFiniteIsomorphisms A U)
variable (normal : ∀ U : S → Type v, TriangleNormal A U)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hW : ∀ d, FiniteFamily (W d))

/-- The output is a valid, normalized lift on both index families,
    with an exact copy of each projected input and the common base identified. -/
def Amalgam (z : Assignment (Union W) X) : Prop :=
  LiftValid H (unionLabel lab) z ∧ LiftMaximal H (unionLabel lab) z ∧
  (∀ s i, z s ⟨false,idx false s i⟩ = z s ⟨true,idx true s i⟩) ∧
  ∀ d, Match H (fun t => lab t d) (w d) (restrict z d)

include G hom normal nonhard hW in
theorem normalize_placed
    (hsep : ∀ k l, k ≠ l → ∀ s x, (L H ky k).Domain s x → ¬ (L H ky l).Domain s x)
    (hw : SafeBandPlacementFamily.Good (L H ky) tags band w)
    (hp : ∀ k, PlacedAt (L H ky) tags band w k)
    (hl : ∀ d, LabelsAt (fun t => lab t d) ky (fun k => tags k d) (natBands band d))
    (hc : ∀ d, Covered H ky (w d))
    (hm : ∀ d, LiftMaximal H (fun t => lab t d) (w d))
    (hs : Shared idx w) :
    ∃ z, Amalgam H lab w idx z := by
  let : ∀ k : K, DenselyOrdered (H.Value (ky k).1 (ky k).2) := fun k => G.dense _ _
  let : ∀ k : K, NoMinOrder (H.Value (ky k).1 (ky k).2) := fun k => G.noMin _ _
  let : ∀ k : K, NoMaxOrder (H.Value (ky k).1 (ky k).2) := fun k => G.noMax _ _
  have hn : ∀ d k, NormalAt (L H ky) (D H ky) (fun k => tags k d) (natBands band d) (w d) k :=
    fun d => tags_of_normal H (fun t => lab t d) ky _ _ (hw d) (hl d) (hm d)
  obtain ⟨z,hz,hmax,heq,hext⟩ := normalize_union (L H ky) (D H ky) tags band w hsep
    (fun k => G.ref (ky k).1) (fun k => G.geo _ _) normal hom nonhard
    (fun k => G.frameFinite _ _) hW hw hp hn
  have hgood := band_good_after (L H ky) tags band w hp hz
  have hstart := band_good_after (L H ky) tags band w hp (union_good (L H ky) tags band w hw)
  have hc' := covered_after H ky (unionTag (L H ky) tags w) (unionBands (L H ky) tags band w)
    hstart hgood (full_edge_transitive hom) (union_covered H ky w hc)
  have hlabel := union_labels H lab ky tags band w hp hl
  refine ⟨z,valid_of_tags H (unionLabel lab) ky _ _ hgood hlabel hc',
    normal_of_tags H (unionLabel lab) ky _ _ hgood hlabel hc' hmax,?_,?_⟩
  · intro s i
    exact (heq s ⟨false,idx false s i⟩ ⟨true,idx true s i⟩).mpr (hs s i)
  · intro d
    exact match_of_union H lab ky tags band w hp hw hl hc hgood hc' d (hext d).1 (hext d).2

end Normalize


section Assembly
open SafeBandUnion SafeBandPlacementFamily
variable (H : Atlas C T) (G : AtlasGeometry H)
variable {W : Bool → S → Type v} {I : S → Type v} {n : T → Nat}
variable (lab : ∀ t d, Sigma (W d) → Fin (n t))
variable (w : ∀ d, Assignment (W d) X)
variable (idx : ∀ d s, I s → W d s)
variable [Finite T] [Finite S] [DecidableEq S]
variable [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ U : S → Type v, ExtendsFiniteIsomorphisms A U)
variable (normal : ∀ U : S → Type v, TriangleNormal A U)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hW : ∀ d, FiniteFamily (W d)) (hI : FiniteFamily I)

include G hom normal nonhard hW hI in
/-- Having identified the fine base, place both actual diagrams into
    common band intervals, then normalize their actual union. -/
theorem amalgamate_shared
    (hv : ∀ d, LiftValid H (labels lab d) (w d))
    (hm : ∀ d, LiftMaximal H (labels lab d) (w d))
    (hs : Shared idx w)
    (hl : ∀ t (i : Sigma I), lab t false ⟨i.1,idx false i.1 i.2⟩ =
      lab t true ⟨i.1,idx true i.1 i.2⟩) :
    ∃ z, Amalgam H (fun t d i => (lab t d i).val) w idx z := by
  let K := Key (C := C) (T := T) w
  let ky := key (C := C) (T := T) w
  let L₀ := FChart H w
  let D₀ := FReader H w
  let tags := FTag H w
  let bands := FBand H w lab
  let : Finite K := finite_key w hW
  let : ∀ k : K, DenselyOrdered (FValue H w k) := fun k => G.dense k.1 k.2.val
  let : ∀ k : K, NoMinOrder (FValue H w k) := fun k => G.noMin k.1 k.2.val
  let : ∀ k : K, NoMaxOrder (FValue H w k) := fun k => G.noMax k.1 k.2.val
  let : ∀ k : K, Nonempty (FValue H w k) := fun k => G.nonempty k.1 k.2.val
  let : ∀ k : K, ∀ d, Finite (FBlock H w k d) :=
    fun k d => finite_children L₀ w hW k d
  have hw : SafeBandPlacementFamily.Good L₀ tags bands w := family_good H w lab hv
  have hb : SharedBands tags bands idx :=
    shared_bands L₀ w (FLabel w lab) idx (valid_classification H w lab hv) (fun k i => hl k.1 i)
  obtain ⟨a,hfix,_,hg,hp,_⟩ := place_family L₀ D₀ tags bands idx
    (separated H w) (fun k d b => represented_children L₀ w k d b)
    (fun k => G.ref k.1) (fun k => G.geo k.1 k.2.val) normal hom hW hI w hw hs hb
  let u := moved a w
  have hm' : ∀ d, LiftMaximal H (labels lab d) (u d) :=
    fun d => maximal_move H (a d) (labels lab d) hom (hm d)
  have hc : ∀ d, Covered H ky (u d) := fun d =>
    covered_after H ky (fun k => tags k d) (natBands bands d)
      (hw d) (hg d) (full_edge_transitive hom) (covered H w d)
  have hshared : Shared idx u := fun s i => (hfix false s i).trans ((hs s i).trans (hfix true s i).symm)
  obtain ⟨z,hv',hm'',hs',he⟩ := normalize_placed H (fun t d i => (lab t d i).val)
    ky tags bands u idx G hom normal nonhard hW (separated H w) hg hp
    (family_labels H w lab hv) hc hm' hshared
  refine ⟨z,hv',hm'',hs',?_⟩
  intro d i j
  exact (match_move H (a d) (labels lab d) hom i j).trans (he d i j)

end Assembly


section CoherentAssembly
open SafeBandUnion SafeBandPlacementFamily
variable (H : Atlas C T) (G : AtlasGeometry H)
variable (q₀ : Y) (trans : Hom.Transitive C.action)
variable {W : Bool → S → Type v} {I : S → Type v} {n : T → Nat}
variable (lab : ∀ t d, Sigma (W d) → Fin (n t))
variable (w : ∀ d, Assignment (W d) X)
variable (idx : ∀ d s, I s → W d s)
variable [Finite T] [Finite S] [DecidableEq S]
variable [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ U : S → Type v, ExtendsFiniteIsomorphisms A U)
variable (normal : ∀ U : S → Type v, TriangleNormal A U)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hW : ∀ d, FiniteFamily (W d)) (hI : FiniteFamily I)

include G hom normal nonhard hW hI in
/-- Indexed amalgamation of normalized lifts, with no assumption that
    the common base or either lifted index family has distinct real points. -/
theorem amalgamate_indexed
    (hv : ∀ d, LiftValid (coherentAtlas H q₀ trans) (labels lab d) (w d))
    (hm : ∀ d, LiftMaximal (coherentAtlas H q₀ trans) (labels lab d) (w d))
    (he : Match (coherentAtlas H q₀ trans)
      (fun t (i : Sigma I) => labels lab false t ⟨i.1,idx false i.1 i.2⟩)
      (base (idx false) (w false)) (base (idx true) (w true)))
    (hl : ∀ t (i : Sigma I), lab t false ⟨i.1,idx false i.1 i.2⟩ =
      lab t true ⟨i.1,idx true i.1 i.2⟩) :
    ∃ z, Amalgam (coherentAtlas H q₀ trans) (fun t d i => (lab t d i).val) w idx z := by
  let H' := coherentAtlas H q₀ trans
  let G' := coherentInputs H q₀ trans G
  obtain ⟨z,hv₁,hm₁,hproj,hfine⟩ :=
    align_first H' w lab idx G' hom normal nonhard trans hW hI hv hm he
  obtain ⟨a,ha⟩ := align_repeated (base (idx false) z) (base (idx true) (w true)) hI hom hfine
  let u : ∀ d, Assignment (W d) X := fun d =>
    Bool.rec (motive := fun d => Assignment (W d) X) (movedFrame z a) (w true) d
  have huv : ∀ d, LiftValid H' (labels lab d) (u d) := by
    intro d
    cases d
    · exact valid_move H a (labels lab false) q₀ trans hv₁
    · exact hv true
  have hum : ∀ d, LiftMaximal H' (labels lab d) (u d) := by
    intro d
    cases d
    · exact maximal_move H' a (labels lab false) hom hm₁
    · exact hm true
  have hus : Shared idx u := ha
  have hup : ∀ d, Match H' (labels lab d) (w d) (u d) := by
    intro d i j
    cases d
    · exact (hproj i j).trans (match_move H' a (labels lab false) hom i j)
    · rfl
  obtain ⟨r,hv₂,hm₂,hs₂,hmatch⟩ :=
    amalgamate_shared H' G' lab u idx hom normal nonhard hW hI huv hum hus hl
  exact ⟨r,hv₂,hm₂,hs₂,fun d i j => (hup d i j).trans (hmatch d i j)⟩

end CoherentAssembly


section NativeAssembly
open SafeBandUnion
variable {W : Bool → S → Type v} {I : S → Type v} {n : T → Nat}
variable (lab : ∀ t d, Sigma (W d) → Fin (n t))
variable (w : ∀ d, Assignment (W d) X)
variable (idx : ∀ d s, I s → W d s)
variable [Finite T] [Finite S] [DecidableEq S]
variable [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ U : S → Type v, ExtendsFiniteIsomorphisms A U)
variable (normal : ∀ U : S → Type v, TriangleNormal A U)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hW : ∀ d, FiniteFamily (W d)) (hI : FiniteFamily I)

include hW hI in
/-- Actual indexed AP at a canonical forest parent, with geometry
    supplied by the native rank theorem. -/
theorem canonical_amalgamate (c : CutIndex A) (q₀ : c.Point)
    (R : T → SelectedRank (SafeParentChart.chart c.invariant) q₀)
    (hd : DistinctTypes R hom (parentTrans c hom) normal nonhard) :
    let H := nativeAtlas R hom (parentTrans c hom) normal nonhard hd
    let H' := coherentAtlas H q₀ (parentTrans c hom)
    (∀ d, LiftValid H' (labels lab d) (w d)) →
    (∀ d, LiftMaximal H' (labels lab d) (w d)) →
    Match H' (fun t (i : Sigma I) => labels lab false t ⟨i.1,idx false i.1 i.2⟩)
      (base (idx false) (w false)) (base (idx true) (w true)) →
    (∀ t (i : Sigma I), lab t false ⟨i.1,idx false i.1 i.2⟩ =
      lab t true ⟨i.1,idx true i.1 i.2⟩) →
    ∃ z, Amalgam H' (fun t d i => (lab t d i).val) w idx z := by
  dsimp only
  exact amalgamate_indexed _ (canonicalInputs hom normal nonhard c R hd) q₀
    (parentTrans c hom) lab w idx hom normal nonhard hW hI

include hW hI in
/-- The universal upper cut is handled by the actual one-point root. -/
theorem root_amalgamate (q₀ : ULift.{v} Unit)
    (R : T → SelectedRank (rootChart A) q₀)
    (hd : DistinctTypes R hom (root_trans A) normal nonhard) :
    let H := nativeAtlas R hom (root_trans A) normal nonhard hd
    let H' := coherentAtlas H q₀ (root_trans A)
    (∀ d, LiftValid H' (labels lab d) (w d)) →
    (∀ d, LiftMaximal H' (labels lab d) (w d)) →
    Match H' (fun t (i : Sigma I) => labels lab false t ⟨i.1,idx false i.1 i.2⟩)
      (base (idx false) (w false)) (base (idx true) (w true)) →
    (∀ t (i : Sigma I), lab t false ⟨i.1,idx false i.1 i.2⟩ =
      lab t true ⟨i.1,idx true i.1 i.2⟩) →
    ∃ z, Amalgam H' (fun t d i => (lab t d i).val) w idx z := by
  dsimp only
  exact amalgamate_indexed _ (rootInputs hom normal nonhard R hd) q₀
    (root_trans A) lab w idx hom normal nonhard hW hI

end NativeAssembly

end NspFormalization.SafeBandAPAssembly
