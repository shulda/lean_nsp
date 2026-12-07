import NspFormalization.SafeBandPlacementFamily

set_option maxHeartbeats 1500000

namespace NspFormalization.SafeBandUnion
open OrderPlacement OrderPlacement.LocalOrder SafeNativeRowCompiler
open SafeBandFamily SafeBandAlignmentFamily SafeBandPlacementFamily
open ExteriorProfiles ProfileNormalization TwoBlockRepair SafeBandUniform
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {K : Type v} {W : Bool → S → Type v} {I : S → Type v}
variable {B : K → Bool → Type v} {n : K → Nat}
variable {J : K → S → Type v} {g : ∀ k, Assignment (J k) X}
variable {Q : K → Type v} [∀ k, LinearOrder (Q k)]
variable (L : ∀ k, LocalOrder A (g k) (Q k)) (D : ∀ k, DomainReader (L k))
variable (tags : ∀ k d, Sigma (W d) → Option (B k d))
variable (band : ∀ k d, B k d → Fin (n k))
variable (w : Lifts (W := W) (X := X))

/-- Use both index families, retaining repetitions of actual points. -/
abbrev Union (W : Bool → S → Type v) (s : S) := Σ d : Bool, W d s

def unionAssignment : Assignment (Union W) X := fun s x => w x.1 s x.2

def restrict (z : Assignment (Union W) X) (d : Bool) : Assignment (W d) X :=
  fun s x => z s ⟨d,x⟩

def edgeIn (d : Bool) (e : Edge (W d)) : Edge (Union W) :=
  (⟨e.1.1,⟨d,e.1.2⟩⟩,⟨e.2.1,⟨d,e.2.2⟩⟩)

@[simp] theorem restrict_union (d : Bool) : restrict (unionAssignment w) d = w d := rfl

@[simp] theorem colour_restrict (z : Assignment (Union W) X) (d : Bool) (e : Edge (W d)) :
    colour (A := A) (restrict z d) e = colour z (edgeIn d e) := rfl

theorem finite_union (hW : ∀ d, FiniteFamily (W d)) : FiniteFamily (Union W) := by
  let : ∀ d, Finite (Sigma (W d)) := fun d => (hW d).to_finite
  let : Finite (Sigma (Union W)) := Finite.of_injective
    (fun i : Sigma (Union W) => (⟨i.2.1,⟨i.1,i.2.2⟩⟩ : Σ d : Bool, Sigma (W d))) (by
      intro i j h
      exact congrArg (fun x : Σ d : Bool, Sigma (W d) => (⟨x.2.1,⟨x.1,x.2.2⟩⟩ : Sigma (Union W))) h)
  exact FiniteFamily.of_finite

/-- The new blocks are the actual represented child values, not the
    disjoint union of the old block names. -/
abbrev UnionBlock (k : K) := {q : Q k // ∃ (d : Bool) (i : Internal tags k d),
  (L k).value i.1.1 (w d i.1.1 i.1.2) = q}

def blockOf (k : K) (d : Bool) (i : Internal tags k d) : UnionBlock L tags w k :=
  ⟨(L k).value i.1.1 (w d i.1.1 i.1.2),⟨d,i,rfl⟩⟩

noncomputable def unionTag (k : K) (i : Sigma (Union W)) : Option (UnionBlock L tags w k) := by
  classical
  exact if h : ∃ b, tags k i.2.1 ⟨i.1,i.2.2⟩ = some b then
    some (blockOf L tags w k i.2.1 ⟨⟨i.1,i.2.2⟩,h⟩)
  else none

theorem tag_none (k : K) (d : Bool) (i : Sigma (W d))
    (h : tags k d i = none) : unionTag L tags w k ⟨i.1,⟨d,i.2⟩⟩ = none := by
  classical
  simp [unionTag,h]

theorem tag_some (k : K) (d : Bool) (i : Internal tags k d) :
    unionTag L tags w k ⟨i.1.1,⟨d,i.1.2⟩⟩ = some (blockOf L tags w k d i) := by
  classical
  simp [unionTag,i.property]

theorem blocks_represented (k : K) (b : UnionBlock L tags w k) :
    ∃ i : Sigma (Union W), unionTag L tags w k i = some b := by
  obtain ⟨d,i,hi⟩ := b.property
  refine ⟨⟨i.1.1,⟨d,i.1.2⟩⟩,(tag_some L tags w k d i).trans ?_⟩
  exact congrArg some (Subtype.ext hi)

theorem finite_blocks (hW : ∀ d, FiniteFamily (W d)) (k : K) :
    Finite (UnionBlock L tags w k) := by
  let : ∀ d, Finite (Sigma (W d)) := fun d => (hW d).to_finite
  let : ∀ d, Finite (Internal tags k d) := fun _ => inferInstance
  exact Finite.of_surjective (fun i : Σ d : Bool, Internal tags k d => blockOf L tags w k i.1 i.2) (by
    intro b
    obtain ⟨d,i,hi⟩ := b.property
    exact ⟨⟨d,i⟩,Subtype.ext hi⟩)

/-- Pick any representative of a new child value. Well-definedness of
    its band will follow from the common disjoint open intervals. -/
noncomputable def unionBand (k : K) (b : UnionBlock L tags w k) : Fin (n k) :=
  let d := Classical.choose b.property
  let i := Classical.choose (Classical.choose_spec b.property)
  band k d (block tags k d i)

theorem band_unique (k : K) (hp : PlacedAt L tags band w k)
    (d d' : Bool) (i : Internal tags k d) (j : Internal tags k d')
    (he : blockOf L tags w k d i = blockOf L tags w k d' j) :
    band k d (block tags k d i) = band k d' (block tags k d' j) := by
  obtain ⟨lo,hi,_,ho,hpt⟩ := hp
  have h₁ := hpt d i.1.1 i.1.2 _ (block_tag tags k d i)
  have h₂ := hpt d' j.1.1 j.1.2 _ (block_tag tags k d' j)
  have hv := congrArg Subtype.val he
  change (L k).value i.1.1 (w d i.1.1 i.1.2) = (L k).value j.1.1 (w d' j.1.1 j.1.2) at hv
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact (not_lt_of_ge ((ho _ _ h).trans (le_of_lt h₂.2.1))) (hv ▸ h₁.2.2)
  · exact (not_lt_of_ge ((ho _ _ h).trans (le_of_lt h₁.2.1))) (hv.symm ▸ h₂.2.2)

theorem band_of (k : K) (hp : PlacedAt L tags band w k)
    (d : Bool) (i : Internal tags k d) :
    unionBand L tags band w k (blockOf L tags w k d i) = band k d (block tags k d i) := by
  let b := blockOf L tags w k d i
  let d' := Classical.choose b.property
  let j := Classical.choose (Classical.choose_spec b.property)
  have hj : blockOf L tags w k d' j = b :=
    Subtype.ext (Classical.choose_spec (Classical.choose_spec b.property))
  exact band_unique L tags band w k hp d' d j i hj

noncomputable abbrev unionBands (k : K) (b : UnionBlock L tags w k) : Nat := (unionBand L tags band w k b).val

/-- Exact classification, with the inherited linear order on actual
    child values. It includes components with no internal points. -/
theorem union_good (hw : SafeBandPlacementFamily.Good L tags band w) :
    SafeBandFamily.Good L (unionTag L tags w) (unionAssignment w) := by
  intro k
  refine ⟨?_,Subtype.val,fun _ _ h => h,?_⟩
  · rintro s ⟨d,j⟩ h
    cases hj : tags k d ⟨s,j⟩ with
    | none => exact (hw d k).1 s j hj
    | some b =>
      have hh := tag_some L tags w k d ⟨⟨s,j⟩,⟨b,hj⟩⟩
      rw [h] at hh
      cases hh
  · rintro s ⟨d,j⟩ b h
    cases hj : tags k d ⟨s,j⟩ with
    | none =>
      have hh := tag_none L tags w k d ⟨s,j⟩ hj
      rw [h] at hh
      cases hh
    | some c =>
      obtain ⟨_,_,_,hr⟩ := (hw d k).2
      have hh := tag_some L tags w k d ⟨⟨s,j⟩,⟨c,hj⟩⟩
      rw [h] at hh
      have he := Option.some.inj hh
      exact ⟨(hr s j c hj).1,congrArg Subtype.val he.symm⟩

/-- Different old blocks on one side have different actual values. -/
theorem block_ne_iff (hw : SafeBandPlacementFamily.Good L tags band w)
    (k : K) (d : Bool) (i j : Internal tags k d) :
    blockOf L tags w k d i ≠ blockOf L tags w k d j ↔
      block tags k d i ≠ block tags k d j := by
  obtain ⟨p,hp,_,hr⟩ := (hw d k).2
  have hi := (hr i.1.1 i.1.2 _ (block_tag tags k d i)).2
  have hj := (hr j.1.1 j.1.2 _ (block_tag tags k d j)).2
  constructor
  · intro hn he
    apply hn
    apply Subtype.ext
    exact hi.trans ((congrArg p he).trans hj.symm)
  · intro hn he
    apply hn
    apply hp
    exact hi.symm.trans ((congrArg Subtype.val he).trans hj)

/-- The selected hidden pairs on either original side are exactly the
    restriction of the union's hidden pairs. In particular new cross-side
    ties cannot change the visibility of an old edge. -/
theorem hidden_in (hw : SafeBandPlacementFamily.Good L tags band w)
    (k : K) (hp : PlacedAt L tags band w k) (d : Bool) (e : Edge (W d)) :
    Hidden (unionTag L tags w k) (unionBands L tags band w k) (edgeIn d e) ↔
      Hidden (tags k d) (natBands band d k) e := by
  rcases e with ⟨i,j⟩
  cases hi : tags k d i with
  | none =>
    have he := tag_none L tags w k d i hi
    simp [Hidden,edgeIn,hi,he]
  | some b =>
    cases hj : tags k d j with
    | none =>
      have he := tag_none L tags w k d j hj
      simp [Hidden,edgeIn,hj,he]
    | some c =>
      let x : Internal tags k d := ⟨i,⟨b,hi⟩⟩
      let y : Internal tags k d := ⟨j,⟨c,hj⟩⟩
      have hx := tag_some L tags w k d x
      have hy := tag_some L tags w k d y
      have hb : block tags k d x = b := Option.some.inj ((block_tag tags k d x).symm.trans hi)
      have hc : block tags k d y = c := Option.some.inj ((block_tag tags k d y).symm.trans hj)
      have hxb : unionBands L tags band w k (blockOf L tags w k d x) = (band k d b).val :=
        congrArg Fin.val ((band_of L tags band w k hp d x).trans (congrArg (band k d) hb))
      have hyb : unionBands L tags band w k (blockOf L tags w k d y) = (band k d c).val :=
        congrArg Fin.val ((band_of L tags band w k hp d y).trans (congrArg (band k d) hc))
      have hne := block_ne_iff L tags band w hw k d x y
      rw [hb,hc] at hne
      change unionTag L tags w k ⟨i.1,⟨d,i.2⟩⟩ = _ at hx
      change unionTag L tags w k ⟨j.1,⟨d,j.2⟩⟩ = _ at hy
      simp [Hidden,edgeIn,hi,hj,hx,hy,hxb,hyb,hne]

/-- A hidden edge of any classified assignment has a genuinely realized
    strict colour in its own chart, regardless of the choice of sign. -/
theorem strict_of_hidden {V : S → Type v} {C : K → Type v} [∀ k, LinearOrder (C k)]
    (t : ∀ k, Sigma V → Option (C k)) (b : ∀ k, C k → Nat)
    {z : Assignment V X} (hz : SafeBandFamily.Good L t z)
    (k : K) (e : Edge V) (he : Hidden (t k) (b k) e) :
    ∃ sg : Bool, SignRealized (L k) sg (colour z e) := by
  obtain ⟨p,q,hp,hq,hn,_⟩ := he
  obtain ⟨v,hv,hr⟩ := (hz k).2
  obtain ⟨h₁,hv₁⟩ := hr e.1.1 e.1.2 p hp
  obtain ⟨h₂,hv₂⟩ := hr e.2.1 e.2.2 q hq
  apply (strict_iff_sign (L k)).mp
  refine ⟨z e.1.1 e.1.2,z e.2.1 e.2.2,h₁,h₂,?_,rfl⟩
  rw [hv₁,hv₂]
  exact fun h => hn (hv.injective h)

/-- Equal actual points have a visible edge in every chart. -/
theorem equal_visible (k : K) {V : S → Type v} {C : K → Type v} [∀ k, LinearOrder (C k)]
    (t : ∀ k, Sigma V → Option (C k)) (b : ∀ k, C k → Nat)
    {z : Assignment V X} (hz : SafeBandFamily.Good L t z)
    (s : S) (x y : V s) (h : z s x = z s y) :
    ¬ Hidden (t k) (b k) (⟨s,x⟩,⟨s,y⟩) := by
  rintro ⟨p,q,hp,hq,hn,_⟩
  obtain ⟨v,hv,hr⟩ := (hz k).2
  apply hn
  apply hv.injective
  exact (hr s x p hp).2.symm.trans ((congrArg ((L k).value s) h).trans (hr s y q hq).2)


/-- The normalization of the union preserves equality of every pair of
    actual real points, not just the equalities named in the common base. -/
theorem equality_preserved {V : S → Type v} {C : K → Type v} [∀ k, LinearOrder (C k)]
    (t : ∀ k, Sigma V → Option (C k)) (b : ∀ k, C k → Nat)
    {f z : Assignment V X} (hf : SafeBandFamily.Good L t f)
    (hz : SafeBandFamily.Good L t z) (he : ExtendsFamily L D t b f z)
    (s : S) (x y : V s) : z s x = z s y ↔ f s x = f s y := by
  constructor
  · intro h
    have hc := he.1 (⟨s,x⟩,⟨s,y⟩) (fun k => equal_visible L k t b hz s x y h)
    exact (A.identity_iff s _ _).mp (hc.symm.trans ((A.identity_iff s _ _).mpr h))
  · intro h
    have hc := he.1 (⟨s,x⟩,⟨s,y⟩) (fun k => equal_visible L k t b hf s x y h)
    exact (A.identity_iff s _ _).mp (hc.trans ((A.identity_iff s _ _).mpr h))

section Normalize
open SafeComponentIndependence Cslib.Complexity
variable [Finite K] [∀ k, DenselyOrdered (Q k)] [∀ k, NoMinOrder (Q k)] [∀ k, NoMaxOrder (Q k)]
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hsep : ∀ k l, k ≠ l → ∀ s x, (L k).Domain s x → ¬ (L l).Domain s x)
variable (ref : K → S) (P : ∀ k, Geometry (L k) (ref k))
variable (hn : ∀ T : S → Type v, TriangleNormal A T)
variable (hh : ∀ T : S → Type v, ExtendsFiniteIsomorphisms A T)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hJ : ∀ k, FiniteFamily (J k)) (hW : ∀ d, FiniteFamily (W d))

include P hn hh hno hJ hW hsep in
/-- Normalize the actual union of two placed realizations. Every
    projected colour of either side survives exactly: at a hidden edge
    the old maximality gives reverse inclusion. Equal real points remain
    equal, and no new equalities of real points are created. -/
theorem normalize_union (hw : SafeBandPlacementFamily.Good L tags band w)
    (hp : ∀ k, PlacedAt L tags band w k)
    (hm : ∀ d k, NormalAt L D (fun k => tags k d) (natBands band d) (w d) k) :
    ∃ z : Assignment (Union W) X,
      SafeBandFamily.Good L (unionTag L tags w) z ∧
      (∀ k, NormalAt L D (unionTag L tags w) (unionBands L tags band w) z k) ∧
      (∀ s x y, z s x = z s y ↔ unionAssignment w s x = unionAssignment w s y) ∧
      ∀ d, ExtendsFamily L D (fun k => tags k d) (natBands band d) (w d) (restrict z d) ∧
        ExtendsFamily L D (fun k => tags k d) (natBands band d) (restrict z d) (w d) := by
  have hf := union_good L tags band w hw
  obtain ⟨z,hz,he,hmax⟩ := normalize_family L D (unionTag L tags w)
    (unionBands L tags band w) hsep ref P hn hh hno hJ (finite_union hW)
    (blocks_represented L tags w) (unionAssignment w) hf
  refine ⟨z,hz,hmax,equality_preserved L D (unionTag L tags w) (unionBands L tags band w) hf hz he,?_⟩
  intro d
  have hvisible (e : Edge (W d)) (h : ∀ k, ¬ Hidden (tags k d) (natBands band d k) e) :
      colour (A := A) (restrict z d) e = colour (w d) e :=
    he.1 (edgeIn d e) (fun k h' => h k ((hidden_in L tags band w hw k (hp k) d e).mp h'))
  have hforward (k : K) (e : Edge (W d)) (h : Hidden (tags k d) (natBands band d k) e) :
      (SafeBandProfiles.exteriorRule (L k) (D k)).Includes () (colour (w d) e) (colour (restrict z d) e) :=
    he.2 k (edgeIn d e) ((hidden_in L tags band w hw k (hp k) d e).mpr h)
  refine ⟨⟨hvisible,hforward⟩,⟨fun e h => (hvisible e h).symm,?_⟩⟩
  intro k e h
  have hhidden := (hidden_in L tags band w hw k (hp k) d e).mpr h
  have hstrict := strict_of_hidden L (unionTag L tags w) (unionBands L tags band w) hz k (edgeIn d e) hhidden
  exact hm d k e h _ hstrict (hforward k e h)

end Normalize

/-- Common intervals force the order of the new block names whenever
    their bands differ. -/
theorem union_band_order (k : K) (hp : PlacedAt L tags band w k)
    (b c : UnionBlock L tags w k)
    (h : unionBands L tags band w k b < unionBands L tags band w k c) : b < c := by
  obtain ⟨d,i,hi⟩ := b.property
  obtain ⟨d',j,hj⟩ := c.property
  have hb : blockOf L tags w k d i = b := Subtype.ext hi
  have hc : blockOf L tags w k d' j = c := Subtype.ext hj
  have hband₁ := band_of L tags band w k hp d i
  have hband₂ := band_of L tags band w k hp d' j
  rw [hb] at hband₁
  rw [hc] at hband₂
  have hlt : band k d (block tags k d i) < band k d' (block tags k d' j) := by
    rw [← hband₁,← hband₂]
    exact h
  obtain ⟨lo,upper,_,ho,hpt⟩ := hp
  have h₁ := hpt d i.1.1 i.1.2 _ (block_tag tags k d i)
  have h₂ := hpt d' j.1.1 j.1.2 _ (block_tag tags k d' j)
  change b.val < c.val
  rw [← hi,← hj]
  exact lt_trans (lt_of_lt_of_le h₁.2.2 (ho _ _ hlt)) h₂.2.1

/-- The order preserved by normalization implies the band comparisons
    required for the projected age, also on the new cross-side edges. -/
theorem band_good_after (hp : ∀ k, PlacedAt L tags band w k)
    {z : Assignment (Union W) X} (hz : SafeBandFamily.Good L (unionTag L tags w) z) :
    BandGood L (unionTag L tags w) (unionBands L tags band w) z := by
  intro k
  obtain ⟨he,p,hm,hr⟩ := hz k
  exact ⟨he,p,hm.injective,fun b c h => hm (union_band_order L tags band w k (hp k) b c h),hr⟩

end NspFormalization.SafeBandUnion
