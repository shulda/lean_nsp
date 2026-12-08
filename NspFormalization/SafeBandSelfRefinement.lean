import NspFormalization.SafeBandComparisonAges

set_option maxHeartbeats 1500000

namespace NspFormalization.SafeBandSelfRefinement
open SafeBandCorrespondence SafeBandProjectedAP SafeBandProjectedAge
open SafeBandListReduction SafeBandRecurrence SafeBandComparisonAges
open SafeBandProfiles SafeBandUniform ExteriorProfiles TwoBlockRepair SafeNativeRowCompiler
open OrderPlacement OrderPlacement.LocalOrder SafeComponentIndependence
open TopSlice CutGeometry TopCuts CutMapFactorization SafeBandCharts
open SafeBandGeometry RankTransversal BinaryExtraction Cslib.Complexity

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y T : Type v} {C : Chart A Y}
attribute [local instance] Atlas.order

section Local
variable {J : S → Type v} {g : Assignment J X} {Q : Type v} [LinearOrder Q]
variable (L : LocalOrder A g Q) (D : DomainReader L) {s : S}

/-- Both repeated-spoke squares of a strict colour contain all tied pairs. -/
def TiedSquares (d : A.Colour s s) : Prop :=
  ∀ x y, L.Domain s x → L.Domain s y → L.value s x = L.value s y →
    Triangle A s s s (A.colour s s x y) d d ∧
    Triangle A s s s (A.colour s s x y) (A.converse s s d) (A.converse s s d)

theorem strict_converse {d : A.Colour s s} (hd : L.Forward d) :
    StrictPalette L s s (A.converse s s d) := by
  obtain ⟨x,y,hx,hy,hlt,he⟩ := hd
  refine ⟨y,x,hy,hx,ne_of_gt hlt,?_⟩
  rw [A.colour_converse,he]

/-- Every safe forward colour and its converse attain the same maximal
    exterior profile.  All realized maximal strict self colours have it. -/
theorem safe_profile (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {d p : A.Colour s s} (hd : L.Forward d) (hs : L.SafeMenu d)
    (hp : StrictPalette L s s p)
    (hm : BlockPair.Maximal (C := L) (R := exteriorRule L D) (level := ()) p) :
    (exteriorRule L D).Includes () p d ∧
    (exteriorRule L D).Includes () d p ∧
    (exteriorRule L D).Includes () p (A.converse s s d) ∧
    (exteriorRule L D).Includes () (A.converse s s d) p := by
  have h := safe_self_includes L D hom hs ((strict_iff_sign L).mp hp)
  exact ⟨h.1,hm d ⟨true,hd⟩ h.1,h.2,hm _ ((strict_iff_sign L).mp (strict_converse L hd)) h.2⟩

theorem safe_maximal (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {d : A.Colour s s} (hs : L.SafeMenu d) :
    BlockPair.Maximal (C := L) (R := exteriorRule L D) (level := ()) d ∧
    BlockPair.Maximal (C := L) (R := exteriorRule L D) (level := ()) (A.converse s s d) := by
  exact ⟨fun _ h _ => (safe_self_includes L D hom hs h).1,
    fun _ h _ => (safe_self_includes L D hom hs h).2⟩

/-- Repeated-spoke squares from the ambient lower cut.  No selector on
    tied menus is needed. -/
theorem tiedSquares_of_cut [Finite S] [DecidableEq S]
    [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)] [Infinite (X s)]
    (normal : ∀ F : S → Type v, TriangleNormal A F)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (floor : AboveFloor A s E)
    (htie : ∀ x y, L.Domain s x → L.Domain s y → (L.value s x = L.value s y ↔ E.r x y))
    {d : A.Colour s s} (hd : L.Forward d) : TiedSquares L d := by
  obtain ⟨a,b,ha,hb,hab,he⟩ := hd
  have hout : ¬ E.r a b := fun h => (ne_of_lt hab) ((htie a b ha hb).mpr h)
  intro x y hx hy ht
  have hxy := (htie x y hx hy).mp ht
  obtain ⟨z,hxz,hyz⟩ := TransversalCuts.square_contains normal hom nonhard hE floor hout x y hxy
  have hrev : ¬ E.r b a := fun h => hout (E.iseqv.symm h)
  obtain ⟨w,hxw,hyw⟩ := TransversalCuts.square_contains normal hom nonhard hE floor hrev x y hxy
  exact ⟨⟨x,y,z,rfl,hyz.trans he,hxz.trans he⟩,
    ⟨x,y,w,rfl,hyw.trans ((A.colour_converse _ _ _ _).trans (congrArg (A.converse s s) he)),
      hxw.trans ((A.colour_converse _ _ _ _).trans (congrArg (A.converse s s) he))⟩⟩


/-- Replacing a strict same-component self edge by the safe colour in
    the target order leaves each tied edge unchanged. -/
noncomputable def refineSelf (d : A.Colour s s) (x y : X s) (a b : Q) :
    A.Colour s s := by
  classical
  exact if L.value s x = L.value s y then A.colour s s x y else safeCross d a b

theorem refineSelf_tied {d : A.Colour s s} {x y : X s} {a b : Q}
    (h : L.value s x = L.value s y) :
    refineSelf L d x y a b = A.colour s s x y := by
  classical
  simp [refineSelf,h]

theorem refineSelf_strict {d : A.Colour s s} {x y : X s} {a b : Q}
    (h : L.value s x ≠ L.value s y) :
    refineSelf L d x y a b = safeCross d a b := by
  classical
  simp [refineSelf,h]

theorem refineSelf_realized {d : A.Colour s s} (hd : L.Forward d)
    (x y : X s) {a b : Q} (h : L.value s x = L.value s y ↔ a = b) :
    ∃ z w, A.colour s s z w = refineSelf L d x y a b := by
  by_cases hxy : L.value s x = L.value s y
  · rw [refineSelf_tied L hxy]
    exact ⟨x,y,rfl⟩
  · rw [refineSelf_strict L hxy]
    exact (L.safe_fits hd (fun he => hxy (h.mpr he))).realized L

theorem refineSelf_converse {d : A.Colour s s} (hd : L.Forward d)
    (x y : X s) {a b : Q} (h : L.value s x = L.value s y ↔ a = b) :
    refineSelf L d y x b a = A.converse s s (refineSelf L d x y a b) := by
  by_cases hxy : L.value s x = L.value s y
  · rw [refineSelf_tied L hxy,refineSelf_tied L hxy.symm,A.colour_converse]
  · rw [refineSelf_strict L hxy,refineSelf_strict L (Ne.symm hxy)]
    have hab : a ≠ b := fun he => hxy (h.mpr he)
    rcases lt_or_gt_of_ne hab with hab | hba
    · simp [safeCross,hab,not_lt_of_ge (le_of_lt hab)]
    · obtain ⟨u,v,_,_,_,huv⟩ := hd
      simp [safeCross,hba,not_lt_of_ge (le_of_lt hba),DiagramGlue.converse_twice (A := A) ⟨u,v,huv⟩]

/-- A triangle consisting of a tied pair and a third distinct child is
    legal in either target direction, by the repeated-spoke squares. -/
theorem refineSelf_tied_left {d : A.Colour s s} (hsq : TiedSquares L d)
    {x y z : X s} (hx : L.Domain s x) (hy : L.Domain s y)
    (hxy : L.value s x = L.value s y) (hyz : L.value s y ≠ L.value s z)
    {a b c : Q} (hab : a = b) :
    Triangle A s s s (refineSelf L d x y a b) (refineSelf L d y z b c)
      (refineSelf L d x z a c) := by
  subst b
  rw [refineSelf_tied L hxy,refineSelf_strict L hyz,
    refineSelf_strict L (fun h => hyz (hxy.symm.trans h))]
  by_cases hac : a < c
  · simpa [safeCross,hac] using (hsq x y hx hy hxy).1
  · simpa [safeCross,hac] using (hsq x y hx hy hxy).2

/-- All internal triangles survive arbitrary reordering of the tied
    classes, when each strict self edge receives the safe orientation. -/
theorem refineSelf_triangle {d : A.Colour s s} (hd : L.Forward d)
    (hsq : TiedSquares L d) (htri : L.TriangleFreedom s)
    {x y z : X s} (hx : L.Domain s x) (hy : L.Domain s y) (hz : L.Domain s z)
    {a b c : Q}
    (hxy : L.value s x = L.value s y ↔ a = b)
    (hyz : L.value s y = L.value s z ↔ b = c)
    (hxz : L.value s x = L.value s z ↔ a = c) :
    Triangle A s s s (refineSelf L d x y a b) (refineSelf L d y z b c)
      (refineSelf L d x z a c) := by
  by_cases h₁ : L.value s x = L.value s y
  · by_cases h₂ : L.value s y = L.value s z
    · rw [refineSelf_tied L h₁,refineSelf_tied L h₂,refineSelf_tied L (h₁.trans h₂)]
      exact ⟨x,y,z,rfl,rfl,rfl⟩
    · exact refineSelf_tied_left L hsq hx hy h₁ h₂ (hxy.mp h₁)
  · by_cases h₂ : L.value s y = L.value s z
    · have h := (refineSelf_tied_left L hsq (a := b) (b := c) (c := a) hy hz h₂
        (fun h => h₁ (h₂.trans h).symm) (hyz.mp h₂)).swap23.swap12
      rw [← refineSelf_converse L hd y x (by simpa only [eq_comm] using hxy),← refineSelf_converse L hd z x (by simpa only [eq_comm] using hxz)] at h
      exact h
    · by_cases h₃ : L.value s x = L.value s z
      · have h := (refineSelf_tied_left L hsq (a := a) (b := c) (c := b) hx hz h₃ (Ne.symm h₂) (hxz.mp h₃)).swap23
        rw [← refineSelf_converse L hd z y (by simpa only [eq_comm] using hyz)] at h
        exact h
      · rw [refineSelf_strict L h₁,refineSelf_strict L h₂,refineSelf_strict L h₃]
        exact L.signed_triangle htri (L.safe_fits hd (fun h => h₁ (hxy.mpr h)))
          (L.safe_fits hd (fun h => h₂ (hyz.mpr h))) (L.safe_fits hd (fun h => h₃ (hxz.mpr h)))

/-- An exterior anchor retains its two spokes during the safe
    reorientation, regardless of the new order of the two children. -/
theorem refineSelf_exterior {d : A.Colour s s} (hs : L.SafeMenu d)
    {t : S} {z : X t} {x y : X s} (hx : L.Domain s x) (hy : L.Domain s y)
    (hside : L.SameSide t z x y) (hne : L.value s x ≠ L.value s y)
    (a b : Q) :
    Triangle A t s s (A.colour t s z x) (refineSelf L d x y a b)
      (A.colour t s z y) := by
  rw [refineSelf_strict L hne]
  by_cases hab : a < b
  · simpa [safeCross,hab] using (hs t z x y hx hy hside).1
  · simpa [safeCross,hab] using (hs t z x y hx hy hside).2

end Local

section AtlasPairs
variable (H : Atlas C T)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
include hom

/-- A safe colour realizes the unique maximal strict self profile in the
    specified parent, with either direction available. -/
theorem safe_pair_profile (k : T × Y) {s : S} {d : A.Colour s s}
    (hd : (H.chart k.1 k.2).Forward d) (hs : (H.chart k.1 k.2).SafeMenu d)
    (l : T → Nat) {x y : X s} (hk : H.HiddenAt k l l x y)
    (hm : PairMaximal H l l x y) :
    H.project l l x y = Sum.inr (H.profile k d) ∧
    H.profile k d = H.profile k (A.converse s s d) := by
  let L := H.chart k.1 k.2
  let D := H.reader k.1 k.2
  have hp : StrictPalette L s s (A.colour s s x y) := ⟨x,y,hk.1,hk.2.1,hk.2.2.1,rfl⟩
  have hi := safe_profile L D hom hd hs hp (hm k hk)
  refine ⟨?_,?_⟩
  · rw [H.project_hidden hk]
    apply congrArg Sum.inr
    ext e
    exact ⟨hi.1 e,hi.2.1 e⟩
  · ext e
    exact ⟨fun h => hi.2.2.1 e (hi.2.1 e h),fun h => hi.1 e (hi.2.2.2 e h)⟩

/-- Fine edges of either safe orientation are actual maximal lifts of
    the unique hidden self profile, at any real occurrences of that colour. -/
theorem safe_pair_good (k : T × Y) {s : S} {d : A.Colour s s}
    (hd : (H.chart k.1 k.2).Forward d) (hs : (H.chart k.1 k.2).SafeMenu d)
    (l : T → Nat) {x y : X s}
    (he : A.colour s s x y = d ∨ A.colour s s x y = A.converse s s d) :
    PairGood H l l x y ∧ H.project l l x y = Sum.inr (H.profile k d) := by
  let L := H.chart k.1 k.2
  let D := H.reader k.1 k.2
  have hm := safe_maximal L D hom hs
  have hst : StrictPalette L s s d := (strict_iff_sign L).mpr ⟨true,hd⟩
  have hp := safe_profile L D hom hd hs hst hm.1
  have eqprof : H.profile k (A.converse s s d) = H.profile k d := by
    ext e
    exact ⟨hp.2.2.2 e,hp.2.2.1 e⟩
  rcases he with he | he
  · have h := self_hidden_transport H hom l (self_hidden_representative H k l hst hm.1) he
    exact ⟨⟨self_pairValid H l x y,h.1⟩,h.2⟩
  · have h := self_hidden_transport H hom l
      (self_hidden_representative H k l (strict_converse L hd) hm.2) he
    exact ⟨⟨self_pairValid H l x y,h.1⟩,h.2.trans (congrArg Sum.inr eqprof)⟩

end AtlasPairs


section NativeReference
open SafeComponentOrder RankOrdered ReferenceRankPlacement CoordinateForest

variable {q₀ : Y} (R : SelectedRank C q₀)
variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (trans : Hom.Transitive C.action)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

/-- The native reference readout ties precisely the original lower cut. -/
theorem native_reference_tied (q : Y) (x y : X R.ref)
    (hx : (R.localChart hom trans normal nonhard q).Domain R.ref x)
    (hy : (R.localChart hom trans normal nonhard q).Domain R.ref y) :
    (R.localChart hom trans normal nonhard q).value R.ref x =
      (R.localChart hom trans normal nonhard q).value R.ref y ↔ R.lower.r x y := by
  let U := R.sliceData hom trans normal nonhard q
  let K := R.sliceTop hom trans q
  let b := R.sliceBase hom trans q
  let _ := U.ownerOrder
  let _ := U.dense
  let _ := U.noMin
  let a : C.Point q R.ref := ⟨x,R.parent_of_domain hom trans normal nonhard q R.ref x hx⟩
  let c : C.Point q R.ref := ⟨y,R.parent_of_domain hom trans normal nonhard q R.ref y hy⟩
  change (nativeOrder C q K b U hom).value R.ref a.val =
    (nativeOrder C q K b U hom).value R.ref c.val ↔ _
  rw [native_reference_value C q K b U hom normal nonhard trans a,
      native_reference_value C q K b U hom normal nonhard trans c]
  exact ⟨fun h => (topValue_eq K b a c).mp (OpenCut.principal_strictMono.injective h),
    fun h => congrArg OpenCut.principal ((topValue_eq K b a c).mpr h)⟩

/-- In a native reference sort every strict colour has both repeated-spoke
    squares containing the full tied cut.  In particular this applies to
    the safe reference colour chosen by the actual geometry package. -/
theorem native_reference_squares (q : Y) {d : A.Colour R.ref R.ref}
    (hd : (R.localChart hom trans normal nonhard q).Forward d) :
    let _ := R.chartOrder hom trans normal nonhard q
    TiedSquares (R.localChart hom trans normal nonhard q) d := by
  let _ := R.chartOrder hom trans normal nonhard q
  let o := (R.representative trans q).val
  let : Infinite (Point R.adjacent.upper o) :=
    class_infinite hom nonhard R.adjacent o R.floor
  let : Infinite (X R.ref) :=
    Infinite.of_injective (fun x : Point R.adjacent.upper o => x.val) Subtype.val_injective
  exact tiedSquares_of_cut (R.localChart hom trans normal nonhard q) normal hom nonhard
    R.lower R.adjacent.lower R.floor (native_reference_tied R hom trans normal nonhard q) hd

end NativeReference

end NspFormalization.SafeBandSelfRefinement
