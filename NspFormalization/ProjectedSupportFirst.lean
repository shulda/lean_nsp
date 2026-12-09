import NspFormalization.ProjectedSiteReturnTied

set_option maxHeartbeats 3000000

namespace NspFormalization.ProjectedSupportFirst
open AgeExtensionSchedule SiteCyclicDiagram NativeSiteRecurrence SiteReturnRamsey
open TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open OrbitAvoidance CoordinateForest
open HierarchicalProjectionReadout HierarchicalCopiedAge HierarchicalNormalization
open SafeBandCorrespondence SafeBandProjectedAP SafeBandProfiles ExteriorProfiles
open SafeBandCharts SafeBandUniform SafeBandGeometry
open SafeBandAPAssembly
open TwoBlockRepair OrderPlacement OrderPlacement.LocalOrder SafeComponentIndependence SafeNativeRowCompiler
open ProjectedComparisonMasks ProjectedComparisonLimit ProjectedSiteReturnComparison ProjectedSiteReturnTied
open ProjectedOwnerReadout SafeBandRetainedTransfer
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels copy_finite projected_finite converseLabel)
open AlternatingWalks DirectedWalks
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Assembly
variable {σ : Bool → S}
variable (u v' x y : Site X σ)

/-- Keep the first pair and prescribe the same two-site pattern on both
    edges to the third block. -/
def starLabel (i j : Fin 3) (a b : Bool) : A.Colour (σ a) (σ b) :=
  if i = j then Read A u u a b
  else if i = 0 ∧ j = 1 then Read A u v' a b
  else if i = 1 ∧ j = 0 then Read A v' u a b
  else if i < j then Read A x y a b else Read A y x a b

private theorem cases3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

theorem starLabel_conv (i j : Fin 3) (a b : Bool) :
    starLabel (A := A) u v' x y j i b a =
      A.converse (σ a) (σ b) (starLabel u v' x y i j a b) := by
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    exact A.colour_converse _ _ _ _

variable (hv : ∀ a b, Read A v' v' a b = Read A u u a b)
variable (hx : ∀ a b, Read A x x a b = Read A u u a b)
variable (hy : ∀ a b, Read A y y a b = Read A u u a b)
variable (htri : ∀ a b c, Triangle A (σ a) (σ b) (σ c)
  (Read A u v' a b) (Read A x y b c) (Read A x y a c))

include hv hx hy htri in
theorem starLabel_triangle (i j k : Fin 3) (a b c : Bool) :
    Triangle A (σ a) (σ b) (σ c) (starLabel (A := A) u v' x y i j a b)
      (starLabel u v' x y j k b c) (starLabel u v' x y i k a c) := by
  let T (i j k : Fin 3) (a b c : Bool) :=
    Triangle A (σ a) (σ b) (σ c) (starLabel (A := A) u v' x y i j a b)
      (starLabel u v' x y j k b c) (starLabel u v' x y i k a c)
  have swap₁ {i j k a b c} (h : T i j k a b c) : T j i k b a c := by
    dsimp only [T] at *
    rw [starLabel_conv u v' x y i j a b]
    exact h.swap12
  have swap₂ {i j k a b c} (h : T i j k a b c) : T i k j a c b := by
    dsimp only [T] at *
    rw [starLabel_conv u v' x y j k b c]
    exact h.swap23
  have sorted (i j k : Fin 3) (hij : i ≤ j) (hjk : j ≤ k) (a b c : Bool) : T i j k a b c := by
    have aaa : Triangle A (σ a) (σ b) (σ c) (Read A u u a b) (Read A u u b c) (Read A u u a c) :=
      ⟨u a,u b,u c,rfl,rfl,rfl⟩
    have aab : Triangle A (σ a) (σ b) (σ c) (Read A u u a b) (Read A u v' b c) (Read A u v' a c) :=
      ⟨u a,u b,v' c,rfl,rfl,rfl⟩
    have abb : Triangle A (σ a) (σ b) (σ c) (Read A u v' a b) (Read A u u b c) (Read A u v' a c) :=
      ⟨u a,v' b,v' c,rfl,hv b c,rfl⟩
    have ccd : Triangle A (σ a) (σ b) (σ c) (Read A u u a b) (Read A x y b c) (Read A x y a c) :=
      ⟨x a,x b,y c,hx a b,rfl,rfl⟩
    have cdd : Triangle A (σ a) (σ b) (σ c) (Read A x y a b) (Read A u u b c) (Read A x y a c) :=
      ⟨x a,y b,y c,rfl,hy b c,rfl⟩
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
      rcases cases3 k with rfl|rfl|rfl
    all_goals first | exact aaa | exact aab | exact abb | exact ccd | exact cdd | exact htri a b c | omega
  change T i j k a b c
  rcases le_total i j with hij|hji
  · rcases le_total j k with hjk|hkj
    · exact sorted _ _ _ hij hjk _ _ _
    · rcases le_total i k with hik|hki
      · exact swap₂ (sorted _ _ _ hik hkj _ _ _)
      · exact swap₂ (swap₁ (sorted _ _ _ hki hij _ _ _))
  · rcases le_total i k with hik|hki
    · exact swap₁ (sorted _ _ _ hji hik _ _ _)
    · rcases le_total j k with hjk|hkj
      · exact swap₁ (swap₂ (sorted _ _ _ hjk hki _ _ _))
      · exact swap₁ (swap₂ (swap₁ (sorted _ _ _ hkj hji _ _ _)))

def starLabels : Labels A (Slots.{v} σ 3) := by
  intro s t x' y'
  rcases x' with ⟨⟨⟨i,a⟩,ha⟩⟩; rcases y' with ⟨⟨⟨j,b⟩,hb⟩⟩
  subst s; subst t
  exact starLabel u v' x y i j a b

include hv hx hy htri in
theorem star_realize (hn : ∀ F : S → Type v, TriangleNormal A F) :
    ∃ z : Fin 3 → Site X σ, ∀ i j a b, Read A (z i) (z j) a b = starLabel u v' x y i j a b := by
  have had : Admissible A (starLabels u v' x y) := by
    constructor
    · rintro s ⟨⟨⟨i,a⟩,ha⟩⟩; subst s
      change starLabel (A := A) u v' x y i i a a = A.identity (σ a)
      simpa [starLabel] using (A.identity_iff _ _ _).mpr (show u a = u a from rfl)
    · rintro s t ⟨⟨⟨i,a⟩,ha⟩⟩ ⟨⟨⟨j,b⟩,hb⟩⟩; subst s; subst t
      exact starLabel_conv u v' x y i j a b
    · rintro s t r ⟨⟨⟨i,a⟩,ha⟩⟩ ⟨⟨⟨j,b⟩,hb⟩⟩ ⟨⟨⟨k,c⟩,hc⟩⟩; subst s; subst t; subst r
      exact starLabel_triangle u v' x y hv hx hy htri i j k a b c
  obtain ⟨f,hf⟩ := had.realize (slots_finite σ 3) (hn _)
  exact ⟨fun i a => f (σ a) (slot σ i a),fun i j a b => hf _ _ (slot σ i a) (slot σ j b)⟩
end Assembly

section Atlas
variable {Y T : Type v} {C : Chart A Y} (B : Atlas C T)
attribute [local instance] Atlas.order
variable {σ : Bool → S} (u v' x y : Site X σ) (t : T)
variable (trans : Hom.Transitive C.action)
variable [Finite S] [DecidableEq S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (G : AtlasGeometry B)

include trans hom normal nonhard G in
/-- Common witness with a prescribed maximal pattern, keeping the base pair. -/
theorem atlas_star (q₀ : Y)
    (hu : TogetherAt B t (u false) (u true) ∧ ¬ StrictAt B t (u false) (u true))
    (hv : TogetherAt B t (v' false) (v' true) ∧ ¬ StrictAt B t (v' false) (v' true))
    (hx : TogetherAt B t (x false) (x true) ∧ ¬ StrictAt B t (x false) (x true))
    (hy : TogetherAt B t (y false) (y true) ∧ ¬ StrictAt B t (y false) (y true))
    {a b c d : Bool} (hc : StrictAt B t (u a) (v' b)) (hd : StrictAt B t (x c) (y d))
    (hwithin : ∀ a b, Read A v' v' a b = Read A u u a b)
    (hwithinX : ∀ a b, Read A x x a b = Read A u u a b)
    (hwithinY : ∀ a b, Read A y y a b = Read A u u a b)
    (hm : ∀ a b, BlockPair.Maximal (C := B.chart t q₀)
      (R := exteriorRule (B.chart t q₀) (B.reader t q₀)) (level := ()) (Read A x y a b)) :
    ∃ w : Fin 3 → Site X σ,
      (∀ i a b, Read A (w i) (w i) a b = Read A u u a b) ∧
      (∀ a b, Read A (w 0) (w 1) a b = Read A u v' a b) ∧
      ∀ i : Fin 3, i < 2 → ∀ a b,
        StrictAt B t (w i a) (w 2 b) ∧
        (exteriorRule (B.chart t q₀) (B.reader t q₀)).Includes () (Read A x y a b) (Read A (w i) (w 2) a b) ∧
        (exteriorRule (B.chart t q₀) (B.reader t q₀)).Includes () (Read A (w i) (w 2) a b) (Read A x y a b) := by
  obtain ⟨q,hud,hvd,hut,hvt,hne⟩ := blocks_of_conflict B u v' t hu hv hc
  obtain ⟨f,hu₀,hv₀,hut₀,hvt₀,hne₀⟩ := blocks_at_base B u v' t trans q₀ q hud hvd hut hvt hne
  obtain ⟨r,hxd,hyd,hxt,hyt,hne'⟩ := blocks_of_conflict B x y t hx hy hd
  obtain ⟨g,hx₀,hy₀,hxt₀,hyt₀,hne₀'⟩ := blocks_at_base B x y t trans q₀ r hxd hyd hxt hyt hne'
  let u₀ : Site X σ := fun a => f.forward (σ a) (u a)
  let v₀ : Site X σ := fun a => f.forward (σ a) (v' a)
  let x₀ : Site X σ := fun a => g.forward (σ a) (x a)
  let y₀ : Site X σ := fun a => g.forward (σ a) (y a)
  let L := B.chart t q₀
  let D := B.reader t q₀
  let R := exteriorRule L D
  let geo := G.geo t q₀
  let : DenselyOrdered (B.Value t q₀) := G.dense t q₀
  let : NoMinOrder (B.Value t q₀) := G.noMin t q₀
  let : NoMaxOrder (B.Value t q₀) := G.noMax t q₀
  let : Nonempty (B.Value t q₀) := G.nonempty t q₀
  have hbase (a b : Bool) : Read A u₀ v₀ a b = Read A u v' a b := f.preserves _ _ _ _
  have hback (a b : Bool) : Read A v₀ u₀ a b = Read A v' u a b := f.preserves _ _ _ _
  have hcross (a b : Bool) : Read A x₀ y₀ a b = Read A x y a b := g.preserves _ _ _ _
  have hm₀ (a b : Bool) : BlockPair.Maximal (C := L) (R := R) (level := ()) (Read A x₀ y₀ a b) := by
    rw [hcross]; exact hm a b
  obtain ⟨up,hup,hutp,hiup,hsp,hpp⟩ := SafeBandTiedCycle.signed_pair L D geo normal hom x₀ y₀ hx₀ hy₀ hxt₀ hyt₀ hne₀' hm₀ true
  have hf := freedom_of_nonhard L D geo normal hom nonhard (G.frameFinite t q₀)
  have hstrict (a b : Bool) : L.MixedForward (σ a) (σ b) (Read A up y₀ a b) := ⟨_,_,hup a,hy₀ b,hsp a b,rfl⟩
  have htri (a b c : Bool) : Triangle A (σ a) (σ b) (σ c)
      (Read A u v' a b) (Read A up y₀ b c) (Read A up y₀ a c) := by
    rcases lt_or_gt_of_ne hne₀ with h | h
    · have hpos : L.value (σ a) (u₀ a) < L.value (σ b) (v₀ b) := by
        rw [hut₀ a,hvt₀ b]; exact h
      exact hf _ _ _ _ _ _ ⟨_,_,hu₀ a,hv₀ b,hpos,hbase a b⟩ (hstrict b c) (hstrict a c)
    · have hpos : L.value (σ b) (v₀ b) < L.value (σ a) (u₀ a) := by
        rw [hut₀ a,hvt₀ b]; exact h
      have ht := hf (σ b) (σ a) (σ c) (Read A v' u b a) (Read A up y₀ a c) (Read A up y₀ b c)
        ⟨_,_,hv₀ b,hu₀ a,hpos,hback b a⟩ (hstrict a c) (hstrict b c)
      simpa only [← A.colour_converse] using ht.swap12
  have hux (a b : Bool) : Read A up up a b = Read A u u a b :=
    (hiup a b).trans ((g.preserves _ _ _ _).trans (hwithinX a b))
  have huy (a b : Bool) : Read A y₀ y₀ a b = Read A u u a b :=
    (g.preserves _ _ _ _).trans (hwithinY a b)
  obtain ⟨w,hw⟩ := star_realize u v' up y₀ hwithin hux huy htri normal
  refine ⟨w,?_,?_,?_⟩
  · intro i a b
    simpa [starLabel] using hw i i a b
  · intro a b
    exact hw 0 1 a b
  · intro i hi a b
    have he : Read A (w i) (w 2) a b = Read A up y₀ a b := by
      rcases cases3 i with rfl|rfl|rfl
      · exact hw 0 2 a b
      · exact hw 1 2 a b
      · omega
    refine ⟨(strictAt_fine B (full_edge_transitive hom) he).mpr ⟨q₀,hup a,hy₀ b,ne_of_lt (hsp a b),rfl⟩,?_⟩
    rw [he,← hcross]; exact ⟨(hpp a b).1,(hpp a b).2.1⟩
end Atlas

section Hierarchy
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable {σ : Bool → Copy P}
variable (u v' x y : SiteCyclicDiagram.Site X (fun a => (σ a).1))

/-- The selected hierarchy supplies the common-witness construction at
    every actual relevant rank, including the root. -/
theorem rank_star {k : H.Rank}
    (hu : H.Together k (u false) (u true) ∧ ¬ H.Strict k (u false) (u true))
    (hv : H.Together k (v' false) (v' true) ∧ ¬ H.Strict k (v' false) (v' true))
    (hx : H.Together k (x false) (x true) ∧ ¬ H.Strict k (x false) (x true))
    (hy : H.Together k (y false) (y true) ∧ ¬ H.Strict k (y false) (y true))
    {a b c d : Bool} (hc : H.Strict k (u a) (v' b)) (hd : H.Strict k (x c) (y d))
    (hwithin : ∀ a b, Read A v' v' a b = Read A u u a b)
    (hwithinX : ∀ a b, Read A x x a b = Read A u u a b)
    (hwithinY : ∀ a b, Read A y y a b = Read A u u a b)
    (hm : ∀ a b, RankMaximal H k (Read A x y a b)) :
    ∃ w : Fin 3 → SiteCyclicDiagram.Site X (fun a => (σ a).1),
      (∀ i a b, Read A (w i) (w i) a b = Read A u u a b) ∧
      (∀ a b, Read A (w 0) (w 1) a b = Read A u v' a b) ∧
      ∀ i : Fin 3, i < 2 → ∀ a b,
        H.Strict k (w i a) (w 2 b) ∧
        (rankRule H).Includes k (Read A x y a b) (Read A (w i) (w 2) a b) ∧
        (rankRule H).Includes k (Read A (w i) (w 2) a b) (Read A x y a b) := by
  cases k with
  | inl r =>
    let T := root_trans A
    let B := root H
    let G := coherentInputs H.rootAtlas H.rootBase T (rootInputs hom normal nonhard H.rootRanks H.rootDistinct)
    have ht {s t : S} (x : X s) (y : X t) := coherent_togetherAt H.rootAtlas H.rootBase T r x y
    have hs {s t : S} (x : X s) (y : X t) := coherent_strictAt H.rootAtlas H.rootBase T r x y
    obtain ⟨w,hw,hb,hc'⟩ := atlas_star B u v' x y r T hom normal nonhard G H.rootBase
      ⟨(ht _ _).mpr hu.1,fun e => hu.2 ((hs _ _).mp e)⟩
      ⟨(ht _ _).mpr hv.1,fun e => hv.2 ((hs _ _).mp e)⟩
      ⟨(ht _ _).mpr hx.1,fun e => hx.2 ((hs _ _).mp e)⟩
      ⟨(ht _ _).mpr hy.1,fun e => hy.2 ((hs _ _).mp e)⟩
      ((hs _ _).mpr hc) ((hs _ _).mpr hd) hwithin hwithinX hwithinY hm
    exact ⟨w,hw,hb,fun i hi a b => ⟨(hs _ _).mp (hc' i hi a b).1,(hc' i hi a b).2⟩⟩
  | inr r =>
    obtain ⟨d,r⟩ := r
    let T := parentTrans (H.rep d) hom
    let B := proper H d
    let G := coherentInputs (H.properAtlas d) (H.properBase d) T
      (canonicalInputs hom normal nonhard (H.rep d) (H.properRanks d) (H.properDistinct d))
    have ht {s t : S} (x : X s) (y : X t) := coherent_togetherAt (H.properAtlas d) (H.properBase d) T r x y
    have hs {s t : S} (x : X s) (y : X t) := coherent_strictAt (H.properAtlas d) (H.properBase d) T r x y
    obtain ⟨w,hw,hb,hc'⟩ := atlas_star B u v' x y r T hom normal nonhard G (H.properBase d)
      ⟨(ht _ _).mpr hu.1,fun e => hu.2 ((hs _ _).mp e)⟩
      ⟨(ht _ _).mpr hv.1,fun e => hv.2 ((hs _ _).mp e)⟩
      ⟨(ht _ _).mpr hx.1,fun e => hx.2 ((hs _ _).mp e)⟩
      ⟨(ht _ _).mpr hy.1,fun e => hy.2 ((hs _ _).mp e)⟩
      ((hs _ _).mpr hc) ((hs _ _).mpr hd) hwithin hwithinX hwithinY hm
    exact ⟨w,hw,hb,fun i hi a b => ⟨(hs _ _).mp (hc' i hi a b).1,(hc' i hi a b).2⟩⟩

variable (M : Model.{0,v,0} (copyLanguage P A))

/-- Complete the base pair by a common projected witness. The base pair
    is kept exactly and all band tests are inherited from the actual
    normalized base or the normalized prescribed pattern. -/
theorem tied_star (ha : ExactAge H P M) {k : H.Rank}
    (hu : H.Together k (u false) (u true) ∧ ¬ H.Strict k (u false) (u true))
    (hv : H.Together k (v' false) (v' true) ∧ ¬ H.Strict k (v' false) (v' true))
    (hx : H.Together k (x false) (x true) ∧ ¬ H.Strict k (x false) (x true))
    (hy : H.Together k (y false) (y true) ∧ ¬ H.Strict k (y false) (y true))
    {a b c d : Bool} (hc : H.Strict k (u a) (v' b)) (hd : H.Strict k (x c) (y d))
    (hband : ∀ a b, copyLabels P (σ a) k = copyLabels P (σ b) k)
    (hwithin : ∀ a b, Read A v' v' a b = Read A u u a b)
    (hwithinX : ∀ a b, Read A x x a b = Read A u u a b)
    (hwithinY : ∀ a b, Read A y y a b = Read A u u a b)
    (gu : ∀ a b, PairGood H (copyLabels P (σ a)) (copyLabels P (σ b)) (u a) (u b))
    (gb : ∀ a b, PairGood H (copyLabels P (σ a)) (copyLabels P (σ b)) (u a) (v' b))
    (gbr : ∀ a b, PairGood H (copyLabels P (σ a)) (copyLabels P (σ b)) (v' a) (u b))
    (gf : ∀ a b, PairGood H (copyLabels P (σ a)) (copyLabels P (σ b)) (x a) (y b))
    (gr : ∀ a b, PairGood H (copyLabels P (σ a)) (copyLabels P (σ b)) (y a) (x b)) :
    ∃ z : Fin 3 → SiteCyclicDiagram.Site M.Point σ,
      (∀ i a b, Read M.palette (z i) (z i) a b =
        pairProject H (copyLabels P (σ a)) (copyLabels P (σ b)) (u a) (u b)) ∧
      (∀ a b, Read M.palette (z 0) (z 1) a b =
        pairProject H (copyLabels P (σ a)) (copyLabels P (σ b)) (u a) (v' b)) ∧
      ∀ i : Fin 3, i < 2 → ∀ a b,
        Read M.palette (z i) (z 2) a b = pairProject H (copyLabels P (σ a)) (copyLabels P (σ b)) (x a) (y b) := by
  have hh (a b : Bool) : H.Hidden k (copyLabels P (σ a)) (copyLabels P (σ b)) (x a) (y b) :=
    ⟨all_strict H P x y hx hy hd a b,hband a b⟩
  obtain ⟨w,hw,hbase,hcross⟩ := rank_star H P u v' x y hu hv hx hy hc hd hwithin hwithinX hwithinY
    (fun a b => (gf a b).2 k (hh a b))
  have forward (i : Fin 3) (hi : i < 2) (a b : Bool) :=
    hidden_transfer H (hh a b) (hcross i hi a b).1 (gf a b) (hcross i hi a b).2.1 (hcross i hi a b).2.2
  have backward (i : Fin 3) (hi : i < 2) (a b : Bool) :
      PairGood H (copyLabels P (σ a)) (copyLabels P (σ b)) (w 2 a) (w i b) := by
    have h := hcross i hi b a
    have hhide := (hidden_swap H k).mp (hh b a)
    have hs := (ProjectedComparisonMasks.strict_swap H).mp h.1
    have hinc : (rankRule H).Includes k (Read A y x a b) (Read A (w 2) (w i) a b) := by
      change (rankRule H).Includes k (A.colour (σ a).1 (σ b).1 (y a) (x b)) (A.colour (σ a).1 (σ b).1 (w 2 a) (w i b))
      rw [A.colour_converse (σ b).1 (σ a).1 (x b) (y a),
        A.colour_converse (σ b).1 (σ a).1 (w i b) (w 2 a)]
      exact (rankRule H).includes_converse k ⟨x b,y a,rfl⟩ h.2.1
    have hdec : (rankRule H).Includes k (Read A (w 2) (w i) a b) (Read A y x a b) := by
      change (rankRule H).Includes k (A.colour (σ a).1 (σ b).1 (w 2 a) (w i b)) (A.colour (σ a).1 (σ b).1 (y a) (x b))
      rw [A.colour_converse (σ b).1 (σ a).1 (w i b) (w 2 a),
        A.colour_converse (σ b).1 (σ a).1 (x b) (y a)]
      exact (rankRule H).includes_converse k ⟨w i b,w 2 a,rfl⟩ h.2.2
    exact (hidden_transfer H hhide hs (gr a b) hinc hdec).1
  have hbaseRev (a b : Bool) : Read A (w 1) (w 0) a b = Read A v' u a b := by
    change A.colour (σ a).1 (σ b).1 (w 1 a) (w 0 b) = A.colour (σ a).1 (σ b).1 (v' a) (u b)
    rw [A.colour_converse (σ b).1 (σ a).1 (w 0 b) (w 1 a), A.colour_converse (σ b).1 (σ a).1 (u b) (v' a)]
    exact congrArg (A.converse _ _) (hbase b a)
  let f : SafeBandProjectedAge.Lift (X := X) P (Slots.{v} σ 3) := by
    intro c ⟨⟨⟨i,a⟩,he⟩⟩; subst c; exact w i a
  have hgood : Valid H P f ∧ Maximal H P f := (good_iff H P f).mpr (by
    rintro c d ⟨⟨⟨i,a⟩,he⟩⟩ ⟨⟨⟨j,b⟩,he'⟩⟩
    subst c; subst d
    change PairGood H (copyLabels P (σ a)) (copyLabels P (σ b)) (w i a) (w j b)
    by_cases h : i = j
    · subst j; exact (pairGood_fine H _ _ (hw i a b)).mpr (gu a b)
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl
    · exact (h rfl).elim
    · exact (pairGood_fine H _ _ (hbase a b)).mpr (gb a b)
    · exact (forward 0 (by decide) a b).1
    · exact (pairGood_fine H _ _ (hbaseRev a b)).mpr (gbr a b)
    · exact (h rfl).elim
    · exact (forward 1 (by decide) a b).1
    · exact backward 0 (by decide) a b
    · exact backward 1 (by decide) a b
    · exact (h rfl).elim)
  obtain ⟨g,hg⟩ := realize_assignment H P M ha (slots_finite σ 3) f hgood.1 hgood.2
  let z (i : Fin 3) (a : Bool) := g (σ a) (slot σ i a)
  have hread (i j : Fin 3) (a b : Bool) : Read M.palette (z i) (z j) a b =
      pairProject H (copyLabels P (σ a)) (copyLabels P (σ b)) (w i a) (w j b) :=
    hg _ _ (slot σ i a) (slot σ j b)
  exact ⟨z,fun i a b => (hread i i a b).trans (pairProject_fine H _ _ (hw i a b)),
    fun a b => (hread 0 1 a b).trans (pairProject_fine H _ _ (hbase a b)),
    fun i hi a b => (hread i 2 a b).trans (forward i hi a b).2⟩
end Hierarchy

section ActualSites
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable {σ : Bool → Copy P} {ref : Site M.Point σ}

/-- Read a strict cross pair on the projected site orbit. The definition
    is independent of the fine lift by pairProject_status. -/
def Conflict (k : H.Rank) (u v' : FixedSite M.palette ref) : Prop :=
  ∃ a b : Bool, ∃ x : X (σ a).1, ∃ y : X (σ b).1,
    pairProject H (copyLabels P (σ a)) (copyLabels P (σ b)) x y = record u v' a b ∧ H.Strict k x y

def pairSites (u v' : FixedSite M.palette ref) (i : Fin 2) : Site M.Point σ :=
  if i = 0 then u.val else v'.val

/-- All four internal labels of a fine two-role site are determined by its
    single visible mixed label. -/
theorem within_of_visible (p : ProjectedComparisonMasks.Site H P (σ false) (σ true))
    (x y : Site X (fun a => (σ a).1))
    (hx : pairProject H (copyLabels P (σ false)) (copyLabels P (σ true)) (x false) (x true) = p.label)
    (hy : pairProject H (copyLabels P (σ false)) (copyLabels P (σ true)) (y false) (y true) = p.label) :
    ∀ a b, Read A x x a b = Read A y y a b := by
  have h := (fine_of_visible H hx).trans (fine_of_visible H hy).symm
  intro a b
  cases a <;> cases b
  · exact ((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm
  · exact h
  · change A.colour (σ true).1 (σ false).1 (x true) (x false) = A.colour (σ true).1 (σ false).1 (y true) (y false)
    rw [A.colour_converse _ _ (x false) (x true),A.colour_converse _ _ (y false) (y true)]
    exact congrArg (A.converse _ _) h
  · exact ((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm

/-- Each fine representative of a visible fixed site has the same tied
    rank status as its defining colour. -/
theorem tied_of_visible (p : ProjectedComparisonMasks.Site H P (σ false) (σ true))
    {k : H.Rank} (hk : Tied H P p k) (x : Site X (fun a => (σ a).1))
    (hx : pairProject H (copyLabels P (σ false)) (copyLabels P (σ true)) (x false) (x true) = p.label) :
    H.Together k (x false) (x true) ∧ ¬ H.Strict k (x false) (x true) := by
  have he := hx.trans (pairProject_visible H p.visible).symm
  have hs := pairProject_status H he k
  exact ⟨hs.1.mpr hk.2,fun e => tied_not_strict H P p hk (hs.2.mp e)⟩

/-- Actual common witness over the specified ambient base pair. The two
    target records are not merely existentially realized separately. -/
theorem common_witness (ha : ExactAge H P M)
    (hh : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)
    (p : ProjectedComparisonMasks.Site H P (σ false) (σ true))
    (hp : Read M.palette ref ref false true = p.label)
    {k : H.Rank} (hk : Tied H P p k)
    (u v' x y : FixedSite M.palette ref)
    (hc : Conflict H P M k u v') (hd : Conflict H P M k x y) :
    ∃ z : FixedSite M.palette ref, record u z = record x y ∧ record v' z = record x y := by
  obtain ⟨w,gw,hw⟩ := good_fine_display H P M ha (pairSites H P M u v')
  obtain ⟨f,gf,hf⟩ := good_fine_display H P M ha (pairSites H P M x y)
  have wlabel (i : Fin 2) : pairProject H (copyLabels P (σ false)) (copyLabels P (σ true)) (w i false) (w i true) = p.label := by
    rw [hw]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact (u.property false true).trans hp
    · exact (v'.property false true).trans hp
  have flabel (i : Fin 2) : pairProject H (copyLabels P (σ false)) (copyLabels P (σ true)) (f i false) (f i true) = p.label := by
    rw [hf]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact (x.property false true).trans hp
    · exact (y.property false true).trans hp
  have wt (i : Fin 2) := tied_of_visible H P p hk (w i) (wlabel i)
  have ft (i : Fin 2) := tied_of_visible H P p hk (f i) (flabel i)
  obtain ⟨a,b,c₁,c₂,he,hc⟩ := hc
  obtain ⟨c,d,d₁,d₂,he',hd⟩ := hd
  have wc : H.Strict k (w 0 a) (w 1 b) :=
    ((pairProject_status H ((hw 0 1 a b).trans he.symm) k).2).mpr hc
  have fc : H.Strict k (f 0 c) (f 1 d) :=
    ((pairProject_status H ((hf 0 1 c d).trans he'.symm) k).2).mpr hd
  have hb (a b : Bool) : copyLabels P (σ a) k = copyLabels P (σ b) k := by
    cases a <;> cases b
    · rfl
    · exact relevant_bands H P _ _ hk.1
    · exact (relevant_bands H P _ _ hk.1).symm
    · rfl
  obtain ⟨r,hr,hbase,hcross⟩ := tied_star H P (w 0) (w 1) (f 0) (f 1) M ha
    (wt 0) (wt 1) (ft 0) (ft 1) wc fc hb
    (within_of_visible H P p (w 1) (w 0) (wlabel 1) (wlabel 0))
    (within_of_visible H P p (f 0) (w 0) (flabel 0) (wlabel 0))
    (within_of_visible H P p (f 1) (w 0) (flabel 1) (wlabel 0))
    (gw 0 0) (gw 0 1) (gw 1 0) (gf 0 1) (gf 1 0)
  let t (i : Fin 3) : FixedSite M.palette ref := ⟨r i,fun a b =>
    (hr i a b).trans ((hw 0 0 a b).trans (u.property a b))⟩
  have ebase : record (t 0) (t 1) = record u v' := by
    funext a b
    exact (hbase a b).trans (hw 0 1 a b)
  have e0 : record (t 0) (t 2) = record x y := by
    funext a b
    exact (hcross 0 (by decide) a b).trans (hf 0 1 a b)
  have e1 : record (t 1) (t 2) = record x y := by
    funext a b
    exact (hcross 1 (by decide) a b).trans (hf 0 1 a b)
  obtain ⟨g,hu,hv⟩ := pair_align hh (t 0) (t 1) u v' ebase
  refine ⟨act g (t 2),?_,?_⟩
  · rw [← hu]; exact ((pair_data hh ref).invariant g (t 0) (t 2)).trans e0
  · rw [← hv]; exact ((pair_data hh ref).invariant g (t 1) (t 2)).trans e1

/-- A witnessed conflict forces an invariant equivalence to identify
    every pair of sites in distinct children of the same selected parent. -/
theorem descent_strict (ha : ExactAge H P M)
    (hh : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)
    (p : ProjectedComparisonMasks.Site H P (σ false) (σ true))
    (hp : Read M.palette ref ref false true = p.label)
    {k : H.Rank} (hk : Tied H P p k)
    (E : Setoid (FixedSite M.palette ref))
    (hE : ∀ g u v', E.r u v' → E.r (act g u) (act g v'))
    {x y : FixedSite M.palette ref} (he : E.r x y) (hd : Conflict H P M k x y)
    (u v' : FixedSite M.palette ref) (hc : Conflict H P M k u v') : E.r u v' := by
  obtain ⟨z,huz,hvz⟩ := common_witness H P M ha hh p hp hk u v' x y hc hd
  obtain ⟨g,hg,hg'⟩ := pair_align hh x y u z huz.symm
  obtain ⟨g',hhg,hhg'⟩ := pair_align hh x y v' z hvz.symm
  have h₁ := hE g x y he
  have h₂ := hE g' x y he
  rw [hg,hg'] at h₁
  rw [hhg,hhg'] at h₂
  exact E.trans h₁ (E.symm h₂)
end ActualSites

section Child
variable {Y T : Type v} {C : Chart A Y} (B : Atlas C T)
attribute [local instance] Atlas.order

/-- A tie with a point transfers its strict child separation. -/
theorem tied_strict_at {k : T} {s t r : S} {x : X s} {y : X t} {z : X r}
    (ht : TogetherAt B k x y ∧ ¬ StrictAt B k x y) (hs : StrictAt B k x z) :
    StrictAt B k y z := by
  obtain ⟨q,hx,hy,he⟩ := (tied_at B).mp ht
  obtain ⟨p,hxp,hzp,hne,_⟩ := hs
  have eq := (B.same_chart hx hxp).2
  change q = p at eq
  subst p
  exact ⟨q,hy,hzp,fun e => hne (he.trans e),rfl⟩
end Child

section Descend
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable {σ : Bool → Copy P} {ref : Site M.Point σ}

theorem tied_strict {k : H.Rank} {s t r : S} {x : X s} {y : X t} {z : X r}
    (ht : H.Together k x y ∧ ¬ H.Strict k x y) (hs : H.Strict k x z) : H.Strict k y z := by
  cases k with
  | inl k => exact tied_strict_at H.rootAtlas ht hs
  | inr k => obtain ⟨d,k⟩ := k; exact tied_strict_at (H.properAtlas d) ht hs

/-- Parent equality is read on a single role of the two tied sites. -/
def CommonParent (k : H.Rank) (u v' : FixedSite M.palette ref) : Prop :=
  ∃ x y : X (σ false).1,
    pairProject H (copyLabels P (σ false)) (copyLabels P (σ false)) x y = record u v' false false ∧ H.Together k x y

/-- Equality of pair records transports the entire conflict test. -/
theorem conflict_record {k : H.Rank} {u v' x y : FixedSite M.palette ref}
    (he : record u v' = record x y) (hc : Conflict H P M k u v') : Conflict H P M k x y := by
  obtain ⟨a,b,c,d,hr,hs⟩ := hc
  exact ⟨a,b,c,d,hr.trans (congrFun (congrFun he a) b),hs⟩

/-- First descent to the actual parent, also for pairs in a single child.
    No independent third-site existence premise is needed. -/
theorem descent_parent (ha : ExactAge H P M)
    (hh : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)
    (p : ProjectedComparisonMasks.Site H P (σ false) (σ true))
    (hp : Read M.palette ref ref false true = p.label)
    {k : H.Rank} (hk : Tied H P p k)
    (E : Setoid (FixedSite M.palette ref))
    (hE : ∀ g u v', E.r u v' → E.r (act g u) (act g v'))
    {x y : FixedSite M.palette ref} (he : E.r x y) (hd : Conflict H P M k x y)
    (u v' : FixedSite M.palette ref) (hc : CommonParent H P M k u v') : E.r u v' := by
  classical
  by_cases hs : Conflict H P M k u v'
  · exact descent_strict H P M ha hh p hp hk E hE he hd u v' hs
  obtain ⟨g,hg⟩ := (pair_data hh ref).transitive x u
  let z := act g y
  have huz : Conflict H P M k u z := by
    apply conflict_record H P M _ hd
    rw [← hg]
    exact ((pair_data hh ref).invariant g x y).symm
  let base (i : Fin 3) : Site M.Point σ := if i = 0 then u.val else if i = 1 then v'.val else z.val
  obtain ⟨w,_,hw⟩ := good_fine_display H P M ha base
  have read01 (a b : Bool) : pairProject H (copyLabels P (σ a)) (copyLabels P (σ b)) (w 0 a) (w 1 b) = record u v' a b := hw 0 1 a b
  have read02 (a b : Bool) : pairProject H (copyLabels P (σ a)) (copyLabels P (σ b)) (w 0 a) (w 2 b) = record u z a b := hw 0 2 a b
  have read12 (a b : Bool) : pairProject H (copyLabels P (σ a)) (copyLabels P (σ b)) (w 1 a) (w 2 b) = record v' z a b := hw 1 2 a b
  obtain ⟨c,d,hc,ht⟩ := hc
  have ht01 : H.Together k (w 0 false) (w 1 false) :=
    ((pairProject_status H ((read01 false false).trans hc.symm) k).1).mpr ht
  have hns : ¬ H.Strict k (w 0 false) (w 1 false) :=
    fun e => hs ⟨false,false,w 0 false,w 1 false,read01 false false,e⟩
  have wlabel (i : Fin 3) : pairProject H (copyLabels P (σ false)) (copyLabels P (σ true)) (w i false) (w i true) = p.label := by
    rw [hw]
    rcases cases3 i with rfl|rfl|rfl
    · exact (u.property false true).trans hp
    · exact (v'.property false true).trans hp
    · exact (z.property false true).trans hp
  obtain ⟨a,b,e,f,hq,hstrict⟩ := huz
  have h02 : H.Strict k (w 0 a) (w 2 b) := ((pairProject_status H ((read02 a b).trans hq.symm) k).2).mpr hstrict
  have hall := all_strict H P (w 0) (w 2)
    (tied_of_visible H P p hk (w 0) (wlabel 0))
    (tied_of_visible H P p hk (w 2) (wlabel 2)) h02
  have hvz : Conflict H P M k v' z :=
    ⟨false,false,w 1 false,w 2 false,read12 false false,tied_strict H ⟨ht01,hns⟩ (hall false false)⟩
  exact E.trans
    (descent_strict H P M ha hh p hp hk E hE he hd u z
      ⟨false,false,w 0 false,w 2 false,read02 false false,hall false false⟩)
    (E.symm (descent_strict H P M ha hh p hp hk E hE he hd v' z hvz))
end Descend
end NspFormalization.ProjectedSupportFirst
