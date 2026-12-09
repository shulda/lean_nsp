import NspFormalization.HierarchicalSelfFineLift

set_option maxHeartbeats 3000000

namespace NspFormalization.HierarchicalMixedFineTriangle
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge HierarchicalNormalization
open HierarchicalSelfFineLift HierarchicalSelfRankKit HierarchicalSelfCuts HierarchicalSelfRecurrence
open SafeBandCorrespondence SafeBandProjectedAP SafeBandProfiles SafeBandUniform
open SafeBandAPAssembly HierarchicalLocalNormalization ExteriorProfiles ComponentRepair SafeBandCharts SafeBandGeometry
open CutGeometry CoordinateForest OrbitAvoidance OrderPlacement OrderPlacement.LocalOrder
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Local
variable {J : S → Type v} {g : Assignment J X} {Q : Type v} [LinearOrder Q]
variable (L : LocalOrder A g Q)

/-- The order on the two self children may be chosen either way if the
    third child is strictly on the same side of both. -/
theorem forward_triangle (hf : Component.MixedFreedom (C := L))
    {s t : S} {d : A.Colour s s} {x y : X s} {z : X t}
    (hd : L.MixedForward s s d) (hx : L.Domain s x) (hy : L.Domain s y)
    (hz : L.Domain t z)
    (hs : (L.value t z < L.value s x ∧ L.value t z < L.value s y) ∨
      (L.value s x < L.value t z ∧ L.value s y < L.value t z)) :
    Triangle A s s t d (A.colour s t y z) (A.colour s t x z) := by
  rcases hs with h | h
  · have ht := hf t s s (A.colour t s z x) d (A.colour t s z y)
      ⟨z,x,hz,hx,h.1,rfl⟩ hd ⟨z,y,hz,hy,h.2,rfl⟩
    simpa only [← A.colour_converse] using ht.swap12.swap23
  · exact hf s s t d (A.colour s t y z) (A.colour s t x z)
      hd ⟨y,z,hy,hz,h.2,rfl⟩ ⟨x,z,hx,hz,h.1,rfl⟩

/-- No assumption that the replacement colour is itself a chosen safe menu
    colour: arbitrary realized strict colours work in this internal case. -/
theorem internal_triangle (hf : Component.MixedFreedom (C := L))
    {s t : S} {d : A.Colour s s} {x y : X s} {z : X t}
    (hd : StrictPalette L s s d) (hx : L.Domain s x) (hy : L.Domain s y)
    (hz : L.Domain t z)
    (hs : (L.value t z < L.value s x ∧ L.value t z < L.value s y) ∨
      (L.value s x < L.value t z ∧ L.value s y < L.value t z)) :
    Triangle A s s t d (A.colour s t y z) (A.colour s t x z) := by
  obtain ⟨a,b,ha,hb,hn,he⟩ := hd
  rcases lt_or_gt_of_ne hn with h | h
  · exact forward_triangle L hf ⟨a,b,ha,hb,h,he⟩ hx hy hz hs
  · have hc : L.MixedForward s s (A.converse s s d) :=
      ⟨b,a,hb,ha,h,(A.colour_converse _ _ _ _).trans (congrArg (A.converse s s) he)⟩
    have ht := forward_triangle L hf hc hy hx hz
      (hs.elim (fun h => Or.inl ⟨h.2,h.1⟩) (fun h => Or.inr ⟨h.2,h.1⟩))
    simpa only [DiagramGlue.converse_twice (show ∃ a b, A.colour s s a b = d from ⟨a,b,he⟩)] using ht.swap12
end Local

section Atlas
variable {Y T : Type v} {C : Chart A Y} (B : Atlas C T)
attribute [local instance] Atlas.order

/-- The coherent signed test is read in the very chart containing the two
    specified points. -/
theorem lt_in_chart {r : T} {q : Y} {s t : S} {x : X s} {y : X t}
    (hx : (B.chart r q).Domain s x) (_hy : (B.chart r q).Domain t y)
    (h : LtAt B r x y) : (B.chart r q).value s x < (B.chart r q).value t y := by
  obtain ⟨u,ha,hb,he⟩ := h
  have eq := (B.same_chart hx ha).2
  subst u
  exact he

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (trans : Hom.Transitive C.action) (G : AtlasGeometry B)

include hom normal nonhard trans G in
/-- A strict replacement with the same exterior profile at the fixed
    representative parent works for both kinds of third point. -/
theorem atlas_triangle {r : T} {q q₀ : Y} {s t : S} {x y : X s} {z : X t}
    {d : A.Colour s s}
    (hx : (B.chart r q).Domain s x) (hy : (B.chart r q).Domain s y)
    (hne : (B.chart r q).value s x ≠ (B.chart r q).value s y)
    (hd : StrictPalette (B.chart r q₀) s s d)
    (hp : B.profile (r,q₀) (A.colour s s x y) = B.profile (r,q₀) d)
    (hs : (B.chart r q).SameSide t z x y) :
    Triangle A s s t d (A.colour s t y z) (A.colour s t x z) := by
  by_cases hz : (B.chart r q).Domain t z
  · let : DenselyOrdered (B.Value r q) := G.dense r q
    let : NoMinOrder (B.Value r q) := G.noMin r q
    let : NoMaxOrder (B.Value r q) := G.noMax r q
    have hf := freedom_of_nonhard (B.chart r q) (B.reader r q) (G.geo r q)
      normal hom nonhard (G.frameFinite r q)
    exact internal_triangle (B.chart r q) hf
      ((strict_parent B trans r q₀ q s s d).mp hd) hx hy hz (hs.resolve_left (fun hn => hn hz))
  · have he := (profile_iff_exterior (B.chart r q) (B.reader r q) hom hx hy hne
      (Rule.spokes (A := A) x y z)).mpr ⟨z,hz,rfl,rfl⟩
    have hprof := profile_parent B trans hom r q q₀
      (show StrictPalette (B.chart r q) s s (A.colour s s x y) from ⟨x,y,hx,hy,hne,rfl⟩)
    have hm : Rule.spokes (A := A) x y z ∈ B.profile (r,q) (A.colour s s x y) := he
    rw [hprof,hp] at hm
    exact hm.2


include hom normal nonhard trans G in
/-- Coherent band eligibility and visibility force the third point to be
    exterior or strictly to one side. This uses the reverse eligibility
    of the two spokes when the third band is smaller. -/
theorem coherent_triangle {r : T} {q₀ : Y} {s t : S} {x y : X s} {z : X t}
    {d : A.Colour s s} (a b : Nat)
    (hxy : StrictAt B r x y)
    (vxz : ¬ (StrictAt B r x z ∧ a = b))
    (vyz : ¬ (StrictAt B r y z ∧ a = b))
    (exz : TogetherAt B r x z → a < b → LtAt (coherentAtlas B q₀ trans) r x z)
    (eyz : TogetherAt B r y z → a < b → LtAt (coherentAtlas B q₀ trans) r y z)
    (ezx : TogetherAt B r z x → b < a → LtAt (coherentAtlas B q₀ trans) r z x)
    (ezy : TogetherAt B r z y → b < a → LtAt (coherentAtlas B q₀ trans) r z y)
    (hd : StrictPalette ((coherentAtlas B q₀ trans).chart r q₀) s s d)
    (hp : (coherentAtlas B q₀ trans).profile (r,q₀) (A.colour s s x y) =
      (coherentAtlas B q₀ trans).profile (r,q₀) d) :
    Triangle A s s t d (A.colour s t y z) (A.colour s t x z) := by
  let N := coherentAtlas B q₀ trans
  obtain ⟨q,hq⟩ := hxy
  have hq' := (coherent_hidden B q₀ trans (r,q) (fun _ => 0) (fun _ => 0) x y).mpr hq
  have hx := hq'.1
  have hy := hq'.2.1
  have hn := hq'.2.2.1
  apply atlas_triangle N hom normal nonhard trans (coherentInputs B q₀ trans G) hx hy hn hd hp
  by_cases hz : (N.chart r q).Domain t z
  · have hz' := (coherent_domain B q₀ trans r q t z).mp hz
    rcases lt_trichotomy a b with hab | hab | hab
    · exact Or.inr (Or.inr ⟨lt_in_chart N hx hz (exz ⟨q,hq.1,hz'⟩ hab),
        lt_in_chart N hy hz (eyz ⟨q,hq.2.1,hz'⟩ hab)⟩)
    · have h₁ : (N.chart r q).value s x = (N.chart r q).value t z := by
        by_contra he
        exact vxz ⟨⟨q,(coherent_hidden B q₀ trans (r,q) (fun _ => 0) (fun _ => 0) x z).mp
          ⟨hx,hz,he,rfl⟩⟩,hab⟩
      have h₂ : (N.chart r q).value s y = (N.chart r q).value t z := by
        by_contra he
        exact vyz ⟨⟨q,(coherent_hidden B q₀ trans (r,q) (fun _ => 0) (fun _ => 0) y z).mp
          ⟨hy,hz,he,rfl⟩⟩,hab⟩
      exact (hn (h₁.trans h₂.symm)).elim
    · exact Or.inr (Or.inl ⟨lt_in_chart N hz hx (ezx ⟨q,hz',hq.1⟩ hab),
        lt_in_chart N hz hy (ezy ⟨q,hz',hq.2.1⟩ hab)⟩)
  · exact Or.inl hz

end Atlas

section Native
attribute [local instance] Atlas.order
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)

/-- In a normalized hierarchy, a hidden self edge can receive any allowed
    fine colour with its maximal exterior profile, as long as both other
    edges are visible. No extra mixed normality premise is used. -/
theorem mixed_triangle {k : H.Rank} {s t : S} {x y : X s} {z : X t}
    {l m : H.Rank → Nat} {d : A.Colour s s}
    (hxy : H.Strict k x y)
    (vxz : ¬ ∃ j, H.Hidden j l m x z)
    (vyz : ¬ ∃ j, H.Hidden j l m y z)
    (exz : H.EligiblePair l m x z) (eyz : H.EligiblePair l m y z)
    (ezx : H.EligiblePair m l z x) (ezy : H.EligiblePair m l z y)
    (hd : RankAllowed H k d)
    (hp : {e | (rankRule H).Profile k (A.colour s s x y) e} =
      {e | (rankRule H).Profile k d e}) :
    Triangle A s s t d (A.colour s t y z) (A.colour s t x z) := by
  cases k with
  | inl r =>
    exact coherent_triangle H.rootAtlas hom normal nonhard (root_trans A)
      (rootInputs hom normal nonhard H.rootRanks H.rootDistinct)
      (l (.inl r)) (m (.inl r)) hxy
      (fun h => vxz ⟨.inl r,h⟩) (fun h => vyz ⟨.inl r,h⟩)
      (exz (.inl r)) (eyz (.inl r)) (ezx (.inl r)) (ezy (.inl r))
      ((strict_iff_sign _).mpr hd) hp
  | inr k =>
    obtain ⟨p,r⟩ := k
    exact coherent_triangle (H.properAtlas p) hom normal nonhard (parentTrans (H.rep p) hom)
      (canonicalInputs hom normal nonhard (H.rep p) (H.properRanks p) (H.properDistinct p))
      (l (.inr ⟨p,r⟩)) (m (.inr ⟨p,r⟩)) hxy
      (fun h => vxz ⟨.inr ⟨p,r⟩,h⟩) (fun h => vyz ⟨.inr ⟨p,r⟩,h⟩)
      (exz (.inr ⟨p,r⟩)) (eyz (.inr ⟨p,r⟩)) (ezx (.inr ⟨p,r⟩)) (ezy (.inr ⟨p,r⟩))
      ((strict_iff_sign _).mpr hd) hp

end Native

section Diagram
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable {V : Copy P → Type v} (l : Labels M.palette V)
open SafeBandProjectedAge (Grouped Lift grouped_finite converseLabel)

/-- The diagonal copied palettes may have profiles; every mixed label is
    an exact fine colour. This is a label test, not a geometric hypothesis. -/
def SelfOnly : Prop := ∀ c e, c ≠ e → ∀ i j,
  ∃ p : A.Colour c.1 e.1, l c e i j = (Sum.inl p : Atlas.ProjectedColour (A := A) c.1 e.1)

/-- Use a single actual local lift of each triangle, with all six directed
    pair tests. The reverse tests are necessary for the band argument. -/
def LocalLifts : Prop := ∀ (c e f : Copy P) (i : V c) (j : V e) (k : V f),
  ∃ (x : X c.1) (y : X e.1) (z : X f.1),
    pairProject H (copyLabels P c) (copyLabels P e) x y = l c e i j ∧
    pairProject H (copyLabels P e) (copyLabels P f) y z = l e f j k ∧
    pairProject H (copyLabels P c) (copyLabels P f) x z = l c f i k ∧
    PairGood H (copyLabels P c) (copyLabels P e) x y ∧
    PairGood H (copyLabels P e) (copyLabels P f) y z ∧
    PairGood H (copyLabels P c) (copyLabels P f) x z ∧
    PairGood H (copyLabels P e) (copyLabels P c) y x ∧
    PairGood H (copyLabels P f) (copyLabels P e) z y ∧
    PairGood H (copyLabels P f) (copyLabels P c) z x

/-- Exact age supplies the local lift even if the full proposed diagram has
    not yet been proved realizable. -/
theorem localLifts_of_admissible (ha : ExactAge H P M) (hl : Admissible M.palette l) :
    LocalLifts H P M l := by
  classical
  intro c e f i j k
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := hl.triangles c e f i j k
  let F : RealAlgebraicity.Frame M.Point := {⟨c,x⟩,⟨e,y⟩,⟨f,z⟩}
  let a : RealAlgebraicity.Family F c := ⟨x,by simp [F]⟩
  let b : RealAlgebraicity.Family F e := ⟨y,by simp [F]⟩
  let w : RealAlgebraicity.Family F f := ⟨z,by simp [F]⟩
  obtain ⟨g,hv,hm,hg⟩ := lift_assignment H P M ha (RealAlgebraicity.family_finite F) (RealAlgebraicity.assignment F)
  have h := (good_iff H P g).mp ⟨hv,hm⟩
  exact ⟨g c a,g e b,g f w,(hg c e a b).trans hxy,(hg e f b w).trans hyz,
    (hg c f a w).trans hxz,h c e a b,h e f b w,h c f a w,h e c b a,h f e w b,h f c w a⟩

theorem selfLifts (hL : LocalLifts H P M l) (c : Copy P) :
    HierarchicalSelfCuts.LocalLifts H P M c (l c c) := by
  intro i j k
  obtain ⟨x,y,z,hxy,hyz,hxz,h₁,h₂,h₃,_,_,_⟩ := hL c c c i j k
  exact ⟨x,y,z,hxy,hyz,hxz,h₁,h₂,h₃⟩

theorem mixed_visible (hs : SelfOnly H P M l) {c e : Copy P} (hne : c ≠ e)
    {i : V c} {j : V e} {x : X c.1} {y : X e.1}
    (h : pairProject H (copyLabels P c) (copyLabels P e) x y = l c e i j) :
    ¬ ∃ k, H.Hidden k (copyLabels P c) (copyLabels P e) x y := by
  rintro ⟨k,hk⟩
  obtain ⟨p,hp⟩ := hs c e hne i j
  rw [pairProject_hidden H hk,hp] at h
  cases h

/-- A common simultaneous refinement for every self sort. The original
    one-copy proof gives all its self triangles and pair realizations. -/
structure RefinementFamily where
  orders : ∀ c, Orders H P M c (l c c)
  self : ∀ c, Refinement H P M c (l c c) (O := orders c)

theorem exists_family (hV : FiniteFamily V) (hl : Admissible M.palette l)
    (hL : LocalLifts H P M l) : Nonempty (RefinementFamily H P M l) := by
  let : Finite (Sigma V) := hV.to_finite
  have ex (c : Copy P) : Nonempty (Orders H P M c (l c c)) := by
    let : Finite (V c) := Finite.of_injective (fun i : V c => (⟨c,i⟩ : Sigma V)) sigma_mk_injective
    exact exists_orders H P M c (l c c) (selfLifts H P M l hL c) (hl.diagonal c) (hl.converse c c)
  let O (c : Copy P) := Classical.choice (ex c)
  exact ⟨⟨O,fun c => Classical.choice (exists_refinement (O c) (selfLifts H P M l hL c))⟩⟩

variable (R : RefinementFamily H P M l) (hs : SelfOnly H P M l)

noncomputable def fine (c e : Copy P) (i : V c) (j : V e) : A.Colour c.1 e.1 := by
  classical
  by_cases he : c = e
  · subst e
    exact (R.self c).fine i j
  · exact Classical.choose (hs c e he i j)

@[simp] theorem fine_self (c : Copy P) (i j : V c) :
    fine H P M l R hs c c i j = (R.self c).fine i j := by
  classical
  simp [fine]

theorem fine_visible {c e : Copy P} {i : V c} {j : V e} {x : X c.1} {y : X e.1}
    (he : pairProject H (copyLabels P c) (copyLabels P e) x y = l c e i j)
    (hv : ¬ ∃ k, H.Hidden k (copyLabels P c) (copyLabels P e) x y) :
    fine H P M l R hs c e i j = A.colour c.1 e.1 x y := by
  classical
  by_cases h : c = e
  · subst e
    rw [fine_self]
    exact (R.self c).visible he (fun ⟨k,hk⟩ => hv ⟨k,hk,rfl⟩)
  · have hh := Classical.choose_spec (hs c e h i j)
    rw [pairProject_visible H hv,hh] at he
    simpa [fine,h] using (Sum.inl.inj he).symm

variable (hl : Admissible M.palette l) (hL : LocalLifts H P M l)
include hL in
theorem fine_pair (c e : Copy P) (i : V c) (j : V e) :
    ∃ x : X c.1, ∃ y : X e.1, A.colour c.1 e.1 x y = fine H P M l R hs c e i j ∧
      pairProject H (copyLabels P c) (copyLabels P e) x y = l c e i j ∧
      PairGood H (copyLabels P c) (copyLabels P e) x y := by
  by_cases he : c = e
  · subst e
    rw [fine_self]
    exact (R.self c).pair_at (selfLifts H P M l hL c) i j
  · obtain ⟨x,y,_,hxy,_,_,hg,_,_,_,_,_⟩ := hL c e e i j j
    exact ⟨x,y,(fine_visible H P M l R hs hxy (mixed_visible H P M l hs he hxy)).symm,hxy,hg⟩

include hl hL in
theorem fine_converse (c e : Copy P) (i : V c) (j : V e) :
    fine H P M l R hs e c j i = A.converse c.1 e.1 (fine H P M l R hs c e i j) := by
  by_cases he : c = e
  · subst e
    rw [fine_self,fine_self]
    exact (R.self c).converse (selfLifts H P M l hL c) (hl.converse c c) i j
  · obtain ⟨x,y,_,hxy,_,_,_,_,_,_,_,_⟩ := hL c e e i j j
    have hyx : pairProject H (copyLabels P e) (copyLabels P c) y x = l e c j i := by
      rw [pairProject_converse H,hxy]
      exact (hl.converse c e i j).symm
    rw [fine_visible H P M l R hs hxy (mixed_visible H P M l hs he hxy),
      fine_visible H P M l R hs hyx (mixed_visible H P M l hs (Ne.symm he) hyx)]
    exact A.colour_converse _ _ _ _

include hL in
/-- The only potentially changed edge in this mixed triangle is its self
    edge. Its replacement has exactly the maximal exterior profile. -/
theorem fine_triangle_left {c e : Copy P} (hne : c ≠ e) (i j : V c) (k : V e) :
    Triangle A c.1 c.1 e.1 (fine H P M l R hs c c i j) (fine H P M l R hs c e j k)
      (fine H P M l R hs c e i k) := by
  obtain ⟨x,y,z,hxy,hyz,hxz,hgxy,hgyz,hgxz,_,hgzy,hgzx⟩ := hL c c e i j k
  have vxz := mixed_visible H P M l hs hne hxz
  have vyz := mixed_visible H P M l hs hne hyz
  rw [fine_visible H P M l R hs hyz vyz,fine_visible H P M l R hs hxz vxz]
  by_cases hh : ∃ r, H.Strict r x y
  · obtain ⟨r,hr⟩ := hh
    let u : RealRank H c.1 := ⟨r,x,y,hr⟩
    let K := kit H u
    let a := (R.orders c).atRank u i
    let b := (R.orders c).atRank u j
    rw [fine_self,(R.self c).hidden u hxy hr]
    exact mixed_triangle H hr vxz vyz hgxz.1 hgyz.1 hgzx.1 hgzy.1
      (K.oriented_allowed a b) (K.oriented_profile ((rank_allowed_iff H r x y).mpr hr)
        (hgxy.2 r ⟨hr,rfl⟩) a b)
  · rw [fine_visible H P M l R hs hxy (fun ⟨r,hr⟩ => hh ⟨r,hr.1⟩)]
    exact ⟨x,y,z,rfl,rfl,rfl⟩

include hl hL in
/-- Every triangle, including those with repeated copies, is preserved. -/
theorem fine_triangle (c e f : Copy P) (i : V c) (j : V e) (k : V f) :
    Triangle A c.1 e.1 f.1 (fine H P M l R hs c e i j)
      (fine H P M l R hs e f j k) (fine H P M l R hs c f i k) := by
  by_cases hce : c = e
  · subst e
    by_cases hcf : c = f
    · subst f
      simp only [fine_self]
      exact (R.self c).triangle (selfLifts H P M l hL c) (hl.converse c c) i j k
    · exact fine_triangle_left H P M l R hs hL hcf i j k
  · by_cases hef : e = f
    · subst f
      have ht := (fine_triangle_left H P M l R hs hL (Ne.symm hce) j k i).swap23.swap12
      simpa only [← fine_converse H P M l R hs hl hL e c k i,← fine_converse H P M l R hs hl hL e c j i] using ht
    · by_cases hcf : c = f
      · subst f
        have ht := (fine_triangle_left H P M l R hs hL hce i k j).swap23
        simpa only [← fine_converse H P M l R hs hl hL c e k j] using ht
      · obtain ⟨x,y,z,hxy,hyz,hxz,_,_,_,_,_,_⟩ := hL c e f i j k
        rw [fine_visible H P M l R hs hxy (mixed_visible H P M l hs hce hxy),
          fine_visible H P M l R hs hyz (mixed_visible H P M l hs hef hyz),
          fine_visible H P M l R hs hxz (mixed_visible H P M l hs hcf hxz)]
        exact ⟨x,y,z,rfl,rfl,rfl⟩

include hl hL in
theorem fine_admissible : Admissible A (fun s t (x : Grouped P V s) (y : Grouped P V t) =>
    fine H P M l R hs ⟨s,x.1⟩ ⟨t,y.1⟩ x.2 y.2) := by
  constructor
  · rintro s ⟨b,i⟩
    let c : Copy P := ⟨s,b⟩
    change fine H P M l R hs c c i i = A.identity c.1
    rw [fine_self]
    exact ((R.self c).identity_iff (selfLifts H P M l hL c) i i).mpr (hl.diagonal c i)
  · rintro s t ⟨b,i⟩ ⟨c,j⟩
    exact fine_converse H P M l R hs hl hL ⟨s,b⟩ ⟨t,c⟩ i j
  · rintro s t u ⟨b,i⟩ ⟨c,j⟩ ⟨e,k⟩
    exact fine_triangle H P M l R hs hl hL ⟨s,b⟩ ⟨t,c⟩ ⟨u,e⟩ i j k

/-- Simultaneous fine lift of any locally realizable diagram with only
    visible mixed edges, for an arbitrary selected hierarchy. -/
theorem visible_fine_lift (hV : FiniteFamily V) (hl' : Admissible M.palette l)
    (hs' : SelfOnly H P M l) (hL' : LocalLifts H P M l) :
    ∃ f : Lift (X := X) P V, Valid H P f ∧ Maximal H P f ∧
      ∀ c e i j, pairProject H (copyLabels P c) (copyLabels P e) (f c i) (f e j) = l c e i j := by
  obtain ⟨R'⟩ := exists_family H P M l hV hl' hL'
  obtain ⟨z,hz⟩ := (fine_admissible H P M l R' hs' hl' hL').realize (grouped_finite P hV) (normal _)
  let f : Lift (X := X) P V := fun c i => z c.1 ⟨c.2,i⟩
  have h (c e : Copy P) (i : V c) (j : V e) :
      PairGood H (copyLabels P c) (copyLabels P e) (f c i) (f e j) ∧
      pairProject H (copyLabels P c) (copyLabels P e) (f c i) (f e j) = l c e i j := by
    obtain ⟨x,y,hxy,hpr,hg⟩ := fine_pair H P M l R' hs' hL' c e i j
    have he : A.colour c.1 e.1 (f c i) (f e j) = A.colour c.1 e.1 x y :=
      (hz _ _ _ _).trans hxy.symm
    exact ⟨(pairGood_fine H _ _ he).mpr hg,(pairProject_fine H _ _ he).trans hpr⟩
  obtain ⟨hv,hm⟩ := (good_iff H P f).mpr (fun c e i j => (h c e i j).1)
  exact ⟨f,hv,hm,fun c e i j => (h c e i j).2⟩

/-- Visible-mixed normality in the actual homogeneous projected limit.
    No assumption of triangle normality for the whole projection is made. -/
theorem visible_diagram_normal (ha : ExactAge H P M) (hV : FiniteFamily V)
    (hl' : Admissible M.palette l) (hs' : SelfOnly H P M l) :
    ∃ g : Assignment V M.Point, ∀ c e i j, M.colour c e (g c i) (g e j) = l c e i j := by
  obtain ⟨f,hv,hm,hf⟩ := visible_fine_lift H P M l hV hl' hs' (localLifts_of_admissible H P M l ha hl')
  obtain ⟨g,hg⟩ := realize_assignment H P M ha hV f hv hm
  exact ⟨g,fun c e i j => (hg c e i j).trans (hf c e i j)⟩

end Diagram

end NspFormalization.HierarchicalMixedFineTriangle
