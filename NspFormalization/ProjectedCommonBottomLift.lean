import NspFormalization.OwnerBundlePhase
import NspFormalization.ProjectedSupportSingleRead

set_option maxHeartbeats 3500000

namespace NspFormalization.ProjectedCommonBottomLift
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge ProjectedOwnerReadout ProjectedMixedAlgebraicity
open ProjectedSupportOwnerAncestry CoordinateForest OrbitAvoidance CutGeometry NativeBottomFamily
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Lift)
open OwnerBundlePhase

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)

/-- The actual cross-copy bottom comparison is read by every fine lift of
    its projected label, not by an independently chosen representative. -/
theorem bottom_ancestor_read {c e : Copy P} (Dc : Data A c.1) (De : Data A e.1)
    (hc : Infinite (X c.1)) (he : Infinite (X e.1))
    (k : CutIndex.Map (De.index he) (Dc.index hc))
    {x : M.Point c} {y : M.Point e} {a : X c.1} {b : X e.1}
    (hf : pairProject H (copyLabels P c) (copyLabels P e) a b = M.colour c e x y) :
    bottomOwner H P M ha c Dc hc x = ownerAncestor H P M ha k (bottomOwner H P M ha e De he y) ↔
      Quotient.mk Dc.cut a = k (Quotient.mk De.cut b) := by
  let p : Part H P M (Dc.index hc) := ⟨⟨c,x⟩,bottomPart H P c Dc hc⟩
  let q : Part H P M (De.index he) := ⟨⟨e,y⟩,bottomPart H P e De he⟩
  change owner H P M ha (Dc.index hc) p = owner H P M ha (Dc.index hc) (partAncestor H P M k q) ↔ _
  rw [owner_eq]
  have h := (read_iff H P M (Dc.index hc) hf).trans
    (same_parent_iff H P (Dc.index hc) p.property (partAncestor H P M k q).property a b)
  change Read H P M (Dc.index hc) p.val (partAncestor H P M k q).val ↔ _ at h
  rw [h]
  change ownerValue H P (Dc.index hc) (bottomPart H P c Dc hc) a =
    ownerValue H P (Dc.index hc) (partAncestor H P M k q).property b ↔ _
  rw [bottom_value H P c Dc hc]
  have hmap : (partAncestor H P M k q).property.some = k.comp (bottomPart H P e De he).some :=
    SafeParentChart.real_map_unique (Dc.index hc).invariant (full_edge_transitive hom)
      (StandardNonhard.obstructionFree nonhard hom) (Dc.index hc).floor _ _
  unfold ownerValue
  rw [hmap]
  change Quotient.mk Dc.cut a = k (ownerValue H P (De.index he) (bottomPart H P e De he) b) ↔ _
  rw [bottom_value H P e De he]

/-- A bottom equality in one copied sort is read exactly by the original
    chosen bottom in each fine lift. -/
theorem bottom_read {c : Copy P} (D : Data A c.1) (hc : Infinite (X c.1))
    {x y : M.Point c} {a b : X c.1}
    (hf : pairProject H (copyLabels P c) (copyLabels P c) a b = M.colour c c x y) :
    bottomOwner H P M ha c D hc x = bottomOwner H P M ha c D hc y ↔ D.cut.r a b := by
  let p : Part H P M (D.index hc) := ⟨⟨c,x⟩,bottomPart H P c D hc⟩
  let q : Part H P M (D.index hc) := ⟨⟨c,y⟩,bottomPart H P c D hc⟩
  change owner H P M ha (D.index hc) p = owner H P M ha (D.index hc) q ↔ _
  rw [owner_eq]
  have h := (read_iff H P M (D.index hc) hf).trans
    (same_parent_iff H P (D.index hc) p.property q.property a b)
  change Read H P M (D.index hc) p.val q.val ↔ _ at h
  rw [h]
  change ownerValue H P (D.index hc) (bottomPart H P c D hc) a =
    ownerValue H P (D.index hc) (bottomPart H P c D hc) b ↔ _
  rw [bottom_value H P c D hc,bottom_value H P c D hc]
  exact ⟨Quotient.exact,Quotient.sound⟩

/-- Phase restriction transfers through a single simultaneous three-point
    lift. A change of projected colour at fixed bottom owner requires the
    common owner and an actual fine alias witness. -/
theorem projected_phase_left {c e : Copy P} (Dc : Data A c.1) (De : Data A e.1)
    (hc : Infinite (X c.1)) (he : Infinite (X e.1))
    (k : CutIndex.Map (De.index he) (Dc.index hc)) (hk : Function.Injective k)
    (x x' : M.Point c) (y : M.Point e)
    (hx : bottomOwner H P M ha c Dc hc x = bottomOwner H P M ha c Dc hc x') :
    M.colour c e x' y = M.colour c e x y ∨
      (bottomOwner H P M ha c Dc hc x = ownerAncestor H P M ha k (bottomOwner H P M ha e De he y) ∧
        ∃ a : X c.1, ∃ b : X e.1,
          pairProject H (copyLabels P c) (copyLabels P e) a b = M.colour c e x y ∧ RealAlias (A.colour c.1 e.1 a b)) := by
  let L : List (Sigma M.Point) := [⟨c,x⟩,⟨c,x'⟩,⟨e,y⟩]
  obtain ⟨f,_,_,hf⟩ := lift_frame H P M ha L
  let i : Frame H P M L c := ⟨x,by simp [L]⟩
  let j : Frame H P M L c := ⟨x',by simp [L]⟩
  let l : Frame H P M L e := ⟨y,by simp [L]⟩
  have hr := (bottom_read H P M ha Dc hc (hf c c i j)).mp hx
  rcases native_bottom_phase hom normal nonhard Dc De hc he k hk (f c i) (f c j) (f e l) hr with h | h
  · left
    exact (hf c e j l).symm.trans ((pairProject_fine H _ _ h).trans (hf c e i l))
  · right
    exact ⟨(bottom_ancestor_read H P M ha Dc De hc he k (hf c e i l)).mpr h.1,
      f c i,f e l,hf c e i l,h.2⟩

/-- Distinct actual owners exclude a phase switch across the two copies. -/
theorem projected_off_owner_left {c e : Copy P} (Dc : Data A c.1) (De : Data A e.1)
    (hc : Infinite (X c.1)) (he : Infinite (X e.1))
    (k : CutIndex.Map (De.index he) (Dc.index hc)) (hk : Function.Injective k)
    (x x' : M.Point c) (y : M.Point e)
    (hx : bottomOwner H P M ha c Dc hc x = bottomOwner H P M ha c Dc hc x')
    (hxy : bottomOwner H P M ha c Dc hc x ≠ ownerAncestor H P M ha k (bottomOwner H P M ha e De he y)) :
    M.colour c e x' y = M.colour c e x y :=
  (projected_phase_left H P M ha Dc De hc he k hk x x' y hx).resolve_right (fun h => hxy h.1)


section Bundle
open SiteCyclicDiagram NativeSiteRecurrence

/-- Two literal roles use actual isomorphic bottom indices. The common
    index is just a reference coordinate, not a folding of the real sorts. -/
structure Bundle (σ : Bool → Copy P) where
  infinite : ∀ j, Infinite (X (σ j).1)
  data : ∀ j, Data A (σ j).1
  common : CutIndex A
  toCommon : ∀ j, CutIndex.Map ((data j).index (infinite j)) common
  fromCommon : ∀ j, CutIndex.Map common ((data j).index (infinite j))

variable {σ : Bool → Copy P} (B : Bundle H P σ)

/-- An actual bottom kind equality provides the common-coordinate maps. -/
noncomputable def bundleOfKind (h : ∀ j, Infinite (X (σ j).1))
    (D : ∀ j, Data A (σ j).1) (hk : ∀ j, ((D j).index (h j)).kind = ((D false).index (h false)).kind) :
    Bundle H P σ where
  infinite := h
  data := D
  common := (D false).index (h false)
  toCommon j := ((CutIndex.kind_eq_iff _ _).mp (hk j)).1.some
  fromCommon j := ((CutIndex.kind_eq_iff _ _).mp (hk j)).2.some

noncomputable def sharedOwner (j : Bool) : Hom (sortAction M.palette (σ j)) (ownerAction H P M ha B.common) :=
  (ownerAncestor H P M ha (B.toCommon j)).comp
    (bottomOwner H P M ha (σ j) (B.data j) (B.infinite j))

/-- Identity on the original cut induces identity on the projected owners. -/
theorem ancestor_id (d : CutIndex A) (a : Owner H P M ha d) :
    ownerAncestor H P M ha (Hom.id d.action) a = a := by
  obtain ⟨p,rfl⟩ := Quotient.mk_surjective a
  exact congrArg (owner H P M ha d) (Subtype.ext rfl)

/-- The shared reference coordinate retains exactly the bottom readout in
    either literal copied role. -/
theorem shared_eq_iff (j : Bool) (x y : M.Point (σ j)) :
    sharedOwner H P M ha B j x = sharedOwner H P M ha B j y ↔
    bottomOwner H P M ha (σ j) (B.data j) (B.infinite j) x =
      bottomOwner H P M ha (σ j) (B.data j) (B.infinite j) y := by
  let k := B.toCommon j
  let l := B.fromCommon j
  have hkl := CutIndex.map_unique (full_edge_transitive hom) (StandardNonhard.obstructionFree nonhard hom)
    (l.comp k) (Hom.id _)
  constructor
  · intro h
    have he (z : M.Point (σ j)) : ownerAncestor H P M ha l (sharedOwner H P M ha B j z) =
        bottomOwner H P M ha (σ j) (B.data j) (B.infinite j) z := by
      change ((ownerAncestor H P M ha l).comp (ownerAncestor H P M ha k))
        (bottomOwner H P M ha (σ j) (B.data j) (B.infinite j) z) = _
      rw [ownerAncestor_comp,hkl,ancestor_id]
    exact (he x).symm.trans ((congrArg (ownerAncestor H P M ha l) h).trans (he y))
  · intro h
    exact congrArg (ownerAncestor H P M ha k) h

/-- Comparing two roles through the common coordinate agrees with the
    direct original map between their actual selected bottom indices. -/
theorem shared_cross_iff (j k : Bool) (x : M.Point (σ j)) (y : M.Point (σ k)) :
    sharedOwner H P M ha B j x = sharedOwner H P M ha B k y ↔
    bottomOwner H P M ha (σ j) (B.data j) (B.infinite j) x =
      ownerAncestor H P M ha ((B.fromCommon j).comp (B.toCommon k))
        (bottomOwner H P M ha (σ k) (B.data k) (B.infinite k) y) := by
  let l := B.fromCommon j
  let m := B.toCommon j
  let t := B.toCommon k
  have hlm := CutIndex.map_unique (full_edge_transitive hom) (StandardNonhard.obstructionFree nonhard hom)
    (l.comp m) (Hom.id _)
  have hml := CutIndex.map_unique (full_edge_transitive hom) (StandardNonhard.obstructionFree nonhard hom)
    (m.comp l) (Hom.id _)
  constructor
  · intro h
    have he := congrArg (ownerAncestor H P M ha l) h
    change ((ownerAncestor H P M ha l).comp (ownerAncestor H P M ha m))
      (bottomOwner H P M ha (σ j) (B.data j) (B.infinite j) x) =
      ((ownerAncestor H P M ha l).comp (ownerAncestor H P M ha t))
      (bottomOwner H P M ha (σ k) (B.data k) (B.infinite k) y) at he
    rw [ownerAncestor_comp,ownerAncestor_comp,hlm,ancestor_id] at he
    exact he
  · intro h
    have he := congrArg (ownerAncestor H P M ha m) h
    change sharedOwner H P M ha B j x =
      ((ownerAncestor H P M ha m).comp (ownerAncestor H P M ha (l.comp t)))
      (bottomOwner H P M ha (σ k) (B.data k) (B.infinite k) y) at he
    have hc : m.comp (l.comp t) = t := CutIndex.map_unique (full_edge_transitive hom)
      (StandardNonhard.obstructionFree nonhard hom) _ _
    rw [ownerAncestor_comp,hc] at he
    exact he

/-- Moving a representative at fixed shared owner leaves its colour to
    every real representative of a different shared owner unchanged. -/
theorem shared_off_owner (j k : Bool) (x x' : M.Point (σ j)) (y : M.Point (σ k))
    (hx : sharedOwner H P M ha B j x = sharedOwner H P M ha B j x')
    (hxy : sharedOwner H P M ha B j x ≠ sharedOwner H P M ha B k y) :
    M.colour (σ j) (σ k) x' y = M.colour (σ j) (σ k) x y := by
  let f := (B.fromCommon j).comp (B.toCommon k)
  let g := (B.fromCommon k).comp (B.toCommon j)
  let e := CutIndex.cutEquiv_of_maps (full_edge_transitive hom) (StandardNonhard.obstructionFree nonhard hom) f g
  exact projected_off_owner_left H P M ha (B.data j) (B.data k) (B.infinite j) (B.infinite k) f e.equiv.injective
    x x' y ((shared_eq_iff H P M ha B j x x').mp hx)
    (fun h => hxy ((shared_cross_iff H P M ha B j k x y).mpr h))

variable {ref : Site M.Point σ}

/-- A common-bottom bundle is a genuine two-role site with equal owner
    readouts, without identifying or choosing either real phase. -/
def CommonSite (x : FixedSite M.palette ref) : Prop :=
  sharedOwner H P M ha B false (x.val false) = sharedOwner H P M ha B true (x.val true)

theorem commonSite_read (x : FixedSite M.palette ref) (hx : CommonSite H P M ha B x) (j : Bool) :
    sharedOwner H P M ha B j (x.val j) = sharedOwner H P M ha B false (x.val false) := by
  cases j
  · rfl
  · exact hx.symm

/-- One actual common-owner witness suffices on the entire site orbit. -/
theorem commonSite_all (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (x : FixedSite M.palette ref) (hx : CommonSite H P M ha B x) (y : FixedSite M.palette ref) :
    CommonSite H P M ha B y := by
  obtain ⟨g,hg⟩ := (pair_data homM ref).transitive x y
  have he (j : Bool) : g.forward (σ j) (x.val j) = y.val j := congrArg (fun w : FixedSite M.palette ref => w.val j) hg
  unfold CommonSite at hx ⊢
  rw [← he false,← he true]
  change sharedOwner H P M ha B false ((sortAction M.palette (σ false)).act g (x.val false)) =
    sharedOwner H P M ha B true ((sortAction M.palette (σ true)).act g (x.val true))
  rw [(sharedOwner H P M ha B false).equivariant,(sharedOwner H P M ha B true).equivariant,hx]

/-- For distinct shared owners an entire actual two-role site can be
    replaced by any other site of its own bundle, fixing the first site.
    Internal labels are retained by the site orbit; all four exterior
    labels are retained by the original phase restriction. -/
theorem move_over_other (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (x y z : FixedSite M.palette ref)
    (hx : CommonSite H P M ha B x) (hy : CommonSite H P M ha B y) (hz : CommonSite H P M ha B z)
    (hyz : sharedOwner H P M ha B false (y.val false) = sharedOwner H P M ha B false (z.val false))
    (hsep : sharedOwner H P M ha B false (y.val false) ≠ sharedOwner H P M ha B false (x.val false)) :
    ∃ g : Relabelling M.palette, act g x = x ∧ act g y = z := by
  have he : record y x = record z x := by
    funext j k
    exact (shared_off_owner H P M ha B j k (y.val j) (z.val j) (x.val k)
      ((commonSite_read H P M ha B y hy j).trans (hyz.trans (commonSite_read H P M ha B z hz j).symm))
      (fun h => hsep ((commonSite_read H P M ha B y hy j).symm.trans (h.trans (commonSite_read H P M ha B x hx k))))).symm
  obtain ⟨g,hg,hg'⟩ := pair_align homM y x z x he
  exact ⟨g,hg',hg⟩

end Bundle


section Mutual
open SiteCyclicDiagram NativeSiteRecurrence
variable {σ : Bool → Copy P} {ref : Site M.Point σ}

/-- Mutual determination of the two literal bottom values yields a genuine
    common reference coordinate and a common-owner site, not just equal kinds. -/
theorem mutual_bundle (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (D : ∀ j, Data A (σ j).1) (hi : ∀ j, Infinite (X (σ j).1))
    (x : FixedSite M.palette ref)
    (hd : Determines H P M ha
      (.inr ⟨(D false).index (hi false),bottomOwner H P M ha (σ false) (D false) (hi false) (x.val false)⟩)
      (.inr ⟨(D true).index (hi true),bottomOwner H P M ha (σ true) (D true) (hi true) (x.val true)⟩))
    (he : Determines H P M ha
      (.inr ⟨(D true).index (hi true),bottomOwner H P M ha (σ true) (D true) (hi true) (x.val true)⟩)
      (.inr ⟨(D false).index (hi false),bottomOwner H P M ha (σ false) (D false) (hi false) (x.val false)⟩)) :
    ∃ B : Bundle H P σ, (∀ j, B.data j = D j) ∧ ∀ y : FixedSite M.palette ref, CommonSite H P M ha B y := by
  have hk := mutual_owner_kind H P M ha homM _ _ _ _ he hd
  have hk' (j : Bool) : ((D j).index (hi j)).kind = ((D false).index (hi false)).kind := by
    cases j
    · rfl
    · exact hk
  let B := bundleOfKind H P hi D hk'
  refine ⟨B,fun _ => rfl,commonSite_all H P M ha B homM x ?_⟩
  apply (shared_cross_iff H P M ha B false true (x.val false) (x.val true)).mpr
  obtain ⟨k,hk⟩ := determines_ancestor H P M ha homM he
  have hm : (B.fromCommon false).comp (B.toCommon true) = k :=
    CutIndex.map_unique (full_edge_transitive hom) (StandardNonhard.obstructionFree nonhard hom) _ _
  rw [hm]
  exact hk.symm

end Mutual

section Saturation
open SiteCyclicDiagram NativeSiteRecurrence ProjectedSupportProduct OrbitalRecurrenceTransfer
universe z
variable {I : Type z} [DecidableEq I] {σ : I → Bool → Copy P}
variable (ref : (i : I) → Site M.Point (σ i))
variable (E : Setoid ((i : I) → Sites H P M ref i))
variable (i : I) (B : Bundle H P (σ i))
variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
variable (hE : ∀ g x y, E.r x y → E.r (piAct (siteAct H P M ref) g x) (piAct (siteAct H P M ref) g y))

include homM hE in
/-- A related pair with distinct common owners saturates the common-owner
    kernel in every ambient slice. The other independent factors need not
    agree in the original witness. -/
theorem bundle_saturation (x y : (j : I) → Sites H P M ref j) (hxy : E.r x y)
    (hx : CommonSite H P M ha B (x i))
    (hsep : sharedOwner H P M ha B false ((y i).val false) ≠ sharedOwner H P M ha B false ((x i).val false))
    (b : (j : I) → Sites H P M ref j) (u w : Sites H P M ref i)
    (huw : sharedOwner H P M ha B false (u.val false) = sharedOwner H P M ha B false (w.val false)) :
    (slice E i b).r u w := by
  have hc := commonSite_all H P M ha B homM (x i) hx
  obtain ⟨g,hg⟩ := (pair_data homM (ref i)).transitive (y i) u
  let q := act g (x i)
  have he (z : Sites H P M ref i) : sharedOwner H P M ha B false ((act g z).val false) =
      (ownerAction H P M ha B.common).act g (sharedOwner H P M ha B false (z.val false)) :=
    (sharedOwner H P M ha B false).equivariant g (z.val false)
  have hqu : sharedOwner H P M ha B false (u.val false) ≠ sharedOwner H P M ha B false (q.val false) := by
    intro h
    apply hsep
    rw [← hg,he,show q = act g (x i) from rfl,he] at h
    exact (ownerAction H P M ha B.common).act_injective g h
  obtain ⟨a,haq,haw⟩ := move_over_other H P M ha B homM q u w (hc q) (hc u) (hc w) huw hqu
  apply star_slice (siteAct H P M ref) E (fun j => (pair_data homM (ref j)).transitive) hE i b y x (E.symm hxy) u w q
  · exact ⟨g,hg,rfl⟩
  · refine ⟨g.thenMove a,?_,?_⟩
    · change act a (act g (y i)) = w
      rw [hg,haw]
    · change act a q = q
      exact haq

end Saturation

end NspFormalization.ProjectedCommonBottomLift
