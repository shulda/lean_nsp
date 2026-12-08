import NspFormalization.HierarchicalNormalization

namespace NspFormalization.HierarchicalProjectionMatch
open OrderPlacement OrderPlacement.LocalOrder SafeNativeRowCompiler
open SafeBandCharts SafeBandUniform SafeBandProfiles ExteriorProfiles
open SafeBandCorrespondence SafeBandProjectedAP ProfileNormalization
open OrbitAvoidance CoordinateForest BinaryExtraction ActualCutForest TopCuts TopSlice
open HierarchicalProjectionReadout HierarchicalNormalization SafeBandGeometry
open Cslib.Complexity

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
attribute [local instance] Atlas.order

section Spokes
variable {J : S → Type v} {b : Assignment J X} {Q : Type v} [LinearOrder Q]
variable (L : LocalOrder A b Q) (D : DomainReader L)
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
include hom

/-- The first-spoke marginal of the exterior profile records exactly
    whether an actual point of the indicated colour is outside the chart. -/
theorem first_spoke {s t r : S} {x : X s} {y : X t}
    (hx : L.Domain s x) (hy : L.Domain t y) (hne : L.value s x ≠ L.value t y)
    (z : X r) :
    (∃ d : A.Colour t r, (exteriorRule L D).Profile () (A.colour s t x y)
      ⟨r,A.colour s r x z,d⟩) ↔ ¬ L.Domain r z := by
  constructor
  · rintro ⟨d,hd⟩ hz
    obtain ⟨z',hz',hc,_⟩ := (profile_iff_exterior L D hom hx hy hne ⟨r,A.colour s r x z,d⟩).mp hd
    exact hz' ((D.reads s r x z' hx).mp (hc ▸ (D.reads s r x z hx).mpr hz))
  · intro hz
    exact ⟨A.colour t r y z,(profile_iff_exterior L D hom hx hy hne _).mpr ⟨z,hz,rfl,rfl⟩⟩

/-- On a participating sort the first-spoke marginal determines the
    entire kernel of its actual parent map, not only one fibre. -/
theorem kernel_read {s t : S} {x : X s} {y : X t}
    (hx : L.Domain s x) (hy : L.Domain t y) (hne : L.value s x ≠ L.value t y)
    {P : Type v} {T : Action (Relabelling A) P} (f : Hom (sortAction A s) T)
    (hf : ∀ z, L.Domain s z ↔ f z = f x) (u z : X s) :
    (∃ d : A.Colour t s, (exteriorRule L D).Profile () (A.colour s t x y)
      ⟨s,A.colour s s u z,d⟩) ↔ f u ≠ f z := by
  obtain ⟨a,ha⟩ := sort_transitive (full_edge_transitive hom) s u x
  change a.forward s u = x at ha
  have hc : A.colour s s x (a.forward s z) = A.colour s s u z := by rw [← ha,a.preserves]
  rw [← hc,first_spoke L D hom hx hy hne (a.forward s z),hf,← ha]
  change ¬ f ((sortAction A s).act a z) = f ((sortAction A s).act a u) ↔ _
  rw [f.equivariant,f.equivariant]
  exact ⟨fun h e => h (congrArg (T.act a) e.symm),fun h e => h (T.act_injective a e).symm⟩

end Spokes

section Parent
variable {Y T : Type v} {C : Chart A Y} (B : Atlas C T)
variable (hh : (full A).EdgeTransitive)
include hh

/-- Domain membership on a participating sort is exactly its parent fibre. -/
theorem domain_kernel {s : S} {k : T} {q : Y} {x : X s}
    (hx : (B.chart k q).Domain s x) (f : Hom (sortAction A s) C.action)
    (hf : ∀ z, C.value s z = some (f z)) (z : X s) :
    (B.chart k q).Domain s z ↔ f z = f x := by
  have hq : f x = q := Option.some.inj ((hf x).symm.trans (B.parent k q s x hx))
  constructor
  · intro hz
    exact (Option.some.inj ((hf z).symm.trans (B.parent k q s z hz))).trans hq.symm
  · intro hz
    exact B.domain_at_parent hh hx ((hf z).trans (congrArg some (hz.trans hq)))

end Parent

section Compare
variable {Y Y' T T' : Type v} {C : Chart A Y} {C' : Chart A Y'}
variable (B : Atlas C T) (B' : Atlas C' T')
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
include hom

/-- Equal untagged profiles give identical kernels on a common endpoint
    sort, even for charts belonging to different parent actions. -/
theorem equal_profile_kernel {s t : S} {k : T} {l : T'} {q : Y} {r : Y'}
    {c d : A.Colour s t}
    (hc : StrictPalette (B.chart k q) s t c) (hd : StrictPalette (B'.chart l r) s t d)
    (hp : B.profile (k,q) c = B'.profile (l,r) d)
    (f : Hom (sortAction A s) C.action) (g : Hom (sortAction A s) C'.action)
    (hf : ∀ z, C.value s z = some (f z)) (hg : ∀ z, C'.value s z = some (g z))
    (u z : X s) : f u = f z ↔ g u = g z := by
  obtain ⟨x,y,hx,hy,hne,rfl⟩ := hc
  obtain ⟨a,b,ha,hb,hne',rfl⟩ := hd
  have h₁ := kernel_read (B.chart k q) (B.reader k q) hom hx hy hne f
    (domain_kernel B (full_edge_transitive hom) hx f hf) u z
  have h₂ := kernel_read (B'.chart l r) (B'.reader l r) hom ha hb hne' g
    (domain_kernel B' (full_edge_transitive hom) ha g hg) u z
  have h : (f u ≠ f z) ↔ (g u ≠ g z) := by
    rw [← h₁,← h₂]
    change (∃ a : A.Colour t s, (⟨s,A.colour s s u z,a⟩ : Entry A s t) ∈ B.profile (k,q) _) ↔
      (∃ a : A.Colour t s, (⟨s,A.colour s s u z,a⟩ : Entry A s t) ∈ B'.profile (l,r) _)
    rw [hp]
  exact not_congr h |> fun e => by simpa only [not_not] using e

end Compare

section Hierarchy
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)

/-- An active sort supplies a total actual map to a proper parent. -/
theorem proper_read {p : CutIndex.Kind A} {r : H.ProperType p} {s : S} {q : (H.rep p).Point}
    {x : X s} (hx : ((proper H p).chart r q).Domain s x) :
    ∃ f : SafeParentChart.ParentMap (H.rep p).invariant s,
      ∀ z, (SafeParentChart.chart (H.rep p).invariant).value s z = some (f z) := by
  let d := H.rep p
  let f := (HierarchicalRankReadout.parent_map_exists d s x q ((proper H p).parent r q s x hx)).some
  exact ⟨f,fun z => SafeParentChart.chart_value d.invariant (full_edge_transitive hom)
    (StandardNonhard.obstructionFree nonhard hom) d.floor f z⟩

noncomputable def rootMap (s : S) : Hom (sortAction A s) (rootChart A).action :=
  ⟨fun _ => ⟨()⟩,fun _ _ => rfl⟩

/-- A root and proper rank cannot share a profile: the marginal on the
    endpoint sort would make a surjective proper-parent map constant. -/
theorem root_proper_profile_ne {r : H.RootType} {p : CutIndex.Kind A} {l : H.ProperType p}
    {s t : S} {c d : A.Colour s t}
    (hc : RankAllowed H (.inl r) c) (hd : RankAllowed H (.inr ⟨p,l⟩) d) :
    {e | (rankRule H).Profile (.inl r) c e} ≠ {e | (rankRule H).Profile (.inr ⟨p,l⟩) d e} := by
  intro hp
  have hc' := (strict_iff_sign ((root H).chart r H.rootBase)).mpr hc
  have hd' := (strict_iff_sign ((proper H p).chart l (H.properBase p))).mpr hd
  obtain ⟨x,y,hx,hy,hne,he⟩ := hd'
  obtain ⟨f,hf⟩ := proper_read H hx
  have hker := equal_profile_kernel (root H) (proper H p) hom hc' ⟨x,y,hx,hy,hne,he⟩ hp (rootMap s) f
    (fun _ => rfl) hf
  obtain ⟨a,b,hn⟩ := (H.rep p).proper
  let hsurj := f.surjective ((H.rep p).transitive (full_edge_transitive hom)) x
  obtain ⟨u,hu⟩ := hsurj (Quotient.mk (H.rep p).cut a)
  obtain ⟨z,hz⟩ := hsurj (Quotient.mk (H.rep p).cut b)
  exact hn (Quotient.exact (hu.symm.trans (((hker u z).mp rfl).trans hz)))

/-- Equal profiles at two proper ranks yield mutual actual equivariant
    parent maps, hence the same parent kind. -/
theorem proper_profile_kind {p q : CutIndex.Kind A} {r : H.ProperType p} {l : H.ProperType q}
    {s t : S} {c d : A.Colour s t}
    (hc : RankAllowed H (.inr ⟨p,r⟩) c) (hd : RankAllowed H (.inr ⟨q,l⟩) d)
    (hp : {e | (rankRule H).Profile (.inr ⟨p,r⟩) c e} = {e | (rankRule H).Profile (.inr ⟨q,l⟩) d e}) : p = q := by
  obtain ⟨x,y,hx,hy,hne,he⟩ := (strict_iff_sign ((proper H p).chart r (H.properBase p))).mpr hc
  obtain ⟨a,b,ha,hb,hne',he'⟩ := (strict_iff_sign ((proper H q).chart l (H.properBase q))).mpr hd
  obtain ⟨f,hf⟩ := proper_read H hx
  obtain ⟨g,hg⟩ := proper_read H ha
  have h := equal_profile_kernel (proper H p) (proper H q) hom
    ⟨x,y,hx,hy,hne,he⟩ ⟨a,b,ha,hb,hne',he'⟩ hp f g hf hg
  let hh := full_edge_transitive hom
  let F := Hom.factor f g (f.surjective ((H.rep p).transitive hh) x) (fun u z => (h u z).mp)
  let G := Hom.factor g f (g.surjective ((H.rep q).transitive hh) a) (fun u z => (h u z).mpr)
  exact (H.repKind p).symm.trans (((CutIndex.kind_eq_iff (H.rep p) (H.rep q)).mpr ⟨⟨F⟩,⟨G⟩⟩).trans (H.repKind q))

/-- Recover the rank from the untagged exterior profile alone; no rank
    identifier, parent identifier or orientation is added to the palette. -/
theorem profile_rank {k l : H.Rank} {s t : S} {c d : A.Colour s t}
    (hc : RankAllowed H k c) (hd : RankAllowed H l d)
    (hp : {e | (rankRule H).Profile k c e} = {e | (rankRule H).Profile l d e}) : k = l := by
  cases k with
  | inl r =>
    cases l with
    | inl j =>
      obtain ⟨x,y,hx,hy,_,_⟩ := (strict_iff_sign ((root H).chart r H.rootBase)).mpr hc
      obtain ⟨a,b,ha,hb,_,_⟩ := (strict_iff_sign ((root H).chart j H.rootBase)).mpr hd
      exact congrArg Sum.inl ((root H).type_of_sort (full_edge_transitive hom) hx ha)
    | inr j => exact (root_proper_profile_ne H hc hd hp).elim
  | inr j =>
    obtain ⟨p,r⟩ := j
    cases l with
    | inl j => exact (root_proper_profile_ne H hd hc hp.symm).elim
    | inr j =>
      obtain ⟨q,l⟩ := j
      have hpq := proper_profile_kind H hc hd hp
      subst q
      obtain ⟨x,y,hx,hy,_,_⟩ := (strict_iff_sign ((proper H p).chart r (H.properBase p))).mpr hc
      obtain ⟨a,b,ha,hb,_,_⟩ := (strict_iff_sign ((proper H p).chart l (H.properBase p))).mpr hd
      have h := (proper H p).type_of_sort (full_edge_transitive hom) hx ha
      subst l
      rfl

section Matching
variable {W : S → Type v} {n : H.Rank → Nat}
variable (labels : ∀ k, Sigma W → Fin (n k))
variable {w z : Assignment W X} (e : Edge W)

/-- The untagged projected colour determines the same optional rank on
    independent lifts, even without eligibility or maximality. -/
theorem match_layout (he : project H labels w e = project H labels z e) :
    layout H labels w e = layout H labels z e := by
  cases hw : layout H labels w e <;> cases hz : layout H labels z e
  · rfl
  · simp only [HierarchicalNormalization.project,hw,hz] at he
    cases he
  · simp only [HierarchicalNormalization.project,hw,hz] at he
    cases he
  · rename_i k l
    simp only [HierarchicalNormalization.project,hw,hz] at he
    have hk := allowed_of_hidden H labels ((layout_some H labels w e k).mp hw)
    have hl := allowed_of_hidden H labels ((layout_some H labels z e l).mp hz)
    exact congrArg some (profile_rank H hk hl (Sum.inr.inj he))

theorem match_visible (he : project H labels w e = project H labels z e)
    (hw : layout H labels w e = none) : colour (A := A) w e = colour z e := by
  have hz := (match_layout H labels e he).symm.trans hw
  simp only [HierarchicalNormalization.project,hw,hz] at he
  exact Sum.inl.inj he

theorem match_hidden (he : project H labels w e = project H labels z e) (k : H.Rank) :
    HiddenEdge H labels k w e ↔ HiddenEdge H labels k z e := by
  rw [← layout_some H labels w e k,← layout_some H labels z e k,match_layout H labels e he]

theorem match_profile (he : project H labels w e = project H labels z e) {k : H.Rank}
    (hw : HiddenEdge H labels k w e) :
    (rankRule H).Includes k (colour w e) (colour z e) ∧
      (rankRule H).Includes k (colour z e) (colour w e) := by
  have hz := (match_hidden H labels e he k).mp hw
  rw [project_hidden H labels hw,project_hidden H labels hz] at he
  have eq := Sum.inr.inj he
  constructor <;> intro a ha
  · exact (Set.ext_iff.mp eq a).mp ha
  · exact (Set.ext_iff.mp eq a).mpr ha

/-- Equal projected colours retain all common actual proper coordinate
    equalities, using the same actual equivariant maps in both lifts. -/
theorem match_coordinate (he : project H labels w e = project H labels z e)
    (d : CutIndex A) (f : SafeParentChart.ParentMap d.invariant e.1.1)
    (g : SafeParentChart.ParentMap d.invariant e.2.1) :
    f (w e.1.1 e.1.2) = g (w e.2.1 e.2.2) ↔ f (z e.1.1 e.1.2) = g (z e.2.1 e.2.2) := by
  cases hw : layout H labels w e with
  | none =>
    obtain ⟨a,_,ha⟩ := full_edge_transitive hom e.1.1 e.2.1
      (w e.1.1 e.1.2,w e.2.1 e.2.2) (z e.1.1 e.1.2,z e.2.1 e.2.2)
      (match_visible H labels e he hw)
    have hx : a.forward e.1.1 (w e.1.1 e.1.2) = z e.1.1 e.1.2 := congrArg Prod.fst ha
    have hy : a.forward e.2.1 (w e.2.1 e.2.2) = z e.2.1 e.2.2 := congrArg Prod.snd ha
    rw [← hx,← hy]
    change _ ↔ f ((sortAction A e.1.1).act a (w e.1.1 e.1.2)) =
      g ((sortAction A e.2.1).act a (w e.2.1 e.2.2))
    rw [f.equivariant,g.equivariant]
    exact ⟨congrArg (d.action.act a),fun h => d.action.act_injective a h⟩
  | some k =>
    have h := (layout_some H labels w e k).mp hw
    exact H.strict_coordinates h.1 ((match_hidden H labels e he k).mp h).1 d f g

/-- Participation together in each selected chart is determined by the
    projected colour. -/
theorem match_together (he : project H labels w e = project H labels z e) (j : H.Rank) :
    H.Together j (w e.1.1 e.1.2) (w e.2.1 e.2.2) ↔ H.Together j (z e.1.1 e.1.2) (z e.2.1 e.2.2) := by
  cases hw : layout H labels w e with
  | none => exact H.together_fine (match_visible H labels e he hw)
  | some k =>
    have h := (layout_some H labels w e k).mp hw
    exact H.strict_together h.1 ((match_hidden H labels e he k).mp h).1

/-- The actual child-distinctness test at every rank survives projection. -/
theorem match_strict (he : project H labels w e = project H labels z e) (j : H.Rank) :
    H.Strict j (w e.1.1 e.1.2) (w e.2.1 e.2.2) ↔ H.Strict j (z e.1.1 e.1.2) (z e.2.1 e.2.2) := by
  cases hw : layout H labels w e with
  | none => exact H.strict_fine (match_visible H labels e he hw)
  | some k =>
    have h := (layout_some H labels w e k).mp hw
    have h' := (match_hidden H labels e he k).mp h
    constructor
    · intro hj
      have eq := H.strict_unique hj h.1
      exact eq.symm ▸ h'.1
    · intro hj
      have eq := H.strict_unique hj h'.1
      exact eq.symm ▸ h.1

/-- A real diagonal is never strict at any rank. -/
theorem no_strict_diagonal (k : H.Rank) (s : S) (x : X s) : ¬ H.Strict k x x := by
  cases k with
  | inl r => rintro ⟨q,hx,hy,hne,_⟩; exact hne rfl
  | inr r => rintro ⟨q,hx,hy,hne,_⟩; exact hne rfl

/-- Actual repeated points, including on packet sorts, are still detected
    by the original identity colour. -/
theorem project_identity (w : Assignment W X) (s : S) (i j : W s) :
    project H labels w (⟨s,i⟩,⟨s,j⟩) = Sum.inl (A.identity s) ↔ w s i = w s j := by
  constructor
  · intro he
    cases hw : layout H labels w (⟨s,i⟩,⟨s,j⟩) with
    | none =>
      simp only [HierarchicalNormalization.project,hw] at he
      exact (A.identity_iff s _ _).mp (Sum.inl.inj he)
    | some k => simp only [HierarchicalNormalization.project,hw] at he; cases he
  · intro he
    have hn : ¬ ∃ k, HiddenEdge H labels k w (⟨s,i⟩,⟨s,j⟩) := by
      rintro ⟨k,hk⟩
      have hs : H.Strict k (w s i) (w s j) := hk.1
      rw [he] at hs
      exact no_strict_diagonal H k s _ hs
    rw [project_visible H labels hn]
    exact congrArg Sum.inl ((A.identity_iff s _ _).mpr he)

/-- The nonempty common-parent relation of every proper coordinate is
    readable from a projected edge, including absence of a map. -/
theorem match_parent (he : project H labels w e = project H labels z e) (d : CutIndex A) :
    SameParent (SafeParentChart.chart d.invariant) (w e.1.1 e.1.2) (w e.2.1 e.2.2) ↔
    SameParent (SafeParentChart.chart d.invariant) (z e.1.1 e.1.2) (z e.2.1 e.2.2) := by
  let hh := full_edge_transitive hom
  let hno := StandardNonhard.obstructionFree nonhard hom
  by_cases hf : Nonempty (SafeParentChart.ParentMap d.invariant e.1.1)
  · by_cases hg : Nonempty (SafeParentChart.ParentMap d.invariant e.2.1)
    · let f := hf.some
      let g := hg.some
      have readf := SafeParentChart.chart_value d.invariant hh hno d.floor f
      have readg := SafeParentChart.chart_value d.invariant hh hno d.floor g
      have eq_iff (u : Assignment W X) :
          SameParent (SafeParentChart.chart d.invariant) (u e.1.1 e.1.2) (u e.2.1 e.2.2) ↔
            f (u e.1.1 e.1.2) = g (u e.2.1 e.2.2) := by
        unfold SameParent
        simp only [readf,readg,Option.some.injEq]
        exact ⟨fun ⟨q,hq,hr⟩ => hq.trans hr.symm,fun h => ⟨_,rfl,h.symm⟩⟩
      exact (eq_iff w).trans ((match_coordinate H labels e he d f g).trans (eq_iff z).symm)
    · constructor <;> rintro ⟨q,_,h⟩ <;> rw [SafeParentChart.chart_absent d.invariant hg] at h <;> cases h
  · constructor <;> rintro ⟨q,h,_⟩ <;> rw [SafeParentChart.chart_absent d.invariant hf] at h <;> cases h

/-- A common projected diagram determines the correspondence of all
    represented actual parents in every proper coordinate. -/
def Match (w z : Assignment W X) : Prop := ∀ e : Edge W, project H labels w e = project H labels z e

variable (hm : Match H labels w z)
include hm in
theorem target_parent_spec (d : CutIndex A) {q : d.Point} (i : Sigma W)
    (hi : (SafeParentChart.chart d.invariant).value i.1 (w i.1 i.2) = some q) :
    (SafeParentChart.chart d.invariant).value i.1 (z i.1 i.2) =
      some (SafeBandCorrespondence.targetParent (C := SafeParentChart.chart d.invariant) w z q) := by
  obtain ⟨r,hr,_⟩ := (match_parent H labels (i,i) (hm (i,i)) d).mp ⟨q,hi,hi⟩
  unfold SafeBandCorrespondence.targetParent
  split
  · rename_i h
    obtain ⟨j,hj,hj'⟩ := Classical.choose_spec h
    obtain ⟨u,hu,hu'⟩ := (match_parent H labels (i,j) (hm (i,j)) d).mp ⟨q,hi,hj⟩
    exact hu.trans (hu'.symm.trans hj')
  · rename_i h
    exact (h ⟨r,i,hi,hr⟩).elim

include hm in
theorem target_parent_injective (d : CutIndex A) {q r : d.Point}
    (hq : ParentRepresented (C := SafeParentChart.chart d.invariant) w q)
    (hr : ParentRepresented (C := SafeParentChart.chart d.invariant) w r)
    (he : SafeBandCorrespondence.targetParent (C := SafeParentChart.chart d.invariant) w z q =
      SafeBandCorrespondence.targetParent (C := SafeParentChart.chart d.invariant) w z r) : q = r := by
  obtain ⟨i,hi⟩ := hq
  obtain ⟨j,hj⟩ := hr
  have hi' := target_parent_spec H labels hm d i hi
  have hj' := target_parent_spec H labels hm d j hj
  obtain ⟨p,hp,hp'⟩ := (match_parent H labels (i,j) (hm (i,j)) d).mpr
    ⟨_,hi',hj'.trans (congrArg some he.symm)⟩
  exact Option.some.inj (hi.symm.trans (hp.trans (hp'.symm.trans hj)))

include hm in
theorem target_domain (p : CutIndex.Kind A) (r : H.ProperType p) {q : (H.rep p).Point} (i : Sigma W)
    (hi : ((proper H p).chart r q).Domain i.1 (w i.1 i.2)) :
    ((proper H p).chart r (SafeBandCorrespondence.targetParent (C := SafeParentChart.chart (H.rep p).invariant) w z q)).Domain i.1 (z i.1 i.2) :=
  (proper H p).domain_at_parent (full_edge_transitive hom) hi
    (target_parent_spec H labels hm (H.rep p) i ((proper H p).parent r q _ _ hi))

omit [Finite S] [DecidableEq S] [∀ (s t : S), Finite (A.Colour s t)] [∀ (s : S), Countable (X s)] in
/-- On two points already in one chart, strictness at the type is
    precisely the local child inequality. -/
theorem local_strict_iff {Y T : Type v} {C : Chart A Y} (B : Atlas C T)
    {r : T} {q : Y} {s t : S} {x : X s} {y : X t}
    (hx : (B.chart r q).Domain s x) (hy : (B.chart r q).Domain t y) :
    StrictAt B r x y ↔ (B.chart r q).value s x ≠ (B.chart r q).value t y := by
  constructor
  · rintro ⟨q',h⟩
    have he := (B.same_chart h.1 hx).2
    change q' = q at he
    subst q'
    exact h.2.2.1
  · intro hn
    exact ⟨q,hx,hy,hn,rfl⟩

include hm in
/-- At every represented proper parent the target base has exactly the
    same child partition, not merely the same parent partition. -/
theorem target_child (p : CutIndex.Kind A) (r : H.ProperType p) {q : (H.rep p).Point} (i j : Sigma W)
    (hi : ((proper H p).chart r q).Domain i.1 (w i.1 i.2))
    (hj : ((proper H p).chart r q).Domain j.1 (w j.1 j.2)) :
    ((proper H p).chart r q).value i.1 (w i.1 i.2) ≠ ((proper H p).chart r q).value j.1 (w j.1 j.2) ↔
    ((proper H p).chart r (SafeBandCorrespondence.targetParent (C := SafeParentChart.chart (H.rep p).invariant) w z q)).value i.1 (z i.1 i.2) ≠
    ((proper H p).chart r (SafeBandCorrespondence.targetParent (C := SafeParentChart.chart (H.rep p).invariant) w z q)).value j.1 (z j.1 j.2) := by
  have h := match_strict H labels (i,j) (hm (i,j)) (.inr ⟨p,r⟩)
  change StrictAt (H.properAtlas p) r (w i.1 i.2) (w j.1 j.2) ↔
    StrictAt (H.properAtlas p) r (z i.1 i.2) (z j.1 j.2) at h
  have h₁ := coherent_strictAt (H.properAtlas p) (H.properBase p) (parentTrans (H.rep p) hom) r (w i.1 i.2) (w j.1 j.2)
  have h₂ := coherent_strictAt (H.properAtlas p) (H.properBase p) (parentTrans (H.rep p) hom) r (z i.1 i.2) (z j.1 j.2)
  exact (local_strict_iff (proper H p) hi hj).symm.trans
    (h₁.trans (h.trans (h₂.symm.trans (local_strict_iff (proper H p)
      (target_domain H labels hm p r i hi) (target_domain H labels hm p r j hj)))))

/-- The singleton root has the same chart membership in any lift. -/
theorem root_target_domain (r : H.RootType) (q : ULift.{v} Unit) (i : Sigma W)
    (hi : ((root H).chart r q).Domain i.1 (w i.1 i.2)) :
    ((root H).chart r q).Domain i.1 (z i.1 i.2) :=
  (root H).domain_at_parent (full_edge_transitive hom) hi (by cases q; rfl)

include hm in
theorem root_target_child (r : H.RootType) (q : ULift.{v} Unit) (i j : Sigma W)
    (hi : ((root H).chart r q).Domain i.1 (w i.1 i.2))
    (hj : ((root H).chart r q).Domain j.1 (w j.1 j.2)) :
    ((root H).chart r q).value i.1 (w i.1 i.2) ≠ ((root H).chart r q).value j.1 (w j.1 j.2) ↔
    ((root H).chart r q).value i.1 (z i.1 i.2) ≠ ((root H).chart r q).value j.1 (z j.1 j.2) := by
  have h := match_strict H labels (i,j) (hm (i,j)) (.inl r)
  change StrictAt H.rootAtlas r (w i.1 i.2) (w j.1 j.2) ↔ StrictAt H.rootAtlas r (z i.1 i.2) (z j.1 j.2) at h
  have h₁ := coherent_strictAt H.rootAtlas H.rootBase (root_trans A) r (w i.1 i.2) (w j.1 j.2)
  have h₂ := coherent_strictAt H.rootAtlas H.rootBase (root_trans A) r (z i.1 i.2) (z j.1 j.2)
  exact (local_strict_iff (root H) hi hj).symm.trans
    (h₁.trans (h.trans (h₂.symm.trans (local_strict_iff (root H)
      (root_target_domain H r q i hi) (root_target_domain H r q j hj)))))

end Matching
end Hierarchy
end NspFormalization.HierarchicalProjectionMatch
