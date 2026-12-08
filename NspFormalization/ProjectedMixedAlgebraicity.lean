import NspFormalization.ProjectedOwnerReadout

set_option maxHeartbeats 2000000

namespace NspFormalization.ProjectedMixedAlgebraicity
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open CoordinateForest OrbitAvoidance CutGeometry ProjectedOwnerReadout
open HierarchicalProjectionReadout HierarchicalCopiedAge HierarchicalSelfRecurrence
open HierarchicalBottomAlgebraicity OwnerFrameAlgebraicity
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Grouped Lift groupAssign grouped_finite)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)

/-- Mixed frame entries are real points or genuine projected owner values. -/
abbrev Entry := Sum (Sigma M.Point) (Sigma fun d : CutIndex A => Owner H P M ha d)

noncomputable def entryAction : Action (Relabelling M.palette) (Entry H P M ha) where
  act a e := match e with
    | .inl z => .inl ((realAction M.palette).act a z)
    | .inr ⟨d,y⟩ => .inr ⟨d,(ownerAction H P M ha d).act a y⟩
  one_act e := by
    rcases e with z | ⟨d,y⟩
    · exact congrArg Sum.inl ((realAction M.palette).one_act z)
    · exact congrArg (fun y : Owner H P M ha d => (Sum.inr ⟨d,y⟩ : Entry H P M ha)) ((ownerAction H P M ha d).one_act y)
  mul_act a b e := by
    rcases e with z | ⟨d,y⟩
    · exact congrArg Sum.inl ((realAction M.palette).mul_act a b z)
    · exact congrArg (fun y : Owner H P M ha d => (Sum.inr ⟨d,y⟩ : Entry H P M ha)) ((ownerAction H P M ha d).mul_act a b y)

/-- Real representatives of a value, including all participating copied sorts. -/
def Represents (e : Entry H P M ha) (z : Sigma M.Point) : Prop := match e with
  | .inl x => z = x
  | .inr ⟨d,y⟩ => ∃ p : Part H P M d, p.val = z ∧ owner H P M ha d p = y

theorem represents_exists (e : Entry H P M ha) : ∃ z, Represents H P M ha e z := by
  rcases e with z | ⟨d,y⟩
  · exact ⟨z,rfl⟩
  · obtain ⟨p,rfl⟩ := Quotient.mk_surjective y
    exact ⟨p.val,p,rfl,rfl⟩

/-- Representatives move equivariantly under actual projected automorphisms. -/
theorem represents_move (a : Relabelling M.palette) {e : Entry H P M ha} {z : Sigma M.Point}
    (hr : Represents H P M ha e z) :
    Represents H P M ha ((entryAction H P M ha).act a e) ((realAction M.palette).act a z) := by
  rcases e with x | ⟨d,y⟩
  · exact congrArg ((realAction M.palette).act a) hr
  · obtain ⟨p,rfl,rfl⟩ := hr
    exact ⟨(partAction H P M d).act a p,rfl,owner_equivariant H P M ha d a p⟩

/-- A real point fixes its represented entry, by its actual readout. -/
theorem entry_fixed (a : Relabelling M.palette) {e : Entry H P M ha} {z : Sigma M.Point}
    (hr : Represents H P M ha e z) (hz : (realAction M.palette).act a z = z) :
    (entryAction H P M ha).act a e = e := by
  rcases e with x | ⟨d,y⟩
  · change z = x at hr
    subst x
    exact congrArg Sum.inl hz
  · obtain ⟨p,rfl,rfl⟩ := hr
    apply congrArg (fun y : Owner H P M ha d => (Sum.inr ⟨d,y⟩ : Entry H P M ha))
    exact (owner_equivariant H P M ha d a p).symm.trans
      (congrArg (owner H P M ha d) (Subtype.ext hz))

noncomputable def fixMixed (L : List (Entry H P M ha)) : SubgroupData (Relabelling M.palette) :=
  (entryAction H P M ha).fixing (fun e => e ∈ L)

/-- A finite real choice of representatives has smaller stabilizer. -/
theorem representative_stabilizer (L : List (Entry H P M ha)) (F : List (Sigma M.Point))
    (hr : ∀ e ∈ L, ∃ z ∈ F, Represents H P M ha e z) :
    ∀ a, ((realAction M.palette).fixing (fun z => z ∈ F)).mem a → (fixMixed H P M ha L).mem a := by
  intro a hf e he
  obtain ⟨z,hz,hrep⟩ := hr e he
  exact entry_fixed H P M ha a hrep (hf z hz)

/-- The actual target is determined by every real representative of one entry. -/
def Determines (e t : Entry H P M ha) : Prop :=
  ∀ z, Represents H P M ha e z → Represents H P M ha t z

/-- Every mixed entry determining a target fixes it; no finite-index assumption. -/
theorem determines_fixed {e t : Entry H P M ha} (h : Determines H P M ha e t)
    (a : Relabelling M.palette) (he : (entryAction H P M ha).act a e = e) :
    (entryAction H P M ha).act a t = t := by
  obtain ⟨z,hz⟩ := represents_exists H P M ha e
  have hz' := represents_move H P M ha a hz
  rw [he] at hz'
  have ht := h z hz
  have ht' := h _ hz'
  have hmove := represents_move H P M ha a ht
  rcases t with x | ⟨d,y⟩
  · change z = x at ht
    change (realAction M.palette).act a z = x at ht'
    exact congrArg Sum.inl ((congrArg ((realAction M.palette).act a) ht).symm.trans ht')
  · obtain ⟨p,hp,hy⟩ := ht'
    obtain ⟨q,hq,hq'⟩ := hmove
    have heq : p = q := Subtype.ext (hp.trans hq.symm)
    subst q
    change owner H P M ha d p = (ownerAction H P M ha d).act a y at hq'
    exact congrArg (fun y : Owner H P M ha d => (Sum.inr ⟨d,y⟩ : Entry H P M ha)) (hq'.symm.trans hy)

variable (hroot : Finite H.RootType) (hproper : ∀ p, Finite (H.ProperType p))
variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)

include hroot hproper homM in
/-- Unary algebraicity over mixed frames, formulated as uniform readout from
    the whole real representative fibre of a single frame entry. -/
theorem mixed_frame_iff (d : CutIndex A) (hd : Infinite d.Point)
    (L : List (Entry H P M ha)) (y : Owner H P M ha d) :
    Finite ((ownerAction H P M ha d).Orbit (fixMixed H P M ha L) y) ↔
    ∃ e ∈ L, Determines H P M ha e (.inr ⟨d,y⟩) := by
  classical
  constructor
  · intro alg
    by_contra hn
    have hex (e : {e : Entry H P M ha // e ∈ L}) :
        ∃ z, Represents H P M ha e.val z ∧ ¬ Represents H P M ha (.inr ⟨d,y⟩) z := by
      by_contra h
      apply hn
      refine ⟨e.val,e.property,?_⟩
      intro z hz
      exact Classical.byContradiction (fun hbad => h ⟨z,hz,hbad⟩)
    choose rep hrep using hex
    let F := L.attach.map rep
    have hf : ∀ e ∈ L, ∃ z ∈ F, Represents H P M ha e z := by
      intro e he
      exact ⟨rep ⟨e,he⟩,List.mem_map.mpr ⟨⟨e,he⟩,by simp,rfl⟩,(hrep ⟨e,he⟩).1⟩
    have hfin := orbit_finite_mono (ownerAction H P M ha d)
      (representative_stabilizer H P M ha L F hf) y alg
    obtain ⟨p,rfl⟩ := Quotient.mk_surjective y
    obtain ⟨q,hq,hr⟩ := (ProjectedOwnerReadout.real_frame_iff H P M ha hroot hproper homM d hd F p).mp hfin
    obtain ⟨e,_,he⟩ := List.mem_map.mp hq
    apply (hrep e).2
    rw [he]
    exact ⟨q,rfl,(owner_eq H P M ha d p q).mpr hr |>.symm⟩
  · rintro ⟨e,he,hr⟩
    let T := ownerAction H P M ha d
    let O := T.Orbit (fixMixed H P M ha L) y
    have hconst (o : O) : o.val = y := by
      obtain ⟨a,ha',ho⟩ := o.property
      have hf := determines_fixed H P M ha hr a (ha' e he)
      change Sum.inr (⟨d,T.act a y⟩ : Sigma fun d => Owner H P M ha d) = Sum.inr ⟨d,y⟩ at hf
      have heq := Sum.inr.inj hf
      have ht : T.act a y = y := by injection heq
      exact ho.symm.trans ht
    exact Finite.of_injective (fun _ : O => ()) (fun u z _ => Subtype.ext ((hconst u).trans (hconst z).symm))

section Ancestors
open HierarchicalNormalization HierarchicalProjectionMatch
open SafeBandRecurrence (Single slot single_finite)

/-- Arbitrary finite one-copy fine displays retain every common proper
    coordinate equality, even if normalization must change their profiles. -/
theorem realize_coordinates (c : Copy P) {I : Type v} [Finite I] (f : I → X c.1) :
    ∃ g : I → M.Point c, ∀ (d : CutIndex A)
      (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1)) (i j : I),
      copyOwner H P M ha d c hc (g i) = copyOwner H P M ha d c hc (g j) ↔
        ownerValue H P d hc (f i) = ownerValue H P d hc (f j) := by
  let w : Lift (X := X) P (Single c I) := fun d i => i.2.down.down.symm ▸ f i.1
  have hv : Valid H P w := by
    rintro ⟨s,⟨b,i,⟨⟨hi⟩⟩⟩⟩ ⟨t,⟨d,j,⟨⟨hj⟩⟩⟩⟩ k _ hlt
    cases hi
    cases hj
    exact (lt_irrefl _ hlt).elim
  obtain ⟨z,hz,hed,hm,_⟩ := normalize_retains H (groupLabel H P) (grouped_finite P (single_finite c I)) (groupAssign P w) hv
  let w' : Lift (X := X) P (Single c I) := fun d i => z d.1 ⟨d.2,i⟩
  obtain ⟨g,hg⟩ := realize_assignment H P M ha (single_finite c I) w' hz hm
  refine ⟨fun i => g c (slot c i),fun d hc i j => ?_⟩
  let pi : Part H P M d := ⟨⟨c,g c (slot c i)⟩,hc⟩
  let pj : Part H P M d := ⟨⟨c,g c (slot c j)⟩,hc⟩
  let ei : Sigma (Grouped P (Single c I)) := ⟨c.1,⟨c.2,slot c i⟩⟩
  let ej : Sigma (Grouped P (Single c I)) := ⟨c.1,⟨c.2,slot c j⟩⟩
  change owner H P M ha d pi = owner H P M ha d pj ↔ _
  exact (owner_eq H P M ha d pi pj).trans
    ((read_iff H P M d (hg c c (slot c i) (slot c j)).symm).trans
      ((same_parent_iff H P d hc hc (w' c (slot c i)) (w' c (slot c j))).trans
        (edit_coordinate H (groupLabel H P) hed d ei ej hc.some hc.some).symm))

include homM in
/-- A uniform readout on a fibre extends to the same copied sort over
    all its owner values, by actual point transitivity. -/
theorem fibre_kernel {d e : CutIndex A} {b : Owner H P M ha d} {y : Owner H P M ha e}
    (hr : Determines H P M ha (.inr ⟨d,b⟩) (.inr ⟨e,y⟩))
    (c : Copy P) (hd : Nonempty (SafeParentChart.ParentMap d.invariant c.1))
    (he : Nonempty (SafeParentChart.ParentMap e.invariant c.1))
    (o : M.Point c) (hb : copyOwner H P M ha d c hd o = b) :
    ∀ x z : M.Point c, copyOwner H P M ha d c hd x = copyOwner H P M ha d c hd z →
      copyOwner H P M ha e c he x = copyOwner H P M ha e c he z := by
  intro x z hxz
  obtain ⟨a,ha'⟩ := sort_transitive (full_edge_transitive homM) c o x
  change a.forward c o = x at ha'
  let u := a.backward c z
  have hu : a.forward c u = z := a.forward_backward c z
  have hu' : copyOwner H P M ha d c hd u = b := by
    apply (ownerAction H P M ha d).act_injective a
    rw [← (copyOwner H P M ha d c hd).equivariant,← hb,← (copyOwner H P M ha d c hd).equivariant]
    change copyOwner H P M ha d c hd (a.forward c u) = copyOwner H P M ha d c hd (a.forward c o)
    rw [hu,ha',hxz]
  have get (t : M.Point c) (ht : copyOwner H P M ha d c hd t = b) :
      copyOwner H P M ha e c he t = y := by
    obtain ⟨p,hp,hq⟩ := hr ⟨c,t⟩ ⟨⟨⟨c,t⟩,hd⟩,rfl,ht⟩
    have hp' : p = (⟨⟨c,t⟩,he⟩ : Part H P M e) := Subtype.ext hp
    subst p
    exact hq
  have eq := (get o hb).trans (get u hu').symm
  have h := congrArg ((ownerAction H P M ha e).act a) eq
  rw [← (copyOwner H P M ha e c he).equivariant,← (copyOwner H P M ha e c he).equivariant] at h
  change copyOwner H P M ha e c he (a.forward c o) = copyOwner H P M ha e c he (a.forward c u) at h
  rwa [ha',hu] at h

include homM in
/-- A uniform mixed owner readout is genuinely an original ancestor map.
    Its direction cannot be reversed merely because projected copies split. -/
theorem determines_ancestor {d e : CutIndex A} {b : Owner H P M ha d} {y : Owner H P M ha e}
    (hr : Determines H P M ha (.inr ⟨d,b⟩) (.inr ⟨e,y⟩)) :
    ∃ k : CutIndex.Map d e, ownerAncestor H P M ha k b = y := by
  obtain ⟨p,rfl⟩ := Quotient.mk_surjective b
  obtain ⟨q,hq,hy⟩ := hr p.val ⟨p,rfl,rfl⟩
  let c := p.val.1
  let hd := p.property
  have he : Nonempty (SafeParentChart.ParentMap e.invariant c.1) := by
    change Nonempty (SafeParentChart.ParentMap e.invariant p.val.1.1)
    rw [← hq]
    exact q.property
  let f : SafeParentChart.ParentMap d.invariant c.1 := hd.some
  let g : SafeParentChart.ParentMap e.invariant c.1 := he.some
  have hk (x z : X c.1) (hxz : f x = f z) : g x = g z := by
    let I := ULift.{v} Bool
    let w (i : I) := if i.down then z else x
    obtain ⟨u,hu⟩ := realize_coordinates H P M ha c w
    let i : I := ⟨false⟩
    let j : I := ⟨true⟩
    have h := (hu d hd i j).mpr (show f (w i) = f (w j) from hxz)
    exact (hu e he i j).mp (fibre_kernel H P M ha homM hr c hd he p.val.2 rfl _ _ h)
  obtain ⟨l,_,_,_⟩ := lift_frame H P M ha [p.val]
  let x : X c.1 := l c ⟨p.val.2,by change p.val ∈ [p.val]; simp⟩
  let fs : Function.Surjective f := f.surjective (d.transitive (full_edge_transitive hom)) x
  let k : CutIndex.Map d e := Hom.factor f g fs hk
  refine ⟨k,?_⟩
  have hp : partAncestor H P M k p = q := Subtype.ext hq.symm
  exact (ownerAncestor_apply H P M ha k p).trans ((congrArg (owner H P M ha e) hp).trans hy)

/-- Every original ancestor map induces a uniform projected readout. -/
theorem ancestor_determines {d e : CutIndex A} (k : CutIndex.Map d e) (b : Owner H P M ha d) :
    Determines H P M ha (.inr ⟨d,b⟩) (.inr ⟨e,ownerAncestor H P M ha k b⟩) := by
  intro z hz
  obtain ⟨p,rfl,rfl⟩ := hz
  exact ⟨partAncestor H P M k p,rfl,(ownerAncestor_apply H P M ha k p).symm⟩

include homM in
theorem determines_ancestor_iff {d e : CutIndex A} (b : Owner H P M ha d) (y : Owner H P M ha e) :
    Determines H P M ha (.inr ⟨d,b⟩) (.inr ⟨e,y⟩) ↔
      ∃ k : CutIndex.Map d e, ownerAncestor H P M ha k b = y := by
  constructor
  · exact determines_ancestor H P M ha homM
  · rintro ⟨k,rfl⟩
    exact ancestor_determines H P M ha k b

end Ancestors

section Bottom
open PacketSwaps

variable (c : Copy P) (D : NativeBottomFamily.Data A c.1) (hi : Infinite (X c.1))

/-- The selected original bottom coordinate participates in this copy. -/
theorem bottomPart : Nonempty (SafeParentChart.ParentMap (D.index hi).invariant c.1) :=
  ⟨TopCuts.toCut D.cut D.invariant⟩

/-- The projected bottom readout in a fine lift is exactly its original
    bottom quotient, including the matching case. -/
theorem bottom_value (x : X c.1) :
    ownerValue H P (D.index hi) (bottomPart H P c D hi) x = Quotient.mk D.cut x := by
  change (bottomPart H P c D hi).some x = Quotient.mk D.cut x
  have he := SafeParentChart.real_map_unique (D.index hi).invariant
    (full_edge_transitive hom) (StandardNonhard.obstructionFree nonhard hom) (D.index hi).floor
    (bottomPart H P c D hi).some (TopCuts.toCut D.cut D.invariant)
  exact congrArg (fun f : SafeParentChart.ParentMap (D.index hi).invariant c.1 => f x) he

noncomputable def bottomOwner : Hom (sortAction M.palette c) (ownerAction H P M ha (D.index hi)) :=
  copyOwner H P M ha (D.index hi) c (bottomPart H P c D hi)

/-- A projected bottom fibre cannot contain three distinct real points of
    the same copy. Lift the whole triple, not three unrelated edges. -/
theorem bottom_no_three (x y z : M.Point c)
    (hy : bottomOwner H P M ha c D hi x = bottomOwner H P M ha c D hi y)
    (hz : bottomOwner H P M ha c D hi x = bottomOwner H P M ha c D hi z) :
    x = y ∨ x = z ∨ y = z := by
  let L : List (Sigma M.Point) := [⟨c,x⟩,⟨c,y⟩,⟨c,z⟩]
  obtain ⟨f,_,_,hf⟩ := lift_frame H P M ha L
  let a : Frame H P M L c := ⟨x,by simp [L]⟩
  let b : Frame H P M L c := ⟨y,by simp [L]⟩
  let d : Frame H P M L c := ⟨z,by simp [L]⟩
  let p (i : Frame H P M L c) : Part H P M (D.index hi) := ⟨⟨c,i.val⟩,bottomPart H P c D hi⟩
  have cut_eq (i j : Frame H P M L c) (h : bottomOwner H P M ha c D hi i.val =
      bottomOwner H P M ha c D hi j.val) : D.cut.r (f c i) (f c j) := by
    have he := (read_frame_iff H P M (D.index hi) hf (p i) (p j) i.property j.property).mp
      ((owner_eq H P M ha (D.index hi) (p i) (p j)).mp h)
    change ownerValue H P (D.index hi) (bottomPart H P c D hi) (f c i) =
      ownerValue H P (D.index hi) (bottomPart H P c D hi) (f c j) at he
    rw [bottom_value H P c D hi,bottom_value H P c D hi] at he
    exact Quotient.exact he
  have inj (i j : Frame H P M L c) (h : f c i = f c j) : i.val = j.val := by
    apply (M.identity_iff c _ _).mp
    exact (hf c c i j).symm.trans ((pairProject_identity H _ _ _ _).mpr h)
  have hab := cut_eq a b hy
  have had := cut_eq a d hz
  rcases D.bottom hi with htwo | ⟨he,_⟩
  · obtain ⟨u,_,_,cover⟩ := htwo (f c a)
    rcases cover _ hab with hb | hb
    · exact Or.inl (inj a b hb.symm)
    · rcases cover _ had with hd | hd
      · exact Or.inr (Or.inl (inj a d hd.symm))
      · exact Or.inr (Or.inr (inj b d (hb.trans hd.symm)))
  · exact Or.inl (inj a b ((he _ _).mp hab))

/-- All fibres of the actual copied bottom coordinate are finite. -/
theorem bottom_finite (b : Owner H P M ha (D.index hi)) :
    Finite {x : M.Point c // bottomOwner H P M ha c D hi x = b} := by
  classical
  let U := {x : M.Point c // bottomOwner H P M ha c D hi x = b}
  by_cases h : Nonempty U
  · let x := h.some
    by_cases h' : ∃ y : U, y ≠ x
    · obtain ⟨y,hy⟩ := h'
      have cover (z : U) : z = x ∨ z = y := by
        rcases bottom_no_three H P M ha c D hi x.val y.val z.val
          (x.property.trans y.property.symm) (x.property.trans z.property.symm) with hxy | hxz | hyz
        · exact (hy (Subtype.ext hxy.symm)).elim
        · exact Or.inl (Subtype.ext hxz.symm)
        · exact Or.inr (Subtype.ext hyz.symm)
      apply Finite.of_injective (fun z : U => decide (z = x))
      intro u v huv
      rcases cover u with hu | hu <;> rcases cover v with hv | hv
      · exact hu.trans hv.symm
      · exfalso; simp [hu,hv,hy] at huv
      · exfalso; simp [hu,hv,hy] at huv
      · exact hu.trans hv.symm
    · apply Finite.of_injective (fun _ : U => ())
      intro u v _
      have he (z : U) : z = x := Classical.byContradiction (fun hz => h' ⟨z,hz⟩)
      exact (he u).trans (he v).symm
  · let : IsEmpty U := ⟨fun x => h ⟨x⟩⟩
    exact Finite.of_subsingleton

/-- Finite real orbits are equivalent to finite orbits of the actual bottom
    coordinate, for every subgroup of the projected automorphism group. -/
theorem bottom_orbit_iff (G : SubgroupData (Relabelling M.palette)) (x : M.Point c) :
    Finite ((sortAction M.palette c).Orbit G x) ↔
    Finite ((ownerAction H P M ha (D.index hi)).Orbit G (bottomOwner H P M ha c D hi x)) :=
  HierarchicalBottomAlgebraicity.finite_iff (bottomOwner H P M ha c D hi) G x (bottom_finite H P M ha c D hi)

include hroot hproper homM in
/-- A real point of an infinite original sort is algebraic over a mixed
    frame exactly when one entry determines its selected bottom owner. -/
theorem real_mixed_frame_iff (L : List (Entry H P M ha)) (x : M.Point c) :
    Finite ((sortAction M.palette c).Orbit (fixMixed H P M ha L) x) ↔
      ∃ e ∈ L, Determines H P M ha e (.inr ⟨D.index hi,bottomOwner H P M ha c D hi x⟩) := by
  rw [bottom_orbit_iff H P M ha c D hi]
  exact mixed_frame_iff H P M ha hroot hproper homM (D.index hi) (D.index_infinite hi) L _

end Bottom

section FiniteTypes
open SafeBandRecurrence (Single slot single_finite)

include ha in
/-- A finite family of real points in one copy has one simultaneous fine lift. -/
theorem lift_one_copy (c : Copy P) {I : Type v} [Finite I] (g : I → M.Point c) :
    ∃ f : I → X c.1, ∀ i j,
      pairProject H (copyLabels P c) (copyLabels P c) (f i) (f j) = M.colour c c (g i) (g j) := by
  let w : Assignment (Single c I) M.Point := fun d i => i.2.down.down.symm ▸ g i.1
  obtain ⟨f,_,_,hf⟩ := lift_assignment H P M ha (single_finite c I) w
  exact ⟨fun i => f c (slot c i),fun i j => hf c c (slot c i) (slot c j)⟩

include ha in
/-- Finite original real sorts remain finite in each projected copy. -/
theorem finite_copy (c : Copy P) (hs : Finite (X c.1)) : Finite (M.Point c) := by
  classical
  by_contra hn
  let : Infinite (M.Point c) := not_finite_iff_infinite.mp hn
  let : Finite (X c.1) := hs
  let : Fintype (X c.1) := Fintype.ofFinite _
  let I := ULift.{v} (Fin (Fintype.card (X c.1) + 1))
  let g (i : I) := Infinite.natEmbedding (M.Point c) i.down.val
  have hg : Function.Injective g := fun i j he => ULift.ext (Fin.ext ((Infinite.natEmbedding (M.Point c)).injective he))
  obtain ⟨f,hf⟩ := lift_one_copy H P M ha c g
  have hinj : Function.Injective f := by
    intro i j h
    apply hg
    apply (M.identity_iff c _ _).mp
    exact (hf i j).symm.trans ((pairProject_identity H _ _ _ _).mpr h)
  have le := Fintype.card_le_of_injective f hinj
  have he : Fintype.card I = Fintype.card (X c.1) + 1 := by simp [I]
  omega

/-- If an original owner type is finite, each participating copy has
    finitely many projected owners of this type. -/
theorem finite_copy_image (d : CutIndex A) (hd : Finite d.Point) (c : Copy P)
    (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1)) :
    Finite (Set.range (copyOwner H P M ha d c hc)) := by
  classical
  let R := Set.range (copyOwner H P M ha d c hc)
  by_contra hn
  let : Infinite R := not_finite_iff_infinite.mp hn
  let : Finite d.Point := hd
  let : Fintype d.Point := Fintype.ofFinite _
  let I := ULift.{v} (Fin (Fintype.card d.Point + 1))
  let r (i : I) := Infinite.natEmbedding R i.down.val
  have hr : Function.Injective r := fun i j he => ULift.ext (Fin.ext ((Infinite.natEmbedding R).injective he))
  let g (i : I) : M.Point c := Classical.choose (r i).property
  have hg (i : I) : copyOwner H P M ha d c hc (g i) = (r i).val := Classical.choose_spec (r i).property
  obtain ⟨f,hf⟩ := lift_one_copy H P M ha c g
  let z (i : I) := ownerValue H P d hc (f i)
  have hinj : Function.Injective z := by
    intro i j h
    apply hr
    apply Subtype.ext
    have he := (read_iff H P M d (p := ⟨c,g i⟩) (q := ⟨c,g j⟩) (hf i j)).mpr ((same_parent_iff H P d hc hc (f i) (f j)).mpr h)
    have he' := (owner_eq H P M ha d ⟨⟨c,g i⟩,hc⟩ ⟨⟨c,g j⟩,hc⟩).mpr he
    exact (hg i).symm.trans (he'.trans (hg j))
  have le := Fintype.card_le_of_injective z hinj
  have he : Fintype.card I = Fintype.card d.Point + 1 := by simp [I]
  omega

/-- Finitely many copied sorts suffice to preserve finiteness of any
    finite original owner carrier, even if its copy images split. -/
theorem finite_owner (d : CutIndex A) (hd : Finite d.Point) : Finite (Owner H P M ha d) := by
  classical
  let : Finite (Copy P) := SafeBandProjectedAge.copy_finite P
  let C := {c : Copy P // Nonempty (SafeParentChart.ParentMap d.invariant c.1)}
  let (c : C) : Finite (Set.range (copyOwner H P M ha d c.val c.property)) :=
    finite_copy_image H P M ha d hd c.val c.property
  let V := Sigma (fun c : C => Set.range (copyOwner H P M ha d c.val c.property))
  apply Finite.of_surjective (fun z : V => z.2.val)
  intro y
  obtain ⟨p,rfl⟩ := Quotient.mk_surjective y
  exact ⟨⟨⟨p.val.1,p.property⟩,⟨owner H P M ha d p,p.val.2,rfl⟩⟩,rfl⟩

end FiniteTypes

include hroot hproper homM in
/-- The infinite-owner case of mixed algebraicity in explicit native map form. -/
theorem mixed_frame_ancestry_iff (d : CutIndex A) (hd : Infinite d.Point)
    (L : List (Entry H P M ha)) (y : Owner H P M ha d) :
    Finite ((ownerAction H P M ha d).Orbit (fixMixed H P M ha L) y) ↔
    (∃ z : Sigma M.Point, Sum.inl z ∈ L ∧ Represents H P M ha (.inr ⟨d,y⟩) z) ∨
    (∃ e : CutIndex A, ∃ b : Owner H P M ha e, Sum.inr ⟨e,b⟩ ∈ L ∧
      ∃ k : CutIndex.Map e d, ownerAncestor H P M ha k b = y) := by
  rw [mixed_frame_iff H P M ha hroot hproper homM d hd L y]
  constructor
  · rintro ⟨z,hz,hr⟩
    rcases z with z | ⟨e,b⟩
    · exact Or.inl ⟨z,hz,hr z rfl⟩
    · exact Or.inr ⟨e,b,hz,determines_ancestor H P M ha homM hr⟩
  · rintro (⟨z,hz,hr⟩ | ⟨e,b,hb,k,rfl⟩)
    · refine ⟨.inl z,hz,?_⟩
      intro t ht
      change t = z at ht
      exact ht.symm ▸ hr
    · exact ⟨.inr ⟨e,b⟩,hb,ancestor_determines H P M ha k b⟩

end NspFormalization.ProjectedMixedAlgebraicity
