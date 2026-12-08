import NspFormalization.HierarchicalBottomAlgebraicity
import NspFormalization.FineEdgeFiniteEndpoint
import NspFormalization.StandardRootedCuts

namespace NspFormalization.FineEdgeIntersectionAlgebraicity
noncomputable section
open OrbitAvoidance CoordinateForest CutGeometry RootedMaps TopCuts
open OwnerFrameAlgebraicity HierarchicalBottomAlgebraicity HierarchicalBracketAvoidance
open ActualCutForest BinaryExtraction Cslib.Complexity
universe v i j
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (normal : ∀ J : S → Type v, TriangleNormal A J)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

omit [∀ s, Countable (X s)] in
include hom nonhard in
theorem frame_map_unique (z : FramePoint A) (d : CutIndex A) (f k : Hom z.action d.action) : f = k := by
  obtain ⟨b,hb⟩ := Quotient.mk_surjective z.val
  let q := toCut z.cut z.invariant
  have he : f.comp q = k.comp q := real_map_unique (full_edge_transitive hom)
    (StandardNonhard.obstructionFree nonhard hom) d.cut d.invariant d.floor b _ _
  apply Hom.ext
  intro x
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  exact congrArg (fun m : Hom (sortAction A z.sort) d.action => m a) he

variable {I : Type i} [Finite I] (F : I → FramePoint A)

include hom normal nonhard in
/-- The algebraic closure of a finite mixed frame in any one infinite
    above-floor quotient is finite, including for an empty frame. -/
theorem finite_frame_alg (d : CutIndex A) (hd : Infinite d.Point) :
    Finite {y : d.Point // Finite (d.action.Orbit (FramePoint.stabilizer F) y)} := by
  classical
  let Y := {y : d.Point // Finite (d.action.Orbit (FramePoint.stabilizer F) y)}
  have read (y : Y) := (owner_frame_iff hom normal nonhard F d hd y.val).mp y.property
  let code (y : Y) : I := (read y).choose
  refine Finite.of_injective code ?_
  intro x y he
  obtain ⟨f,hf⟩ := (read x).choose_spec
  obtain ⟨k,hk⟩ := (read y).choose_spec
  change f (F (code x)).val = x.val at hf
  change k (F (code y)).val = y.val at hk
  have eq (a b : I) (f : Hom (F a).action d.action) (k : Hom (F b).action d.action)
      (h : a = b) : f (F a).val = k (F b).val := by
    subst b
    rw [frame_map_unique hom nonhard (F a) d f k]
  exact Subtype.ext (hf.symm.trans ((eq _ _ f k he).trans hk))

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
/-- Moving a frame entry keeps its sort, cut and action definitionally. -/
def moved (a : Relabelling A) (z : FramePoint A) : FramePoint A :=
  { z with val := z.action.act a z.val }

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem moved_fixes (a b : Relabelling A) (z : FramePoint A) :
    (moved a z).Fixes b ↔ z.Fixes (a⁻¹*b*a) := by
  change z.action.act b (z.action.act a z.val) = z.action.act a z.val ↔
    z.action.act (a⁻¹*b*a) z.val = z.val
  rw [z.action.mul_act,z.action.mul_act]
  constructor
  · intro h
    rw [h,z.action.inv_act]
  · intro h
    exact z.action.act_injective a⁻¹ (h.trans (z.action.inv_act a z.val).symm)

variable (H : SubgroupData (Relabelling A)) (hH : ∀ a, (FramePoint.stabilizer F).mem a → H.mem a)
variable {J : Type j} [Finite J] (L : J → FramePoint A)

include hom normal nonhard hH in
/-- Adding parameters to an arbitrary overgroup of a finite frame fixer
    contributes only the unary algebraic values of the new parameters.
    No support classification of the overgroup is assumed. -/
theorem owner_intersection_iff (d : CutIndex A) (hd : Infinite d.Point) (y : d.Point) :
    Finite (d.action.Orbit (H.inter (FramePoint.stabilizer L)) y) ↔
      Finite (d.action.Orbit H y) ∨ ∃ l : J, ∃ f : Hom (L l).action d.action, f (L l).val = y := by
  classical
  constructor
  · intro halg
    by_cases hfin : Finite (d.action.Orbit H y)
    · exact Or.inl hfin
    right
    let T := d.action
    let U := {z : d.Point // Finite (T.Orbit (FramePoint.stabilizer F) z)}
    let : Finite U := finite_frame_alg hom normal nonhard F d hd
    have fresh : ∃ a, H.mem a ∧ ¬ Finite (T.Orbit (FramePoint.stabilizer F) (T.act a y)) := by
      by_contra hn
      have all (z : T.Orbit H y) : Finite (T.Orbit (FramePoint.stabilizer F) z.val) := by
        obtain ⟨a,ha,he⟩ := z.property
        rw [← he]
        by_contra hn'
        exact hn ⟨a,ha,hn'⟩
      exact hfin (Finite.of_injective (fun z : T.Orbit H y => (⟨z.val,all z⟩ : U))
        (fun _ _ h => Subtype.ext (congrArg (fun z : U => z.val) h)))
    obtain ⟨a,ha,hfresh⟩ := fresh
    let M : I ⊕ J → FramePoint A := Sum.elim F (fun l => moved a (L l))
    let V := FramePoint.stabilizer M
    have conj (b : Relabelling A) (hb : V.mem b) :
        (H.inter (FramePoint.stabilizer L)).mem (a⁻¹*b*a) := by
      refine ⟨H.mul_mem (H.mul_mem (H.inv_mem ha) (hH b (fun k => hb (.inl k)))) ha,?_⟩
      intro l
      exact (moved_fixes a b (L l)).mp (hb (.inr l))
    let _ := halg
    let f (z : T.Orbit V (T.act a y)) : T.Orbit (H.inter (FramePoint.stabilizer L)) y :=
      ⟨T.act a⁻¹ z.val,by
        obtain ⟨b,hb,he⟩ := z.property
        refine ⟨a⁻¹*b*a,conj b hb,?_⟩
        rw [T.mul_act,T.mul_act,he]⟩
    have fin : Finite (T.Orbit V (T.act a y)) := Finite.of_injective f (fun _ _ he =>
      Subtype.ext (T.act_injective _ (congrArg Subtype.val he)))
    obtain ⟨k,r,hr⟩ := (owner_frame_iff hom normal nonhard M d hd (T.act a y)).mp fin
    cases k with
    | inl k =>
      exact (hfresh ((owner_frame_iff hom normal nonhard F d hd (T.act a y)).mpr ⟨k,r,hr⟩)).elim
    | inr l =>
      let r' : Hom (L l).action d.action := r
      change r' ((L l).action.act a (L l).val) = T.act a y at hr
      rw [r'.equivariant] at hr
      exact ⟨l,r',T.act_injective a hr⟩
  · rintro (h | ⟨l,f,hf⟩)
    · exact orbit_finite_mono d.action (H := H.inter (FramePoint.stabilizer L)) (K := H) (fun _ h => h.1) y h
    · apply orbit_finite_mono d.action (H := H.inter (FramePoint.stabilizer L))
        (K := FramePoint.stabilizer L) (fun _ h => h.2) y
      exact (owner_frame_iff hom normal nonhard L d hd y).mpr ⟨l,f,hf⟩

include hom normal nonhard hH in
/-- The same intersection rule for real points, with the matching
    packet retained as the exact finite fibre of the bottom quotient. -/
theorem real_intersection_iff {s : S} (B : NativeBottomFamily.Data A s) (hi : Infinite (X s)) (x : X s) :
    Finite ((sortAction A s).Orbit (H.inter (FramePoint.stabilizer L)) x) ↔
      Finite ((sortAction A s).Orbit H x) ∨
        ∃ l : J, ∃ f : Hom (L l).action (B.index hi).action, f (L l).val = Quotient.mk B.cut x := by
  rw [bottom_orbit_iff B hi,owner_intersection_iff hom normal nonhard F H hH L (B.index hi) (B.index_infinite hi),← bottom_orbit_iff B hi]


section RealSlice
open FineOrbitIndex FineRootedRefinementIndex FineEdgeFiniteEndpoint RootedSquares OrderPlacement RootedCuts
variable {s t : S} (x : X s) (y : X t)
variable (K : Subgroup (Relabelling A)) (hK : pairFix (A := A) x y ≤ K)

include hom normal nonhard hK in
/-- The intersection with the opposite real-point fixer is exactly a real
    invariant cut on the varying endpoint. This uses actual rooted
    homogeneity and the native rooted cut theorem, not projected homogeneity. -/
theorem real_slice_cut : ∃ E : Setoid (X s), ColourInvariant (A.colour s s) E ∧
    ∀ a : Relabelling A, a.forward t y = y → (a ∈ K ↔ E.r x (a.forward s x)) := by
  let g := unaryAssignment y
  let P := frameSubgroup (A := A) g
  let T := rootAction (A := A) g x
  let o : Root (A := A) g x := ⟨x,fun _ _ => rfl⟩
  let Q := K.subgroupOf P
  let ht := root_transitive hom g (refSlot_finite t) x
  have hQ : pointSubgroup T o ≤ Q := by
    intro a ha
    apply hK
    refine ⟨?_,?_⟩
    · exact (pointSubgroup_mem _ _ _).mpr (congrArg (fun z : Root (A := A) g x => z.val)
        ((pointSubgroup_mem T o a).mp ha))
    · have hp : a.val ∈ P := a.property
      change a.val ∈ pointSubgroup (sortAction A t) y
      rwa [← unaryFrame_eq y]
  let E := subgroupSetoid T ht o Q
  have hE := rootInvariant_of_action g E (subgroupSetoid_invariant T ht o Q hQ)
  obtain ⟨D,hD,read⟩ := StandardRootedCuts.rooted_cut g (refSlot_finite t) normal hom nonhard E hE
  refine ⟨D,hD,?_⟩
  intro a ha
  have hp : a ∈ P := by
    change a ∈ frameSubgroup (A := A) (unaryAssignment y)
    rw [unaryFrame_eq,pointSubgroup_mem]
    exact ha
  let b : P := ⟨a,hp⟩
  have he : E.r o (T.act b o) ↔ b ∈ Q := by
    simpa only [T.one_act,inv_one,one_mul] using subgroupSetoid_iff T ht o Q hQ 1 b
  exact he.symm.trans (read o (T.act b o))

variable (B : NativeBottomFamily.Data A s) (hi : Infinite (X s))

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
/-- The exact extra unary frame is the opposite real endpoint. -/
theorem opposite_frame_eq (a : Relabelling A) :
    (FramePoint.stabilizer (fun _ : Unit => FramePoint.real (A := A) t y)).mem a ↔ a.forward t y = y := by
  rw [FramePoint.mem_stabilizer]
  exact ⟨fun h => (FramePoint.fixes_real t y a).mp (h ()),fun h _ => (FramePoint.fixes_real t y a).mpr h⟩

include hom normal nonhard hK in
/-- If the varying endpoint has an infinite orbit over K, and its bottom
    is not a readout of the opposite real endpoint, that orbit stays
    infinite on fixing the opposite endpoint. -/
theorem infinite_real_slice (hInf : Infinite ((sortAction A s).Orbit (FineEdgeFiniteEndpoint.asData K) x))
    (hfree : ∀ f : Hom (sortAction A t) (B.index hi).action, f y ≠ Quotient.mk B.cut x) :
    Infinite ((sortAction A s).Orbit ((FineEdgeFiniteEndpoint.asData K).inter
      (FramePoint.stabilizer (fun _ : Unit => FramePoint.real (A := A) t y))) x) := by
  apply not_finite_iff_infinite.mp
  intro h
  have hF (a : Relabelling A) (ha : (FramePoint.stabilizer (pairFrame (A := A) x y)).mem a) :
      (FineEdgeFiniteEndpoint.asData K).mem a := hK ((pairFrame_mem x y a).mp ha)
  rcases (real_intersection_iff hom normal nonhard (pairFrame x y) (FineEdgeFiniteEndpoint.asData K)
    hF (fun _ : Unit => FramePoint.real t y) B hi x).mp h with h | ⟨l,f,h⟩
  · exact hInf.not_finite h
  · exact hfree (f.comp (toCut (FramePoint.equalityCut t) (FramePoint.equality_inv t))) h

include hom normal nonhard hK in
/-- For an infinite, nonalgebraic varying slice, the class-stabilizer cut
    is strictly above the matching floor. Thus phase equality is not
    incorrectly dropped in the complementary finite-slice case. -/
theorem slice_cut_strict (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (read : ∀ a : Relabelling A, a.forward t y = y → (a ∈ K ↔ E.r x (a.forward s x)))
    (hInf : Infinite ((sortAction A s).Orbit (FineEdgeFiniteEndpoint.asData K) x))
    (hfree : ∀ f : Hom (sortAction A t) (B.index hi).action, f y ≠ Quotient.mk B.cut x) :
    Refines B.cut E ∧ ¬ Refines E B.cut := by
  have noRef : ¬ Refines E B.cut := by
    intro hRef
    let L := (FineEdgeFiniteEndpoint.asData K).inter (FramePoint.stabilizer (fun _ : Unit => FramePoint.real (A := A) t y))
    have hinf : Infinite ((sortAction A s).Orbit L x) := infinite_real_slice hom normal nonhard x y K hK B hi hInf hfree
    apply hinf.not_finite
    let f (z : (sortAction A s).Orbit L x) : {u : X s // Quotient.mk B.cut u = Quotient.mk B.cut x} :=
      ⟨z.val,by
        obtain ⟨a,ha,he⟩ := z.property
        have hy := (opposite_frame_eq y a).mp ha.2
        have hr := hRef x (a.forward s x) ((read a hy).mp ha.1)
        change a.forward s x = z.val at he
        rw [← he]
        exact Quotient.sound (B.cut.symm hr)⟩
    let _ := bottom_finite_fibre B hi (Quotient.mk B.cut x)
    exact Finite.of_injective f (fun _ _ he => Subtype.ext (congrArg (fun z : {u : X s // Quotient.mk B.cut u = Quotient.mk B.cut x} => z.val) he))
  have align := BinarySections.pointAlign_of_homogeneous hom s
  exact ⟨(CutChain.comparable (StandardNonhard.obstructionFree nonhard hom) B.cut E B.invariant hE align).resolve_right noRef,noRef⟩


include hom normal nonhard hK in
/-- A cut above the floor on a real rooted slice is either supplied by
    the opposite real parameter (so its entire stabilizer is contained
    in K), or its value is genuinely algebraic over K. -/
theorem slice_cut_algebraic_or_unary (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (floor : AboveFloor A s E)
    (read : ∀ a : Relabelling A, a.forward t y = y → (a ∈ K ↔ E.r x (a.forward s x)))
    (hi : Infinite (X s)) :
    (∀ a : Relabelling A, a.forward t y = y → a ∈ K) ∨
      (Proper E ∧ Finite ((cutAction E hE).Orbit (FineEdgeFiniteEndpoint.asData K) (Quotient.mk E x))) := by
  classical
  by_cases hp : Proper E
  · let d : CutIndex A := ⟨⟨s,⟨E,hE⟩⟩,floor,hp⟩
    let : Infinite (X s) := hi
    have hd : Infinite d.Point := proper_quotient_infinite (StandardNonhard.obstructionFree nonhard hom)
      (BinarySections.pointAlign_of_homogeneous hom s) E hE hp
    let L := fun _ : Unit => FramePoint.real (A := A) t y
    let V := (FineEdgeFiniteEndpoint.asData K).inter (FramePoint.stabilizer L)
    let q : d.Point := Quotient.mk E x
    have halg : Finite (d.action.Orbit V q) := by
      apply Finite.of_injective (fun _ : d.action.Orbit V q => ())
      have fixed (z : d.action.Orbit V q) : z.val = q := by
        obtain ⟨a,ha,he⟩ := z.property
        rw [← he]
        exact Quotient.sound (E.symm ((read a ((opposite_frame_eq y a).mp ha.2)).mp ha.1))
      intro a b _
      exact Subtype.ext ((fixed a).trans (fixed b).symm)
    have hF (a : Relabelling A) (ha : (FramePoint.stabilizer (pairFrame (A := A) x y)).mem a) :
        (FineEdgeFiniteEndpoint.asData K).mem a := hK ((pairFrame_mem x y a).mp ha)
    rcases (owner_intersection_iff hom normal nonhard (pairFrame x y) (FineEdgeFiniteEndpoint.asData K)
      hF L d hd q).mp halg with h | ⟨l,f,h⟩
    · exact Or.inr ⟨hp,h⟩
    · left
      intro a ha
      have he : (L l).action.act a (L l).val = (L l).val := (FramePoint.fixes_real t y a).mpr ha
      have hq : d.action.act a q = q := h ▸ f.fixed (L l).val a he
      exact (read a ha).mpr (E.symm (Quotient.exact hq))
  · left
    intro a ha
    apply (read a ha).mpr
    by_contra he
    exact hp ⟨x,a.forward s x,he⟩

include hom normal nonhard hK in
/-- For an infinite varying orbit with no common bottom readout, the
    exact rooted stabilizer is either the whole opposite-point fixer or
    a mixed owner/real fixer with an algebraic proper cut value. -/
theorem real_slice_support (hInf : Infinite ((sortAction A s).Orbit (FineEdgeFiniteEndpoint.asData K) x))
    (hfree : ∀ f : Hom (sortAction A t) (B.index hi).action, f y ≠ Quotient.mk B.cut x) :
    (∀ a : Relabelling A, a.forward t y = y → a ∈ K) ∨
      ∃ (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E),
        Proper E ∧ Refines B.cut E ∧ ¬ Refines E B.cut ∧
        Finite ((cutAction E hE).Orbit (FineEdgeFiniteEndpoint.asData K) (Quotient.mk E x)) ∧
        ∀ a : Relabelling A, a.forward t y = y → (a ∈ K ↔ E.r x (a.forward s x)) := by
  obtain ⟨E,hE,read⟩ := real_slice_cut hom normal nonhard x y K hK
  obtain ⟨href,hstrict⟩ := slice_cut_strict hom normal nonhard x y K hK B hi E hE read hInf hfree
  have floor : AboveFloor A s E := fun D hD htwo a b hab => href a b (B.floor D hD htwo a b hab)
  rcases slice_cut_algebraic_or_unary hom normal nonhard x y K hK E hE floor read hi with h | ⟨hp,hf⟩
  · exact Or.inl h
  · exact Or.inr ⟨E,hE,hp,href,hstrict,hf,read⟩

end RealSlice

section UnaryIndex
open FineOrbitIndex FineRootedRefinementIndex FineEdgeFiniteEndpoint RootedSquares OrderPlacement RootedCuts

include hom normal nonhard in
/-- The unary point stabilizer has the two-index property, by the actual
    empty-frame rooted theorem (also for finite sorts). -/
theorem unary_twoIndex {s : S} (x : X s) : TwoIndex (pointSubgroup (sortAction A s) x) := by
  intro K H hK hKH hfin
  let J : S → Type v := fun _ => PEmpty
  let g : Assignment J X := fun _ j => PEmpty.elim j
  let P := frameSubgroup (A := A) g
  let T := rootAction (A := A) g x
  let o : Root (A := A) g x := ⟨x,fun _ _ => rfl⟩
  let K' := K.subgroupOf P
  let H' := H.subgroupOf P
  have hP : P = ⊤ := by
    ext a
    exact ⟨fun _ => trivial,fun _ _ j => PEmpty.elim j⟩
  have hJ : FiniteFamily J := ⟨[],fun z => PEmpty.elim z.2⟩
  have hK' : pointSubgroup T o ≤ K' := by
    intro a ha
    apply hK
    exact (pointSubgroup_mem _ _ _).mpr (congrArg (fun z : Root (A := A) g x => z.val)
      ((pointSubgroup_mem T o a).mp ha))
  have hidx : K'.relIndex H' = K.relIndex H := by
    change (K.comap P.subtype).relIndex (H.comap P.subtype) = _
    rw [Subgroup.relIndex_comap,Subgroup.map_comap_eq,P.range_subtype,hP,top_inf_eq]
  obtain ⟨n,hn⟩ := rooted_twoIndex normal hom nonhard g hJ o K' H' hK'
    (Subgroup.comap_mono hKH) (hidx ▸ hfin)
  exact ⟨n,hidx.symm.trans hn⟩

variable {s t : S} (x : X s) (y : X t)
variable (K H : Subgroup (Relabelling A)) (hK : pairFix (A := A) x y ≤ K)
variable (B : NativeBottomFamily.Data A s) (hi : Infinite (X s))

include hom normal nonhard hK in
/-- For an infinite varying orbit with no common bottom readout, either
    the finite index is already a power of two, or the finer subgroup
    contains the mixed fixer of the opposite real endpoint and a proper
    above-floor algebraic value. The latter is the precise next frame. -/
theorem reduce_one_slice (hKH : K ≤ H) (hfin : K.relIndex H ≠ 0)
    (hInf : Infinite ((sortAction A s).Orbit (FineEdgeFiniteEndpoint.asData K) x))
    (hfree : ∀ f : Hom (sortAction A t) (B.index hi).action, f y ≠ Quotient.mk B.cut x) :
    (∃ n : Nat, K.relIndex H = 2 ^ n) ∨
      ∃ (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E),
        Proper E ∧ Refines B.cut E ∧ ¬ Refines E B.cut ∧
        Finite ((cutAction E hE).Orbit (FineEdgeFiniteEndpoint.asData K) (Quotient.mk E x)) ∧
        ∀ a : Relabelling A, a.forward t y = y → (a ∈ K ↔ E.r x (a.forward s x)) := by
  rcases real_slice_support hom normal nonhard x y K hK B hi hInf hfree with h | h
  · left
    exact unary_twoIndex hom normal nonhard y K H
      (fun a ha => h a ((pointSubgroup_mem _ _ _).mp ha)) hKH hfin
  · exact Or.inr h

end UnaryIndex

end
end NspFormalization.FineEdgeIntersectionAlgebraicity
