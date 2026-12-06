import NspFormalization.SafeSpokeGeometry
import NspFormalization.TopSlice

namespace NspFormalization.SafeSliceRank
open CutGeometry RankTransversal RankOrdered ReferenceRankPlacement ExteriorSpokeExtrema
open TopSlice TopCuts CutMapFactorization BinaryExtraction CoordinateForest OrbitAvoidance
open TransversalRecurrence DirectedWalks Cslib.Complexity
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y : Type y} (C : Chart A Y) (q : Y)
variable {s : S} {E F : Setoid (X s)} (h : Adjacent (A := A) E F) (o : X s)
variable (hf : ∀ x : X s, C.value s x = some q ↔ F.r o x)

/-- The selected reference point belongs to the actual mixed slice. -/
def base : C.Point q s := ⟨o,(hf o).mpr (F.iseqv.refl o)⟩

/-- Restrict the original lower cut to the actual mixed slice. -/
def cut : Setoid (C.Point q s) where
  r a b := E.r a.val b.val
  iseqv := ⟨fun _ => E.iseqv.refl _,E.iseqv.symm,E.iseqv.trans⟩

include h in
theorem cut_invariant : ColourInvariant ((C.palette q).colour s s) (cut C q (E := E)) :=
  fun a b c d he => h.lower a.val b.val c.val d.val he

include h o hf in
/-- The reference coordinate kernel really is the named parent cut. -/
theorem kernel_eq (hh : (full A).EdgeTransitive) : C.kernel s = F := by
  apply Setoid.ext
  intro a b
  obtain ⟨g,hg⟩ := sort_transitive hh s a o
  change g.forward s a = o at hg
  have he : A.colour s s o (g.forward s b) = A.colour s s a b := by rw [← hg,g.preserves]
  have hk := (C.kernel_invariant hh s) o (g.forward s b) a b he
  have hF := h.upper o (g.forward s b) a b he
  have ho : C.value s o = some q := (base C q o hf).property
  have hread : (C.kernel s).r o (g.forward s b) ↔ F.r o (g.forward s b) := by
    change C.value s o = C.value s (g.forward s b) ↔ _
    rw [ho,eq_comm]
    exact hf _
  exact hk.symm.trans (hread.trans hF)

include h o hf in
/-- Every proper invariant cut in the mixed real slice extends below F;
    adjacency in the ambient sort then proves maximality of the restriction. -/
theorem top (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) :
    IsTop (C.palette q) s (cut C q (E := E)) := by
  have he := full_edge_transitive hh
  obtain ⟨a,ha,ha'⟩ := CutChain.strict_witness E F h.lower h.upper
    (BinarySections.pointAlign_of_homogeneous hh s) h.strict o
  refine ⟨cut_invariant C q h,⟨base C q o hf,⟨a,(hf a).mpr ha⟩,ha'⟩,?_⟩
  intro K hK hp
  let G := C.liftCut he (base C q o hf) ⟨K,hK⟩
  have href : Refines G.val F := by
    have hl := C.liftCut_refines he (base C q o hf) ⟨K,hK⟩
    rw [kernel_eq C q h o hf he] at hl
    exact hl
  have hstrict : ¬ Refines F G.val := by
    intro hall
    obtain ⟨x,y,hxy⟩ := hp
    apply hxy
    exact (C.liftCut_restrict he (base C q o hf) ⟨K,hK⟩ x y).mp
      (hall x.val y.val (F.iseqv.trans (F.iseqv.symm ((hf x.val).mp x.property)) ((hf y.val).mp y.property)))
  have hl := h.maximal G.val G.property href hstrict
  intro x y hxy
  exact hl x.val y.val ((C.liftCut_restrict he (base C q o hf) ⟨K,hK⟩ x y).mpr hxy)

/-- Actual reference real points of the two presentations coincide. -/
def pointEquiv : Point h.upper o ≃ C.Point q s where
  toFun x := ⟨x.val,(hf x.val).mpr (in_class x)⟩
  invFun x := ofClass h.upper o ⟨x.val,(hf x.val).mp x.property⟩
  left_inv _x := Subtype.ext rfl
  right_inv _x := Subtype.ext rfl

variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)

include h o hf hh in
/-- Precisely the original rank colours occur on distinct top owners in
    the mixed slice. Unused palette names remain unused. -/
theorem rank_iff (p : A.Colour s s) : RankColour E F p ↔
    RankColour (A := C.palette q) (cut C q (E := E)) (FullCut (X := C.Point q) s) p := by
  constructor
  · rintro ⟨a,b,hab,hF,hE⟩
    obtain ⟨x,y,he,hne⟩ := realized_class hh h o hab hF hE
    exact ⟨pointEquiv C q h o hf x,pointEquiv C q h o hf y,he,trivial,hne⟩
  · rintro ⟨a,b,he,_,hne⟩
    exact ⟨a.val,b.val,he,F.iseqv.trans (F.iseqv.symm ((hf a.val).mp a.property)) ((hf b.val).mp b.property),hne⟩

/-- The actual owner quotient is the same quotient up to this explicit
    equivalence, not a new abstract coloured quotient. -/
def ownerEquiv : Owner h o ≃ Owner (topAdjacent (top C q h o hf hh)) (base C q o hf) := by
  let H := topAdjacent (top C q h o hf hh)
  let b := base C q o hf
  let f (x : Point h.upper o) : Point H.upper b := ofClass H.upper b ⟨pointEquiv C q h o hf x,trivial⟩
  let g (x : Point H.upper b) : Point h.upper o := (pointEquiv C q h o hf).symm x.val
  refine ⟨Quotient.map f (fun _ _ he => he),Quotient.map g (fun _ _ he => he),?_,?_⟩
  · intro x
    refine Quotient.inductionOn x ?_
    intro a
    exact congrArg (Quotient.mk _) (show g (f a) = a from Subtype.ext rfl)
  · intro x
    refine Quotient.inductionOn x ?_
    intro a
    exact congrArg (Quotient.mk _) (show f (g a) = a from Subtype.ext (Subtype.ext rfl))

/-- Guarded real owner values commute with the explicit quotient map. -/
theorem ownerEquiv_value (x : C.Point q s) :
    ownerEquiv C q h o hf hh (value h o x.val) = value (topAdjacent (top C q h o hf hh)) (base C q o hf) x := by
  rw [value_of_class ((hf x.val).mp x.property),value_of_class (show (FullCut (X := C.Point q) s).r (base C q o hf) x from trivial)]
  apply congrArg (Quotient.mk _)
  exact Subtype.ext (Subtype.ext rfl)

/-- Positive returns in the actual mixed slice project to actual ambient
    positive returns. No quotient cycle lifting is assumed. -/
theorem returns_ambient (p : A.Colour s s)
    (hr : Returns (fun a b : C.Point q s => (C.palette q).colour s s a b = p)) :
    Returns (fun a b : X s => A.colour s s a b = p) := by
  obtain ⟨a,n,hn,hw⟩ := hr
  exact ⟨a.val,n,hn,hw.map Subtype.val (fun _ _ he => he)⟩

section Native
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (floor : AboveFloor A s E) (ht : Hom.Transitive C.action)
include hn hno floor ht

/-- The actual mixed slice has a native ordered top certificate, deduced
    from the ambient acyclic rank and not from any assumed quotient order. -/
theorem ordered (D : Data h o) : Nonempty (Data (topAdjacent (top C q h o hf hh)) (base C q o hf)) := by
  let H := top C q h o hf hh
  let : ∀ t, Countable (C.Point q t) := fun _ => Function.Injective.countable Subtype.val_injective
  let : ∀ t u, Finite ((C.palette q).Colour t u) := fun t u => inferInstanceAs (Finite (A.Colour t u))
  let : Infinite (Point h.upper o) := class_infinite hh hno h o floor
  let : Infinite (C.Point q s) := Infinite.of_injective (pointEquiv C q h o hf) (pointEquiv C q h o hf).injective
  have hnC : ∀ I : S → Type v, TriangleNormal (C.palette q) I := fun I => C.triangleNormal ht hn (full_edge_transitive hh) q I
  have hhC : ∀ I : S → Type v, ExtendsFiniteIsomorphisms (C.palette q) I := C.homogeneous hh q
  have hnoC := StandardTopSlice.nonhard C q (base C q o hf) (full_edge_transitive hh) hno
  obtain ⟨x,y,hxy⟩ := H.proper
  let p := A.colour s s x.val y.val
  have hr : RankColour (A := C.palette q) (cut C q (E := E)) (FullCut (X := C.Point q) s) p := ⟨x,y,rfl,trivial,hxy⟩
  have hp := (rank_iff C q h o hf hh p).mpr hr
  exact ordered_rank hnC hhC hnoC (topAdjacent H) (base C q o hf) (top_above_floor H) p hr
    (fun hret => D.acyclic p hp (returns_ambient C q p hret))

end Native

/-- The two actual owner orders agree up to a single reversal. -/
theorem order_compare (D : Data h o) (U : Data (topAdjacent (top C q h o hf hh)) (base C q o hf)) :
    (∀ a b, @LT.lt _ U.ownerOrder.toLT (ownerEquiv C q h o hf hh a) (ownerEquiv C q h o hf hh b) ↔ @LT.lt _ D.ownerOrder.toLT a b) ∨
    (∀ a b, @LT.lt _ U.ownerOrder.toLT (ownerEquiv C q h o hf hh a) (ownerEquiv C q h o hf hh b) ↔ @LT.lt _ D.ownerOrder.toLT b a) := by
  let e := ownerEquiv C q h o hf hh
  let _ := D.ownerOrder
  let _ := U.ownerOrder
  let R (a b : Owner h o) : Prop := e a < e b
  have inv : CutRigidity.Invariant (OrderedRankActions.action D) R := by
    intro g a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y
    rw [OrderedRankActions.action_mk,OrderedRankActions.action_mk]
    change @LT.lt _ U.ownerOrder.toLT (e (Quotient.mk _ (OrderedRankActions.movePoint h o g x))) (e (Quotient.mk _ (OrderedRankActions.movePoint h o g y))) ↔
      @LT.lt _ U.ownerOrder.toLT (e (Quotient.mk _ x)) (e (Quotient.mk _ y))
    rw [show e (Quotient.mk _ (OrderedRankActions.movePoint h o g x)) = Quotient.mk _ (ofClass (topAdjacent (top C q h o hf hh)).upper (base C q o hf) ⟨pointEquiv C q h o hf (OrderedRankActions.movePoint h o g x),trivial⟩) from rfl,
      show e (Quotient.mk _ (OrderedRankActions.movePoint h o g y)) = Quotient.mk _ (ofClass (topAdjacent (top C q h o hf hh)).upper (base C q o hf) ⟨pointEquiv C q h o hf (OrderedRankActions.movePoint h o g y),trivial⟩) from rfl,
      show e (Quotient.mk _ x) = Quotient.mk _ (ofClass (topAdjacent (top C q h o hf hh)).upper (base C q o hf) ⟨pointEquiv C q h o hf x,trivial⟩) from rfl,
      show e (Quotient.mk _ y) = Quotient.mk _ (ofClass (topAdjacent (top C q h o hf hh)).upper (base C q o hf) ⟨pointEquiv C q h o hf y,trivial⟩) from rfl,
      U.owner_lt,U.owner_lt]
    change (¬ E.r (g.val.forward s x.val) (g.val.forward s y.val) ∧ U.Forward (A.colour s s (g.val.forward s x.val) (g.val.forward s y.val))) ↔
      (¬ E.r x.val y.val ∧ U.Forward (A.colour s s x.val y.val))
    rw [g.val.preserves]
    exact and_congr (not_congr (h.lower _ _ _ _ (g.val.preserves s s x.val y.val))) Iff.rfl
  exact OrderedRankActions.uniqueOrder D (full_edge_transitive hh) R (fun a => lt_irrefl (e a))
    (fun _ _ _ => lt_trans) (fun _ _ hne => lt_or_gt_of_ne (fun he => hne (e.injective he))) inv

end NspFormalization.SafeSliceRank
