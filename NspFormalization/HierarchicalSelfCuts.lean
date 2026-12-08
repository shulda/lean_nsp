import NspFormalization.HierarchicalSelfRecurrence

set_option maxHeartbeats 2000000

namespace NspFormalization.HierarchicalSelfCuts
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalNormalization HierarchicalProjectionMatch HierarchicalCopiedAge
open HierarchicalRankReadout HierarchicalSelfRecurrence CutGeometry TopCuts RankTransversal CoordinateForest OrbitAvoidance SafeBandUniform
open SafeBandGeometry SafeBandCharts SafeBandCorrespondence SafeBandProjectedAP OrderPlacement OrderPlacement.LocalOrder
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels)
open SafeBandRecurrence (Single slot display single_finite display_slot)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Cut
variable {s : S} {E F D : Setoid (X s)}

/-- Every invariant cut is constant on a given adjacent rank. -/
theorem adjacent_cut_constant (hno : CutChain.ObstructionFree A)
    (ha : PointAlign (A.colour s s)) (h : Adjacent (A := A) E F)
    (hD : ColourInvariant (A.colour s s) D) {x y a b : X s}
    (hxy : F.r x y ∧ ¬ E.r x y) (hab : F.r a b ∧ ¬ E.r a b) :
    D.r x y ↔ D.r a b := by
  by_cases hFD : Refines F D
  · exact ⟨fun _ => hFD _ _ hab.1,fun _ => hFD _ _ hxy.1⟩
  · have hDF : Refines D F := (CutChain.comparable hno F D h.upper hD ha).resolve_left hFD
    have hDE := h.maximal D hD hDF hFD
    exact ⟨fun hd => (hxy.2 (hDE _ _ hd)).elim,fun hd => (hab.2 (hDE _ _ hd)).elim⟩
end Cut

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}

section Native
variable {Y : Type v} {C : Chart A Y} {q₀ : Y} (R : SelectedRank C q₀)
variable (trans : Hom.Transitive C.action)

/-- The participating sort has the same adjacent rank at every parent. -/
theorem native_cut_constant {s : S} {D : Setoid (X s)}
    (hD : ColourInvariant (A.colour s s) D) (q r : Y) {x y a b : X s}
    (hx : (R.localChart hom trans normal nonhard q).Domain s x)
    (hy : (R.localChart hom trans normal nonhard q).Domain s y)
    (ha : (R.localChart hom trans normal nonhard r).Domain s a)
    (hb : (R.localChart hom trans normal nonhard r).Domain s b)
    (hxy : (R.localChart hom trans normal nonhard q).value s x ≠
      (R.localChart hom trans normal nonhard q).value s y)
    (hab : (R.localChart hom trans normal nonhard r).value s a ≠
      (R.localChart hom trans normal nonhard r).value s b) : D.r x y ↔ D.r a b := by
  obtain ⟨E,hE,_,he⟩ := strict_pair_rank R hom normal nonhard trans q s x y hx hy hxy
  obtain ⟨F,hF,_,hf⟩ := strict_pair_rank R hom normal nonhard trans r s a b ha hb hab
  rw [← lower_unique hE hF] at hf
  exact adjacent_cut_constant (StandardNonhard.obstructionFree nonhard hom)
    (BinarySections.pointAlign_of_homogeneous hom s) hE hD he hf
end Native

variable (H : Hierarchy hom normal nonhard)

/-- Strict self edges at the same native hierarchy rank agree on every
    invariant cut, not only those represented by proper owner maps. -/
theorem strict_cut_constant {k : H.Rank} {s : S} {D : Setoid (X s)}
    (hD : ColourInvariant (A.colour s s) D) {x y a b : X s}
    (hxy : H.Strict k x y) (hab : H.Strict k a b) : D.r x y ↔ D.r a b := by
  cases k with
  | inl r =>
    obtain ⟨q,hx,hy,hne,_⟩ := hxy
    obtain ⟨p,ha,hb,hne',_⟩ := hab
    exact native_cut_constant (hom := hom) (normal := normal) (nonhard := nonhard)
      (H.rootRanks r) (root_trans A) hD q p hx hy ha hb hne hne'
  | inr k =>
    obtain ⟨p,r⟩ := k
    obtain ⟨q,hx,hy,hne,_⟩ := hxy
    obtain ⟨u,ha,hb,hne',_⟩ := hab
    exact native_cut_constant (hom := hom) (normal := normal) (nonhard := nonhard)
      (H.properRanks p r) (parentTrans (H.rep p) hom) hD q u hx hy ha hb hne hne'

/-- A projected self label determines the value of every invariant original
    cut, on arbitrary fine lifts, even ones not normalized. -/
theorem pairProject_cut {s : S} {D : Setoid (X s)}
    (hD : ColourInvariant (A.colour s s) D) {l m l' m' : H.Rank → Nat}
    {x y a b : X s} (he : pairProject H l m x y = pairProject H l' m' a b) :
    D.r x y ↔ D.r a b := by
  by_cases hx : ∃ k, H.Hidden k l m x y
  · obtain ⟨k,hk⟩ := hx
    by_cases ha : ∃ j, H.Hidden j l' m' a b
    · obtain ⟨j,hj⟩ := ha
      rw [pairProject_hidden H hk,pairProject_hidden H hj] at he
      have eq := profile_rank H ((rank_allowed_iff H k x y).mpr hk.1)
        ((rank_allowed_iff H j a b).mpr hj.1) (Sum.inr.inj he)
      subst j
      exact strict_cut_constant H hD hk.1 hj.1
    · rw [pairProject_hidden H hk,pairProject_visible H ha] at he
      cases he
  · by_cases ha : ∃ j, H.Hidden j l' m' a b
    · obtain ⟨j,hj⟩ := ha
      rw [pairProject_visible H hx,pairProject_hidden H hj] at he
      cases he
    · rw [pairProject_visible H hx,pairProject_visible H ha] at he
      exact hD _ _ _ _ (Sum.inl.inj he)

section LocalDiagram
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (c : Copy P)
variable {I : Type v} (d : I → I → M.palette.Colour c c)

/-- Local exact witnesses for a single copied sort. -/
def LocalLifts : Prop := ∀ i j k, ∃ x y z : X c.1,
  pairProject H (copyLabels P c) (copyLabels P c) x y = d i j ∧
  pairProject H (copyLabels P c) (copyLabels P c) y z = d j k ∧
  pairProject H (copyLabels P c) (copyLabels P c) x z = d i k ∧
  PairGood H (copyLabels P c) (copyLabels P c) x y ∧
  PairGood H (copyLabels P c) (copyLabels P c) y z ∧
  PairGood H (copyLabels P c) (copyLabels P c) x z

/-- The finite witnesses come from the exact actual projected age. -/
theorem localLifts_of_triangles (ha : ExactAge H P M)
    (ht : ∀ i j k, Triangle M.palette c c c (d i j) (d j k) (d i k)) :
    LocalLifts H P M c d := by
  intro i j k
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := ht i j k
  change M.colour c c x y = d i j at hxy
  change M.colour c c y z = d j k at hyz
  change M.colour c c x z = d i k at hxz
  let J := ULift.{v} (Fin 3)
  let g (a : J) : M.Point c := if a.down = 0 then x else if a.down = 1 then y else z
  obtain ⟨f,hv,hm,hf⟩ := lift_assignment H P M ha (single_finite c J) (display g)
  have hg := (good_iff H P f).mp ⟨hv,hm⟩
  let a : Single c J c := slot c (⟨0⟩ : J)
  let b : Single c J c := slot c (⟨1⟩ : J)
  let e : Single c J c := slot c (⟨2⟩ : J)
  refine ⟨f c a,f c b,f c e,?_,?_,?_,hg c c a b,hg c c b e,hg c c a e⟩
  · exact (hf c c a b).trans (by simp only [a,b,display_slot,g]; exact hxy)
  · exact (hf c c b e).trans (by simp only [b,e,display_slot,g]; exact hyz)
  · exact (hf c c a e).trans (by simp only [a,e,display_slot,g]; exact hxz)

/-- Pull the cut back by any witness for a single edge. -/
def Read (D : Setoid (X c.1)) (i j : I) : Prop := ∃ x y : X c.1,
  pairProject H (copyLabels P c) (copyLabels P c) x y = d i j ∧ D.r x y

theorem read_iff {D : Setoid (X c.1)} (hD : ColourInvariant (A.colour c.1 c.1) D)
    {i j : I} {x y : X c.1}
    (he : pairProject H (copyLabels P c) (copyLabels P c) x y = d i j) :
    Read H P M c d D i j ↔ D.r x y := by
  constructor
  · rintro ⟨a,b,hab,h⟩
    exact (pairProject_cut H hD (hab.trans he.symm)).mp h
  · exact fun h => ⟨x,y,he,h⟩

/-- Triangle witnesses make every readout a genuine equivalence on the
    whole locally legal diagram, even before a simultaneous fine lift. -/
theorem read_equivalence {D : Setoid (X c.1)}
    (hD : ColourInvariant (A.colour c.1 c.1) D)
    (hL : LocalLifts H P M c d) (hd : ∀ i, d i i = M.palette.identity c)
    (hc : ∀ i j, d j i = M.palette.converse c c (d i j)) :
    Equivalence (Read H P M c d D) := by
  constructor
  · intro i
    obtain ⟨x,y,_,he,_,_,_,_,_⟩ := hL i i i
    have eq : x = y := (pairProject_identity H _ _ x y).mp (he.trans (hd i))
    exact ⟨x,y,he,eq ▸ D.iseqv.refl x⟩
  · intro i j h
    obtain ⟨x,y,_,he,_,_,_,_,_⟩ := hL i j j
    have ht := (read_iff H P M c d hD he).mp h
    refine ⟨y,x,?_,D.iseqv.symm ht⟩
    rw [pairProject_converse H,he]
    exact (hc i j).symm
  · intro i j k h h'
    obtain ⟨x,y,z,he,hf,hg,_,_,_⟩ := hL i j k
    exact (read_iff H P M c d hD hg).mpr (D.iseqv.trans
      ((read_iff H P M c d hD he).mp h) ((read_iff H P M c d hD hf).mp h'))

/-- The readout preserves refinement, without any new geometry premise. -/
theorem read_refines {D E : Setoid (X c.1)} (h : Refines D E) :
    ∀ i j, Read H P M c d D i j → Read H P M c d E i j := by
  rintro i j ⟨x,y,he,hxy⟩
  exact ⟨x,y,he,h _ _ hxy⟩

/-- Pull back a cut as an actual setoid for subsequent finite order choices. -/
def readSetoid (D : Setoid (X c.1))
    (hD : ColourInvariant (A.colour c.1 c.1) D)
    (hL : LocalLifts H P M c d) (hd : ∀ i, d i i = M.palette.identity c)
    (hc : ∀ i j, d j i = M.palette.converse c c (d i j)) : Setoid I :=
  ⟨Read H P M c d D,read_equivalence H P M c d hD hL hd hc⟩

/-- Coherent numeric order labels on all classes of a chosen invariant cut.
    Restricting this order to each upper class gives the independent local
    orders; no comparison between different upper classes is imposed. -/
theorem exists_class_order [Finite I] (D : Setoid (X c.1))
    (hD : ColourInvariant (A.colour c.1 c.1) D)
    (hL : LocalLifts H P M c d) (hd : ∀ i, d i i = M.palette.identity c)
    (hc : ∀ i j, d j i = M.palette.converse c c (d i j)) :
    ∃ r : I → Nat, ∀ i j, r i = r j ↔ Read H P M c d D i j := by
  let E := readSetoid H P M c d D hD hL hd hc
  let : Finite (Quotient E) := Finite.of_surjective _ Quotient.mk_surjective
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (Quotient E)
  exact ⟨fun i => f (Quotient.mk E i),fun i j =>
    ⟨fun h => Quotient.exact (hf h),fun h => congrArg f (Quotient.sound h)⟩⟩

/-- The order can be chosen simultaneously for every invariant cut,
    even when different selected ranks share the same lower cut. -/
theorem exists_all_class_orders [Finite I]
    (hL : LocalLifts H P M c d) (hd : ∀ i, d i i = M.palette.identity c)
    (hc : ∀ i j, d j i = M.palette.converse c c (d i j)) :
    ∃ r : {D : Setoid (X c.1) // ColourInvariant (A.colour c.1 c.1) D} → I → Nat,
      ∀ D i j, r D i = r D j ↔ Read H P M c d D.val i j := by
  classical
  choose r hr using fun D : {D : Setoid (X c.1) // ColourInvariant (A.colour c.1 c.1) D} =>
    exists_class_order H P M c d D.val D.property hL hd hc
  exact ⟨r,hr⟩

/-- Equality is recovered as literal identity on any separated diagram. -/
theorem read_equality {D : Setoid (X c.1)} (heq : ∀ x y, D.r x y ↔ x = y)
    (hL : LocalLifts H P M c d) (hsep : ∀ i j, d i j = M.palette.identity c ↔ i = j) :
    ∀ i j, Read H P M c d D i j ↔ i = j := by
  intro i j
  constructor
  · rintro ⟨x,y,h,hxy⟩
    exact (hsep i j).mp (h.symm.trans ((pairProject_identity H _ _ x y).mpr ((heq x y).mp hxy)))
  · intro h
    obtain ⟨x,y,_,he,_,_,_,_,_⟩ := hL i j j
    have hx := (pairProject_identity H _ _ x y).mp (he.trans ((hsep i j).mpr h))
    exact ⟨x,y,he,(heq x y).mpr hx⟩

end LocalDiagram
end NspFormalization.HierarchicalSelfCuts
