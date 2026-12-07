import NspFormalization.SafeComponentOrder
import NspFormalization.SafeParentUniform
import NspFormalization.MultiGapPlacement

namespace NspFormalization.SafeNativeMenu
open CutGeometry RankTransversal RankOrdered ReferenceRankPlacement ExteriorSpokeExtrema
open TopSlice TopCuts CutMapFactorization BinaryExtraction OrbitAvoidance CoordinateForest
open SafeSpokeGeometry OrderedRankActions RankSigns CutRigidity Cslib.Complexity
open OrderPlacement OrderPlacement.LocalOrder SafeComponentOrder
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y : Type y} (C : Chart A Y) (q : Y)
variable {s : S} {E F : Setoid (X s)} (h : Adjacent (A := A) E F) (o : X s)
variable (hf : ∀ x : X s, C.value s x = some q ↔ F.r o x)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (U : SafeSliceAnchorApplication.SliceData C q h o hf hh)

noncomputable abbrev component : let _ := U.ownerOrder;
    LocalOrder A (unaryAssignment (SafeSliceRank.base C q o hf).val)
      (OpenCut (Owner (topAdjacent (SafeSliceRank.top C q h o hf hh)) (SafeSliceRank.base C q o hf))) :=
  nativeOrder C q (SafeSliceRank.top C q h o hf hh) (SafeSliceRank.base C q o hf) U hh

/-- The component's reference fibre is exactly the named ambient class. -/
theorem reference_domain (a : X s) : let _ := U.ownerOrder;
    (component C q h o hf hh U).Domain s a ↔ F.r o a := by
  let _ := U.ownerOrder
  let K := SafeSliceRank.top C q h o hf hh
  let p := SafeSliceRank.base C q o hf
  let act := nativeAct C q K p U
  let base := nativeBase C q K p U
  change (localOrder C q act base hh p).Domain s a ↔ F.r o a
  rw [local_domain C q act base hh p s a]
  exact ⟨fun ha => (hf a).mp ha.1,fun ha => ⟨(hf a).mpr ha,native_ref_exists C q K p U⟩⟩

variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (ht : Hom.Transitive C.action)
include hn hno ht

/-- The exact SameSide test in the mixed real LocalOrder supplies the
    native anchor condition in the selected actual slice. -/
theorem inside_condition {t : S} (a b : C.Point q s) (z : C.Point q t) :
    let _ := U.ownerOrder;
    (component C q h o hf hh U).SameSide t z.val a.val b.val →
      SafeSliceAnchorApplication.Condition C q h o hf hh U a b z := by
  let _ := U.ownerOrder
  let _ := U.dense
  let _ := U.noMin
  let K := SafeSliceRank.top C q h o hf hh
  let p := SafeSliceRank.base C q o hf
  let act := nativeAct C q K p U
  let base := nativeBase C q K p U
  change (localOrder C q act base hh p).SameSide t z.val a.val b.val → _
  intro hs
  have hc := anchor_condition C q act base hh p a b z hs
  have hv (x : C.Point q s) : sliceValue C q act base s x = OpenCut.principal (topValue K p x) := by
    rw [← value_of_slice C q act base x]
    exact native_reference_value C q K p U hh hn hno ht x
  rw [hv a,hv b] at hc
  unfold SafeSliceAnchorApplication.Condition
  dsimp only
  rw [value_of_class (show (FullCut (X := C.Point q) s).r p a from trivial),
      value_of_class (show (FullCut (X := C.Point q) s).r p b from trivial)]
  exact hc

variable (D : Data h o)

/-- Every mixed-component pair passing SameSide has one common ambient
    open direction, provided the actual outside-parent states are open. -/
theorem common_end
    (outside : ∀ t (a : X s) (z : X t), F.r o a → C.value t z ≠ some q →
      HasEnd D (A.colour s t a z) z true) :
    let _ := U.ownerOrder;
    ∀ t (a b : X s) (z : X t),
      (component C q h o hf hh U).Domain s a → (component C q h o hf hh U).Domain s b →
      (component C q h o hf hh U).SameSide t z a b →
      ∃ up : Bool, HasEnd D (A.colour s t a z) z up ∧ HasEnd D (A.colour s t b z) z up := by
  let _ := U.ownerOrder
  change ∀ t (a b : X s) (z : X t), _
  intro t a b z ha hb hs
  have ha' := (reference_domain C q h o hf hh U a).mp ha
  have hb' := (reference_domain C q h o hf hh U b).mp hb
  by_cases hz : C.value t z = some q
  · let a' : C.Point q s := ⟨a,(hf a).mpr ha'⟩
    let b' : C.Point q s := ⟨b,(hf b).mpr hb'⟩
    let z' : C.Point q t := ⟨z,hz⟩
    exact SafeSliceAnchorApplication.inside C q h o hf hh hn hno D ht U a' b' z'
      (inside_condition C q h o hf hh U hn hno ht a' b' z' hs)
  · exact ⟨true,outside t a z ha' hz,outside t b z hb' hz⟩

/-- An ambient common-end-safe colour works in the mixed component,
    after taking its converse if the selected reference is reversed. -/
theorem menu_of_common
    (outside : ∀ t (a : X s) (z : X t), F.r o a → C.value t z ≠ some q →
      HasEnd D (A.colour s t a z) z true)
    (d : A.Colour s s) (hd : RankColour E F d)
    (hm : ∀ t (z : X t) (a b : X s) (up : Bool),
      HasEnd D (A.colour s t a z) z up → HasEnd D (A.colour s t b z) z up →
      Triangle A t s s (A.colour t s z a) d (A.colour t s z b) ∧
      Triangle A t s s (A.colour t s z a) (A.converse s s d) (A.colour t s z b)) :
    let _ := U.ownerOrder;
    ∃ c : A.Colour s s, (c = d ∨ c = A.converse s s d) ∧
      (component C q h o hf hh U).Forward c ∧ (component C q h o hf hh U).SafeMenu c := by
  let _ := U.ownerOrder
  let K := SafeSliceRank.top C q h o hf hh
  let p := SafeSliceRank.base C q o hf
  let L := component C q h o hf hh U
  change ∃ c : A.Colour s s, (c = d ∨ c = A.converse s s d) ∧ L.Forward c ∧ L.SafeMenu c
  have menu : L.SafeMenu d := by
    intro t z a b ha hb hs
    obtain ⟨up,hp,hq⟩ := common_end C q h o hf hh U hn hno ht D outside t a b z ha hb hs
    exact hm t z a b up hp hq
  have hr := (SafeSliceRank.rank_iff C q h o hf hh d).mp hd
  have fwd (c : A.Colour s s) : L.Forward c ↔ U.Forward c :=
    native_forward C q K p U hh hn hno ht c
  by_cases hdir : U.Forward d
  · exact ⟨d,Or.inl rfl,(fwd d).mpr hdir,menu⟩
  · refine ⟨A.converse s s d,Or.inr rfl,(fwd _).mpr ((converse_forward U hr).mpr hdir),?_⟩
    intro t z a b ha hb hs
    have hc := menu t z a b ha hb hs
    obtain ⟨x,y,hxy,_,_⟩ := hd
    have htwice := DiagramGlue.converse_twice (show ∃ x y, A.colour s s x y = d from ⟨x,y,hxy⟩)
    exact ⟨hc.2,htwice.symm ▸ hc.1⟩

variable (floorE : AboveFloor A s E)
include floorE

/-- A safe colour for the actual mixed component. -/
theorem safe
    (outside : ∀ t (a : X s) (z : X t), F.r o a → C.value t z ≠ some q →
      HasEnd D (A.colour s t a z) z true) :
    let _ := U.ownerOrder;
    ∃ d : A.Colour s s, (component C q h o hf hh U).Forward d ∧ (component C q h o hf hh U).SafeMenu d := by
  let _ := U.ownerOrder
  change ∃ d : A.Colour s s, _
  obtain ⟨d,hd,hm⟩ := SafeCommonEnds.common_anchor D hn hh hno floorE
  obtain ⟨c,_,hc,hs⟩ := menu_of_common C q h o hf hh U hn hno ht D outside d (D.forward_rank hd) hm
  exact ⟨c,hc,hs⟩

end NspFormalization.SafeNativeMenu

namespace NspFormalization.SafeNativeMenu
open CutGeometry RankTransversal RankOrdered ReferenceRankPlacement ExteriorSpokeExtrema
open TopSlice TopCuts CutMapFactorization BinaryExtraction OrbitAvoidance CoordinateForest
open SafeSpokeGeometry OrderedRankActions RankSigns CutRigidity Cslib.Complexity
open OrderPlacement OrderPlacement.LocalOrder SafeComponentOrder
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y : Type y} (C : Chart A Y) (q : Y)
variable {s : S} {E F : Setoid (X s)} (h : Adjacent (A := A) E F) (o : X s)
variable (hf : ∀ x : X s, C.value s x = some q ↔ F.r o x)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (U : SafeSliceAnchorApplication.SliceData C q h o hf hh)
variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (ht : Hom.Transitive C.action)
variable (D : Data h o) (floorE : AboveFloor A s E)
include hn hno ht floorE

/-- The selected native component satisfies all geometric inputs of the
    existing finite gap placement theorem. -/
theorem placement_inputs
    (outside : ∀ t (a : X s) (z : X t), F.r o a → C.value t z ≠ some q →
      HasEnd D (A.colour s t a z) z true) :
    let _ := U.ownerOrder;
    let L := component C q h o hf hh U;
    Nonempty (L.FibreLink s) ∧ L.TriangleFreedom s ∧
      (∃ d : A.Colour s s, L.Forward d ∧ L.SafeMenu d) ∧
      ∀ a b, a < b → ∃ x, L.Domain s x ∧ a < L.value s x ∧ L.value s x < b := by
  let _ := U.ownerOrder
  let K := SafeSliceRank.top C q h o hf hh
  let p := SafeSliceRank.base C q o hf
  let L := component C q h o hf hh U
  change Nonempty (L.FibreLink s) ∧ L.TriangleFreedom s ∧
    (∃ d : A.Colour s s, L.Forward d ∧ L.SafeMenu d) ∧ _
  exact ⟨⟨fibreLink C q (nativeAct C q K p U) (nativeBase C q K p U) hh p⟩,
    native_triangleFreedom C q K p U hh hn hno ht,
    safe C q h o hf hh U hn hno ht D floorE outside,
    native_dense C q K p U hh hn hno ht⟩

/-- Simultaneous relative placement of an actual finite display, in any
    disjoint finite family of gaps of the selected mixed component. -/
theorem place_in_gaps {B I G : Type v} [Finite B] [Finite I] [Finite G] {J : S → Type v}
    (e : Assignment J X) (hJ : FiniteFamily J)
    (outside : ∀ t (a : X s) (z : X t), F.r o a → C.value t z ≠ some q →
      HasEnd D (A.colour s t a z) z true)
    (typ : I → S) (w : ∀ i, X (typ i)) (group : I → B) :
    let _ := U.ownerOrder;
    let L := component C q h o hf hh U;
    ∀ (pos : B → OpenCut (Owner (topAdjacent (SafeSliceRank.top C q h o hf hh)) (SafeSliceRank.base C q o hf)))
      (gap : B → G) (l r : G → OpenCut (Owner (topAdjacent (SafeSliceRank.top C q h o hf hh)) (SafeSliceRank.base C q o hf)))
      (lo hi : B → OpenCut (Owner (topAdjacent (SafeSliceRank.top C q h o hf hh)) (SafeSliceRank.base C q o hf))),
      (∀ i, L.Domain (typ i) (w i)) →
      (∀ i, L.value (typ i) (w i) = pos (group i)) → Function.Injective pos →
      (∀ i, l (gap i) < pos i ∧ pos i < r (gap i)) →
      (∀ i, l (gap i) ≤ lo i ∧ lo i < hi i ∧ hi i ≤ r (gap i)) →
      (∀ i j, gap i = gap j → pos i < pos j → hi i ≤ lo j) →
      (∀ k j, k ≠ j → r k ≤ l j ∨ r j ≤ l k) →
      (∀ k t (x : J t), L.Domain t (e t x) → L.value t (e t x) ≤ l k ∨ r k ≤ L.value t (e t x)) →
      ∃ a : Relabelling A, C.action.act a q = q ∧ (∀ t j, a.forward t (e t j) = e t j) ∧
        (∀ i, L.Domain (typ i) (a.forward (typ i) (w i)) ∧
          lo (group i) < L.value (typ i) (a.forward (typ i) (w i)) ∧
          L.value (typ i) (a.forward (typ i) (w i)) < hi (group i)) ∧
        (∀ i j, L.value (typ i) (a.forward (typ i) (w i)) < L.value (typ j) (a.forward (typ j) (w j)) ↔
          L.value (typ i) (w i) < L.value (typ j) (w j)) ∧
        (∀ i j, L.value (typ i) (a.forward (typ i) (w i)) = L.value (typ j) (a.forward (typ j) (w j)) ↔
          L.value (typ i) (w i) = L.value (typ j) (w j)) := by
  let _ := U.ownerOrder
  let _ := U.dense
  let _ := U.noMin
  dsimp only
  intro pos gap l r lo hi hw hv hinj hp hi' hord hdisj hg
  obtain ⟨⟨link⟩,htri,⟨d,hd,hm⟩,hdense⟩ := placement_inputs C q h o hf hh U hn hno ht D floorE outside
  let L := component C q h o hf hh U
  by_cases hI : Nonempty I
  · obtain ⟨a,ha,hmove⟩ := L.place_in_gaps e hJ link hn hh htri d hd hm hdense
      typ w group pos hw hv hinj gap l r lo hi hp hi' hord hdisj hg
    obtain ⟨i⟩ := hI
    let K := SafeSliceRank.top C q h o hf hh
    let p := SafeSliceRank.base C q o hf
    let act := nativeAct C q K p U
    let base := nativeBase C q K p U
    have inside (t : S) (x : X t) (hx : L.Domain t x) : C.value t x = some q :=
      ((local_domain C q act base hh p t x).mp hx).1
    have hparent := C.equivariant a (typ i) (w i)
    rw [inside _ _ (hw i),inside _ _ (hmove i).1] at hparent
    have hfix : C.action.act a q = q := (Option.some.inj hparent).symm
    have hlt (i j : I) : L.value (typ i) (a.forward (typ i) (w i)) < L.value (typ j) (a.forward (typ j) (w j)) ↔
        L.value (typ i) (w i) < L.value (typ j) (w j) := by
      rw [L.reads _ _ _ _ (hmove i).1 (hmove j).1,a.preserves,L.reads _ _ _ _ (hw i) (hw j)]
    refine ⟨a,hfix,ha,hmove,hlt,fun i j => ?_⟩
    exact ⟨fun he => le_antisymm (le_of_not_gt (fun h => (ne_of_lt ((hlt j i).mpr h)) he.symm))
      (le_of_not_gt (fun h => (ne_of_lt ((hlt i j).mpr h)) he)),
      fun he => le_antisymm (le_of_not_gt (fun h => (ne_of_lt ((hlt j i).mp h)) he.symm))
      (le_of_not_gt (fun h => (ne_of_lt ((hlt i j).mp h)) he))⟩
  · refine ⟨1,C.action.one_act q,fun _ _ => rfl,fun i => (hI ⟨i⟩).elim,
      fun i _ => (hI ⟨i⟩).elim,fun i _ => (hI ⟨i⟩).elim⟩

end NspFormalization.SafeNativeMenu

namespace NspFormalization.SafeNativeMenu
open CutGeometry RankTransversal RankOrdered ReferenceRankPlacement ExteriorSpokeExtrema
open TopSlice TopCuts CutMapFactorization BinaryExtraction OrbitAvoidance CoordinateForest
open SafeSpokeGeometry OrderedRankActions RankSigns CutRigidity Cslib.Complexity
open OrderPlacement OrderPlacement.LocalOrder SafeComponentOrder
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {E F : Setoid (X s)} (h : Adjacent (A := A) E F) (o : X s)
variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (D : Data h o) (floorE : AboveFloor A s E) (floorF : AboveFloor A s F)
include hn hh hno floorE floorF D

/-- All the exterior-state premises of the placement construction are
    theorems for the actual above-floor parent chart. -/
theorem parent_outside (t : S) (a : X s) (z : X t) (ha : F.r o a)
    (hz : (SafeParentChart.chart h.upper).value t z ≠ some (Quotient.mk F o)) :
    HasEnd D (A.colour s t a z) z true := by
  let : Infinite (Point h.upper o) := class_infinite hh hno h o floorE
  let : Infinite (X s) := Infinite.of_injective (fun x : Point h.upper o => x.val) Subtype.val_injective
  exact (SafeParentChart.outside_ends h.upper hn hh hno floorF D floorE ha hz).1

/-- For the actual parent chart the mixed component satisfies the exact
    placement interfaces, without any exterior-state hypothesis. -/
theorem parent_inputs
    (U : SafeSliceAnchorApplication.SliceData (SafeParentChart.chart h.upper) (Quotient.mk F o) h o
      (SafeSliceAnchorApplication.parentFibre h o hh hno floorF) hh) :
    let _ := U.ownerOrder;
    let L := component (SafeParentChart.chart h.upper) (Quotient.mk F o) h o
      (SafeSliceAnchorApplication.parentFibre h o hh hno floorF) hh U;
    Nonempty (L.FibreLink s) ∧ L.TriangleFreedom s ∧
      (∃ d : A.Colour s s, L.Forward d ∧ L.SafeMenu d) ∧
      ∀ a b, a < b → ∃ x, L.Domain s x ∧ a < L.value s x ∧ L.value s x < b :=
  placement_inputs (SafeParentChart.chart h.upper) (Quotient.mk F o) h o
    (SafeSliceAnchorApplication.parentFibre h o hh hno floorF) hh U hn hno
    (SafeParentChart.chart_transitive h.upper (full_edge_transitive hh)) D floorE
    (parent_outside h o hn hh hno D floorE floorF)

omit floorF in
/-- The root chart needs no exterior test because every real point has
    the unique root coordinate. -/
theorem root_inputs (hall : ∀ a b, F.r a b)
    (U : SafeSliceAnchorApplication.SliceData (SafeParentChart.rootChart A) () h o
      (SafeSliceAnchorApplication.rootFibre o hall) hh) :
    let _ := U.ownerOrder;
    let L := component (SafeParentChart.rootChart A) () h o
      (SafeSliceAnchorApplication.rootFibre o hall) hh U;
    Nonempty (L.FibreLink s) ∧ L.TriangleFreedom s ∧
      (∃ d : A.Colour s s, L.Forward d ∧ L.SafeMenu d) ∧
      ∀ a b, a < b → ∃ x, L.Domain s x ∧ a < L.value s x ∧ L.value s x < b :=
  placement_inputs (SafeParentChart.rootChart A) () h o
    (SafeSliceAnchorApplication.rootFibre o hall) hh U hn hno
    SafeParentChart.rootChart_transitive D floorE
    (fun _ _ _ _ hz => (hz rfl).elim)

/-- The same unordered pair of fine colours is safe in every actual
    parent and every orientation of its reference certificate. -/
theorem uniform_parent_menu :
    ∃ d : A.Colour s s, D.Forward d ∧ ∀ (u : X s)
      (U : SafeSliceAnchorApplication.SliceData (SafeParentChart.chart h.upper) (Quotient.mk F u) h u
        (SafeSliceAnchorApplication.parentFibre h u hh hno floorF) hh),
      let _ := U.ownerOrder;
      let L := component (SafeParentChart.chart h.upper) (Quotient.mk F u) h u
        (SafeSliceAnchorApplication.parentFibre h u hh hno floorF) hh U;
      ∃ c : A.Colour s s, (c = d ∨ c = A.converse s s d) ∧ L.Forward c ∧ L.SafeMenu c := by
  obtain ⟨d,hd,hm⟩ := SafeParentUniform.uniform_common_anchor D hh hn hno floorE
  refine ⟨d,hd,fun u U => ?_⟩
  have hr := D.forward_rank hd
  obtain ⟨W⟩ := ordered_rank hn hh hno h u floorE d hr (D.acyclic d hr)
  exact menu_of_common (SafeParentChart.chart h.upper) (Quotient.mk F u) h u
    (SafeSliceAnchorApplication.parentFibre h u hh hno floorF) hh U hn hno
    (SafeParentChart.chart_transitive h.upper (full_edge_transitive hh)) W
    (parent_outside h u hn hh hno W floorE floorF) d (D.forward_rank hd)
    (fun t z a b up hp hq => hm u W t z a b ⟨up,hp,hq⟩)

end NspFormalization.SafeNativeMenu
