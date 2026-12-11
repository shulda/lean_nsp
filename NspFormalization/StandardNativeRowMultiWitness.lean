import NspFormalization.StandardNativeRowEssentialSeed
import NspFormalization.HierarchicalLevelPlacement
import NspFormalization.StandardNativeRowFamily

namespace NspFormalization.StandardNativeRowMultiWitness
open OrderPlacement OrderPlacement.LocalOrder BinaryExtraction
open StandardNativeRowLexGrid StandardNativeRowInjectionRepair StandardNativeRowSectionDichotomy
open StandardNativeRowEssentialSeed SafeComponentIndependence SafeNativeRowCompiler
open HierarchicalPlacementMotion HierarchicalLevelPlacement

universe v a

section FiniteRank
variable {B : Type v} [LinearOrder B] [Finite B]

/-- Use a common finite axis for any two finite sets of represented values. -/
theorem exists_rank : ∃ k : Nat, ∀ m ≥ k, ∃ r : B → Fin m, StrictMono r := by
  classical
  let : Fintype B := Fintype.ofFinite B
  let below (b : B) := (Finset.univ : Finset B).filter (fun x => x < b)
  refine ⟨Fintype.card B + 1, fun m hm => ?_⟩
  let r (b : B) : Fin m := ⟨(below b).card, by
    have hb := Finset.card_le_card (Finset.filter_subset (fun x => x < b) (Finset.univ : Finset B))
    rw [Finset.card_univ] at hb
    change (below b).card ≤ Fintype.card B at hb
    omega⟩
  refine ⟨r,?_⟩
  intro b c h
  change (below b).card < (below c).card
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans (Finset.mem_filter.mp hx).2 h⟩
  · intro he
    have hb : b ∈ below c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [← he] at hb
    exact (lt_irrefl _) (Finset.mem_filter.mp hb).2

end FiniteRank

section Placement
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {J W : S → Type v} {e : Assignment J X} {Q : Type v} [LinearOrder Q]
variable (L : LocalOrder A e Q) (w : Assignment W X)
variable {m : Nat} (axis : Fin (m+m) → Q)

/-- All values in this actual chart, including other windows, are moved by
    one real automorphism, fixing every exterior point of the finite tuple. -/
structure AxisMove where
  rank : Block L w → Fin m
  ordered : StrictMono rank
  auto : Relabelling A
  exterior : ∀ s i, ¬ L.Domain s (w s i) → auto.forward s (w s i) = w s i
  interior : ∀ i : InChart L w, L.Domain i.val.1 (auto.forward i.val.1 (w i.val.1 i.val.2)) ∧
    axis (lowIndex (rank (group L w i))) < L.value i.val.1 (auto.forward i.val.1 (w i.val.1 i.val.2)) ∧
    L.value i.val.1 (auto.forward i.val.1 (w i.val.1 i.val.2)) < axis (highIndex (rank (group L w i)))

namespace AxisMove
variable {L w axis} (M : AxisMove L w axis)

def moved : Assignment W X := fun s i => M.auto.forward s (w s i)

theorem domain (s : S) (i : W s) : L.Domain s (M.moved s i) ↔ L.Domain s (w s i) := by
  constructor
  · intro h
    by_contra hn
    exact hn ((M.exterior s i hn) ▸ h)
  · intro h
    exact (M.interior ⟨⟨s,i⟩,h⟩).1

theorem read_lt (i j : InChart L w) :
    L.value i.val.1 (M.moved i.val.1 i.val.2) < L.value j.val.1 (M.moved j.val.1 j.val.2) ↔
    L.value i.val.1 (w i.val.1 i.val.2) < L.value j.val.1 (w j.val.1 j.val.2) := by
  rw [L.reads _ _ _ _ ((M.domain _ _).mpr i.property) ((M.domain _ _).mpr j.property),
    L.reads _ _ _ _ i.property j.property]
  change L.lessList _ _ (A.colour _ _ (M.auto.forward _ _) (M.auto.forward _ _)) ↔ _
  rw [M.auto.preserves]

theorem read_eq (i j : InChart L w) :
    L.value i.val.1 (M.moved i.val.1 i.val.2) = L.value j.val.1 (M.moved j.val.1 j.val.2) ↔
    L.value i.val.1 (w i.val.1 i.val.2) = L.value j.val.1 (w j.val.1 j.val.2) := by
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt (fun hlt => (ne_of_lt ((M.read_lt j i).mpr hlt)) h.symm))
      (le_of_not_gt (fun hlt => (ne_of_lt ((M.read_lt i j).mpr hlt)) h))
  · intro h
    exact le_antisymm (le_of_not_gt (fun hlt => (ne_of_lt ((M.read_lt j i).mp hlt)) h.symm))
      (le_of_not_gt (fun hlt => (ne_of_lt ((M.read_lt i j).mp hlt)) h))

theorem envelope (haxis : StrictMono axis) (i : InChart L w) :
    axis ⟨0,by have := (M.rank (group L w i)).isLt; omega⟩ ≤ L.value i.val.1 (M.moved i.val.1 i.val.2) ∧
    L.value i.val.1 (M.moved i.val.1 i.val.2) ≤ axis ⟨m+m-1,by have := (M.rank (group L w i)).isLt; omega⟩ := by
  have h := interval_envelope haxis (M.rank (group L w i))
  exact ⟨h.1.trans (M.interior i).2.1.le,(M.interior i).2.2.le.trans h.2⟩

end AxisMove

variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q] [Nonempty Q]
variable {geomRef : S} (P : Geometry L geomRef)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)

include P normal hom in
/-- Prescribed paired intervals on an axis can contain every old value
    of the finite chart. Full diagrams, not merely the chart signs, survive. -/
theorem place_axis (hW : FiniteFamily W) (haxis : StrictMono axis)
    (r : Block L w → Fin m) (hr : StrictMono r) : Nonempty (AxisMove L w axis) := by
  classical
  let E (s : S) := {i : W s // ¬ L.Domain s (w s i)}
  let frame : Assignment E X := fun s i => w s i.val
  let : Finite (Sigma W) := hW.to_finite
  let : Finite (Sigma E) := Finite.of_injective
    (fun i : Sigma E => (⟨i.1,i.2.val⟩ : Sigma W)) (by
      intro i j h
      cases i with | mk s i => cases j with | mk t j =>
        obtain ⟨rfl,h⟩ := Sigma.mk.inj_iff.mp h
        exact congrArg (Sigma.mk s) (Subtype.ext (eq_of_heq h)))
  let : Finite (Block L w) := finite_blocks L w hW
  let lo (b : Block L w) := axis (lowIndex (r b))
  let hi (b : Block L w) := axis (highIndex (r b))
  obtain ⟨a,ha,hmove⟩ := place_over_exterior L frame FiniteFamily.of_finite P.link normal hom
    P.triangles P.colour P.forward P.menu P.dense
    (fun i : InChart L w => i.val.1) (fun i => w i.val.1 i.val.2)
    (group L w) Subtype.val lo hi (fun i => i.property) (fun _ => rfl) Subtype.val_injective
    (fun b => interval_nonempty haxis (r b))
    (fun b c h => (interval_order haxis (hr h)).le)
    (fun _ i => i.property)
  exact ⟨⟨r,hr,a,fun s i h => ha s ⟨i,h⟩,hmove⟩⟩

end Placement
section GridPriority
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {J : S → Type v} {e : Assignment J X} {Q : Type v} [LinearOrder Q]
variable (L : LocalOrder A e Q) (ref : S)

/-- The order priority may be either coordinate of the original operation.
    Switch the operation, not the original witnesses. -/
def transpose (f : Binary L) : Binary L := f.mix (Binary.proj L 1) (Binary.proj L 0)

@[simp] theorem transpose_read (f : Binary L) (x y : RefValue L ref) :
    refOutput L (transpose L f).run ref x y = refOutput L f.run ref y x := by
  have h := Binary.act_mix f ref (Binary.proj L 1) (Binary.proj L 0) x y
  simp only [Binary.act_proj_one,Binary.act_proj_zero] at h
  exact congrArg Subtype.val h

/-- Select the priority axis and orient the ambient operation accordingly.
    Keep the injection certificate, also in the transposed case. -/
theorem orient_grid (f : Binary L) (hinj : Function.Injective
    (fun p : RefValue L ref × RefValue L ref => refOutput L f.run ref p.1 p.2))
    {n : Nat} (G : Grid (refOutput L f.run ref) n) :
    ∃ (g : Binary L) (a b : Fin n → RefValue L ref),
      Function.Injective (fun p : RefValue L ref × RefValue L ref => refOutput L g.run ref p.1 p.2) ∧
      StrictMono a ∧ StrictMono b ∧
      ∀ i j k l : Fin n, i < j → k < l → refOutput L g.run ref (a i) (b l) < refOutput L g.run ref (a j) (b k) := by
  cases h : G.priority with
  | true =>
    refine ⟨f,G.first,G.second,hinj,G.first_mono,G.second_mono,?_⟩
    intro i j k l hij hkl
    have ho := G.opposite i j k l hij hkl
    simpa only [h,ite_true] using ho
  | false =>
    refine ⟨transpose L f,G.second,G.first,?_,G.second_mono,G.first_mono,?_⟩
    · intro p q he
      have he' : (p.2,p.1) = (q.2,q.1) := hinj (by simpa only [transpose_read] using he)
      exact Prod.ext (congrArg Prod.snd he') (congrArg Prod.fst he')
    · intro i j k l hij hkl
      have ho := G.opposite k l i j hkl hij
      simpa only [h,Bool.false_eq_true,ite_false,transpose_read] using ho

end GridPriority

section Combine
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {J W : S → Type v} {e : Assignment J X} {Q : Type v} [LinearOrder Q]
variable (L : LocalOrder A e Q) (ref : S) (w d : Assignment W X)

/-- The selected common chart imposes only positive membership in both
    inputs, not an identical partition of the remaining variables. -/
abbrev Joint := {i : Sigma W // L.Domain i.1 (w i.1 i.2) ∧ L.Domain i.1 (d i.1 i.2)}

def read (z : Assignment W X) (i : Sigma W) : Q := L.value i.1 (z i.1 i.2)

def pairColour (A : Palette.{0,v,0} S X) (z : Assignment W X) (i j : Sigma W) : A.Colour i.1 j.1 :=
  A.colour i.1 j.1 (z i.1 i.2) (z j.1 j.2)

/-- A real reference representative is required only when breaking a tie.
    A strict comparison may join distinct dense images. -/
def OnImage (z : Assignment W X) (i : Sigma W) : Prop :=
  ∃ x : X ref, L.Domain ref x ∧ L.value ref x = read L z i

structure Combined (z : Assignment W X) : Prop where
  choice : ∀ i j : Sigma W, pairColour A z i j = pairColour A w i j ∨ pairColour A z i j = pairColour A d i j
  domain : ∀ i : Joint L w d, L.Domain i.val.1 (z i.val.1 i.val.2)
  first : ∀ i j : Joint L w d, read L w i.val < read L w j.val → read L z i.val < read L z j.val
  second : ∀ i j : Joint L w d, OnImage L ref w i.val → read L w i.val = read L w j.val →
    read L d i.val < read L d j.val → read L z i.val < read L z j.val
  tied : ∀ i j : Joint L w d, read L w i.val = read L w j.val → read L d i.val = read L d j.val →
    read L z i.val = read L z j.val

namespace Combined
variable {L ref w d} {z : Assignment W X} (C : Combined L ref w d z)
include C

/-- Both opposed strict signs follow by exchanging the endpoints. -/
theorem opposed (i j : Joint L w d) (hw : read L w i.val < read L w j.val)
    (hd : read L d j.val < read L d i.val) : pairColour A z i.val j.val = pairColour A w i.val j.val := by
  rcases C.choice i.val j.val with h | h
  · exact h
  · exfalso
    have hl := (L.reads _ _ _ _ (C.domain i) (C.domain j)).mp (C.first i j hw)
    change L.lessList _ _ (pairColour A z i.val j.val) at hl
    rw [h] at hl
    exact lt_asymm hd ((L.reads _ _ _ _ i.property.2 j.property.2).mpr hl)

theorem opposed_reverse (i j : Joint L w d) (hw : read L w j.val < read L w i.val)
    (hd : read L d i.val < read L d j.val) : pairColour A z i.val j.val = pairColour A w i.val j.val := by
  have h := C.opposed j i hw hd
  change A.colour _ _ (z j.val.1 j.val.2) (z i.val.1 i.val.2) =
    A.colour _ _ (w j.val.1 j.val.2) (w i.val.1 i.val.2) at h
  exact (A.colour_converse _ _ _ _).trans
    ((congrArg (A.converse j.val.1 i.val.1) h).trans (A.colour_converse _ _ _ _).symm)

/-- When breaking a first tie the second fine colour must be used. -/
theorem break_colour (i j : Joint L w d) (href : OnImage L ref w i.val)
    (hw : read L w i.val = read L w j.val) (hd : read L d i.val < read L d j.val) :
    pairColour A z i.val j.val = pairColour A d i.val j.val := by
  rcases C.choice i.val j.val with h | h
  · exfalso
    have hl := (L.reads _ _ _ _ (C.domain i) (C.domain j)).mp (C.second i j href hw hd)
    change L.lessList _ _ (pairColour A z i.val j.val) at hl
    rw [h] at hl
    exact (ne_of_lt ((L.reads _ _ _ _ i.property.1 j.property.1).mpr hl)) hw
  · exact h

end Combined

variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q] [Nonempty Q]
variable {geomRef : S} (D : DomainReader L) (P : Geometry L geomRef)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)

omit [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q] [Nonempty Q] in
include D hom in
/-- If one value of a real sort has a representative in the chosen image,
    every value of that sort in this fibre has such a representative. -/
theorem ref_of_tie {t : S} {x : X t} {a : X ref} (hx : L.Domain t x) (ha : L.Domain ref a)
    (he : L.value t x = L.value ref a) (y : X t) (hy : L.Domain t y) :
    ∃ b : RefValue L ref, L.value t y = b.val := by
  have ht := covers_of_tie L t D hom (t := ref) ⟨x,a,hx,ha,he⟩
  obtain ⟨u,hu,heu⟩ := ht ⟨L.value t y,y,hy,rfl⟩
  exact ⟨⟨L.value t y,u,hu,heu⟩,rfl⟩

include D P normal hom in
/-- A finite priority grid produces a genuine combined tuple, with no
    restriction on the other variables' membership in this component. -/
theorem combine_from_grid (hW : FiniteFamily W) (f : Binary L)
    (hinj : Function.Injective (fun p : RefValue L ref × RefValue L ref => refOutput L f.run ref p.1 p.2))
    {m : Nat} (a b : Fin (m+m) → RefValue L ref) (ha : StrictMono a) (hb : StrictMono b)
    (hcorner : ∀ i j k l : Fin (m+m), i < j → k < l →
      refOutput L f.run ref (a i) (b l) < refOutput L f.run ref (a j) (b k))
    (ra : Block L w → Fin m) (hra : StrictMono ra) (rb : Block L d → Fin m) (hrb : StrictMono rb) :
    ∃ z, Combined L ref w d z := by
  classical
  have ha' : StrictMono (fun i => (a i).val) := fun i j h => ha h
  have hb' : StrictMono (fun i => (b i).val) := fun i j h => hb h
  obtain ⟨U⟩ := place_axis L w (fun i => (a i).val) P normal hom hW ha' ra hra
  obtain ⟨V⟩ := place_axis L d (fun i => (b i).val) P normal hom hW hb' rb hrb
  let z : Assignment W X := fun s i => f.run s (two (U.moved s i) (V.moved s i))
  let ia (i : Joint L w d) : InChart L w := ⟨i.val,i.property.1⟩
  let ib (i : Joint L w d) : InChart L d := ⟨i.val,i.property.2⟩
  have du (i : Joint L w d) := (U.interior (ia i)).1
  have dv (i : Joint L w d) := (V.interior (ib i)).1
  refine ⟨z,⟨?_,fun i => f.closed _ _ _ (du i) (dv i),?_,?_,?_⟩⟩
  · intro i j
    have hc := output_choice f.preserves (U.moved i.1 i.2,U.moved j.1 j.2) (V.moved i.1 i.2,V.moved j.1 j.2)
    change A.colour i.1 j.1 (z i.1 i.2) (z j.1 j.2) =
      A.colour i.1 j.1 (U.moved i.1 i.2) (U.moved j.1 j.2) ∨
      A.colour i.1 j.1 (z i.1 i.2) (z j.1 j.2) = A.colour i.1 j.1 (V.moved i.1 i.2) (V.moved j.1 j.2) at hc
    simpa only [pairColour,AxisMove.moved,U.auto.preserves,V.auto.preserves] using hc
  · intro i j h
    have hr : U.rank (group L w (ia i)) < U.rank (group L w (ia j)) := U.ordered h
    have hi : highIndex (U.rank (group L w (ia i))) < lowIndex (U.rank (group L w (ia j))) := by
      change 2*(U.rank (group L w (ia i))).val+1 < 2*(U.rank (group L w (ia j))).val
      omega
    have hm : 0 < m := Nat.zero_lt_of_lt (U.rank (group L w (ia i))).isLt
    let lo : Fin (m+m) := ⟨0,by omega⟩
    let hi' : Fin (m+m) := ⟨m+m-1,by omega⟩
    have he : lo < hi' := by change 0 < m+m-1; omega
    exact corner_bound L f.run f.preserves f.closed (du i) (dv i) (du j) (dv j)
      (a (highIndex (U.rank (group L w (ia i))))) (a (lowIndex (U.rank (group L w (ia j))))) (b lo) (b hi')
      (U.interior (ia i)).2.2.le (V.envelope hb' (ib i)).2 (U.interior (ia j)).2.1.le
      (V.envelope hb' (ib j)).1 (hcorner _ _ _ _ hi he)
  · intro i j href hw hd
    obtain ⟨x,hx,hxv⟩ := href
    obtain ⟨u,hu⟩ := ref_of_tie L ref D hom i.property.1 hx hxv.symm (U.moved i.val.1 i.val.2) (du i)
    obtain ⟨v,hv⟩ := ref_of_tie L ref D hom i.property.1 hx hxv.symm (V.moved i.val.1 i.val.2) (dv i)
    obtain ⟨r,hr⟩ := ref_of_tie L ref D hom j.property.1 hx (hw.symm.trans hxv.symm)
      (V.moved j.val.1 j.val.2) (dv j)
    have he := (U.read_eq (ia i) (ia j)).mpr hw
    have hlt := (V.read_lt (ib i) (ib j)).mpr hd
    exact break_tie L f.run f.preserves f.closed (du i) (dv i) (du j) (dv j) u v r hu
      (he.symm.trans hu) hv hr (by change v.val < r.val; rw [← hv,← hr]; exact hlt) hinj
  · intro i j h h'
    exact StandardNativeRowLexGrid.read_eq L f.run f.preserves f.closed (du i) (dv i) (du j) (dv j)
      ((U.read_eq (ia i) (ia j)).mpr h) ((V.read_eq (ib i) (ib j)).mpr h')

variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)] [∀ t r, Finite (A.Colour t r)]
variable (nonhard : ¬ Cslib.Complexity.NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include D P normal hom nonhard in
/-- Actual multicolour witness combination, from nonhardness and the
    existing safe geometry. The finite placement uses a grid big enough
    for every value in the common chart, so no additional windows need
    to be assumed movable. -/
theorem combine_of_nonhard (hJ : FiniteFamily J) (hW : FiniteFamily W)
    (inh : ∃ x, L.Domain ref x) (multi : Multicolour L ref) : ∃ z, Combined L ref w d z := by
  let : Finite (Block L w) := finite_blocks L w hW
  let : Finite (Block L d) := finite_blocks L d hW
  obtain ⟨m₁,h₁⟩ := exists_rank (B := Block L w)
  obtain ⟨m₂,h₂⟩ := exists_rank (B := Block L d)
  let m := max m₁ m₂
  obtain ⟨ra,hra⟩ := h₁ m (le_max_left _ _)
  obtain ⟨rb,hrb⟩ := h₂ m (le_max_right _ _)
  obtain ⟨f,hinj⟩ := multicolour_injection L ref D P normal hom nonhard hJ inh multi
  have hi : Function.Injective (fun p : RefValue L ref × RefValue L ref => refOutput L f.run ref p.1 p.2) :=
    fun _ _ he => hinj (Subtype.ext he)
  obtain ⟨G⟩ := ref_grid L f.run ref (image_dense L ref P normal hom inh) hi (m+m)
  obtain ⟨g,a,b,hg,ha,hb,hcorner⟩ := orient_grid L ref f hi G
  exact combine_from_grid L ref w d D P normal hom hW g hg a b ha hb hcorner ra hra rb hrb

end Combine

section NativeLists
open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardParentQueries (Values Holds All)
open StandardNativeRowSemantics StandardNativeRowReadout
open StandardNativeRowFamily (Base)
open StandardNativeRowCompleteness (reassemble reassemble_on)
open StandardNativeStarRowCompleteness (SpokeLists)
open StandardIndexedCertificate (left_mem right_mem varOf)
open HierarchicalProjectionReadout Cslib.Complexity
open Cslib.Logic.PL hiding occurrences
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable (I : Packet A) (w d z : Values X)

/-- Read conservative choice on the actual literal names. -/
def ChoiceOn : Prop := ∀ i ∈ occurrences I, ∀ j ∈ occurrences I,
  A.colour i.1 j.1 (z i.1 i.2) (z j.1 j.2) = A.colour i.1 j.1 (w i.1 i.2) (w j.1 j.2) ∨
  A.colour i.1 j.1 (z i.1 i.2) (z j.1 j.2) = A.colour i.1 j.1 (d i.1 i.2) (d j.1 j.2)

theorem holds_choice (C : ChoiceOn I w d z) (c : InConstraint A) (hc : c ∈ I.1 ++ I.2)
    (hw : Holds w c) (hd : Holds d c) : Holds z c := by
  rcases c with ⟨rel,names⟩
  cases rel with
  | inl s =>
    rcases names with _ | ⟨a,_ | ⟨b,bs⟩⟩ <;> simp [Holds] at hw ⊢
  | inr rel =>
    obtain ⟨s,t,L⟩ := rel
    rcases names with _ | ⟨a,_ | ⟨b,_ | ⟨x,xs⟩⟩⟩
    · simp [Holds] at hw
    · simp [Holds] at hw
    · change L (A.colour s t (w s a) (w t b)) = true at hw
      change L (A.colour s t (d s a) (d t b)) = true at hd
      change L (A.colour s t (z s a) (z t b)) = true
      rcases C (s,a) (left_mem hc) (t,b) (right_mem hc) with h | h
      · rw [h]; exact hw
      · rw [h]; exact hd
    · simp [Holds] at hw

theorem spokes_choice (C : ChoiceOn I w d z) (i x y : Nat)
    (hw : SpokeLists I i x y w) (hd : SpokeLists I i x y d) : SpokeLists I i x y z := by
  intro c hc hs
  exact holds_choice I w d z C c (List.mem_append_left _ hc) (hw c hc hs) (hd c hc hs)

variable [Finite S] [DecidableEq S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A))

/-- All base lists, the previous mask and literal child ties are preserved
    by conservative choice on the actual finite packet. -/
theorem base_of_choice (C : ChoiceOn I w d z) (hw : Base H p ls I w) (hd : Base H p ls I d) :
    Base H p ls I z := by
  refine ⟨?_,?_,?_,?_⟩
  · intro k a ha b hb heq hchild hstrict
    rcases C a ha b hb with h | h
    · exact hw.1 k a ha b hb heq hchild ((H.strict_fine h).mp hstrict)
    · exact hd.1 k a ha b hb heq hchild ((H.strict_fine h).mp hstrict)
  · intro a ha b hb
    rcases C a ha b hb with h | h
    · rw [h]; exact hw.2.1 a ha b hb
    · rw [h]; exact hd.2.1 a ha b hb
  · intro c hc
    rcases hw.2.2.1 c hc with ho | h
    · exact Or.inl ho
    · rcases hd.2.2.1 c hc with ho | h'
      · exact Or.inl ho
      · exact Or.inr (holds_choice I w d z C c (List.mem_append_left _ hc) h h')
  · intro c hc
    exact holds_choice I w d z C c (List.mem_append_right _ hc) (hw.2.2.2 c hc) (hd.2.2.2 c hc)

omit [Finite S] [DecidableEq S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)] in
theorem literal_choice {J : S → Type v} {e : Assignment J X} {Q : Type v} [LinearOrder Q]
    (L : LocalOrder A e Q) (ref : S) (u : Assignment (RowVar I) X)
    (C : Combined L ref (values I w) (values I d) u) : ChoiceOn I w d (reassemble I w u) := by
  intro i hi j hj
  let a := varOf (I.1 ++ I.2) i.1 i.2 hi
  let b := varOf (I.1 ++ I.2) j.1 j.2 hj
  have ha := reassemble_on I w u i.1 a
  have hb := reassemble_on I w u j.1 b
  change reassemble I w u i.1 i.2 = u i.1 a at ha
  change reassemble I w u j.1 j.2 = u j.1 b at hb
  rw [ha,hb]
  exact C.choice ⟨i.1,a⟩ ⟨j.1,b⟩

end NativeLists

end NspFormalization.StandardNativeRowMultiWitness
