import NspFormalization.SafeSliceRank

namespace NspFormalization.SafeSliceEndTransfer
open CutGeometry RankTransversal RankOrdered ReferenceRankPlacement ExteriorSpokeExtrema
open TopSlice TopCuts SafeSliceRank SafeSpokeGeometry CutMapFactorization BinaryExtraction
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y : Type y} (C : Chart A Y) (q : Y)
variable {s : S} {E F : Setoid (X s)} (h : Adjacent (A := A) E F) (o : X s)
variable (hf : ∀ x : X s, C.value s x = some q ↔ F.r o x)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (D : Data h o)
variable (U : Data (topAdjacent (top C q h o hf hh)) (base C q o hf))

/-- With equal orientations an actual open slice fibre remains open in
    the very same direction in its ambient named parent. -/
theorem transfer_mono {t : S} (z : C.Point q t) {p : A.Colour s t} {up : Bool}
    (hc : ∀ a b, @LT.lt _ U.ownerOrder.toLT (ownerEquiv C q h o hf hh a) (ownerEquiv C q h o hf hh b) ↔
      @LT.lt _ D.ownerOrder.toLT a b)
    (hp : HasEnd U p z up) : HasEnd D p z.val up := by
  intro k
  obtain ⟨x,hx,hlt⟩ := hp (ownerEquiv C q h o hf hh k)
  refine ⟨x.val,⟨(hf x.val).mp x.property,hx.2⟩,?_⟩
  have hv := ownerEquiv_value C q h o hf hh x
  cases up
  · change @LT.lt _ D.ownerOrder.toLT (value h o x.val) k
    apply (hc _ _).mp
    rw [hv]
    exact hlt
  · change @LT.lt _ D.ownerOrder.toLT k (value h o x.val)
    apply (hc _ _).mp
    rw [hv]
    exact hlt

/-- The antitone owner identification reverses the selected open end. -/
theorem transfer_anti {t : S} (z : C.Point q t) {p : A.Colour s t} {up : Bool}
    (hc : ∀ a b, @LT.lt _ U.ownerOrder.toLT (ownerEquiv C q h o hf hh a) (ownerEquiv C q h o hf hh b) ↔
      @LT.lt _ D.ownerOrder.toLT b a)
    (hp : HasEnd U p z up) : HasEnd D p z.val (!up) := by
  intro k
  obtain ⟨x,hx,hlt⟩ := hp (ownerEquiv C q h o hf hh k)
  refine ⟨x.val,⟨(hf x.val).mp x.property,hx.2⟩,?_⟩
  have hv := ownerEquiv_value C q h o hf hh x
  cases up
  · change @LT.lt _ D.ownerOrder.toLT k (value h o x.val)
    apply (hc _ _).mp
    rw [hv]
    exact hlt
  · change @LT.lt _ D.ownerOrder.toLT (value h o x.val) k
    apply (hc _ _).mp
    rw [hv]
    exact hlt

/-- The single comparison of the two owner orders is shared by the two
    states; there is no independent choice of orientation for each spoke. -/
theorem transfer_common {t : S} (z : C.Point q t) {p r : A.Colour s t} {up : Bool}
    (hp : HasEnd U p z up) (hr : HasEnd U r z up) :
    ∃ dir : Bool, HasEnd D p z.val dir ∧ HasEnd D r z.val dir := by
  rcases order_compare C q h o hf hh D U with hm | ha
  · exact ⟨up,transfer_mono C q h o hf hh D U z hm hp,transfer_mono C q h o hf hh D U z hm hr⟩
  · exact ⟨!up,transfer_anti C q h o hf hh D U z ha hp,transfer_anti C q h o hf hh D U z ha hr⟩

end NspFormalization.SafeSliceEndTransfer
