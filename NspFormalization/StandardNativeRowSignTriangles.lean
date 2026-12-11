import NspFormalization.StandardNativeRowDisplayAlign

namespace NspFormalization.StandardNativeRowSignTriangles
open OrderPlacement OrderPlacement.LocalOrder SafeNativeRowCompiler SafeComponentIndependence
open StandardNativeRowSectionDichotomy StandardNativeRowLexGrid StandardNativeRowMultiWitness
open SafeNativeRowPlacement BinaryExtraction ComponentRepair DiagramGlue

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {J W : S → Type v} {e : Assignment J X} {Q : Type v} [LinearOrder Q]
variable (L : LocalOrder A e Q) (ref : S)

/-- No two realized forward colours on types covering the chosen image. -/
theorem unique_forward (hn : ¬ Multicolour L ref) {s t : S}
    (hs : CoversReference L ref s) (ht : CoversReference L ref t)
    {p q : A.Colour s t} (hp : L.MixedForward s t p) (hq : L.MixedForward s t q) : p = q := by
  by_contra h
  exact hn ⟨s,t,hs,ht,p,q,h,hp,hq⟩

section Geometry
variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q]
variable {geomRef : S} (D : DomainReader L) (P : Geometry L geomRef)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
include P normal hom

/-- Over an exterior point move just one real vertex, keeping its exact spoke. -/
theorem exterior_point {s r : S} (x : X s) (z : X r) (hx : L.Domain s x)
    (hz : ¬ L.Domain r z) (lo hi : Q) (hlt : lo < hi) :
    ∃ y : X s, L.Domain s y ∧ lo < L.value s y ∧ L.value s y < hi ∧
      A.colour s r y z = A.colour s r x z := by
  obtain ⟨a,ha,hm⟩ := move_block L geomRef P normal hom (unaryAssignment z) (refSlot_finite r)
    (fun _ : PUnit.{v+1} => s) (fun _ => x) (L.value s x) lo hi hlt (fun _ => hx) (fun _ => rfl)
    (Or.inl (by rintro t ⟨⟨he⟩⟩; subst t; exact hz))
  have hfix : a.forward r z = z := ha r ⟨⟨rfl⟩⟩
  refine ⟨a.forward s x,(hm PUnit.unit).1,(hm PUnit.unit).2.1,(hm PUnit.unit).2.2,?_⟩
  calc
    A.colour s r (a.forward s x) z = A.colour s r (a.forward s x) (a.forward r z) := congrArg (A.colour s r (a.forward s x)) hfix.symm
    _ = A.colour s r x z := a.preserves _ _ _ _

/-- Both exterior spokes of a tied pair are compatible with its unique
    strict forward colour. The two vertices can move independently. -/
theorem exterior_split (hn : ¬ Multicolour L ref) {s t r : S}
    (hs : CoversReference L ref s) (ht : CoversReference L ref t)
    {p : A.Colour s t} (hp : L.MixedForward s t p)
    (x : X s) (y : X t) (z : X r) (hx : L.Domain s x) (hy : L.Domain t y)
    (hz : ¬ L.Domain r z) :
    Triangle A s t r p (A.colour t r y z) (A.colour s r x z) := by
  obtain ⟨b,hb⟩ := exists_gt (L.value s x)
  obtain ⟨c,hc⟩ := exists_gt b
  obtain ⟨u,hu,_,hub,huz⟩ := exterior_point L P normal hom x z hx hz _ b hb
  obtain ⟨v,hv,hbv,_,hvz⟩ := exterior_point L P normal hom y z hy hz b c hc
  exact ⟨u,v,z,unique_forward L ref hn hs ht ⟨u,v,hu,hv,hub.trans hbv,rfl⟩ hp,hvz,huz⟩

/-- Every value of a participating sort tied to the reference image lies
    in that image; in particular each covering sort has points in both rays. -/
theorem above_cover (inh : ∃ x, L.Domain ref x) {t : S} (ht : CoversReference L ref t) (q : Q) :
    ∃ y : X t, L.Domain t y ∧ q < L.value t y := by
  obtain ⟨r,hr⟩ := exists_gt q
  obtain ⟨x,hx,hqx,_⟩ := image_dense L ref P normal hom inh q r hr
  obtain ⟨y,hy,he⟩ := ht ⟨L.value ref x,x,hx,rfl⟩
  exact ⟨y,hy,by rw [he]; exact hqx⟩

theorem below_cover (inh : ∃ x, L.Domain ref x) {t : S} (ht : CoversReference L ref t) (q : Q) :
    ∃ y : X t, L.Domain t y ∧ L.value t y < q := by
  obtain ⟨r,hr⟩ := exists_lt q
  obtain ⟨x,hx,_,hxq⟩ := image_dense L ref P normal hom inh r q hr
  obtain ⟨y,hy,he⟩ := ht ⟨L.value ref x,x,hx,rfl⟩
  exact ⟨y,hy,by rw [he]; exact hxq⟩

/-- Keep the entire old tied edge and choose an actual third point above it.
    Both desired strict spokes are then forced by the single-colour test. -/
theorem tied_below (hn : ¬ Multicolour L ref) (inh : ∃ x, L.Domain ref x)
    {s t r : S} (hs : CoversReference L ref s) (ht : CoversReference L ref t)
    (hr : CoversReference L ref r) (x : X s) (y : X t)
    (hx : L.Domain s x) (hy : L.Domain t y) (he : L.value s x = L.value t y)
    {p : A.Colour t r} {q : A.Colour s r}
    (hp : L.MixedForward t r p) (hq : L.MixedForward s r q) :
    Triangle A s t r (A.colour s t x y) p q := by
  obtain ⟨z,hz,hlt⟩ := above_cover L ref P normal hom inh hr (L.value t y)
  exact ⟨x,y,z,rfl,unique_forward L ref hn ht hr ⟨y,z,hy,hz,hlt,rfl⟩ hp,
    unique_forward L ref hn hs hr ⟨x,z,hx,hz,by rw [he]; exact hlt,rfl⟩ hq⟩

/-- Symmetric case: the new strict point lies below the retained tied edge. -/
theorem tied_above (hn : ¬ Multicolour L ref) (inh : ∃ x, L.Domain ref x)
    {s t r : S} (hs : CoversReference L ref s) (ht : CoversReference L ref t)
    (hr : CoversReference L ref r) (y : X t) (z : X r)
    (hy : L.Domain t y) (hz : L.Domain r z) (he : L.value t y = L.value r z)
    {p : A.Colour s t} {q : A.Colour s r}
    (hp : L.MixedForward s t p) (hq : L.MixedForward s r q) :
    Triangle A s t r p (A.colour t r y z) q := by
  obtain ⟨x,hx,hlt⟩ := below_cover L ref P normal hom inh hs (L.value t y)
  exact ⟨x,y,z,unique_forward L ref hn hs ht ⟨x,y,hx,hy,hlt,rfl⟩ hp,rfl,
    unique_forward L ref hn hs hr ⟨x,z,hx,hz,by rw [← he]; exact hlt,rfl⟩ hq⟩

end Geometry

section Edit
variable (w d : Assignment W X) (sel : Sigma W → Prop)

/-- The selected part is saturated under first-witness child equality;
    only its members need to belong to the common chart in the second witness. -/
structure Selected : Prop where
  first : ∀ i, sel i → L.Domain i.1 (w i.1 i.2)
  second : ∀ i, sel i → L.Domain i.1 (d i.1 i.2)
  covers : ∀ i, sel i → CoversReference L ref i.1
  saturated : ∀ i j, sel i → L.Domain j.1 (w j.1 j.2) → read L w i = read L w j → sel j

/-- Edit only a first tie within the selected part if the second comparison is strict. -/
def changed (i j : Sigma W) : Prop :=
  sel i ∧ sel j ∧ read L w i = read L w j ∧ read L d i ≠ read L d j

theorem changed_symm (i j : Sigma W) : changed L w d sel i j ↔ changed L w d sel j i := by
  unfold changed
  exact ⟨fun ⟨hi,hj,he,hn⟩ => ⟨hj,hi,he.symm,Ne.symm hn⟩,
    fun ⟨hj,hi,he,hn⟩ => ⟨hi,hj,he.symm,Ne.symm hn⟩⟩

noncomputable def edit (i j : Sigma W) : A.Colour i.1 j.1 := by
  classical
  exact if changed L w d sel i j then pairColour A d i j else pairColour A w i j

theorem edit_new (i j : Sigma W) (h : changed L w d sel i j) :
    edit L w d sel i j = pairColour A d i j := by simp [edit,h]

theorem edit_old (i j : Sigma W) (h : ¬ changed L w d sel i j) :
    edit L w d sel i j = pairColour A w i j := by simp [edit,h]

theorem edit_choice (i j : Sigma W) : edit L w d sel i j = pairColour A w i j ∨
    edit L w d sel i j = pairColour A d i j := by
  classical
  by_cases h : changed L w d sel i j
  · exact Or.inr (edit_new L w d sel i j h)
  · exact Or.inl (edit_old L w d sel i j h)

theorem edit_converse (i j : Sigma W) : edit L w d sel j i = A.converse i.1 j.1 (edit L w d sel i j) := by
  classical
  by_cases h : changed L w d sel i j
  · rw [edit_new L w d sel i j h,edit_new L w d sel j i ((changed_symm L w d sel i j).mp h)]
    exact A.colour_converse _ _ _ _
  · rw [edit_old L w d sel i j h,edit_old L w d sel j i (fun h' => h ((changed_symm L w d sel i j).mpr h'))]
    exact A.colour_converse _ _ _ _

def EditTriangle (i j k : Sigma W) : Prop := Triangle A i.1 j.1 k.1
  (edit L w d sel i j) (edit L w d sel j k) (edit L w d sel i k)

theorem edit_swap12 {i j k : Sigma W} (h : EditTriangle L w d sel i j k) : EditTriangle L w d sel j i k := by
  unfold EditTriangle at *
  rw [edit_converse L w d sel i j]
  exact h.swap12

theorem edit_swap23 {i j k : Sigma W} (h : EditTriangle L w d sel i j k) : EditTriangle L w d sel i k j := by
  unfold EditTriangle at *
  rw [edit_converse L w d sel j k]
  exact h.swap23

variable (H : Selected L ref w d sel)
include H in
theorem new_forward (i j : Sigma W) (h : changed L w d sel i j) (hlt : read L d i < read L d j) :
    L.MixedForward i.1 j.1 (edit L w d sel i j) := by
  rw [edit_new L w d sel i j h]
  exact ⟨d i.1 i.2,d j.1 j.2,H.second i h.1,H.second j h.2.1,hlt,rfl⟩

theorem old_forward (i j : Sigma W) (hi : L.Domain i.1 (w i.1 i.2)) (hj : L.Domain j.1 (w j.1 j.2))
    (hlt : read L w i < read L w j) : L.MixedForward i.1 j.1 (edit L w d sel i j) := by
  rw [edit_old L w d sel i j (fun h => (ne_of_lt hlt) h.2.2.1)]
  exact ⟨w i.1 i.2,w j.1 j.2,hi,hj,hlt,rfl⟩

variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q]
variable {geomRef : S} (P : Geometry L geomRef)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)

include H P normal hom in
/-- Check the changed triangle by using the actual first tie and the second
    direction. A third point can be exterior, strictly separated in the
    old chart, or in the same old tie class. -/
theorem changed_triangle (hn : ¬ Multicolour L ref) (inh : ∃ x, L.Domain ref x)
    (free : Component.MixedFreedom (C := L)) (i j k : Sigma W)
    (h : changed L w d sel i j) (hlt : read L d i < read L d j) : EditTriangle L w d sel i j k := by
  have hi := H.first i h.1
  have hj := H.first j h.2.1
  have covi := H.covers i h.1
  have covj := H.covers j h.2.1
  have hf := new_forward L ref w d sel H i j h hlt
  by_cases hk : L.Domain k.1 (w k.1 k.2)
  · rcases lt_trichotomy (read L w j) (read L w k) with hjk | hjk | hkj
    · exact free _ _ _ _ _ _ hf (old_forward L w d sel j k hj hk hjk)
        (old_forward L w d sel i k hi hk (lt_of_eq_of_lt h.2.2.1 hjk))
    · have hik := h.2.2.1.trans hjk
      have sk := H.saturated i k h.1 hk hik
      have covk := H.covers k sk
      by_cases hdi : read L d i = read L d k
      · have hjk' : read L d k < read L d j := hdi ▸ hlt
        have hc : changed L w d sel k j := ⟨sk,h.2.1,hjk.symm,ne_of_lt hjk'⟩
        have htri : EditTriangle L w d sel i k j := by
          unfold EditTriangle
          rw [edit_old L w d sel i k (fun h => h.2.2.2 hdi)]
          exact tied_below L ref P normal hom hn inh covi covk covj (w i.1 i.2) (w k.1 k.2) hi hk hik
            (new_forward L ref w d sel H k j hc hjk') hf
        exact edit_swap23 L w d sel htri
      · by_cases hdj : read L d j = read L d k
        · have hik' : read L d i < read L d k := hdj ▸ hlt
          have hc : changed L w d sel i k := ⟨h.1,sk,hik,ne_of_lt hik'⟩
          unfold EditTriangle
          rw [edit_old L w d sel j k (fun h => h.2.2.2 hdj)]
          exact tied_above L ref P normal hom hn inh covi covj covk (w j.1 j.2) (w k.1 k.2) hj hk hjk hf
            (new_forward L ref w d sel H i k hc hik')
        · unfold EditTriangle
          rw [edit_new L w d sel i j h,edit_new L w d sel j k ⟨h.2.1,sk,hjk,hdj⟩,
            edit_new L w d sel i k ⟨h.1,sk,hik,hdi⟩]
          exact ⟨d i.1 i.2,d j.1 j.2,d k.1 k.2,rfl,rfl,rfl⟩
    · have hki : read L w k < read L w i := h.2.2.1 ▸ hkj
      have htri : EditTriangle L w d sel k i j := free _ _ _ _ _ _
        (old_forward L w d sel k i hk hi hki) hf (old_forward L w d sel k j hk hj hkj)
      exact edit_swap23 L w d sel (edit_swap12 L w d sel htri)
  · unfold EditTriangle
    rw [edit_old L w d sel j k (fun h => hk (H.first k h.2.1)),
      edit_old L w d sel i k (fun h => hk (H.first k h.2.1))]
    exact exterior_split L ref P normal hom hn covi covj hf (w i.1 i.2) (w j.1 j.2) (w k.1 k.2) hi hj hk

include H P normal hom in
theorem any_changed_triangle (hn : ¬ Multicolour L ref) (inh : ∃ x, L.Domain ref x)
    (free : Component.MixedFreedom (C := L)) (i j k : Sigma W) (h : changed L w d sel i j) :
    EditTriangle L w d sel i j k := by
  rcases lt_or_gt_of_ne h.2.2.2 with hl | hl
  · exact changed_triangle L ref w d sel H P normal hom hn inh free i j k h hl
  · exact edit_swap12 L w d sel (changed_triangle L ref w d sel H P normal hom hn inh free j i k
      ((changed_symm L w d sel i j).mp h) hl)

include H P normal hom in
theorem all_triangles (hn : ¬ Multicolour L ref) (inh : ∃ x, L.Domain ref x)
    (free : Component.MixedFreedom (C := L)) (i j k : Sigma W) : EditTriangle L w d sel i j k := by
  classical
  by_cases hij : changed L w d sel i j
  · exact any_changed_triangle L ref w d sel H P normal hom hn inh free i j k hij
  by_cases hjk : changed L w d sel j k
  · exact edit_swap12 L w d sel (edit_swap23 L w d sel
      (any_changed_triangle L ref w d sel H P normal hom hn inh free j k i hjk))
  by_cases hik : changed L w d sel i k
  · exact edit_swap23 L w d sel (any_changed_triangle L ref w d sel H P normal hom hn inh free i k j hik)
  unfold EditTriangle
  rw [edit_old L w d sel i j hij,edit_old L w d sel j k hjk,edit_old L w d sel i k hik]
  exact ⟨w i.1 i.2,w j.1 j.2,w k.1 k.2,rfl,rfl,rfl⟩

noncomputable def labels : Labels A W := fun s t x y => edit L w d sel ⟨s,x⟩ ⟨t,y⟩

include H P normal hom in
theorem edit_admissible (hn : ¬ Multicolour L ref) (inh : ∃ x, L.Domain ref x)
    (free : Component.MixedFreedom (C := L)) : Admissible A (labels L w d sel) where
  diagonal s x := (edit_old L w d sel ⟨s,x⟩ ⟨s,x⟩ (fun h => h.2.2.2 rfl)).trans
    ((A.identity_iff _ _ _).mpr rfl)
  converse s t x y := edit_converse L w d sel ⟨s,x⟩ ⟨t,y⟩
  triangles s t r x y z := all_triangles L ref w d sel H P normal hom hn inh free ⟨s,x⟩ ⟨t,y⟩ ⟨r,z⟩

include H P normal hom in
/-- Normality of the original model realizes the literal edited diagram,
    including repeated real points. -/
theorem realize_edit (hn : ¬ Multicolour L ref) (inh : ∃ x, L.Domain ref x)
    (free : Component.MixedFreedom (C := L)) (hW : FiniteFamily W) :
    ∃ z : Assignment W X, ∀ i j, pairColour A z i j = edit L w d sel i j := by
  let E := edit_admissible L ref w d sel H P normal hom hn inh free
  obtain ⟨z,hz⟩ := E.realize hW (normal E.Collapsed)
  exact ⟨z,fun i j => hz i.1 j.1 i.2 j.2⟩

variable [Finite S] [DecidableEq S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
variable (D : DomainReader L)
variable (nonhard : ¬ Cslib.Complexity.NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include H P normal hom D nonhard in
theorem realize_edit_of_nonhard (hn : ¬ Multicolour L ref) (inh : ∃ x, L.Domain ref x)
    (hJ : FiniteFamily J) (hW : FiniteFamily W) :
    ∃ z : Assignment W X, ∀ i j, pairColour A z i j = edit L w d sel i j :=
  realize_edit L ref w d sel H P normal hom hn inh
    (SafeBandProfiles.freedom_of_nonhard L D P normal hom nonhard hJ) hW

end Edit

section Windows
variable (w d : Assignment W X)
variable (D : DomainReader L) (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable {n : Nat} (key : Sigma W → Fin n) (c : Fin n)

include D hom in
/-- Actual disjoint windows give saturation of the selected reference image
    in the selected display. No window condition on the second witness is needed. -/
theorem selected_of_windows (win : StandardNativeDisplayWindows.Windows L key w)
    (hfirst : ∀ i, key i = c → L.Domain i.1 (w i.1 i.2))
    (hsecond : ∀ i, key i = c → L.Domain i.1 (d i.1 i.2)) :
    Selected L ref w d (fun i => key i = c ∧ OnImage L ref w i) where
  first i hi := hfirst i hi.1
  second i hi := hsecond i hi.1
  covers i hi := by
    obtain ⟨x,hx,he⟩ := hi.2
    exact covers_of_tie L ref D hom ⟨x,w i.1 i.2,hx,hfirst i hi.1,he⟩
  saturated i j hi hj he := by
    have hi' := hfirst i hi.1
    have hk : key j = key i := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · exact (ne_of_lt (win j i hj hi' h)) he.symm
      · exact (ne_of_lt (win i j hi' hj h)) he
    obtain ⟨x,hx,hxi⟩ := hi.2
    exact ⟨hk.trans hi.1,x,hx,hxi.trans he⟩

end Windows

end NspFormalization.StandardNativeRowSignTriangles
