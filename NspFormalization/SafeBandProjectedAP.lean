import NspFormalization.SafeBandGeometry

set_option maxHeartbeats 1500000

namespace NspFormalization.SafeBandProjectedAP
open TopSlice OrbitAvoidance CoordinateForest
open OrderPlacement OrderPlacement.LocalOrder SafeNativeRowCompiler
open SafeBandCharts SafeBandUniform SafeBandProfiles ExteriorProfiles
open ProfileNormalization SafeBandFamily SafeBandAlignmentFamily SafeBandCorrespondence
open SafeBandGeometry SafeComponentIndependence Cslib.Complexity BinaryExtraction

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- Move the naming frame and read every value through the inverse of
    the same genuine relabelling. -/
def movedFrame {J : S → Type v} (g : Assignment J X) (a : Relabelling A) :
    Assignment J X := fun s i => a.forward s (g s i)

theorem backward_colour (a : Relabelling A) (s t : S) (x : X s) (y : X t) :
    A.colour s t (a.backward s x) (a.backward t y) = A.colour s t x y := by
  rw [← a.preserves s t (a.backward s x) (a.backward t y),a.forward_backward,a.forward_backward]

section MoveChart
variable {J : S → Type v} {g : Assignment J X} {Q : Type v} [LinearOrder Q]
variable (L : LocalOrder A g Q) (a : Relabelling A)

theorem moved_domainList (s : S) (x : X s) :
    domainByLists A (movedFrame g a) s (fun t j => L.domainList t s j) x ↔
      L.Domain s (a.backward s x) := by
  have he (t : S) (j : J t) :
      A.colour t s (a.forward t (g t j)) x = A.colour t s (g t j) (a.backward s x) := by
    rw [← a.preserves t s (g t j) (a.backward s x),a.forward_backward]
  constructor <;> intro h t j
  · have h' := h t j
    change L.domainList t s j (A.colour t s (a.forward t (g t j)) x) at h'
    rwa [he t j] at h'
  · change L.domainList t s j (A.colour t s (a.forward t (g t j)) x)
    rw [he t j]
    exact h t j

def movedChart : LocalOrder A (movedFrame g a) Q where
  value s x := L.value s (a.backward s x)
  domainList := L.domainList
  lessList := L.lessList
  reads s t x y hx hy := by
    have h := L.reads s t _ _ ((moved_domainList L a s x).mp hx)
      ((moved_domainList L a t y).mp hy)
    rwa [backward_colour] at h

theorem moved_domain (s : S) (x : X s) :
    (movedChart L a).Domain s x ↔ L.Domain s (a.backward s x) :=
  moved_domainList L a s x

@[simp] theorem moved_forward_domain (s : S) (x : X s) :
    (movedChart L a).Domain s (a.forward s x) ↔ L.Domain s x := by
  rw [moved_domain,a.backward_forward]

@[simp] theorem moved_forward_value (s : S) (x : X s) :
    (movedChart L a).value s (a.forward s x) = L.value s x := by
  change L.value s (a.backward s (a.forward s x)) = _
  rw [a.backward_forward]

def movedReader (D : DomainReader L) : DomainReader (movedChart L a) where
  allowed := D.allowed
  reads s t x y hx := by
    rw [moved_domain,← backward_colour a s t x y]
    exact D.reads s t _ _ ((moved_domain L a s x).mp hx)

theorem moved_forward_iff {ref : S} (c : A.Colour ref ref) :
    (movedChart L a).Forward c ↔ L.Forward c := by
  constructor
  · rintro ⟨x,y,hx,hy,hlt,hc⟩
    exact ⟨a.backward ref x,a.backward ref y,(moved_domain L a ref x).mp hx,
      (moved_domain L a ref y).mp hy,hlt,(backward_colour a ref ref x y).trans hc⟩
  · rintro ⟨x,y,hx,hy,hlt,hc⟩
    refine ⟨a.forward ref x,a.forward ref y,(moved_forward_domain L a ref x).mpr hx,
      (moved_forward_domain L a ref y).mpr hy,?_,(a.preserves ref ref x y).trans hc⟩
    rwa [moved_forward_value,moved_forward_value]

theorem moved_sameSide {ref : S} (s : S) (z : X s) (x y : X ref) :
    (movedChart L a).SameSide s z x y ↔
      L.SameSide s (a.backward s z) (a.backward ref x) (a.backward ref y) := by
  unfold SameSide
  rw [moved_domain]
  rfl

/-- All the local geometry moves with its naming frame, with unchanged
    value order and forward palette. -/
def movedGeometry {ref : S} (G : Geometry L ref) : Geometry (movedChart L a) ref where
  link := {
    sameList := G.link.sameList
    reads := by
      intro s x y hy
      rw [moved_domain,← backward_colour a s ref x y]
      exact G.link.reads s _ _ ((moved_domain L a ref y).mp hy) }
  triangles := by
    intro p q d hp hq hd
    exact G.triangles p q d ((moved_forward_iff L a p).mp hp)
      ((moved_forward_iff L a q).mp hq) ((moved_forward_iff L a d).mp hd)
  colour := G.colour
  forward := (moved_forward_iff L a G.colour).mpr G.forward
  menu := by
    intro s z x y hx hy hs
    have h := G.menu s (a.backward s z) (a.backward ref x) (a.backward ref y)
      ((moved_domain L a ref x).mp hx) ((moved_domain L a ref y).mp hy)
      ((moved_sameSide L a s z x y).mp hs)
    rwa [backward_colour,backward_colour] at h
  dense := by
    intro l r h
    obtain ⟨x,hx,hl,hr⟩ := G.dense l r h
    refine ⟨a.forward ref x,(moved_forward_domain L a ref x).mpr hx,?_,?_⟩
    · rwa [moved_forward_value]
    · rwa [moved_forward_value]

end MoveChart

section Coherent
variable {Y T : Type v} {C : Chart A Y}
variable (H : Atlas C T) (q₀ : Y) (trans : Hom.Transitive C.action)
attribute [local instance] Atlas.order

noncomputable def toParent (q : Y) : Relabelling A :=
  Classical.choose (trans q₀ q)

theorem toParent_spec (q : Y) : C.action.act (toParent q₀ trans q) q₀ = q :=
  Classical.choose_spec (trans q₀ q)

noncomputable def chartAt (t : T) (q : Y) :
    LocalOrder A (movedFrame (H.anchor t q₀) (toParent q₀ trans q)) (H.Value t q₀) :=
  movedChart (H.chart t q₀) (toParent q₀ trans q)

/-- Reorient by transporting the entire chart, not by imposing a
    sign on an independently chosen owner order. The underlying real
    domain is exactly the original native domain. -/
theorem chartAt_domain (t : T) (q : Y) (s : S) (x : X s) :
    (chartAt H q₀ trans t q).Domain s x ↔ (H.chart t q).Domain s x := by
  let a := toParent q₀ trans q
  have hm := H.motion t q₀ q a (toParent_spec q₀ trans q)
  have he := hm.domain s (a.backward s x)
  rw [a.forward_backward] at he
  exact (moved_domain (H.chart t q₀) a s x).trans he.symm

theorem chartAt_distinct (t : T) (q : Y) {s u : S} {x : X s} {y : X u}
    (hx : (chartAt H q₀ trans t q).Domain s x)
    (hy : (chartAt H q₀ trans t q).Domain u y) :
    ((chartAt H q₀ trans t q).value s x ≠ (chartAt H q₀ trans t q).value u y) ↔
      ((H.chart t q).value s x ≠ (H.chart t q).value u y) := by
  let a := toParent q₀ trans q
  have hm := H.motion t q₀ q a (toParent_spec q₀ trans q)
  have he := hm.distinct s u (a.backward s x) (a.backward u y)
    ((moved_domain (H.chart t q₀) a s x).mp hx)
    ((moved_domain (H.chart t q₀) a u y).mp hy)
  rw [a.forward_backward,a.forward_backward] at he
  exact he.symm

theorem chartAt_move_domain (t : T) (q r : Y) (a : Relabelling A)
    (ha : C.action.act a q = r) (s : S) (x : X s) :
    (chartAt H q₀ trans t r).Domain s (a.forward s x) ↔
      (chartAt H q₀ trans t q).Domain s x := by
  rw [chartAt_domain,chartAt_domain]
  exact (H.motion t q r a ha).domain s x

/-- All the charts for a type use literally the same forward fine list.
    Consequently EVERY parent motion preserves the chosen band direction. -/
theorem chartAt_move_lt (t : T) (q r : Y) (a : Relabelling A)
    (ha : C.action.act a q = r) {s u : S} {x : X s} {y : X u}
    (hx : (chartAt H q₀ trans t q).Domain s x)
    (hy : (chartAt H q₀ trans t q).Domain u y) :
    ((chartAt H q₀ trans t r).value s (a.forward s x) <
       (chartAt H q₀ trans t r).value u (a.forward u y)) ↔
      ((chartAt H q₀ trans t q).value s x < (chartAt H q₀ trans t q).value u y) := by
  rw [(chartAt H q₀ trans t r).reads s u _ _
      ((chartAt_move_domain H q₀ trans t q r a ha s x).mpr hx)
      ((chartAt_move_domain H q₀ trans t q r a ha u y).mpr hy),
    (chartAt H q₀ trans t q).reads s u _ _ hx hy,a.preserves]
  rfl

noncomputable def coherentAtlas : Atlas C T where
  Frame t _ := H.Frame t q₀
  anchor t q := movedFrame (H.anchor t q₀) (toParent q₀ trans q)
  Value t _ := H.Value t q₀
  order t _ := H.order t q₀
  chart t q := chartAt H q₀ trans t q
  reader t q := movedReader (H.chart t q₀) (toParent q₀ trans q) (H.reader t q₀)
  parent t q s x hx := H.parent t q s x ((chartAt_domain H q₀ trans t q s x).mp hx)
  separate := by
    intro t u q hne s x hx hy
    exact H.separate t u q hne s x ((chartAt_domain H q₀ trans t q s x).mp hx)
      ((chartAt_domain H q₀ trans u q s x).mp hy)
  motion t q r a ha := by
    refine ⟨chartAt_move_domain H q₀ trans t q r a ha,?_⟩
    intro s u x y hx hy
    constructor
    · intro h he
      rcases lt_or_gt_of_ne h with hlt | hgt
      · exact (ne_of_lt ((chartAt_move_lt H q₀ trans t q r a ha hx hy).mp hlt)) he
      · exact (ne_of_gt ((chartAt_move_lt H q₀ trans t q r a ha hy hx).mp hgt)) he
    · intro h he
      rcases lt_or_gt_of_ne h with hlt | hgt
      · exact (ne_of_lt ((chartAt_move_lt H q₀ trans t q r a ha hx hy).mpr hlt)) he
      · exact (ne_of_gt ((chartAt_move_lt H q₀ trans t q r a ha hy hx).mpr hgt)) he

theorem coherent_domain (t : T) (q : Y) (s : S) (x : X s) :
    ((coherentAtlas H q₀ trans).chart t q).Domain s x ↔ (H.chart t q).Domain s x :=
  chartAt_domain H q₀ trans t q s x

theorem coherent_lt (t : T) (q r : Y) (a : Relabelling A)
    (ha : C.action.act a q = r) {s u : S} {x : X s} {y : X u}
    (hx : ((coherentAtlas H q₀ trans).chart t q).Domain s x)
    (hy : ((coherentAtlas H q₀ trans).chart t q).Domain u y) :
    (((coherentAtlas H q₀ trans).chart t r).value s (a.forward s x) <
       ((coherentAtlas H q₀ trans).chart t r).value u (a.forward u y)) ↔
      (((coherentAtlas H q₀ trans).chart t q).value s x <
        ((coherentAtlas H q₀ trans).chart t q).value u y) :=
  chartAt_move_lt H q₀ trans t q r a ha hx hy

noncomputable def coherentGeometry (t : T) (q : Y) (ref : S)
    (G : Geometry (H.chart t q₀) ref) :
    Geometry ((coherentAtlas H q₀ trans).chart t q) ref :=
  movedGeometry (H.chart t q₀) (toParent q₀ trans q) G

theorem coherent_hidden (k : T × Y) (l m : T → Nat) {s u : S} (x : X s) (y : X u) :
    (coherentAtlas H q₀ trans).HiddenAt k l m x y ↔ H.HiddenAt k l m x y := by
  constructor
  · intro h
    exact ⟨(coherent_domain H q₀ trans k.1 k.2 s x).mp h.1,
      (coherent_domain H q₀ trans k.1 k.2 u y).mp h.2.1,
      (chartAt_distinct H q₀ trans k.1 k.2 h.1 h.2.1).mp h.2.2.1,h.2.2.2⟩
  · intro h
    have hx := (coherent_domain H q₀ trans k.1 k.2 s x).mpr h.1
    have hy := (coherent_domain H q₀ trans k.1 k.2 u y).mpr h.2.1
    exact ⟨hx,hy,(chartAt_distinct H q₀ trans k.1 k.2 hx hy).mpr h.2.2.1,h.2.2.2⟩

theorem coherent_profile (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (k : T × Y) (l m : T → Nat) {s u : S} (x : X s) (y : X u)
    (h : H.HiddenAt k l m x y) :
    (coherentAtlas H q₀ trans).profile k (A.colour s u x y) =
      H.profile k (A.colour s u x y) := by
  let H' := coherentAtlas H q₀ trans
  have h' := (coherent_hidden H q₀ trans k l m x y).mpr h
  ext e
  change (exteriorRule (H'.chart k.1 k.2) (H'.reader k.1 k.2)).Profile () (A.colour s u x y) e ↔
    (exteriorRule (H.chart k.1 k.2) (H.reader k.1 k.2)).Profile () (A.colour s u x y) e
  rw [profile_iff_exterior (H'.chart k.1 k.2) (H'.reader k.1 k.2) hom h'.1 h'.2.1 h'.2.2.1,
    profile_iff_exterior (H.chart k.1 k.2) (H.reader k.1 k.2) hom h.1 h.2.1 h.2.2.1]
  constructor <;> rintro ⟨z,hz,hx,hy⟩
  · exact ⟨z,fun hd => hz ((coherent_domain H q₀ trans k.1 k.2 e.1 z).mpr hd),hx,hy⟩
  · exact ⟨z,fun hd => hz ((coherent_domain H q₀ trans k.1 k.2 e.1 z).mp hd),hx,hy⟩

/-- Changing the arbitrary local orientations has no effect on a single
    projected colour. Only the now coherent strict band inequalities
    restrict admissible lifts. -/
theorem coherent_project (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (l m : T → Nat) {s u : S} (x : X s) (y : X u) :
    (coherentAtlas H q₀ trans).project l m x y = H.project l m x y := by
  by_cases hh : ∃ k, H.HiddenAt k l m x y
  · obtain ⟨k,hk⟩ := hh
    rw [Atlas.project_hidden _ ((coherent_hidden H q₀ trans k l m x y).mpr hk),
      H.project_hidden hk,coherent_profile H q₀ trans hom k l m x y hk]
  · have hh' : ¬ ∃ k, (coherentAtlas H q₀ trans).HiddenAt k l m x y := by
      rintro ⟨k,hk⟩
      exact hh ⟨k,(coherent_hidden H q₀ trans k l m x y).mp hk⟩
    rw [Atlas.project_visible _ hh',H.project_visible hh]

end Coherent

section Lift
variable {Y T : Type v} {C : Chart A Y} (H : Atlas C T)
variable {V : S → Type v} (labels : T → Sigma V → Nat)
attribute [local instance] Atlas.order

/-- Admissible band comparisons on the actual finite indexed lift. -/
def LiftValid (f : Assignment V X) : Prop :=
  ∀ (k : T × Y) (i j : Sigma V), (H.chart k.1 k.2).Domain i.1 (f i.1 i.2) →
    (H.chart k.1 k.2).Domain j.1 (f j.1 j.2) → labels k.1 i < labels k.1 j →
    (H.chart k.1 k.2).value i.1 (f i.1 i.2) < (H.chart k.1 k.2).value j.1 (f j.1 j.2)

def LiftMaximal (f : Assignment V X) : Prop :=
  ∀ (k : T × Y) (e : Edge V),
    H.HiddenAt k (fun t => labels t e.1) (fun t => labels t e.2)
      (f e.1.1 e.1.2) (f e.2.1 e.2.2) →
    TwoBlockRepair.BlockPair.Maximal (C := H.chart k.1 k.2)
      (R := exteriorRule (H.chart k.1 k.2) (H.reader k.1 k.2)) (level := ()) (colour f e)

section Tags
variable {K : Type v} {B : K → Type v} (key : K → T × Y)
variable (tags : ∀ k, Sigma V → Option (B k)) (bands : ∀ k, B k → Nat)

def Covered (f : Assignment V X) : Prop :=
  ∀ (k : T × Y) (i : Sigma V), (H.chart k.1 k.2).Domain i.1 (f i.1 i.2) → ∃ j, key j = k

def LabelsAt : Prop :=
  ∀ k (i : Sigma V) b, tags k i = some b → bands k b = labels (key k).1 i

variable {f z : Assignment V X}
variable (hf : BandGood (sourceCharts H key) tags bands f)
variable (hz : BandGood (sourceCharts H key) tags bands z)
variable (hl : LabelsAt labels key tags bands)

omit H in
theorem labelsAt_base (h : LabelsAt labels key tags bands) :
    BaseLabels key tags bands (fun _ x => x) labels := h

-- Coverage of real points of an atlas is invariant under a complete
-- classification with fixed tags, even when the index family contains
-- all sorts rather than just the active ones.
include hf hz in
theorem covered_after (hh : (full A).EdgeTransitive)
    (hc : Covered H key f) : Covered H key z := by
  intro k i hi
  obtain ⟨r,_,hd⟩ := H.domain_of_sort hh hi (f i.1 i.2)
  obtain ⟨j,hj⟩ := hc (k.1,r) i hd
  have hd' : (sourceCharts H key j).Domain i.1 (f i.1 i.2) := by
    change (H.chart (key j).1 (key j).2).Domain i.1 (f i.1 i.2)
    rwa [hj]
  obtain ⟨b,hb⟩ := tag_present H key tags bands (fun _ x => x) f hf j i hd'
  have he := tag_domain H key tags bands (fun _ x => x) z hz j i b hb
  obtain ⟨ht,hq⟩ := H.same_chart he hi
  exact ⟨j,Prod.ext ht hq⟩

include hf hl in
theorem tag_hidden (k : K) (e : Edge V) :
    Hidden (tags k) (bands k) e ↔
      H.HiddenAt (key k) (fun t => labels t e.1) (fun t => labels t e.2)
        (f e.1.1 e.1.2) (f e.2.1 e.2.2) :=
  hidden_iff_actual H key tags bands (fun _ x => x) f labels hf hl k e.1 e.2

include hf hl in
theorem valid_of_tags (hc : Covered H key f) : LiftValid H labels f := by
  intro k i j hi hj hlt
  obtain ⟨l,hl'⟩ := hc k i hi
  subst k
  obtain ⟨b,hb⟩ := tag_present H key tags bands (fun _ x => x) f hf l i hi
  obtain ⟨c,hc'⟩ := tag_present H key tags bands (fun _ x => x) f hf l j hj
  obtain ⟨val,_,hord,hr⟩ := (hf l).2
  have hlt' : bands l b < bands l c := by rw [hl l i b hb,hl l j c hc']; exact hlt
  change (sourceCharts H key l).value i.1 (f i.1 i.2) <
    (sourceCharts H key l).value j.1 (f j.1 j.2)
  rw [(hr i.1 i.2 b hb).2,(hr j.1 j.2 c hc').2]
  exact hord b c hlt'

include hf hl in
theorem normal_of_tags (hc : Covered H key f)
    (hn : ∀ k, NormalAt (sourceCharts H key) (sourceReaders H key) tags bands f k) :
    LiftMaximal H labels f := by
  intro k e he
  obtain ⟨l,hl'⟩ := hc k e.1 he.1
  subst k
  exact hn l e ((tag_hidden H labels key tags bands hf hl l e).mpr he)

include hf hl in
theorem tags_of_normal (hn : LiftMaximal H labels f) :
    ∀ k, NormalAt (sourceCharts H key) (sourceReaders H key) tags bands f k := by
  intro k e he
  exact hn (key k) e ((tag_hidden H labels key tags bands hf hl k e).mp he)

include hf hz hl in
/-- Fixed complete tags and mutual profile inclusion preserve the exact
    projected diagram, not just a refinement or a list of possible colours. -/
theorem match_of_extends (hc : Covered H key f) (hc' : Covered H key z)
    (he : ExtendsFamily (sourceCharts H key) (sourceReaders H key) tags bands f z)
    (he' : ExtendsFamily (sourceCharts H key) (sourceReaders H key) tags bands z f) :
    Match H labels f z := by
  intro i j
  let e : Edge V := (i,j)
  by_cases hk : ∃ k, Hidden (tags k) (bands k) e
  · obtain ⟨k,hk⟩ := hk
    have ha := (tag_hidden H labels key tags bands hf hl k e).mp hk
    have hb := (tag_hidden H labels key tags bands hz hl k e).mp hk
    rw [H.project_hidden ha,H.project_hidden hb]
    apply congrArg Sum.inr
    ext x
    exact ⟨he.2 k e hk x,he'.2 k e hk x⟩
  · have hn : ∀ k, ¬ Hidden (tags k) (bands k) e := fun k h => hk ⟨k,h⟩
    have hv (u : Assignment V X) (hu : BandGood (sourceCharts H key) tags bands u)
        (hcover : Covered H key u) : ¬ ∃ k, H.HiddenAt k (fun t => labels t i) (fun t => labels t j)
          (u i.1 i.2) (u j.1 j.2) := by
      rintro ⟨k,hk⟩
      obtain ⟨l,hl'⟩ := hcover k i hk.1
      subst k
      exact hn l ((tag_hidden H labels key tags bands hu hl l e).mpr hk)
    rw [H.project_visible (hv f hf hc),H.project_visible (hv z hz hc')]
    exact congrArg Sum.inl (he.1 e hn).symm

end Tags
end Lift

section Realignment
variable {V : S → Type v} (f z : Assignment V X)
variable (hV : FiniteFamily V)
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)

include hV hom in
/-- Realize an exact finite fine diagram match by one relabelling,
    without assuming that either indexed assignment is injective. -/
theorem align_repeated (he : ∀ e : Edge V, colour (A := A) f e = colour z e) :
    ∃ a : Relabelling A, ∀ s i, a.forward s (f s i) = z s i := by
  classical
  have eq_iff (s : S) (i j : V s) : f s i = f s j ↔ z s i = z s j := by
    have h := he (⟨s,i⟩,⟨s,j⟩)
    change A.colour s s (f s i) (f s j) = A.colour s s (z s i) (z s j) at h
    rw [← A.identity_iff s (f s i) (f s j),← A.identity_iff s (z s i) (z s j),h]
  let J (s : S) := {x : X s // ∃ i, f s i = x}
  let imagePoint (s : S) (i : V s) : J s := ⟨f s i,⟨i,rfl⟩⟩
  let : Finite (Sigma V) := hV.to_finite
  let : Finite (Sigma J) := Finite.of_surjective
    (fun i : Sigma V => (⟨i.1,imagePoint i.1 i.2⟩ : Sigma J)) (by
      rintro ⟨s,x⟩
      obtain ⟨i,hi⟩ := x.property
      exact ⟨⟨s,i⟩,congrArg (Sigma.mk s) (Subtype.ext hi)⟩)
  let a₀ : Assignment J X := fun _ x => x.val
  let a₁ : Assignment J X := fun s x => z s (Classical.choose x.property)
  have heq (s : S) (i : V s) : a₁ s (imagePoint s i) = z s i :=
    (eq_iff s _ i).mp (Classical.choose_spec (imagePoint s i).property)
  obtain ⟨a,ha⟩ := hom J FiniteFamily.of_finite a₀ a₁
    (fun _ _ _ h => Subtype.ext h) (by
      intro s x y h
      exact Subtype.ext ((Classical.choose_spec x.property).symm.trans
        (((eq_iff s _ _).mpr h).trans (Classical.choose_spec y.property)))) (by
      intro s t x y
      have h := he (⟨s,Classical.choose x.property⟩,⟨t,Classical.choose y.property⟩)
      change A.colour s t (f s _) (f t _) = A.colour s t (z s _) (z t _) at h
      rw [Classical.choose_spec x.property,Classical.choose_spec y.property] at h
      exact h)
  exact ⟨a,fun s i => (ha s (imagePoint s i)).trans (heq s i)⟩

end Realignment

section RelabelLift
variable {Y T : Type v} {C : Chart A Y} (H : Atlas C T)
attribute [local instance] Atlas.order
variable (a : Relabelling A)

theorem hidden_move {k : T × Y} {l m : T → Nat} {s u : S} {x : X s} {y : X u}
    (hk : H.HiddenAt k l m x y) :
    H.HiddenAt (k.1,C.action.act a k.2) l m (a.forward s x) (a.forward u y) := by
  let M := H.motion k.1 k.2 (C.action.act a k.2) a rfl
  exact ⟨(M.domain s x).mpr hk.1,(M.domain u y).mpr hk.2.1,
    (M.distinct s u x y hk.1 hk.2.1).mpr hk.2.2.1,hk.2.2.2⟩

theorem hidden_preimage {k : T × Y} {l m : T → Nat} {s u : S} {x : X s} {y : X u}
    (hk : H.HiddenAt k l m (a.forward s x) (a.forward u y)) :
    H.HiddenAt (k.1,C.action.act a⁻¹ k.2) l m x y := by
  have he := hidden_move H a⁻¹ hk
  change H.HiddenAt _ _ _ (a.backward s (a.forward s x)) (a.backward u (a.forward u y)) at he
  rwa [a.backward_forward,a.backward_forward] at he

theorem profile_move (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {k : T × Y} {l m : T → Nat} {s u : S} {x : X s} {y : X u}
    (hk : H.HiddenAt k l m x y) :
    H.profile (k.1,C.action.act a k.2) (A.colour s u (a.forward s x) (a.forward u y)) =
      H.profile k (A.colour s u x y) := by
  rw [a.preserves]
  ext e
  have hs : StrictPalette (H.chart k.1 k.2) s u (A.colour s u x y) :=
    ⟨x,y,hk.1,hk.2.1,hk.2.2.1,rfl⟩
  exact (profile_between (H.chart k.1 k.2) (H.chart k.1 (C.action.act a k.2))
    (H.reader k.1 k.2) (H.reader k.1 _) a (H.motion k.1 k.2 _ a rfl) hom hs e).symm

/-- An actual relabelling preserves the complete projected label. -/
theorem project_move (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (l m : T → Nat) {s u : S} (x : X s) (y : X u) :
    H.project l m (a.forward s x) (a.forward u y) = H.project l m x y := by
  by_cases hh : ∃ k, H.HiddenAt k l m x y
  · obtain ⟨k,hk⟩ := hh
    rw [H.project_hidden (hidden_move H a hk),H.project_hidden hk,profile_move H a hom hk]
  · have hh' : ¬ ∃ k, H.HiddenAt k l m (a.forward s x) (a.forward u y) := by
      rintro ⟨k,hk⟩
      exact hh ⟨_,hidden_preimage H a hk⟩
    rw [H.project_visible hh',H.project_visible hh,a.preserves]

variable {V : S → Type v} (labels : T → Sigma V → Nat)
variable {f : Assignment V X}

theorem match_move (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) :
    Match H labels f (movedFrame f a) := by
  intro i j
  exact (project_move H a hom (fun t => labels t i) (fun t => labels t j) (f i.1 i.2) (f j.1 j.2)).symm

theorem maximal_move (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hm : LiftMaximal H labels f) : LiftMaximal H labels (movedFrame f a) := by
  rintro ⟨t,q⟩ e hk
  let r := C.action.act a⁻¹ q
  have hr : C.action.act a r = q := C.action.act_inv a q
  have he : H.HiddenAt (t,r) (fun t => labels t e.1) (fun t => labels t e.2)
      (f e.1.1 e.1.2) (f e.2.1 e.2.2) := hidden_preimage H a hk
  have hs : StrictPalette (H.chart t r) e.1.1 e.2.1 (colour f e) :=
    ⟨_,_,he.1,he.2.1,he.2.2.1,rfl⟩
  have h := (maximal_between (H.chart t r) (H.chart t q) (H.reader t r) (H.reader t q)
    a (H.motion t r q a hr) hom hs).mp (hm (t,r) e he)
  have hc : colour (A := A) (movedFrame f a) e = colour f e := a.preserves _ _ _ _
  rw [hc]
  exact h

variable (q₀ : Y) (trans : Hom.Transitive C.action)

/-- The coherent atlas also makes the band constraints invariant under
    every ambient relabelling, including movements to a new parent. -/
theorem valid_move (hf : LiftValid (coherentAtlas H q₀ trans) labels f) :
    LiftValid (coherentAtlas H q₀ trans) labels (movedFrame f a) := by
  rintro ⟨t,q⟩ i j hi hj hlt
  let H' := coherentAtlas H q₀ trans
  let r := C.action.act a⁻¹ q
  have hr : C.action.act a r = q := C.action.act_inv a q
  let M := H'.motion t r q a hr
  have hx : (H'.chart t r).Domain i.1 (f i.1 i.2) := (M.domain _ _).mp hi
  have hy : (H'.chart t r).Domain j.1 (f j.1 j.2) := (M.domain _ _).mp hj
  exact (coherent_lt H q₀ trans t r q a hr hx hy).mpr (hf (t,r) i j hx hy hlt)

end RelabelLift

section FiniteAtlas
variable {Y T : Type v} {C : Chart A Y} (H : Atlas C T)
attribute [local instance] Atlas.order

/-- Only geometric data on the actual atlas, not an alignment or
    amalgamation oracle. The native reference geometry supplies this. -/
structure AtlasGeometry where
  ref : T → S
  geo : ∀ t q, Geometry (H.chart t q) (ref t)
  frameFinite : ∀ t q, FiniteFamily (H.Frame t q)
  dense : ∀ t q, DenselyOrdered (H.Value t q)
  noMin : ∀ t q, NoMinOrder (H.Value t q)
  noMax : ∀ t q, NoMaxOrder (H.Value t q)
  nonempty : ∀ t q, Nonempty (H.Value t q)

noncomputable def coherentInputs (q₀ : Y) (trans : Hom.Transitive C.action)
    (G : AtlasGeometry H) : AtlasGeometry (coherentAtlas H q₀ trans) where
  ref := G.ref
  geo t q := coherentGeometry H q₀ trans t q (G.ref t) (G.geo t q₀)
  frameFinite t _ := G.frameFinite t q₀
  dense t _ := G.dense t q₀
  noMin t _ := G.noMin t q₀
  noMax t _ := G.noMax t q₀
  nonempty t _ := G.nonempty t q₀

variable {W : Bool → S → Type v} (w : ∀ d, Assignment (W d) X)
variable {n : T → Nat} (lab : ∀ t d, Sigma (W d) → Fin (n t))

abbrev Key := ChartIndex (C := C) (T := T) w
abbrev key (k : Key (C := C) (T := T) w) : T × Y := (k.1,k.2.val)
abbrev FValue (k : Key (C := C) (T := T) w) := H.Value k.1 k.2.val
abbrev FOrder (k : Key (C := C) (T := T) w) := H.order k.1 k.2.val
attribute [local instance] FOrder
abbrev FChart := sourceCharts H (key (C := C) (T := T) w)
abbrev FReader := sourceReaders H (key (C := C) (T := T) w)
abbrev FLabel (k : Key (C := C) (T := T) w) (d : Bool) := lab k.1 d
abbrev FBlock (k : Key (C := C) (T := T) w) (d : Bool) :=
  ChildBlock (FChart H w) w k d
noncomputable abbrev FTag (k : Key (C := C) (T := T) w) (d : Bool) :=
  classify (FChart H w) w k d
noncomputable abbrev FBand (k : Key (C := C) (T := T) w) (d : Bool) :=
  blockBand (FChart H w) w (FLabel w lab) k d
abbrev labels (d : Bool) (t : T) (i : Sigma (W d)) : Nat := (lab t d i).val

theorem finite_key [Finite T] (hW : ∀ d, FiniteFamily (W d)) :
    Finite (Key (C := C) (T := T) w) := by
  let : Finite (Parent (C := C) w) := finite_parents (C := C) w hW
  infer_instance

theorem key_injective : Function.Injective (key (C := C) (T := T) w) := by
  intro k l he
  exact Prod.ext (congrArg (fun x : T × Y => x.1) he) (Subtype.ext (congrArg (fun x : T × Y => x.2) he))

theorem separated (k l : Key (C := C) (T := T) w) (hne : k ≠ l) (s : S) (x : X s)
    (hx : (FChart H w k).Domain s x) : ¬ (FChart H w l).Domain s x := by
  intro hy
  obtain ⟨ht,hq⟩ := H.same_chart hx hy
  exact hne (key_injective w (Prod.ext ht hq))

theorem covered (d : Bool) : Covered H (key (C := C) (T := T) w) (w d) := by
  intro k i hi
  exact ⟨⟨k.1,⟨k.2,⟨d,i,H.parent k.1 k.2 i.1 (w d i.1 i.2) hi⟩⟩⟩,rfl⟩

theorem valid_classification (hv : ∀ d, LiftValid H (labels lab d) (w d)) :
    BandValid (FChart H w) w (FLabel w lab) := by
  intro k d i j hlt
  exact hv d (key w k) i.val j.val i.property j.property hlt

theorem family_good (hv : ∀ d, LiftValid H (labels lab d) (w d)) :
    SafeBandPlacementFamily.Good (FChart H w) (FTag H w) (FBand H w lab) w :=
  classified_good (FChart H w) w (FLabel w lab) (valid_classification H w lab hv)

theorem family_labels (hv : ∀ d, LiftValid H (labels lab d) (w d)) (d : Bool) :
    LabelsAt (labels lab d) (key (C := C) (T := T) w)
      (fun k => FTag H w k d) (SafeBandPlacementFamily.natBands (FBand H w lab) d) := by
  intro k i b hb
  exact congrArg Fin.val (band_of_classified (FChart H w) w (FLabel w lab)
    (valid_classification H w lab hv) k d i b hb)

theorem family_maximal (hv : ∀ d, LiftValid H (labels lab d) (w d))
    (hm : ∀ d, LiftMaximal H (labels lab d) (w d)) (d : Bool) :
    ∀ k, NormalAt (FChart H w) (FReader H w) (fun k => FTag H w k d)
      (SafeBandPlacementFamily.natBands (FBand H w lab) d) (w d) k :=
  tags_of_normal H (labels lab d) (key w) _ _ (family_good H w lab hv d)
    (family_labels H w lab hv d) (hm d)


section Align
variable {I : S → Type v} (idx : ∀ d s, I s → W d s)
variable (G : AtlasGeometry H)
variable [Finite T] [Finite S] [DecidableEq S]
variable [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ U : S → Type v, ExtendsFiniteIsomorphisms A U)
variable (normal : ∀ U : S → Type v, TriangleNormal A U)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (trans : Hom.Transitive C.action)
variable (hW : ∀ d, FiniteFamily (W d)) (hI : FiniteFamily I)

include G hom normal nonhard trans hW hI in
/-- Align the first lifted diagram with the exact fine labels of the
    second base, without changing its projected labels. -/
theorem align_first (hv : ∀ d, LiftValid H (labels lab d) (w d))
    (hm : ∀ d, LiftMaximal H (labels lab d) (w d))
    (he : Match H (fun t (i : Sigma I) => labels lab false t ⟨i.1,idx false i.1 i.2⟩)
      (base (idx false) (w false)) (base (idx true) (w true))) :
    ∃ z : Assignment (W false) X, LiftValid H (labels lab false) z ∧
      LiftMaximal H (labels lab false) z ∧ Match H (labels lab false) (w false) z ∧
      ∀ e : Edge I, colour (A := A) (base (idx false) z) e =
        colour (base (idx true) (w true)) e := by
  let K := Key (C := C) (T := T) w
  let ky := key (C := C) (T := T) w
  let L := FChart H w
  let D := FReader H w
  let tag := fun k : K => FTag H w k false
  let band := SafeBandPlacementFamily.natBands (FBand H w lab) false
  let target := base (idx true) (w true)
  let bl := fun t (i : Sigma I) => labels lab false t ⟨i.1,idx false i.1 i.2⟩
  let M := targetCharts H ky (idx false) (w false) target
  let mv := targetMove ky (idx false) (w false) target trans
  let : Finite K := finite_key w hW
  let : ∀ k : K, DenselyOrdered (FValue H w k) := fun k => G.dense k.1 k.2.val
  let : ∀ k : K, NoMinOrder (FValue H w k) := fun k => G.noMin k.1 k.2.val
  let : ∀ k : K, NoMaxOrder (FValue H w k) := fun k => G.noMax k.1 k.2.val
  have hw : BandGood L tag band (w false) := family_good H w lab hv false
  have hl : BaseLabels ky tag band (idx false) bl := by
    intro k i b hb
    exact family_labels H w lab hv false k ⟨i.1,idx false i.1 i.2⟩ b hb
  have hc : BaseCover H ky (idx false) (w false) := by
    intro k i hi
    exact covered H w false k ⟨i.1,idx false i.1 i.2⟩ hi
  have Hc : Compatible L D tag band (idx false) (w false) target :=
    SafeBandCorrespondence.compatible H ky tag band (idx false) (w false) target bl hw hl he hom trans hc
  have ht : ∀ k, TargetAt M tag (idx false) target k :=
    target_at H ky tag band (idx false) (w false) target bl hw (full_edge_transitive hom) he
  have hmot : ∀ k, ComponentMotion (L k) (M k) (mv k) :=
    target_motion H ky (idx false) (w false) target trans
  obtain ⟨z,hz,hfor,hback,hmax,hfine⟩ := align_family L D tag band
    (separated H w) (idx false) M mv hmot (fun k => G.ref k.1)
    (fun k => G.geo k.1 k.2.val) normal hom nonhard
    (fun k => G.frameFinite k.1 k.2.val) (hW false) hI
    (fun k b => represented_children L w k false b)
    (w false) hw target Hc ht (family_maximal H w lab hv hm false)
  have hc' : Covered H ky z := covered_after H ky tag band hw hz
    (full_edge_transitive hom) (covered H w false)
  refine ⟨z,valid_of_tags H (labels lab false) ky tag band hz
      (family_labels H w lab hv false) hc',
    normal_of_tags H (labels lab false) ky tag band hz
      (family_labels H w lab hv false) hc' hmax,
    match_of_extends H (labels lab false) ky tag band hw hz
      (family_labels H w lab hv false) (covered H w false) hc' hfor hback,?_⟩
  exact hfine
end Align

end FiniteAtlas

end NspFormalization.SafeBandProjectedAP
