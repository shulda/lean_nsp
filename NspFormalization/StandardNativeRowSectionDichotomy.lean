import NspFormalization.StandardNativeRowInjectionRepair
import NspFormalization.SafeBandProfiles

namespace NspFormalization.StandardNativeRowSectionDichotomy
open OrderPlacement OrderPlacement.LocalOrder BinaryExtraction
open StandardNativeRowLexGrid StandardNativeRowInjectionRepair
open SafeNativeRowCompiler SafeComponentIndependence TwoBlockRepair ComponentRepair

universe v a
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {J : S → Type v} {e : Assignment J X} {Q : Type a} [LinearOrder Q]
variable (L : LocalOrder A e Q) (ref : S)

/-- Every actual reference value has a representative in the indicated sort. -/
def CoversReference (t : S) : Prop := ∀ y : RefValue L ref,
  ∃ x : X t, L.Domain t x ∧ L.value t x = y.val

/-- Two distinct strict colours on types in the selected reference image. -/
def Multicolour : Prop := ∃ s t : S, CoversReference L ref s ∧ CoversReference L ref t ∧
  ∃ p q : A.Colour s t, p ≠ q ∧ L.MixedForward s t p ∧ L.MixedForward s t q

/-- Existence of an actual tie with the reference image. -/
def TieToReference (t : S) : Prop := ∃ x : X ref, ∃ y : X t,
  L.Domain ref x ∧ L.Domain t y ∧ L.value ref x = L.value t y

/-- One actual tie implies coverage of the entire reference image by
    aligning its reference endpoint and transporting the other endpoint. -/
theorem covers_of_tie (D : DomainReader L) (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {t : S} (ht : TieToReference L ref t) : CoversReference L ref t := by
  obtain ⟨x,y,hx,hy,hxy⟩ := ht
  intro a
  obtain ⟨m,hm⟩ := CoordinateForest.sort_transitive (full_edge_transitive hom) ref x (refPoint L a)
  change m.forward ref x = refPoint L a at hm
  have hx' : L.Domain ref (m.forward ref x) := hm ▸ refPoint_domain L a
  have hy' : L.Domain t (m.forward t y) := (D.reads ref t _ _ hx').mp (by
    rw [m.preserves]; exact (D.reads ref t x y hx).mpr hy)
  refine ⟨m.forward t y,hy',?_⟩
  have he := same_value_moved L m hx hy hx' hy' hxy
  rw [hm,refPoint_value] at he
  exact he.symm

/-- The multicolour condition can use either sign of the original ordered
    palette; the backwards case changes both endpoint roles by converse. -/
theorem multicolour_of_sign {s t : S} (hs : CoversReference L ref s) (ht : CoversReference L ref t)
    {p q : A.Colour s t} (hne : p ≠ q) (b : Bool)
    (hp : SignRealized L b p) (hq : SignRealized L b q) : Multicolour L ref := by
  cases b
  · obtain ⟨x,y,hx,hy,hxy,hp'⟩ := hp
    obtain ⟨a,c,ha,hc,hac,hq'⟩ := hq
    have hne' : A.converse s t p ≠ A.converse s t q := by
      intro he
      have hp'' := DiagramGlue.converse_twice (show ∃ x y, A.colour s t x y = p from ⟨x,y,hp'⟩)
      have hq'' := DiagramGlue.converse_twice (show ∃ x y, A.colour s t x y = q from ⟨a,c,hq'⟩)
      exact hne (hp''.symm.trans ((congrArg (A.converse t s) he).trans hq''))
    refine ⟨t,s,ht,hs,A.converse s t p,A.converse s t q,hne',?_,?_⟩
    · exact ⟨y,x,hy,hx,hxy,(A.colour_converse _ _ _ _).trans (congrArg (A.converse s t) hp')⟩
    · exact ⟨c,a,hc,ha,hac,(A.colour_converse _ _ _ _).trans (congrArg (A.converse s t) hq')⟩
  · exact ⟨s,t,hs,ht,p,q,hne,hp,hq⟩

/-- The literal repeated-sign test on sorts tied to the reference image. -/
theorem multicolour_of_ties (D : DomainReader L) (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {s t : S} (hs : TieToReference L ref s) (ht : TieToReference L ref t)
    {p q : A.Colour s t} (hne : p ≠ q) (b : Bool)
    (hp : SignRealized L b p) (hq : SignRealized L b q) : Multicolour L ref :=
  multicolour_of_sign L ref (covers_of_tie L ref D hom hs) (covers_of_tie L ref D hom ht) hne b hp hq

section Reads
variable {L} (f : Binary L)

/-- Monotone comparison to a reference evaluation with the same second value. -/
theorem lower_bound {t : S} {x y : X t} (hx : L.Domain t x) (hy : L.Domain t y)
    (a b : RefValue L ref) (ha : a.val ≤ L.value t x) (hb : L.value t y = b.val) :
    (f.act ref a b).val ≤ L.value t (f.run t (two x y)) := by
  apply read_le L f.run f.preserves f.closed (refPoint_domain L a) (refPoint_domain L b) hx hy
  · rwa [refPoint_value]
  · rw [refPoint_value,hb]

theorem upper_bound {t : S} {x y : X t} (hx : L.Domain t x) (hy : L.Domain t y)
    (a b : RefValue L ref) (ha : L.value t x ≤ a.val) (hb : L.value t y = b.val) :
    L.value t (f.run t (two x y)) ≤ (f.act ref a b).val := by
  apply read_le L f.run f.preserves f.closed hx hy (refPoint_domain L a) (refPoint_domain L b)
  · rwa [refPoint_value]
  · rw [refPoint_value,hb]

theorem interval_constant {t : S} {x y : X t} (hx : L.Domain t x) (hy : L.Domain t y)
    (a b c : RefValue L ref) (ha : a.val ≤ L.value t x) (hb : L.value t x ≤ b.val)
    (hc : L.value t y = c.val) (he : f.act ref a c = f.act ref b c) :
    L.value t (f.run t (two x y)) = (f.act ref a c).val := by
  apply le_antisymm
  · rw [he]; exact upper_bound ref f hx hy b c hb hc
  · exact lower_bound ref f hx hy a c ha hc

/-- If a line collapses two distinct ordered values, the corresponding
    real outputs (with the same fixed second point) are identical. -/
theorem collapse_pair {t : S} {x z y : X t} (hx : L.Domain t x) (hz : L.Domain t z) (hy : L.Domain t y)
    (hne : L.value t x ≠ L.value t z)
    (he : L.value t (f.run t (two x y)) = L.value t (f.run t (two z y))) :
    f.run t (two x y) = f.run t (two z y) := by
  have ho := output_choice f.preserves (x,z) (y,y)
  change A.colour t t (f.run t (two x y)) (f.run t (two z y)) = A.colour t t x z ∨
    A.colour t t (f.run t (two x y)) (f.run t (two z y)) = A.colour t t y y at ho
  rcases ho with h | h
  · have hd := (L.different_iff hx hz).mpr hne
    rw [← h] at hd
    exact (((L.different_iff (f.closed t x y hx hy) (f.closed t z y hz hy)).mp hd) he).elim
  · exact (A.identity_iff _ _ _).mp (h.trans ((A.identity_iff _ _ _).mpr rfl))

/-- A strict output from a tied second comparison has the first fine colour. -/
theorem keep_strict {s t : S} {x y : X s} {z w : X t}
    (hx : L.Domain s x) (hy : L.Domain s y) (hz : L.Domain t z) (hw : L.Domain t w)
    (htie : L.value s y = L.value t w)
    (hne : L.value s (f.run s (two x y)) ≠ L.value t (f.run t (two z w))) :
    A.colour s t (f.run s (two x y)) (f.run t (two z w)) = A.colour s t x z := by
  rcases output_choice f.preserves (x,z) (y,w) with h | h
  · exact h
  · change A.colour s t (f.run s (two x y)) (f.run t (two z w)) = A.colour s t y w at h
    have hd := (L.different_iff (f.closed s x y hx hy) (f.closed t z w hz hw)).mpr hne
    rw [h] at hd
    exact (((L.different_iff hy hw).mp hd) htie).elim

end Reads

section Placement
variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q]
variable {geomRef : S} (D : DomainReader L) (P : Geometry L geomRef)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)

omit [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q] in
/-- The selected reference image has a forward colour on any sort
    covering that image, using just two distinct actual values. -/
theorem self_forward {t : S} (cover : CoversReference L ref t) {a b : RefValue L ref} (hab : a < b) :
    ∃ c : A.Colour t t, L.MixedForward t t c := by
  obtain ⟨x,hx,hxa⟩ := cover a
  obtain ⟨y,hy,hyb⟩ := cover b
  exact ⟨_,x,y,hx,hy,by rw [hxa,hyb]; exact hab,rfl⟩

include D P normal hom

/-- Actual mixed triangle freedom followed by unframed relative placement.
    Membership of the original triangle follows by reading the two spokes
    from the domain anchor, not by assuming an arbitrary abstract chart. -/
theorem place_triangle (free : Component.MixedFreedom (C := L)) {s t r : S}
    {p : A.Colour s t} {q : A.Colour t r} {d : A.Colour s r}
    (hp : L.MixedForward s t p) (hq : L.MixedForward t r q) (hd : L.MixedForward s r d)
    (l₀ h₀ l₁ h₁ l₂ h₂ : Q) (hi₀ : l₀ < h₀) (hi₁ : l₁ < h₁) (hi₂ : l₂ < h₂)
    (h01 : h₀ ≤ l₁) (h12 : h₁ ≤ l₂) :
    ∃ (x : X s) (y : X t) (z : X r), L.Domain s x ∧ L.Domain t y ∧ L.Domain r z ∧
      (l₀ < L.value s x ∧ L.value s x < h₀) ∧
      (l₁ < L.value t y ∧ L.value t y < h₁) ∧
      (l₂ < L.value r z ∧ L.value r z < h₂) ∧
      A.colour s t x y = p ∧ A.colour t r y z = q ∧ A.colour s r x z = d := by
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := free s t r p q d hp hq hd
  obtain ⟨x₀,y₀,hx₀,hy₀,hord,hp₀⟩ := hp
  obtain ⟨m,_,hm⟩ := full_edge_transitive hom s t (x,y) (x₀,y₀) (hxy.trans hp₀.symm)
  have mx : m.forward s x = x₀ := congrArg Prod.fst hm
  have my : m.forward t y = y₀ := congrArg Prod.snd hm
  let z₀ := m.forward r z
  have hzcol : A.colour t r y₀ z₀ = q := by rw [← my]; exact (m.preserves t r y z).trans hyz
  have hzcol' : A.colour s r x₀ z₀ = d := by rw [← mx]; exact (m.preserves s r x z).trans hxz
  obtain ⟨b,c,hb,hc,hbc,hq₀⟩ := hq
  have hz₀ : L.Domain r z₀ := (D.reads t r y₀ z₀ hy₀).mp (by
    rw [hzcol,← hq₀]; exact (D.reads t r b c hb).mpr hc)
  have hord' : L.value t y₀ < L.value r z₀ := (L.reads t r y₀ z₀ hy₀ hz₀).mpr (by
    rw [hzcol,← hq₀]; exact (L.reads t r b c hb hc).mp hbc)
  let typ := threeTypes.{0,v} s t r
  let w := threeTuple x₀ y₀ z₀
  let lo : Three.{v} → Q := fun i => match i with | .z => l₀ | .x => l₁ | .y => l₂
  let hi : Three.{v} → Q := fun i => match i with | .z => h₀ | .x => h₁ | .y => h₂
  have ht : ∀ i j, L.pos typ w i < L.pos typ w j → hi i ≤ lo j := by
    intro i j h
    cases i <;> cases j <;> change _ at h <;>
      first | exact (lt_irrefl _ h).elim | exact h01 | exact h12 |
        exact h01.trans (hi₁.le.trans h12) |
        exact (lt_asymm h hord).elim | exact (lt_asymm h hord').elim |
        exact (lt_asymm h (hord.trans hord')).elim
  obtain ⟨u,hu,he,huI⟩ := L.places_unframed typ P.link normal hom P.triangles P.colour P.forward P.dense
    w (L.three_fibre hx₀ hy₀ hz₀) (L.three_distinct (ne_of_lt hord) (ne_of_lt (hord.trans hord')) (ne_of_lt hord'))
    lo hi (fun i => by cases i <;> assumption) ht
  let a := unpack typ u .z
  let b := unpack typ u .x
  let c := unpack typ u .y
  refine ⟨a,b,c,hu .z,hu .x,hu .y,huI .z,huI .x,huI .y,?_,?_,?_⟩
  · have h := congrFun (congrFun (congrFun (congrFun he s) t) (slot typ .z)) (slot typ .x)
    exact h.trans hp₀
  · have h := congrFun (congrFun (congrFun (congrFun he t) r) (slot typ .x)) (slot typ .y)
    exact h.trans hzcol
  · have h := congrFun (congrFun (congrFun (congrFun he s) r) (slot typ .z)) (slot typ .y)
    exact h.trans hzcol'

variable {L ref} (f : Binary L)

/-- A nontrivial plateau cannot have a larger output on its right:
    the two distinct same-sign spokes would have to survive a real collapse. -/
theorem no_right_plateau (free : Component.MixedFreedom (C := L)) {s t : S}
    (hs : CoversReference L ref s) (ht : CoversReference L ref t)
    {p q : A.Colour s t} (hpq : p ≠ q) (hp : L.MixedForward s t p) (hq : L.MixedForward s t q)
    (a b c y : RefValue L ref) (hab : a < b) (hbc : b < c)
    (he : f.act ref a y = f.act ref b y) (hout : f.act ref b y < f.act ref c y) : False := by
  obtain ⟨d,hd⟩ := self_forward L ref hs hab
  obtain ⟨m,ham,hmb⟩ := exists_between (show a.val < b.val from hab)
  obtain ⟨n,hcn⟩ := exists_gt c.val
  obtain ⟨x₀,x₁,z,hx₀,hx₁,hz,hi₀,hi₁,hi₂,hxx,hq',hp'⟩ :=
    place_triangle L D P normal hom free hd hq hp a.val m m b.val c.val n ham hmb hcn le_rfl hbc.le
  obtain ⟨u,hu,huv⟩ := hs y
  obtain ⟨w,hw,hwv⟩ := ht y
  have h₀ := interval_constant ref f hx₀ hu a b y hi₀.1.le (hi₀.2.trans hmb).le huv he
  have h₁ := interval_constant ref f hx₁ hu a b y (ham.trans hi₁.1).le hi₁.2.le huv he
  have hcollapse := collapse_pair f hx₀ hx₁ hu (ne_of_lt (hi₀.2.trans hi₁.1)) (h₀.trans h₁.symm)
  have h₂ := lower_bound ref f hz hw c y hi₂.1.le hwv
  have hstrict : (f.act ref a y).val < L.value t (f.run t (two z w)) := by
    rw [he]; exact lt_of_lt_of_le hout h₂
  have hsp₀ := keep_strict f hx₀ hu hz hw (huv.trans hwv.symm) (ne_of_lt (h₀.trans_lt hstrict))
  have hsp₁ := keep_strict f hx₁ hu hz hw (huv.trans hwv.symm) (ne_of_lt (h₁.trans_lt hstrict))
  rw [hcollapse,hsp₁,hq',hp'] at hsp₀
  exact hpq hsp₀.symm

/-- The left ray uses the other endpoint type and the two incoming spokes.
    No symmetry between the original sorted fine palettes is assumed. -/
theorem no_left_plateau (free : Component.MixedFreedom (C := L)) {s t : S}
    (hs : CoversReference L ref s) (ht : CoversReference L ref t)
    {p q : A.Colour s t} (hpq : p ≠ q) (hp : L.MixedForward s t p) (hq : L.MixedForward s t q)
    (a b c y : RefValue L ref) (hab : a < b) (hca : c < a)
    (he : f.act ref a y = f.act ref b y) (hout : f.act ref c y < f.act ref a y) : False := by
  obtain ⟨d,hd⟩ := self_forward L ref ht hab
  obtain ⟨m,ham,hmb⟩ := exists_between (show a.val < b.val from hab)
  obtain ⟨n,hnc⟩ := exists_lt c.val
  obtain ⟨z,x₀,x₁,hz,hx₀,hx₁,hi₂,hi₀,hi₁,hp',hxx,hq'⟩ :=
    place_triangle L D P normal hom free hp hd hq n c.val a.val m m b.val hnc ham hmb hca.le le_rfl
  obtain ⟨u,hu,huv⟩ := ht y
  obtain ⟨w,hw,hwv⟩ := hs y
  have h₀ := interval_constant ref f hx₀ hu a b y hi₀.1.le (hi₀.2.trans hmb).le huv he
  have h₁ := interval_constant ref f hx₁ hu a b y (ham.trans hi₁.1).le hi₁.2.le huv he
  have hcollapse := collapse_pair f hx₀ hx₁ hu (ne_of_lt (hi₀.2.trans hi₁.1)) (h₀.trans h₁.symm)
  have h₂ := upper_bound ref f hz hw c y hi₂.2.le hwv
  have hstrict : L.value s (f.run s (two z w)) < (f.act ref a y).val := lt_of_le_of_lt h₂ hout
  have hsp₀ := keep_strict f hz hw hx₀ hu (hwv.trans huv.symm) (ne_of_lt (hstrict.trans_eq h₀.symm))
  have hsp₁ := keep_strict f hz hw hx₁ hu (hwv.trans huv.symm) (ne_of_lt (hstrict.trans_eq h₁.symm))
  rw [hcollapse,hsp₁,hq',hp'] at hsp₀
  exact hpq hsp₀.symm

/-- Every horizontal section of the actual induced operation is constant
    or injective on the selected reference image. -/
theorem horizontal_section (free : Component.MixedFreedom (C := L)) (multi : Multicolour L ref)
    (y : RefValue L ref) : Function.Injective (fun x => f.act ref x y) ∨ ∀ a b, f.act ref a y = f.act ref b y := by
  classical
  by_cases h : Function.Injective (fun x => f.act ref x y)
  · exact Or.inl h
  right
  have hpair : ∃ a b : RefValue L ref, a < b ∧ f.act ref a y = f.act ref b y := by
    unfold Function.Injective at h
    push Not at h
    obtain ⟨a,b,he,hne⟩ := h
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact ⟨a,b,hab,he⟩
    · exact ⟨b,a,hba,he.symm⟩
  obtain ⟨a,b,hab,he⟩ := hpair
  obtain ⟨s,t,hs,ht,p,q,hpq,hp,hq⟩ := multi
  have all (c : RefValue L ref) : f.act ref c y = f.act ref a y := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have hca : c < a := by
        by_contra hn
        exact (not_lt_of_ge (f.act_monotone ref (le_of_not_gt hn) le_rfl)) hlt
      exact no_left_plateau D P normal hom f free hs ht hpq hp hq a b c y hab hca he hlt
    · have hbc : b < c := by
        by_contra hn
        exact (not_lt_of_ge (f.act_monotone ref (le_of_not_gt hn) le_rfl)) (he ▸ hgt)
      exact no_right_plateau D P normal hom f free hs ht hpq hp hq a b c y hab hbc he (he ▸ hgt)
  exact fun c d => (all c).trans (all d).symm

/-- The exact section dichotomy required by the ambient injection theorem.
    Both orientations use the same actual mixed triangle geometry. -/
theorem section_dichotomy (free : Component.MixedFreedom (C := L)) (multi : Multicolour L ref) :
    Binary.SectionDichotomy L ref := by
  intro f
  refine ⟨horizontal_section D P normal hom f free multi,?_⟩
  intro x
  let g := f.mix (Binary.proj L 1) (Binary.proj L 0)
  have h := horizontal_section D P normal hom g free multi x
  simpa only [g,Binary.act_mix,Binary.act_proj_one,Binary.act_proj_zero,Binary.VerticalAt] using h

end Placement

section Native
open Cslib.Complexity
variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q]
variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)] [∀ t r, Finite (A.Colour t r)]
variable {geomRef : S} (D : DomainReader L) (P : Geometry L geomRef)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include D P normal hom nonhard in
/-- The section premise of PR532 follows from actual safe geometry and
    nonhardness in the multicolour case, on any selected reference image
    in the component. The geometric bracket reference may be different. -/
theorem section_of_nonhard (hJ : FiniteFamily J) (multi : Multicolour L ref) :
    Binary.SectionDichotomy L ref :=
  section_dichotomy D P normal hom (SafeBandProfiles.freedom_of_nonhard L D P normal hom nonhard hJ) multi

include P normal hom in
omit [Finite S] [DecidableEq S] [∀ t, Countable (X t)] [∀ t r, Finite (A.Colour t r)] in
/-- Any inhabited image is dense in the common completion, by the already
    checked actual one-block placement over the empty frame. -/
theorem image_dense (h : ∃ x, L.Domain ref x) :
    ∀ a b : Q, a < b → ∃ x, L.Domain ref x ∧ a < L.value ref x ∧ L.value ref x < b := by
  obtain ⟨x,hx⟩ := h
  intro a b hab
  let E : S → Type v := fun _ => ULift.{v} Empty
  let frame : Assignment E X := fun _ z => nomatch z.down
  have he : FiniteFamily E := ⟨[],by rintro ⟨t,⟨z⟩⟩; cases z⟩
  obtain ⟨m,_,hm⟩ := SafeNativeRowPlacement.move_block L geomRef P normal hom frame he
    (fun _ : PUnit.{v+1} => ref) (fun _ => x) (L.value ref x) a b hab (fun _ => hx) (fun _ => rfl)
    (Or.inl (by intro t z; cases z.down))
  exact ⟨m.forward ref x,hm PUnit.unit⟩

include D P normal hom nonhard in
/-- The earlier output compactness now needs only the actual essential
    binary seed, not a separate section-dichotomy hypothesis. -/
theorem injection_of_nonhard (hJ : FiniteFamily J) (multi : Multicolour L ref) (f : Binary L)
    (hfirst : ∃ a b y, f.act ref a y ≠ f.act ref b y)
    (hsecond : ∃ x a b, f.act ref x a ≠ f.act ref x b) :
    ∃ k : Binary L, Function.Injective (fun p : RefInput L ref => k.act ref p.1 p.2) :=
  ambient_injection L ref hJ hom (SafeBandProfiles.fibreLink L D ref)
    (section_of_nonhard L ref D P normal hom nonhard hJ multi) f hfirst hsecond

include D P normal hom nonhard in
/-- Directly discharge the section premise in the finite-grid caller. -/
theorem grid_of_nonhard (hJ : FiniteFamily J) (multi : Multicolour L ref) (f : Binary L)
    (hfirst : ∃ a b y, f.act ref a y ≠ f.act ref b y)
    (hsecond : ∃ x a b, f.act ref x a ≠ f.act ref x b) (m : Nat) :
    ∃ k : Binary L, Nonempty (Grid (refOutput L k.run ref) m) := by
  obtain ⟨a,_⟩ := show ∃ a : RefValue L ref, True from by
    obtain ⟨a,_,_,_⟩ := hfirst
    exact ⟨a,trivial⟩
  let : Nonempty Q := ⟨a.val⟩
  exact ambient_grid L ref hJ hom (SafeBandProfiles.fibreLink L D ref)
    (section_of_nonhard L ref D P normal hom nonhard hJ multi) f hfirst hsecond
    (image_dense L ref P normal hom ⟨refPoint L a,refPoint_domain L a⟩) m

end Native
end NspFormalization.StandardNativeRowSectionDichotomy
