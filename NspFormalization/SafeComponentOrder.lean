import NspFormalization.SafeReferenceCompletion

namespace NspFormalization.SafeComponentOrder
open TopSlice CutRigidity BinaryExtraction OrbitAvoidance
open OrderPlacement OrderPlacement.LocalOrder
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y : Type y} (C : Chart A Y) (q : Y)
variable {Q : Type v} [LinearOrder Q]
variable (act : CutRigidity.Action (Relabelling (C.palette q)) Q)
variable (base : OpenCut Q)

/-- Only sorts with an actual equivariant reading participate. Empty
    sorts cause no difficulty since membership still requires a real point. -/
def HasReading (t : S) : Prop :=
  ∃ f : C.Point q t → OpenCut Q, ∀ g x, f (g.forward t x) = cutAction act g (f x)

/-- Choose one actual reading on each participating sort. The default
    value is used only outside the component. -/
noncomputable def sliceValue (t : S) (x : C.Point q t) : OpenCut Q := by
  classical
  exact if h : HasReading C q act t then Classical.choose h x else base

theorem sliceValue_eq {t : S} (hr : HasReading C q act t) (x : C.Point q t) :
    sliceValue C q act base t x = Classical.choose hr x := by
  classical
  simp [sliceValue,hr]

theorem sliceValue_equivariant {t : S} (hr : HasReading C q act t) (g : Relabelling (C.palette q)) (x : C.Point q t) :
    sliceValue C q act base t (g.forward t x) = cutAction act g (sliceValue C q act base t x) := by
  rw [sliceValue_eq C q act base hr,sliceValue_eq C q act base hr]
  exact Classical.choose_spec hr g x

/-- The actual local component consists of all points in the named
    chart on sorts with a reading, and no other points. -/
def Domain (t : S) (x : X t) : Prop := C.value t x = some q ∧ HasReading C q act t

noncomputable def value (t : S) (x : X t) : OpenCut Q := by
  classical
  exact if h : C.value t x = some q then sliceValue C q act base t ⟨x,h⟩ else base

theorem value_of_slice {t : S} (x : C.Point q t) :
    value C q act base t x.val = sliceValue C q act base t x := by
  classical
  simp [value,x.property]

/-- The actual pair colours in the named parent, including pairs from
    different participating sorts. -/
def SameParent (t r : S) (c : A.Colour t r) : Prop :=
  ∃ x : C.Point q t, ∃ z : C.Point q r, A.colour t r x.val z.val = c

variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
include hh

theorem same_parent_left {t r : S} (x : C.Point q t) (z : X r) :
    SameParent C q t r (A.colour t r x.val z) ↔ C.value r z = some q := by
  constructor
  · rintro ⟨a,b,hab⟩
    obtain ⟨u,hu,hz⟩ := C.pair_same_value (full_edge_transitive hh) a b x.val z hab
    exact hz.trans (hu.symm.trans x.property)
  · intro hz
    exact ⟨x,⟨z,hz⟩,rfl⟩

theorem same_parent_right {t r : S} (x : X t) (z : C.Point q r) :
    SameParent C q t r (A.colour t r x z.val) ↔ C.value t x = some q := by
  constructor
  · rintro ⟨a,b,hab⟩
    obtain ⟨u,hx,hu⟩ := C.pair_same_value (full_edge_transitive hh) a b x z.val hab
    exact hx.trans (hu.symm.trans z.property)
  · intro hx
    exact ⟨⟨x,hx⟩,z,rfl⟩

omit hh in
/-- Membership in the component is an exact list to one real parent
    representative. The sort tag also tests reading existence. -/
def domainList {ref : S} (t r : S) (_ : RefSlot.{0,v} ref t) (c : A.Colour t r) : Prop :=
  HasReading C q act r ∧ SameParent C q t r c

theorem domain_list_iff {ref : S} (p : C.Point q ref) (t : S) (x : X t) :
    domainByLists A (unaryAssignment p.val) t (fun r j => domainList C q act r t j) x ↔ Domain C q act t x := by
  constructor
  · intro hx
    have he := hx ref ⟨⟨rfl⟩⟩
    exact ⟨(same_parent_left C q hh p x).mp he.2,he.1⟩
  · rintro ⟨hx,hr⟩ r ⟨⟨he⟩⟩
    subst r
    exact ⟨hr,(same_parent_left C q hh p x).mpr hx⟩

omit hh in
/-- The strict comparison lists use actual pairs, not a purported fine
    palette on the completed order. -/
def lessList (t r : S) (c : A.Colour t r) : Prop :=
  HasReading C q act t ∧ HasReading C q act r ∧
    ∃ x : C.Point q t, ∃ z : C.Point q r,
      A.colour t r x.val z.val = c ∧
        sliceValue C q act base t x < sliceValue C q act base r z

/-- Real pair alignment inside the actual slice preserves comparisons
    of any two chosen equivariant readings. -/
theorem comparison_reads {t r : S} (x : C.Point q t) (z : C.Point q r)
    (hx : HasReading C q act t) (hz : HasReading C q act r) :
    sliceValue C q act base t x < sliceValue C q act base r z ↔
      lessList C q act base t r (A.colour t r x.val z.val) := by
  constructor
  · intro h
    exact ⟨hx,hz,x,z,rfl,h⟩
  · rintro ⟨_,_,a,b,hab,hlt⟩
    obtain ⟨g,_,hg⟩ := full_edge_transitive (C.homogeneous hh q) t r (a,b) (x,z) hab
    have ha : g.forward t a = x := congrArg Prod.fst hg
    have hb : g.forward r b = z := congrArg Prod.snd hg
    rw [← ha,← hb,sliceValue_equivariant C q act base hx,sliceValue_equivariant C q act base hz]
    exact (cutAction act g).strictMono hlt

/-- The actual mixed LocalOrder, with the original ambient palette and
    one real naming point. All membership/comparison lists are derived. -/
noncomputable def localOrder {ref : S} (p : C.Point q ref) :
    LocalOrder A (unaryAssignment p.val) (OpenCut Q) := by
  refine ⟨value C q act base,domainList C q act,lessList C q act base,?_⟩
  intro t r x z hx hz
  obtain ⟨ha,hra⟩ := (domain_list_iff C q act hh p t x).mp hx
  obtain ⟨hb,hrb⟩ := (domain_list_iff C q act hh p r z).mp hz
  change value C q act base t x < value C q act base r z ↔ _
  rw [value_of_slice C q act base (⟨x,ha⟩ : C.Point q t),value_of_slice C q act base (⟨z,hb⟩ : C.Point q r)]
  exact comparison_reads C q act base hh ⟨x,ha⟩ ⟨z,hb⟩ hra hrb

theorem local_domain {ref : S} (p : C.Point q ref) (t : S) (x : X t) :
    (localOrder C q act base hh p).Domain t x ↔ Domain C q act t x :=
  domain_list_iff C q act hh p t x

/-- A new reference representative can replace the original parent
    naming point without changing the domain test. -/
def fibreLink {ref : S} (p : C.Point q ref) :
    (localOrder C q act base hh p).FibreLink ref := by
  refine ⟨fun t c => HasReading C q act t ∧ SameParent C q t ref c,?_⟩
  intro t x y hy
  have hy' := (local_domain C q act base hh p ref y).mp hy
  rw [local_domain C q act base hh p t x]
  exact ⟨fun hx => ⟨hx.2,(same_parent_right C q hh x (⟨y,hy'.1⟩ : C.Point q ref)).mpr hx.1⟩,
    fun hx => ⟨(same_parent_right C q hh x (⟨y,hy'.1⟩ : C.Point q ref)).mp hx.2,hx.1⟩⟩

/-- A dense chosen reference reading is dense in the actual mixed
    LocalOrder on the original real structure. -/
theorem dense_reference {ref : S} (p : C.Point q ref) (hr : HasReading C q act ref)
    (hd : DenseImage (sliceValue C q act base ref)) :
    ∀ a b : OpenCut Q, a < b → ∃ x : X ref,
      (localOrder C q act base hh p).Domain ref x ∧
        a < (localOrder C q act base hh p).value ref x ∧
        (localOrder C q act base hh p).value ref x < b := by
  intro a b hab
  obtain ⟨x,hax,hxb⟩ := hd a b hab
  refine ⟨x.val,(local_domain C q act base hh p ref x.val).mpr ⟨x.property,hr⟩,?_⟩
  change a < value C q act base ref x.val ∧ value C q act base ref x.val < b
  rw [value_of_slice C q act base x]
  exact ⟨hax,hxb⟩

/-- The gap test of the actual LocalOrder is exactly sufficient for the
    native common-reference anchor condition inside the parent. -/
theorem anchor_condition {ref t : S} (p a b : C.Point q ref) (z : C.Point q t)
    (hs : (localOrder C q act base hh p).SameSide t z.val a.val b.val) :
    SafeReferenceCompletion.AnchorCondition act (fun g x => g.forward t x)
      (sliceValue C q act base ref a) (sliceValue C q act base ref b) z := by
  by_cases hr : HasReading C q act t
  · have hz := (local_domain C q act base hh p t z.val).mpr ⟨z.property,hr⟩
    refine Or.inr ⟨sliceValue C q act base t,sliceValue_equivariant C q act base hr,?_⟩
    rcases hs with h | h | h
    · exact (h hz).elim
    · apply Or.inl
      change value C q act base t z.val < value C q act base ref a.val ∧
        value C q act base t z.val < value C q act base ref b.val at h
      rw [value_of_slice C q act base z,value_of_slice C q act base a,value_of_slice C q act base b] at h
      exact h
    · apply Or.inr
      change value C q act base ref a.val < value C q act base t z.val ∧
        value C q act base ref b.val < value C q act base t z.val at h
      rw [value_of_slice C q act base z,value_of_slice C q act base a,value_of_slice C q act base b] at h
      exact h
  · exact Or.inl hr

end NspFormalization.SafeComponentOrder

namespace NspFormalization.SafeComponentOrder
open TopSlice CutRigidity BinaryExtraction OrbitAvoidance
open OrderPlacement OrderPlacement.LocalOrder CutGeometry RankTransversal RankOrdered
open ReferenceRankPlacement TopCuts CutMapFactorization OrderedRankActions RankSigns
open Cslib.Complexity CoordinateForest
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y : Type y} (C : Chart A Y) (q : Y)
variable {ref : S} {K : Setoid (C.Point q ref)} (hK : IsTop (C.palette q) ref K)
variable (p : C.Point q ref) (U : Data (topAdjacent hK) p)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)

abbrev nativeAct : let _ := U.ownerOrder; CutRigidity.Action (Relabelling (C.palette q)) (Owner (topAdjacent hK) p) :=
  globalAction U (fun _ _ => trivial)

noncomputable def nativeBase : let _ := U.ownerOrder; OpenCut (Owner (topAdjacent hK) p) := by
  let _ := U.ownerOrder
  let _ := U.dense
  let _ := U.noMin
  exact OpenCut.principal (topValue hK p p)

/-- The reference coordinate is the actual ordered top of the selected
    slice, not an independent order on arbitrary quotient labels. -/
noncomputable def nativeOrder : let _ := U.ownerOrder; LocalOrder A (unaryAssignment p.val) (OpenCut (Owner (topAdjacent hK) p)) := by
  let _ := U.ownerOrder
  exact localOrder C q (nativeAct C q hK p U) (nativeBase C q hK p U) hh p

theorem native_ref_exists : let _ := U.ownerOrder; HasReading C q (nativeAct C q hK p U) ref := by
  let _ := U.ownerOrder
  let _ := U.dense
  let _ := U.noMin
  exact ⟨fun x => OpenCut.principal (topValue hK p x),SafeReferenceCompletion.principal_reading hK p U⟩

variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (ht : Hom.Transitive C.action)
include hh hn hno ht

/-- The chosen reading of the reference sort is its canonical principal
    reading, by the already checked native uniqueness theorem. -/
theorem native_reference_value (x : C.Point q ref) :
    let _ := U.ownerOrder
    let _ := U.dense
    let _ := U.noMin
    (nativeOrder C q hK p U hh).value ref x.val = OpenCut.principal (topValue hK p x) := by
  let _ := U.ownerOrder
  let _ := U.dense
  let _ := U.noMin
  let act := nativeAct C q hK p U
  let base := nativeBase C q hK p U
  let : ∀ t, Countable (C.Point q t) := fun _ => Function.Injective.countable Subtype.val_injective
  let : ∀ t r, Finite ((C.palette q).Colour t r) := fun _ _ => inferInstanceAs (Finite (A.Colour _ _))
  have hnC : ∀ I : S → Type v, TriangleNormal (C.palette q) I := fun I => C.triangleNormal ht hn (full_edge_transitive hh) q I
  have hhC := C.homogeneous hh q
  have hnoC := StandardTopSlice.nonhard C q p (full_edge_transitive hh) hno
  have hr := native_ref_exists C q hK p U
  have he := SafeTopAnchor.reading_unique U (fun _ _ => trivial) hnC hhC hnoC p
    (sliceValue C q act base ref) (fun x => OpenCut.principal (topValue hK p x))
    (sliceValue_equivariant C q act base hr) (SafeReferenceCompletion.principal_reading hK p U)
  change value C q act base ref x.val = _
  rw [value_of_slice C q act base x]
  exact congrFun he x

/-- The actual reference readout is dense in the common completion. -/
theorem native_dense : let _ := U.ownerOrder;
    ∀ a b : OpenCut (Owner (topAdjacent hK) p), a < b → ∃ x : X ref,
      (nativeOrder C q hK p U hh).Domain ref x ∧
        a < (nativeOrder C q hK p U hh).value ref x ∧
        (nativeOrder C q hK p U hh).value ref x < b := by
  let _ := U.ownerOrder
  let _ := U.dense
  let _ := U.noMin
  dsimp only
  intro a b hab
  obtain ⟨c,hac,hcb⟩ := OpenCut.principal_dense hab
  obtain ⟨x,hx,hxc⟩ := ExteriorSpokeCuts.value_surj (h := topAdjacent hK) (o := p) c
  have hv : topValue hK p x = c := by
    rw [← hxc,value_of_class hx]
    rfl
  have hdom := (local_domain C q (nativeAct C q hK p U) (nativeBase C q hK p U) hh p ref x.val).mpr
    ⟨x.property,native_ref_exists C q hK p U⟩
  refine ⟨x.val,hdom,?_⟩
  rw [native_reference_value C q hK p U hh hn hno ht x,hv]
  exact ⟨hac,hcb⟩

/-- The forward fine palette of the actual reference fibre is exactly
    the one in its native ordered-top certificate. -/
theorem native_forward (d : A.Colour ref ref) : let _ := U.ownerOrder;
    (nativeOrder C q hK p U hh).Forward (ref := ref) d ↔ U.Forward d := by
  let _ := U.ownerOrder
  let _ := U.dense
  let _ := U.noMin
  let L := nativeOrder C q hK p U hh
  let act := nativeAct C q hK p U
  let base := nativeBase C q hK p U
  have hdom (x : C.Point q ref) : L.Domain ref x.val :=
    (local_domain C q act base hh p ref x.val).mpr ⟨x.property,native_ref_exists C q hK p U⟩
  change L.Forward d ↔ U.Forward d
  constructor
  · rintro ⟨x,y,hx,hy,hxy,hc⟩
    let a : C.Point q ref := ⟨x,((local_domain C q act base hh p ref x).mp hx).1⟩
    let b : C.Point q ref := ⟨y,((local_domain C q act base hh p ref y).mp hy).1⟩
    change L.value ref a.val < L.value ref b.val at hxy
    change (nativeOrder C q hK p U hh).value ref a.val < (nativeOrder C q hK p U hh).value ref b.val at hxy
    rw [native_reference_value C q hK p U hh hn hno ht a,native_reference_value C q hK p U hh hn hno ht b] at hxy
    have hl := OpenCut.principal_strictMono.lt_iff_lt.mp hxy
    have hf := (U.owner_lt (ofClass (topAdjacent hK).upper p ⟨a,trivial⟩) (ofClass (topAdjacent hK).upper p ⟨b,trivial⟩)).mp hl
    exact hc ▸ hf.2
  · intro hd
    obtain ⟨a,b,hab,_,hne⟩ := U.forward_rank hd
    refine ⟨a.val,b.val,hdom a,hdom b,?_,hab⟩
    change (nativeOrder C q hK p U hh).value ref a.val < (nativeOrder C q hK p U hh).value ref b.val
    rw [native_reference_value C q hK p U hh hn hno ht a,native_reference_value C q hK p U hh hn hno ht b]
    apply OpenCut.principal_strictMono
    exact (U.owner_lt (ofClass (topAdjacent hK).upper p ⟨a,trivial⟩) (ofClass (topAdjacent hK).upper p ⟨b,trivial⟩)).mpr ⟨hne,hab.symm ▸ hd⟩

/-- Reference triangles with consistent strict signs are actual ambient
    fine triangles. No mixed quotient realization is assumed. -/
theorem native_triangleFreedom : let _ := U.ownerOrder;
    (nativeOrder C q hK p U hh).TriangleFreedom ref := by
  let _ := U.ownerOrder
  change (nativeOrder C q hK p U hh).TriangleFreedom ref
  intro a b c ha hb hc
  have ha' := (native_forward C q hK p U hh hn hno ht a).mp ha
  have hb' := (native_forward C q hK p U hh hn hno ht b).mp hb
  have hc' := (native_forward C q hK p U hh hn hno ht c).mp hc
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := uniform_triangle U (C.homogeneous hh q)
    (U.forward_rank ha') (U.forward_rank hb') (U.forward_rank hc')
    ⟨fun _ => hb',fun _ => ha'⟩ ⟨fun _ => hc',fun _ => ha'⟩
  exact ⟨x.val,y.val,z.val,hxy,hyz,hxz⟩

end NspFormalization.SafeComponentOrder
