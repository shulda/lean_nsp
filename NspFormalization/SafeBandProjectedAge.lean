import NspFormalization.SafeBandAPAssembly
import NspFormalization.HomogeneousLimit

set_option maxHeartbeats 1500000

namespace NspFormalization.SafeBandProjectedAge
open AgeExtensionSchedule SafeBandCorrespondence SafeBandProjectedAP SafeBandAPAssembly
open TopSlice OrbitAvoidance CoordinateForest ActualCutForest SafeBandCharts SafeBandGeometry
open OrderPlacement OrderPlacement.LocalOrder SafeBandProfiles ExteriorProfiles
open Cslib.Complexity BinaryExtraction SafeBandUnion

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y T : Type v} {C : Chart A Y}
attribute [local instance] Atlas.order

section Language
variable (H : Atlas C T)

theorem diagonal_visible {s : S} (l m : T → Nat) (x : X s) :
    H.project l m x x = Sum.inl (A.identity s) := by
  rw [H.project_visible (by
    rintro ⟨k,hk⟩
    exact hk.2.2.1 rfl)]
  exact congrArg Sum.inl ((A.identity_iff s x x).mpr rfl)

theorem project_identity {s : S} (l m : T → Nat) (x y : X s) :
    H.project l m x y = Sum.inl (A.identity s) ↔ x = y := by
  constructor
  · intro h
    by_cases hh : ∃ k, H.HiddenAt k l m x y
    · obtain ⟨k,hk⟩ := hh
      rw [H.project_hidden hk] at h
      cases h
    · rw [H.project_visible hh] at h
      exact (A.identity_iff s x y).mp (Sum.inl.inj h)
  · rintro rfl
    exact diagonal_visible H l m x

def converseLabel (s u : S) :
    Atlas.ProjectedColour (A := A) s u → Atlas.ProjectedColour (A := A) u s
  | .inl c => .inl (A.converse s u c)
  | .inr p => .inr {e | swap e ∈ p}

theorem hidden_swap {k : T × Y} {s u : S} {l m : T → Nat}
    {x : X s} {y : X u} :
    H.HiddenAt k l m x y ↔ H.HiddenAt k m l y x := by
  constructor <;> rintro ⟨hx,hy,hne,he⟩ <;> exact ⟨hy,hx,hne.symm,he.symm⟩

theorem project_converse {s u : S} (l m : T → Nat) (x : X s) (y : X u) :
    H.project m l y x = converseLabel (A := A) s u (H.project l m x y) := by
  by_cases hh : ∃ k, H.HiddenAt k l m x y
  · obtain ⟨k,hk⟩ := hh
    rw [H.project_hidden hk,H.project_hidden ((hidden_swap H).mp hk)]
    apply congrArg Sum.inr
    ext e
    change (exteriorRule (H.chart k.1 k.2) (H.reader k.1 k.2)).Profile ()
      (A.colour u s y x) e ↔
      (exteriorRule (H.chart k.1 k.2) (H.reader k.1 k.2)).Profile ()
        (A.colour s u x y) (swap e)
    rw [A.colour_converse]
    simpa only [swap_swap] using
      (exteriorRule (H.chart k.1 k.2) (H.reader k.1 k.2)).profile_swap_iff ()
        (show ∃ a b, A.colour s u a b = A.colour s u x y from ⟨x,y,rfl⟩) (swap e)
  · have hh' : ¬ ∃ k, H.HiddenAt k m l y x := by
      rintro ⟨k,hk⟩
      exact hh ⟨k,(hidden_swap H).mpr hk⟩
    rw [H.project_visible hh,H.project_visible hh',A.colour_converse]
    rfl

theorem projected_finite [Finite S] [∀ s u, Finite (A.Colour s u)] (s u : S) :
    Finite (Atlas.ProjectedColour (A := A) s u) := by
  let : Finite (Entry A s u) := entry_finite s u
  infer_instance

end Language

/-- A finite collection of copies of each real sort and the band label
    of a copy in every selected component. -/
structure Scheme (S : Type) {T : Type v} (n : T → Nat) where
  count : S → Nat
  tag : ∀ t s, Fin (count s) → Fin (n t)

variable {n : T → Nat}

abbrev Copy (P : Scheme S n) := Σ s : S, Fin (P.count s)

def copyLanguage (P : Scheme S n) (A : Palette.{0,v,0} S X) :
    Language (Copy P) where
  Colour a b := Atlas.ProjectedColour (A := A) a.1 b.1
  identity a := Sum.inl (A.identity a.1)
  converse a b := converseLabel a.1 b.1

def copyLabels (P : Scheme S n) (c : Copy P) (t : T) : Nat := (P.tag t c.1 c.2).val

section NativeScheme
variable (H : Atlas C T) (hh : (full A).EdgeTransitive) (positive : ∀ t, 0 < n t)

def Participates (s : S) (t : T) : Prop := ∃ q x, (H.chart t q).Domain s x

include hh in
theorem participates_unique {s : S} {t u : T}
    (ht : Participates H s t) (hu : Participates H s u) : t = u := by
  obtain ⟨q,x,hx⟩ := ht
  obtain ⟨r,y,hy⟩ := hu
  exact H.type_of_sort hh hx hy

noncomputable def copyCount (s : S) : Nat := by
  classical
  exact if h : ∃ t, Participates H s t then n (Classical.choose h) else 1

include hh in
theorem count_active {s : S} {t : T} (ht : Participates H s t) :
    copyCount (n := n) H s = n t := by
  classical
  unfold copyCount
  rw [dite_eq_left ⟨t,ht⟩,participates_unique H hh (Classical.choose_spec (show ∃ u, Participates H s u from ⟨t,ht⟩)) ht]

theorem count_inactive {s : S} (hs : ¬ ∃ t, Participates H s t) :
    copyCount (n := n) H s = 1 := by
  classical
  simp [copyCount,hs]

noncomputable def nativeScheme : Scheme S n where
  count := copyCount (n := n) H
  tag t _s i := if h : i.val < n t then ⟨i.val,h⟩ else ⟨0,positive t⟩

include hh in
theorem native_tag {s : S} {t : T} (ht : Participates H s t)
    (i : Fin ((nativeScheme H positive).count s)) :
    ((nativeScheme H positive).tag t s i).val = i.val := by
  have hi := i.isLt
  change i.val < copyCount (n := n) H s at hi
  rw [count_active H hh ht] at hi
  simp [nativeScheme,hi]

end NativeScheme


section FiniteLifts
variable (P : Scheme S n)

/-- Regroup the copied points by original real sort. -/
abbrev Grouped (V : Copy P → Type v) (s : S) := Σ b : Fin (P.count s), V ⟨s,b⟩

def groupLabel {V : Copy P → Type v} (t : T) (i : Sigma (Grouped P V)) : Nat :=
  (P.tag t i.1 i.2.1).val

abbrev Lift (V : Copy P → Type v) := ∀ c, V c → X c.1

def groupAssign {V : Copy P → Type v} (f : Lift (X := X) P V) : Assignment (Grouped P V) X :=
  fun s i => f ⟨s,i.1⟩ i.2

variable (H : Atlas C T)

abbrev Valid {V : Copy P → Type v} (f : Lift (X := X) P V) :=
  LiftValid H (groupLabel P) (groupAssign P f)

abbrev Maximal {V : Copy P → Type v} (f : Lift (X := X) P V) :=
  LiftMaximal H (groupLabel P) (groupAssign P f)

theorem grouped_finite {V : Copy P → Type v} (h : FiniteFamily V) :
    FiniteFamily (Grouped P V) := by
  let : Finite (Sigma V) := h.to_finite
  let : Finite (Sigma (Grouped P V)) := Finite.of_injective
    (fun i : Sigma (Grouped P V) => (⟨⟨i.1,i.2.1⟩,i.2.2⟩ : Sigma V))
    (by intro i j he; exact congrArg (fun x : Sigma V =>
      (⟨x.1.1,⟨x.1.2,x.2⟩⟩ : Sigma (Grouped P V))) he)
  exact FiniteFamily.of_finite

variable {V U : Copy P → Type v}
variable (f : Lift (X := X) P V) (g : Lift (X := X) P U)

theorem valid_pull (e : ∀ c, U c → V c) (he : ∀ c x, g c x = f c (e c x))
    (h : Valid P H f) : Valid P H g := by
  intro k ⟨s,⟨b,x⟩⟩ ⟨r,⟨c,y⟩⟩
  change _ → _ → (P.tag k.1 s b).val < (P.tag k.1 r c).val → _
  simp only [groupAssign,he]
  exact h k ⟨s,⟨b,e ⟨s,b⟩ x⟩⟩ ⟨r,⟨c,e ⟨r,c⟩ y⟩⟩

theorem maximal_pull (e : ∀ c, U c → V c) (he : ∀ c x, g c x = f c (e c x))
    (h : Maximal P H f) : Maximal P H g := by
  rintro k ⟨⟨s,⟨b,x⟩⟩,⟨r,⟨c,y⟩⟩⟩ hh
  have hh' : H.HiddenAt k (copyLabels P ⟨s,b⟩) (copyLabels P ⟨r,c⟩)
      (g ⟨s,b⟩ x) (g ⟨r,c⟩ y) := hh
  rw [he,he] at hh'
  have hm := h k (⟨s,⟨b,e ⟨s,b⟩ x⟩⟩,⟨r,⟨c,e ⟨r,c⟩ y⟩⟩) hh'
  simpa only [ProfileNormalization.colour,groupAssign,he] using hm

/-- An injective finite lift in each copy is a genuine coloured model.
    The same real point is allowed in different copies. -/
noncomputable def modelOf (hf : ∀ c, Function.Injective (f c)) :
    Model.{0,v,0} (copyLanguage P A) where
  Point := V
  colour c d x y := H.project (copyLabels P c) (copyLabels P d) (f c x) (f d y)
  identity_iff c x y := by
    change H.project _ _ _ _ = Sum.inl (A.identity c.1) ↔ _
    exact (project_identity H _ _ _ _).trans ⟨fun h => hf c h,congrArg (f c)⟩
  converse c d x y := project_converse H _ _ _ _

end FiniteLifts

section Family
variable (P : Scheme S n) (H : Atlas C T)

abbrev RealPoint := Σ c : Copy P, X c.1
abbrev Family := Finset (RealPoint (X := X) P)

abbrev Point (F : Family (X := X) P) (c : Copy P) :=
  {x : X c.1 // (⟨c,x⟩ : RealPoint P) ∈ F}

def read (F : Family (X := X) P) : Lift (X := X) P (Point P F) :=
  fun _ x => x.val

theorem point_finite (F : Family (X := X) P) : FiniteFamily (Point P F) := by
  let : Finite (Sigma (Point P F)) := Finite.of_injective
    (fun i : Sigma (Point P F) => (⟨(⟨i.1,i.2.val⟩ : RealPoint P),i.2.property⟩ : {x // x ∈ F}))
    (by
      rintro ⟨c,x⟩ ⟨d,y⟩ h
      have hh := congrArg Subtype.val h
      obtain ⟨hcd,hxy⟩ := Sigma.mk.inj hh
      change c = d at hcd
      subst d
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq hxy))))
  exact FiniteFamily.of_finite

abbrev Index := {F : Family (X := X) P // Valid P H (read P F) ∧ Maximal P H (read P F)}

noncomputable def model (F : Index P H) : Model.{0,v,0} (copyLanguage P A) :=
  modelOf P H (read P F.val) (fun _ _ _ h => Subtype.ext h)

theorem model_finite (F : Index P H) : FiniteFamily (model P H F).Point :=
  point_finite P F.val

def empty : Index P H := ⟨∅,by
  constructor
  · rintro k ⟨s,⟨b,x⟩⟩
    exact (Finset.notMem_empty _ x.property).elim
  · rintro k ⟨⟨s,⟨b,x⟩⟩,_⟩
    exact (Finset.notMem_empty _ x.property).elim⟩

section Image
variable {V : Copy P → Type v} (f : Lift (X := X) P V) (hV : FiniteFamily V)

/-- The finite image of a lift, retaining its copied sort. -/
noncomputable def imageFamily : Family (X := X) P := by
  classical
  let : Finite (Sigma V) := hV.to_finite
  let : Fintype (Sigma V) := Fintype.ofFinite _
  exact Finset.univ.image (fun i : Sigma V => (⟨i.1,f i.1 i.2⟩ : RealPoint P))

theorem mem_image (c : Copy P) (x : V c) :
    (⟨c,f c x⟩ : RealPoint P) ∈ imageFamily P f hV := by
  classical
  unfold imageFamily
  let : Finite (Sigma V) := hV.to_finite
  let : Fintype (Sigma V) := Fintype.ofFinite _
  exact Finset.mem_image.mpr ⟨⟨c,x⟩,Finset.mem_univ _,rfl⟩

theorem image_surj (c : Copy P) (x : Point P (imageFamily P f hV) c) :
    ∃ i : V c, f c i = x.val := by
  classical
  have hx := x.property
  unfold imageFamily at hx
  let : Finite (Sigma V) := hV.to_finite
  let : Fintype (Sigma V) := Fintype.ofFinite _
  obtain ⟨⟨d,i⟩,_,he⟩ := Finset.mem_image.mp hx
  obtain ⟨hd,hi⟩ := Sigma.mk.inj he
  change d = c at hd
  subst d
  exact ⟨i,eq_of_heq hi⟩

noncomputable def preimage (c : Copy P) (x : Point P (imageFamily P f hV) c) : V c :=
  Classical.choose (image_surj P f hV c x)

theorem preimage_eq (c : Copy P) (x : Point P (imageFamily P f hV) c) :
    f c (preimage P f hV c x) = x.val :=
  Classical.choose_spec (image_surj P f hV c x)

noncomputable def imageIndex (hv : Valid P H f) (hm : Maximal P H f) : Index P H :=
  ⟨imageFamily P f hV,
    valid_pull P H f (read P (imageFamily P f hV)) (preimage P f hV)
      (fun c x => (preimage_eq P f hV c x).symm) hv,
    maximal_pull P H f (read P (imageFamily P f hV)) (preimage P f hV)
      (fun c x => (preimage_eq P f hV c x).symm) hm⟩

def imagePoint (c : Copy P) (x : V c) : Point P (imageFamily P f hV) c :=
  ⟨f c x,mem_image P f hV c x⟩

theorem imagePoint_surj (c : Copy P) : Function.Surjective (imagePoint P f hV c) := by
  intro x
  exact ⟨preimage P f hV c x,Subtype.ext (preimage_eq P f hV c x)⟩

end Image
end Family


section Package
variable (P : Scheme S n) (H : Atlas C T)

theorem copy_finite [Finite S] : Finite (Copy P) := by
  infer_instance

theorem index_countable [Finite S] [∀ s, Countable (X s)] :
    Countable (Index P H) := by
  let : Finite (Copy P) := copy_finite P
  let : ∀ c : Copy P, Countable (X c.1) := fun c => inferInstance
  infer_instance

/-- Preserve all colours, including the identity, to obtain an embedding. -/
def embOfColours {M N : Model.{0,v,0} (copyLanguage P A)}
    (e : ∀ c, M.Point c → N.Point c)
    (h : ∀ c d x y, N.colour c d (e c x) (e d y) = M.colour c d x y) :
    Emb M N where
  map := e
  injective c := by
    intro x y he
    apply (M.identity_iff c x y).mp
    rw [← h c c x y,he]
    exact (N.identity_iff c _ _).mpr rfl
  preserves := h

def emptyEmb (F : Index P H) : Emb (model P H (empty P H)) (model P H F) where
  map _ x := (Finset.notMem_empty _ x.property).elim
  injective _ x _ _ := (Finset.notMem_empty _ x.property).elim
  preserves _ _ x _ := (Finset.notMem_empty _ x.property).elim

theorem hereditary_image (M : Model.{0,v,0} (copyLanguage P A))
    (hM : FiniteFamily M.Point) (F : Index P H)
    (e : Emb M (model P H F)) :
    ∃ G : Index P H, Nonempty (Iso M (model P H G)) := by
  let f : Lift (X := X) P M.Point := fun c x => (e.map c x).val
  have hv : Valid P H f := valid_pull P H (read P F.val) f e.map (fun _ _ => rfl) F.property.1
  have hm : Maximal P H f := maximal_pull P H (read P F.val) f e.map (fun _ _ => rfl) F.property.2
  let G := imageIndex P H f hM hv hm
  let i : Emb M (model P H G) :=
    embOfColours P (imagePoint P f hM) (fun c d x y => e.preserves c d x y)
  exact ⟨G,⟨⟨i, imagePoint_surj P f hM⟩⟩⟩

/-- The precise indexed amalgamation interface, discharged by the native
    theorem before any actual age is constructed. -/
def IndexedAP : Prop :=
  ∀ (W : Bool → S → Type v) (I : S → Type v)
    (lab : ∀ t d, Sigma (W d) → Fin (n t))
    (w : ∀ d, Assignment (W d) X)
    (idx : ∀ d s, I s → W d s),
    (∀ d, FiniteFamily (W d)) → FiniteFamily I →
    (∀ d, LiftValid H (labels lab d) (w d)) →
    (∀ d, LiftMaximal H (labels lab d) (w d)) →
    Match H (fun t (i : Sigma I) => labels lab false t ⟨i.1,idx false i.1 i.2⟩)
      (base (idx false) (w false)) (base (idx true) (w true)) →
    (∀ t (i : Sigma I), lab t false ⟨i.1,idx false i.1 i.2⟩ =
      lab t true ⟨i.1,idx true i.1 i.2⟩) →
    ∃ z, Amalgam H (fun t d i => (lab t d i).val) w idx z

theorem amalgam_of_indexed (hAP : IndexedAP (n := n) H)
    (a b c : Index P H) (f : Emb (model P H a) (model P H b))
    (g : Emb (model P H a) (model P H c)) :
    ∃ d : Index P H, ∃ i : Emb (model P H b) (model P H d),
      ∃ j : Emb (model P H c) (model P H d), f.trans i = g.trans j := by
  let F : Bool → Index P H := fun d => Bool.rec b c d
  let V (d : Bool) := Point P (F d).val
  let e : ∀ d, Emb (model P H a) (model P H (F d)) :=
    fun d => Bool.rec (motive := fun d => Emb (model P H a) (model P H (F d))) f g d
  let W (d : Bool) := Grouped P (V d)
  let I := Grouped P (Point P a.val)
  let lab (t : T) (d : Bool) (i : Sigma (W d)) := P.tag t i.1 i.2.1
  let w (d : Bool) := groupAssign P (read P (F d).val)
  let idx (d : Bool) (s : S) (i : I s) : W d s := ⟨i.1,(e d).map ⟨s,i.1⟩ i.2⟩
  have hW (d : Bool) : FiniteFamily (W d) := grouped_finite P (model_finite P H (F d))
  have hI : FiniteFamily I := grouped_finite P (model_finite P H a)
  have hv (d : Bool) : LiftValid H (labels lab d) (w d) := (F d).property.1
  have hm (d : Bool) : LiftMaximal H (labels lab d) (w d) := (F d).property.2
  have he : Match H (fun t (i : Sigma I) => labels lab false t ⟨i.1,idx false i.1 i.2⟩)
      (base (idx false) (w false)) (base (idx true) (w true)) := by
    rintro ⟨s,⟨k,x⟩⟩ ⟨r,⟨l,y⟩⟩
    exact (f.preserves ⟨s,k⟩ ⟨r,l⟩ x y).trans (g.preserves ⟨s,k⟩ ⟨r,l⟩ x y).symm
  obtain ⟨z,hzv,hzm,hshared,hmatch⟩ := hAP W I lab w idx hW hI hv hm he (fun _ _ => rfl)
  let U (c : Copy P) := Σ d : Bool, V d c
  let zf : Lift (X := X) P U := fun c i => z c.1 ⟨i.1,⟨c.2,i.2⟩⟩
  have hU : FiniteFamily U := by
    let : ∀ d, Finite (Sigma (V d)) := fun d => (model_finite P H (F d)).to_finite
    let : Finite (Sigma U) := Finite.of_injective
      (fun i : Sigma U => (⟨i.2.1,⟨i.1,i.2.2⟩⟩ : Σ d : Bool, Sigma (V d)))
      (by intro i j h; exact congrArg (fun x : Σ d : Bool, Sigma (V d) =>
        (⟨x.2.1,⟨x.1,x.2.2⟩⟩ : Sigma U)) h)
    exact FiniteFamily.of_finite
  have huv : Valid P H zf := by
    rintro k ⟨s,⟨i,⟨d,x⟩⟩⟩ ⟨r,⟨j,⟨d',y⟩⟩⟩
    exact hzv k ⟨s,⟨d,⟨i,x⟩⟩⟩ ⟨r,⟨d',⟨j,y⟩⟩⟩
  have hum : Maximal P H zf := by
    rintro k ⟨⟨s,⟨i,⟨d,x⟩⟩⟩,⟨r,⟨j,⟨d',y⟩⟩⟩⟩
    exact hzm k (⟨s,⟨d,⟨i,x⟩⟩⟩,⟨r,⟨d',⟨j,y⟩⟩⟩)
  let D := imageIndex P H zf hU huv hum
  let incl (d : Bool) (c : Copy P) (x : V d c) := imagePoint P zf hU c ⟨d,x⟩
  have hp (d : Bool) (c c' : Copy P) (x : V d c) (y : V d c') :
      (model P H D).colour c c' (incl d c x) (incl d c' y) =
        (model P H (F d)).colour c c' x y :=
    (hmatch d ⟨c.1,⟨c.2,x⟩⟩ ⟨c'.1,⟨c'.2,y⟩⟩).symm
  let i : Emb (model P H b) (model P H D) := embOfColours P (incl false) (hp false)
  let j : Emb (model P H c) (model P H D) := embOfColours P (incl true) (hp true)
  exact ⟨D,i,j,Emb.ext (fun c x => Subtype.ext (hshared c.1 ⟨c.2,x⟩))⟩

noncomputable def age (hAP : IndexedAP (n := n) H) :
    Age.{0,v,0,v} (copyLanguage P A) (Index P H) where
  model := model P H
  finite := model_finite P H
  inhabited := ⟨empty P H⟩
  joint b c := by
    obtain ⟨d,i,j,_⟩ := amalgam_of_indexed P H hAP (empty P H) b c
      (emptyEmb P H b) (emptyEmb P H c)
    exact ⟨d,⟨i,j⟩⟩
  amalgam := amalgam_of_indexed P H hAP

theorem hereditary (hAP : IndexedAP (n := n) H) : (age P H hAP).Hereditary := by
  rintro M hM ⟨F,⟨e⟩⟩
  exact hereditary_image P H M hM F e

end Package

section Actual
variable (H : Atlas C T) (G : AtlasGeometry H) (q₀ : Y) (trans : Hom.Transitive C.action)
variable [Finite T] [Finite S] [DecidableEq S]
variable [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ U : S → Type v, ExtendsFiniteIsomorphisms A U)
variable (normal : ∀ U : S → Type v, TriangleNormal A U)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include G hom normal nonhard in
theorem indexedAP : IndexedAP (n := n) (coherentAtlas H q₀ trans) := by
  intro W I lab w idx hW hI
  exact amalgamate_indexed H G q₀ trans lab w idx hom normal nonhard hW hI

noncomputable def actualAge (P : Scheme S n) :
    Age.{0,v,0,v} (copyLanguage P A) (Index P (coherentAtlas H q₀ trans)) :=
  age P (coherentAtlas H q₀ trans) (indexedAP H G q₀ trans hom normal nonhard)

theorem actualHereditary (P : Scheme S n) :
    (actualAge H G q₀ trans hom normal nonhard P).Hereditary :=
  hereditary P _ _

end Actual


section Limit
variable (P : Scheme S n) (H : Atlas C T)
variable [Finite S] [∀ s, Countable (X s)]

/-- A countable homogeneous limit with exactly the finite projected age. -/
theorem limit_of_indexed (hAP : IndexedAP (n := n) H) :
    ∃ M : Model.{0,v,0} (copyLanguage P A),
      Countable (Sigma M.Point) ∧ M.FiniteExtension ∧
      (∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J) ∧
      ∀ B : Model.{0,v,0} (copyLanguage P A), FiniteFamily B.Point →
        (Nonempty (Emb B M) ↔ ∃ a : Index P H, Nonempty (Iso B (model P H a))) := by
  let : Countable (Index P H) := index_countable P H
  exact HomogeneousLimit.exists_homogeneous_limit (age P H hAP) (hereditary P H hAP)

end Limit

section Native
open SafeNativeRowCompiler
variable [Finite T] [Finite S] [DecidableEq S]
variable [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ U : S → Type v, ExtendsFiniteIsomorphisms A U)
variable (normal : ∀ U : S → Type v, TriangleNormal A U)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (positive : ∀ t, 0 < n t)

noncomputable def canonicalAtlas (c : CutIndex A) (q₀ : c.Point)
    (R : T → SelectedRank (SafeParentChart.chart c.invariant) q₀)
    (hd : DistinctTypes R hom (parentTrans c hom) normal nonhard) :=
  coherentAtlas (nativeAtlas R hom (parentTrans c hom) normal nonhard hd) q₀ (parentTrans c hom)

noncomputable def rootAtlas (q₀ : ULift.{v} Unit)
    (R : T → SelectedRank (rootChart A) q₀)
    (hd : DistinctTypes R hom (root_trans A) normal nonhard) :=
  coherentAtlas (nativeAtlas R hom (root_trans A) normal nonhard hd) q₀ (root_trans A)

theorem canonical_indexedAP (c : CutIndex A) (q₀ : c.Point)
    (R : T → SelectedRank (SafeParentChart.chart c.invariant) q₀)
    (hd : DistinctTypes R hom (parentTrans c hom) normal nonhard) :
    IndexedAP (n := n) (canonicalAtlas hom normal nonhard c q₀ R hd) :=
  indexedAP _ (canonicalInputs hom normal nonhard c R hd) q₀ (parentTrans c hom)
    hom normal nonhard

theorem root_indexedAP (q₀ : ULift.{v} Unit)
    (R : T → SelectedRank (rootChart A) q₀)
    (hd : DistinctTypes R hom (root_trans A) normal nonhard) :
    IndexedAP (n := n) (rootAtlas hom normal nonhard q₀ R hd) :=
  indexedAP _ (rootInputs hom normal nonhard R hd) q₀ (root_trans A)
    hom normal nonhard

/-- The actual copied-sort age at a common canonical parent. -/
noncomputable def canonicalAge (c : CutIndex A) (q₀ : c.Point)
    (R : T → SelectedRank (SafeParentChart.chart c.invariant) q₀)
    (hd : DistinctTypes R hom (parentTrans c hom) normal nonhard) :=
  age (nativeScheme (canonicalAtlas hom normal nonhard c q₀ R hd) positive) _
    (canonical_indexedAP hom normal nonhard c q₀ R hd)

/-- The corresponding construction at the universal root. -/
noncomputable def rootAge (q₀ : ULift.{v} Unit)
    (R : T → SelectedRank (rootChart A) q₀)
    (hd : DistinctTypes R hom (root_trans A) normal nonhard) :=
  age (nativeScheme (rootAtlas hom normal nonhard q₀ R hd) positive) _
    (root_indexedAP hom normal nonhard q₀ R hd)

theorem canonical_hereditary (c : CutIndex A) (q₀ : c.Point)
    (R : T → SelectedRank (SafeParentChart.chart c.invariant) q₀)
    (hd : DistinctTypes R hom (parentTrans c hom) normal nonhard) :
    (canonicalAge hom normal nonhard positive c q₀ R hd).Hereditary :=
  hereditary _ _ _

theorem root_hereditary (q₀ : ULift.{v} Unit)
    (R : T → SelectedRank (rootChart A) q₀)
    (hd : DistinctTypes R hom (root_trans A) normal nonhard) :
    (rootAge hom normal nonhard positive q₀ R hd).Hereditary :=
  hereditary _ _ _

theorem canonical_limit (c : CutIndex A) (q₀ : c.Point)
    (R : T → SelectedRank (SafeParentChart.chart c.invariant) q₀)
    (hd : DistinctTypes R hom (parentTrans c hom) normal nonhard) :
    let H := canonicalAtlas hom normal nonhard c q₀ R hd
    let P := nativeScheme H positive
    ∃ M : Model.{0,v,0} (copyLanguage P A),
      Countable (Sigma M.Point) ∧ M.FiniteExtension ∧
      (∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J) ∧
      ∀ B : Model.{0,v,0} (copyLanguage P A), FiniteFamily B.Point →
        (Nonempty (Emb B M) ↔ ∃ a : Index P H, Nonempty (Iso B (model P H a))) :=
  limit_of_indexed _ _ (canonical_indexedAP hom normal nonhard c q₀ R hd)

theorem root_limit (q₀ : ULift.{v} Unit)
    (R : T → SelectedRank (rootChart A) q₀)
    (hd : DistinctTypes R hom (root_trans A) normal nonhard) :
    let H := rootAtlas hom normal nonhard q₀ R hd
    let P := nativeScheme H positive
    ∃ M : Model.{0,v,0} (copyLanguage P A),
      Countable (Sigma M.Point) ∧ M.FiniteExtension ∧
      (∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J) ∧
      ∀ B : Model.{0,v,0} (copyLanguage P A), FiniteFamily B.Point →
        (Nonempty (Emb B M) ↔ ∃ a : Index P H, Nonempty (Iso B (model P H a))) :=
  limit_of_indexed _ _ (root_indexedAP hom normal nonhard q₀ R hd)

end Native

end NspFormalization.SafeBandProjectedAge
