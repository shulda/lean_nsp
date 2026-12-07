import NspFormalization.SafeBandCharts

set_option maxHeartbeats 1500000

namespace NspFormalization.SafeBandCorrespondence
open TopSlice OrbitAvoidance CoordinateForest
open OrderPlacement OrderPlacement.LocalOrder SafeNativeRowCompiler
open SafeBandCharts SafeBandUniform SafeBandProfiles ExteriorProfiles
open ProfileNormalization SafeBandFamily SafeBandAlignmentFamily
open Cslib.Complexity BinaryExtraction

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y T : Type v} {C : Chart A Y}

/-- Parent-indexed real charts; the native construction below supplies
    the motion and separation properties. -/
structure Atlas (C : Chart A Y) (T : Type v) where
  Frame : T → Y → S → Type v
  anchor : ∀ t q, Assignment (Frame t q) X
  Value : T → Y → Type v
  order : ∀ t q, LinearOrder (Value t q)
  chart : ∀ t q, let _ := order t q; LocalOrder A (anchor t q) (Value t q)
  reader : ∀ t q, let _ := order t q; DomainReader (chart t q)
  parent : ∀ t q s x, (chart t q).Domain s x → C.value s x = some q
  motion : ∀ t q r (a : Relabelling A), C.action.act a q = r →
    ComponentMotion (chart t q) (chart t r) a
  separate : ∀ t u q, t ≠ u → ∀ s x, (chart t q).Domain s x → ¬ (chart u q).Domain s x

attribute [local instance] Atlas.order

namespace Atlas
variable (H : Atlas C T)

theorem same_chart {t u : T} {q r : Y} {s : S} {x : X s}
    (hx : (H.chart t q).Domain s x) (hy : (H.chart u r).Domain s x) :
    t = u ∧ q = r := by
  have he := Option.some.inj ((H.parent t q s x hx).symm.trans (H.parent u r s x hy))
  subst r
  exact ⟨by by_contra hn; exact H.separate t u q hn s x hx hy,rfl⟩

variable (hh : (full A).EdgeTransitive)

include hh in
/-- A participating real sort has the same selected type at every
    actual point, and the parent is its actual coordinate. -/
theorem domain_of_sort {t : T} {q : Y} {s : S} {x : X s}
    (hx : (H.chart t q).Domain s x) (y : X s) :
    ∃ r, C.value s y = some r ∧ (H.chart t r).Domain s y := by
  obtain ⟨a,ha⟩ := sort_transitive hh s x y
  change a.forward s x = y at ha
  refine ⟨C.action.act a q,?_,?_⟩
  · rw [← ha,C.forward_value a (H.parent t q s x hx)]
  · rw [← ha]
    exact ((H.motion t q _ a rfl).domain s x).mpr hx

include hh in
theorem type_of_sort {t u : T} {q r : Y} {s : S} {x y : X s}
    (hx : (H.chart t q).Domain s x) (hy : (H.chart u r).Domain s y) :
    t = u := by
  obtain ⟨r',_,hz⟩ := H.domain_of_sort hh hx y
  exact (H.same_chart hz hy).1

include hh in
theorem domain_at_parent {t : T} {q r : Y} {s : S} {x y : X s}
    (hx : (H.chart t q).Domain s x) (hy : C.value s y = some r) :
    (H.chart t r).Domain s y := by
  obtain ⟨r',hr',hz⟩ := H.domain_of_sort hh hx y
  have he := Option.some.inj (hr'.symm.trans hy)
  exact he ▸ hz

include hh in
/-- Distinctness of child readouts is detected by the fine colour,
    even between different actual parents and chosen order orientations. -/
theorem distinct_of_colour {t : T} {q r : Y} {s u : S}
    {x : X s} {y : X u} {x' : X s} {y' : X u}
    (hx : (H.chart t q).Domain s x) (hy : (H.chart t q).Domain u y)
    (hx' : (H.chart t r).Domain s x')
    (he : A.colour s u x y = A.colour s u x' y') :
    (H.chart t q).value s x ≠ (H.chart t q).value u y ↔
      (H.chart t r).value s x' ≠ (H.chart t r).value u y' := by
  obtain ⟨a,_,ha⟩ := hh s u (x,y) (x',y') he
  have h₁ : a.forward s x = x' := congrArg Prod.fst ha
  have h₂ : a.forward u y = y' := congrArg Prod.snd ha
  have hp := C.forward_value a (H.parent t q s x hx)
  rw [h₁,H.parent t r s x' hx'] at hp
  have hqr : C.action.act a q = r := (Option.some.inj hp).symm
  have hm := (H.motion t q r a hqr).distinct s u x y hx hy
  rw [h₁,h₂] at hm
  exact hm.symm

end Atlas

section Parent
variable (C : Chart A Y) (hh : (full A).EdgeTransitive)

def SameParent {s t : S} (x : X s) (y : X t) : Prop :=
  ∃ q, C.value s x = some q ∧ C.value t y = some q

include hh in
theorem sameParent_fine {s t : S} {x x' : X s} {y y' : X t}
    (he : A.colour s t x y = A.colour s t x' y') :
    SameParent C x y ↔ SameParent C x' y' := by
  constructor
  · rintro ⟨q,hx,hy⟩
    exact C.pair_same_value hh ⟨x,hx⟩ ⟨y,hy⟩ x' y' he
  · rintro ⟨q,hx,hy⟩
    exact C.pair_same_value hh ⟨x',hx⟩ ⟨y',hy⟩ x y he.symm

end Parent

namespace Atlas
variable (H : Atlas C T)
variable {s u : S}

/-- A hidden edge is strictly between child values of the same selected
    type, actual parent, and band. -/
def HiddenAt (k : T × Y) (l m : T → Nat) (x : X s) (y : X u) : Prop :=
  (H.chart k.1 k.2).Domain s x ∧ (H.chart k.1 k.2).Domain u y ∧
  (H.chart k.1 k.2).value s x ≠ (H.chart k.1 k.2).value u y ∧ l k.1 = m k.1

theorem hidden_unique {k j : T × Y} {l m : T → Nat} {x : X s} {y : X u}
    (hk : H.HiddenAt k l m x y) (hj : H.HiddenAt j l m x y) : k = j :=
  let he := H.same_chart hk.1 hj.1
  Prod.ext he.1 he.2

abbrev ProjectedColour (s u : S) := A.Colour s u ⊕ Set (Entry A s u)

def profile (k : T × Y) (c : A.Colour s u) : Set (Entry A s u) :=
  {e | (exteriorRule (H.chart k.1 k.2) (H.reader k.1 k.2)).Profile () c e}

/-- Only the profile, not a parent identifier, orientation or fine
    colour, is retained on hidden edges. -/
noncomputable def project (l m : T → Nat) (x : X s) (y : X u) : ProjectedColour (A := A) s u := by
  classical
  exact if h : ∃ k, H.HiddenAt k l m x y then Sum.inr (H.profile (Classical.choose h) (A.colour s u x y))
    else Sum.inl (A.colour s u x y)

theorem project_hidden {k : T × Y} {l m : T → Nat} {x : X s} {y : X u}
    (hk : H.HiddenAt k l m x y) :
    H.project l m x y = Sum.inr (H.profile k (A.colour s u x y)) := by
  unfold project
  split
  · rename_i h
    rw [H.hidden_unique (Classical.choose_spec h) hk]
  · rename_i h
    exact (h ⟨k,hk⟩).elim

theorem project_visible {l m : T → Nat} {x : X s} {y : X u}
    (h : ¬ ∃ k, H.HiddenAt k l m x y) :
    H.project l m x y = Sum.inl (A.colour s u x y) := by
  classical
  simp [project,h]

theorem hidden_parent {k : T × Y} {l m : T → Nat} {x : X s} {y : X u}
    (hk : H.HiddenAt k l m x y) : SameParent C x y :=
  ⟨k.2,H.parent _ _ _ _ hk.1,H.parent _ _ _ _ hk.2.1⟩

variable (hh : (full A).EdgeTransitive)

theorem match_visible {l m : T → Nat} {x x' : X s} {y y' : X u}
    (he : H.project l m x y = H.project l m x' y')
    (hv : ¬ ∃ k, H.HiddenAt k l m x y) :
    ¬ (∃ j, H.HiddenAt j l m x' y') ∧ A.colour s u x y = A.colour s u x' y' := by
  rw [H.project_visible hv] at he
  have hv' : ¬ ∃ j, H.HiddenAt j l m x' y' := by
    rintro ⟨j,hj⟩
    rw [H.project_hidden hj] at he
    cases he
  rw [H.project_visible hv'] at he
  exact ⟨hv',Sum.inl.inj he⟩

include hh in
theorem match_hidden {k : T × Y} {l m : T → Nat} {x x' : X s} {y y' : X u}
    (he : H.project l m x y = H.project l m x' y')
    (hk : H.HiddenAt k l m x y) :
    ∃ r, H.HiddenAt (k.1,r) l m x' y' ∧
      H.profile k (A.colour s u x y) = H.profile (k.1,r) (A.colour s u x' y') := by
  have h' : ∃ j, H.HiddenAt j l m x' y' := by
    by_contra hv
    rw [H.project_hidden hk,H.project_visible hv] at he
    cases he
  obtain ⟨⟨t,r⟩,hj⟩ := h'
  have ht := H.type_of_sort hh hk.1 hj.1
  change k.1 = t at ht
  subst t
  rw [H.project_hidden hk,H.project_hidden hj] at he
  exact ⟨r,hj,Sum.inr.inj he⟩

include hh in
/-- Equality of projected edge labels retains the full parent-equality
    information; no parent tag is added to the colour. -/
theorem match_parent {l m : T → Nat} {x x' : X s} {y y' : X u}
    (he : H.project l m x y = H.project l m x' y') :
    SameParent C x y ↔ SameParent C x' y' := by
  by_cases h : ∃ k, H.HiddenAt k l m x y
  · obtain ⟨k,hk⟩ := h
    obtain ⟨r,hr,_⟩ := H.match_hidden hh he hk
    exact ⟨fun _ => H.hidden_parent hr,fun _ => H.hidden_parent hk⟩
  · exact sameParent_fine C hh (H.match_visible he h).2

end Atlas

namespace Atlas
variable (H : Atlas C T) (hh : (full A).EdgeTransitive)

include hh in
theorem match_child {t : T} {q r : Y} {s u : S} {l m : T → Nat}
    {x x' : X s} {y y' : X u}
    (hx : (H.chart t q).Domain s x) (hy : (H.chart t q).Domain u y)
    (hx' : (H.chart t r).Domain s x')
    (he : H.project l m x y = H.project l m x' y') :
    ((H.chart t q).value s x ≠ (H.chart t q).value u y) ↔
      ((H.chart t r).value s x' ≠ (H.chart t r).value u y') := by
  by_cases h : ∃ k, H.HiddenAt k l m x y
  · obtain ⟨k,hk⟩ := h
    have hkey : k = (t,q) := let e := H.same_chart hk.1 hx; Prod.ext e.1 e.2
    subst k
    obtain ⟨r',hr,_⟩ := H.match_hidden hh he hk
    have hrq := (H.same_chart hr.1 hx').2
    change r' = r at hrq
    subst r'
    exact ⟨fun _ => hr.2.2.1,fun _ => hk.2.2.1⟩
  · exact H.distinct_of_colour hh hx hy hx' (H.match_visible he h).2

/-- Transport the target profile to the source parent with the already
    checked strict-palette/profile transport. -/
theorem match_profile (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (trans : Hom.Transitive C.action)
    {t : T} {q r : Y} {s u : S} {l m : T → Nat}
    {x x' : X s} {y y' : X u}
    (hx' : (H.chart t r).Domain s x')
    (hk : H.HiddenAt (t,q) l m x y)
    (he : H.project l m x y = H.project l m x' y') :
    (exteriorRule (H.chart t q) (H.reader t q)).Includes ()
      (A.colour s u x y) (A.colour s u x' y') := by
  obtain ⟨r',hr,hprof⟩ := H.match_hidden (full_edge_transitive hom) he hk
  have hrq := (H.same_chart hr.1 hx').2
  change r' = r at hrq
  subst r'
  obtain ⟨a,ha⟩ := trans q r
  have hm := H.motion t q r a ha
  have hs : StrictPalette (H.chart t r) s u (A.colour s u x' y') :=
    ⟨x',y',hr.1,hr.2.1,hr.2.2.1,rfl⟩
  have hs' := (strictPalette_between (H.chart t q) (H.chart t r) a hm s u _).mpr hs
  intro e h
  have hm' : e ∈ H.profile (t,q) (A.colour s u x y) := h
  rw [hprof] at hm'
  exact (profile_between (H.chart t q) (H.chart t r) (H.reader t q) (H.reader t r)
    a hm hom hs' e).mpr hm'

end Atlas

section Native
open SafeComponentOrder RankTransversal RankOrdered ReferenceRankPlacement TopCuts CutMapFactorization
variable {q₀ : Y} (R : T → SelectedRank C q₀)
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (trans : Hom.Transitive C.action)
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

/-- The native selected ranks give the atlas, without assuming
    a family of arbitrary parent charts as additional data. -/
noncomputable def nativeAtlas
    (hd : DistinctTypes R hom trans normal nonhard) : Atlas C T where
  Frame := fun t _ => RefSlot.{0,v} (R t).ref
  anchor := fun t q => unaryAssignment ((R t).representative trans q).val
  Value := fun t q => (R t).Value hom trans normal nonhard q
  order := fun t q => (R t).chartOrder hom trans normal nonhard q
  chart := fun t q => (R t).localChart hom trans normal nonhard q
  reader := fun t q => (R t).reader hom trans normal nonhard q
  parent := fun t q s x hx => (R t).parent_of_domain hom trans normal nonhard q s x hx
  motion := fun t q r a ha => (R t).motion hom trans normal nonhard q r a ha
  separate := by
    intro t u q hne s x hx hy
    obtain ⟨a,ha⟩ := trans q q₀
    exact disjoint_at_base R hom trans normal nonhard hd t u hne s (a.forward s x)
      (((R t).motion hom trans normal nonhard q q₀ a ha).domain s x |>.mpr hx)
      (((R u).motion hom trans normal nonhard q q₀ a ha).domain s x |>.mpr hy)

end Native

section Base
variable (H : Atlas C T)
variable {I : S → Type v} (labels : T → Sigma I → Nat)
variable (w z : Assignment I X)

/-- Exact equality of projected pair labels on the shared base.
    The band labels are attached to the copied vertex types, not points. -/
def Match : Prop :=
  ∀ i j : Sigma I,
    H.project (fun t => labels t i) (fun t => labels t j) (w i.1 i.2) (w j.1 j.2) =
      H.project (fun t => labels t i) (fun t => labels t j) (z i.1 i.2) (z j.1 j.2)

variable (hh : (full A).EdgeTransitive)

include hh in
theorem parent_match (hm : Match H labels w z) (i j : Sigma I) :
    SameParent C (w i.1 i.2) (w j.1 j.2) ↔ SameParent C (z i.1 i.2) (z j.1 j.2) :=
  H.match_parent hh (hm i j)

def ParentRepresented (q : Y) : Prop := ∃ i : Sigma I, C.value i.1 (w i.1 i.2) = some q

/-- When represented, the target parent is forced by the shared base.
    Otherwise the target is immaterial and we use the source parent itself. -/
noncomputable def targetParent (q : Y) : Y := by
  classical
  exact if h : ∃ r, ∃ i : Sigma I,
    C.value i.1 (w i.1 i.2) = some q ∧ C.value i.1 (z i.1 i.2) = some r
    then Classical.choose h else q

include hh in
theorem target_parent_spec (hm : Match H labels w z) {q : Y} (i : Sigma I)
    (hi : C.value i.1 (w i.1 i.2) = some q) :
    C.value i.1 (z i.1 i.2) = some (targetParent (C := C) w z q) := by
  obtain ⟨r,hr,_⟩ := (parent_match H labels w z hh hm i i).mp ⟨q,hi,hi⟩
  unfold targetParent
  split
  · rename_i h
    obtain ⟨j,hj,hj'⟩ := Classical.choose_spec h
    obtain ⟨u,hu,hu'⟩ := (parent_match H labels w z hh hm i j).mp ⟨q,hi,hj⟩
    exact hu.trans (hu'.symm.trans hj')
  · rename_i h
    exact (h ⟨r,i,hi,hr⟩).elim

theorem absent_parent {q : Y} (hn : ¬ ParentRepresented (C := C) w q) :
    targetParent (C := C) w z q = q := by
  unfold targetParent
  split
  · rename_i h
    obtain ⟨i,hi,_⟩ := Classical.choose_spec h
    exact (hn ⟨i,hi⟩).elim
  · rfl

include hh in
theorem target_parent_injective (hm : Match H labels w z) {q r : Y}
    (hq : ParentRepresented (C := C) w q) (hr : ParentRepresented (C := C) w r)
    (he : targetParent (C := C) w z q = targetParent (C := C) w z r) : q = r := by
  obtain ⟨i,hi⟩ := hq
  obtain ⟨j,hj⟩ := hr
  have hi' := target_parent_spec H labels w z hh hm i hi
  have hj' := target_parent_spec H labels w z hh hm j hj
  obtain ⟨p,hp,hp'⟩ := (parent_match H labels w z hh hm i j).mpr
    ⟨targetParent (C := C) w z q,hi',hj'.trans (congrArg some he.symm)⟩
  exact Option.some.inj (hi.symm.trans (hp.trans (hp'.symm.trans hj)))

include hh in
theorem target_domain (hm : Match H labels w z) {t : T} {q : Y} (i : Sigma I)
    (hi : (H.chart t q).Domain i.1 (w i.1 i.2)) :
    (H.chart t (targetParent (C := C) w z q)).Domain i.1 (z i.1 i.2) :=
  H.domain_at_parent hh hi
    (target_parent_spec H labels w z hh hm i (H.parent t q i.1 (w i.1 i.2) hi))

include hh in
theorem target_child (hm : Match H labels w z) {t : T} {q : Y} (i j : Sigma I)
    (hi : (H.chart t q).Domain i.1 (w i.1 i.2))
    (hj : (H.chart t q).Domain j.1 (w j.1 j.2)) :
    ((H.chart t q).value i.1 (w i.1 i.2) ≠ (H.chart t q).value j.1 (w j.1 j.2)) ↔
      ((H.chart t (targetParent (C := C) w z q)).value i.1 (z i.1 i.2) ≠
       (H.chart t (targetParent (C := C) w z q)).value j.1 (z j.1 j.2)) :=
  H.match_child hh hi hj (target_domain H labels w z hh hm i hi) (hm i j)

end Base


section Alignment
variable (H : Atlas C T)
variable {K : Type v} {B : K → Type v} {I W : S → Type v}
variable (key : K → T × Y)

abbrev sourceCharts (k : K) := H.chart (key k).1 (key k).2
abbrev sourceReaders (k : K) := H.reader (key k).1 (key k).2

variable (tags : ∀ k, Sigma W → Option (B k)) (bands : ∀ k, B k → Nat)
variable (idx : ∀ s, I s → W s)
variable (w : Assignment W X) (z : Assignment I X)
variable (labels : T → Sigma I → Nat)

abbrev base : Assignment I X := fun s i => w s (idx s i)

noncomputable abbrev targetCharts (k : K) :=
  H.chart (key k).1 (targetParent (C := C) (base idx w) z (key k).2)

def BaseLabels : Prop :=
  ∀ k (i : Sigma I) b, baseTag tags idx k i = some b → bands k b = labels (key k).1 i

def BaseCover : Prop :=
  ∀ (k : T × Y) (i : Sigma I), (H.chart k.1 k.2).Domain i.1 (base idx w i.1 i.2) →
    ∃ j, key j = k

variable (hw : BandGood (sourceCharts H key) tags bands w)
variable (hl : BaseLabels key tags bands idx labels)

include hw in
theorem tag_domain (k : K) (i : Sigma I) (b : B k)
    (hb : baseTag tags idx k i = some b) :
    (sourceCharts H key k).Domain i.1 (base idx w i.1 i.2) := by
  obtain ⟨_,_,_,hm⟩ := (hw k).2
  exact (hm i.1 (idx i.1 i.2) b hb).1

include hw in
theorem tag_present (k : K) (i : Sigma I)
    (hi : (sourceCharts H key k).Domain i.1 (base idx w i.1 i.2)) :
    ∃ b, baseTag tags idx k i = some b := by
  cases h : baseTag tags idx k i with
  | none => exact ((hw k).1 i.1 (idx i.1 i.2) h hi).elim
  | some b => exact ⟨b,rfl⟩

include hw in
theorem tag_distinct (k : K) (i j : Sigma I) (b c : B k)
    (hb : baseTag tags idx k i = some b) (hc : baseTag tags idx k j = some c) :
    ((sourceCharts H key k).value i.1 (base idx w i.1 i.2) ≠
       (sourceCharts H key k).value j.1 (base idx w j.1 j.2)) ↔ b ≠ c := by
  obtain ⟨val,hv,_,hm⟩ := (hw k).2
  have he := (hm i.1 (idx i.1 i.2) b hb).2
  have hf := (hm j.1 (idx j.1 j.2) c hc).2
  change _ ≠ _ ↔ _
  rw [show (sourceCharts H key k).value i.1 (base idx w i.1 i.2) = val b from he,
      show (sourceCharts H key k).value j.1 (base idx w j.1 j.2) = val c from hf]
  exact ⟨fun h e => h (congrArg val e),fun h e => h (hv e)⟩

include hw hl in
theorem hidden_iff_actual (k : K) (i j : Sigma I) :
    Hidden (tags k) (bands k) (baseEdge idx (i,j)) ↔
      H.HiddenAt (key k) (fun t => labels t i) (fun t => labels t j)
        (base idx w i.1 i.2) (base idx w j.1 j.2) := by
  constructor
  · rintro ⟨b,c,hb,hc,hne,he⟩
    exact ⟨tag_domain H key tags bands idx w hw k i b hb,
      tag_domain H key tags bands idx w hw k j c hc,
      (tag_distinct H key tags bands idx w hw k i j b c hb hc).mpr hne,
      (hl k i b hb).symm.trans (he.trans (hl k j c hc))⟩
  · intro h
    obtain ⟨b,hb⟩ := tag_present H key tags bands idx w hw k i h.1
    obtain ⟨c,hc⟩ := tag_present H key tags bands idx w hw k j h.2.1
    exact ⟨b,c,hb,hc,(tag_distinct H key tags bands idx w hw k i j b c hb hc).mp h.2.2.1,
      (hl k i b hb).trans (h.2.2.2.trans (hl k j c hc).symm)⟩

variable (hh : (full A).EdgeTransitive)
variable (hm : Match H labels (base idx w) z)

include hh hm hw in
/-- The selected part of every source component has exactly the target
    child partition, not just equality of its visible colour lists. -/
theorem target_at (k : K) :
    TargetAt (targetCharts H key idx w z) tags idx z k := by
  have dom (b : B k) (s : S) (x : Selected tags idx k b s) :
      (targetCharts H key idx w z k).Domain s (z s x.val) :=
    target_domain H labels (base idx w) z hh hm ⟨s,x.val⟩
      (tag_domain H key tags bands idx w hw k ⟨s,x.val⟩ b x.property)
  have diff (b c : B k) (s t : S) (x : Selected tags idx k b s) (y : Selected tags idx k c t) :
      (targetCharts H key idx w z k).value s (z s x.val) ≠
        (targetCharts H key idx w z k).value t (z t y.val) ↔ b ≠ c := by
    have h := target_child H labels (base idx w) z hh hm ⟨s,x.val⟩ ⟨t,y.val⟩
      (tag_domain H key tags bands idx w hw k ⟨s,x.val⟩ b x.property)
      (tag_domain H key tags bands idx w hw k ⟨t,y.val⟩ c y.property)
    exact h.symm.trans (tag_distinct H key tags bands idx w hw k ⟨s,x.val⟩ ⟨t,y.val⟩ b c x.property y.property)
  refine ⟨dom,?_,?_⟩
  · intro b s t x y
    by_contra h
    exact (diff b b s t x y).mp h rfl
  · intro b c hne s t x y
    exact (diff b c s t x y).mpr hne

variable (hom : ∀ U : S → Type v, ExtendsFiniteIsomorphisms A U)
variable (trans : Hom.Transitive C.action)

/-- Parent motion is chosen only after the parent correspondence has
    been derived from the exact projected shared diagram. -/
noncomputable def targetMove (k : K) : Relabelling A :=
  Classical.choose (trans (key k).2 (targetParent (C := C) (base idx w) z (key k).2))

theorem target_motion (k : K) :
    ComponentMotion (sourceCharts H key k) (targetCharts H key idx w z k)
      (targetMove key idx w z trans k) :=
  H.motion _ _ _ _ (Classical.choose_spec (trans (key k).2
    (targetParent (C := C) (base idx w) z (key k).2)))

include hw hl hm hom trans in
/-- Exact projected equality supplies the profile-inclusion premise of
    the existing alignment theorem, in the actual source component. -/
theorem compatible (hc : BaseCover H key idx w) :
    Compatible (sourceCharts H key) (sourceReaders H key) tags bands idx w z := by
  refine ⟨?_,?_⟩
  · rintro ⟨i,j⟩ hv
    have hnone : ¬ ∃ k, H.HiddenAt k (fun t => labels t i) (fun t => labels t j)
        (base idx w i.1 i.2) (base idx w j.1 j.2) := by
      rintro ⟨k,hk⟩
      obtain ⟨l,hl'⟩ := hc k i hk.1
      have hh' : H.HiddenAt (key l) (fun t => labels t i) (fun t => labels t j)
          (base idx w i.1 i.2) (base idx w j.1 j.2) := hl'.symm ▸ hk
      exact hv l ((hidden_iff_actual H key tags bands idx w labels hw hl l i j).mpr hh')
    exact (H.match_visible (hm i j) hnone).2.symm
  · rintro k ⟨i,j⟩ hk
    have h := (hidden_iff_actual H key tags bands idx w labels hw hl k i j).mp hk
    have hi := target_domain H labels (base idx w) z (full_edge_transitive hom) hm i h.1
    exact H.match_profile hom trans hi h (hm i j)

end Alignment


section NativeCover
variable {q₀ : Y} (R : T → SelectedRank C q₀)
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (trans : Hom.Transitive C.action)
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hd : DistinctTypes R hom trans normal nonhard)
variable {W : Bool → S → Type v} (w : ∀ d, Assignment (W d) X)
variable {I : S → Type v} (idx : ∀ d s, I s → W d s)

abbrev nativeKey (k : ChartIndex (C := C) (T := T) w) : T × Y := (k.1,k.2.val)

/-- Coverage of the shared base is automatic for the finite native
    chart family, including charts whose parent is absent from the base. -/
theorem native_baseCover (d : Bool) :
    BaseCover (nativeAtlas R hom trans normal nonhard hd) (nativeKey (C := C) (T := T) w)
      (idx d) (w d) := by
  intro k i hi
  obtain ⟨j,hj,hq,_⟩ := cover_chart R hom trans normal nonhard w k.1 k.2 d
    ⟨i.1,idx d i.1 i.2⟩ hi
  exact ⟨j,Prod.ext hj hq⟩

end NativeCover

section ClassificationLabels
variable (H : Atlas C T)
variable {K : Type v} {W : Bool → S → Type v} {I : S → Type v}
variable (key : K → T × Y)
variable (w : ∀ d, Assignment (W d) X)
variable {n : T → Nat} (bands : ∀ t d, Sigma (W d) → Fin (n t))
variable (idx : ∀ d s, I s → W d s)
variable (labels : T → Sigma I → Nat)

abbrev localBands (k : K) (d : Bool) := bands (key k).1 d

theorem classified_baseLabels
    (hv : SafeBandCharts.BandValid (sourceCharts H key) w (localBands key bands))
    (hs : ∀ t d (i : Sigma I), (bands t d ⟨i.1,idx d i.1 i.2⟩).val = labels t i)
    (d : Bool) :
    BaseLabels key (fun k => classify (sourceCharts H key) w k d)
      (fun k b => (blockBand (sourceCharts H key) w (localBands key bands) k d b).val)
      (idx d) labels := by
  intro k i b hb
  have he := band_of_classified (sourceCharts H key) w (localBands key bands) hv k d
    ⟨i.1,idx d i.1 i.2⟩ b hb
  exact (congrArg Fin.val he).trans (hs (key k).1 d i)

end ClassificationLabels

end NspFormalization.SafeBandCorrespondence
