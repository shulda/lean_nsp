import NspFormalization.HierarchicalBracketAvoidance
import NspFormalization.HierarchicalLevelPlacement
import NspFormalization.SafeBandListReduction

namespace NspFormalization.HierarchicalCoherentAvoidance
open SafeBandCharts SafeBandGeometry HierarchicalBracketAvoidance HierarchicalLevelPlacement
open HierarchicalPlacementMotion
open SafeBandCorrespondence SafeBandProjectedAP
open TopSlice CutGeometry CoordinateForest OrbitAvoidance RankTransversal BinaryExtraction
open OrderPlacement OrderPlacement.LocalOrder SafeBandUniform Cslib.Complexity
open ActualCutForest TopCuts SafeComponentOrder SafeComponentIndependence SafeNativeRowCompiler

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
attribute [local instance] Atlas.order

section Protect
variable {Y T I : Type v} {C : Chart A Y} (H : Atlas C T)
variable (t : T) (q : Y) (ref : S) (typ : I → S) (w : ∀ i, X (typ i))
variable (d : CutIndex A) (bad : List (d.Point × d.Point))

/-- The intervals are read in the very chart used for band placement. -/
def KeepsBands (lo hi : I → H.Value t q) (a : Relabelling A) : Prop :=
  ∀ i : Internal (H.chart t q) typ w,
    (H.chart t q).Domain (typ i.val) (a.forward (typ i.val) (w i.val)) ∧
      lo i.val < (H.chart t q).value (typ i.val) (a.forward (typ i.val) (w i.val)) ∧
      (H.chart t q).value (typ i.val) (a.forward (typ i.val) (w i.val)) < hi i.val

/-- Real reference brackets in a placed chart are sufficient for both
    preservation of its intervals and avoidance, when actual coordinate
    ties force child equality in that chart. -/
theorem protect_chart [Finite I] (G : Geometry (H.chart t q) ref)
    (tie : ∀ (x : X ref) (j : I) (f : SafeParentChart.ParentMap d.invariant ref)
      (g : SafeParentChart.ParentMap d.invariant (typ j)),
      (H.chart t q).Domain ref x → f x = g (w j) →
        (H.chart t q).Domain (typ j) (w j) ∧
          (H.chart t q).value ref x = (H.chart t q).value (typ j) (w j))
    (hsrc : DisplayedSources typ w d bad)
    (lo hi : I → H.Value t q)
    (inside : ∀ i : Internal (H.chart t q) typ w,
      lo i.val < (H.chart t q).value (typ i.val) (w i.val) ∧
        (H.chart t q).value (typ i.val) (w i.val) < hi i.val) :
    Nonempty (Protection d bad (KeepsBands H t q typ w lo hi)) := by
  let L := H.chart t q
  obtain ⟨B⟩ := exists_brackets L ref typ w G.dense lo hi inside
  refine ⟨⟨Internal L typ w × Bool,inferInstance,fun b => FramePoint.real ref (B.point b),?_,?_⟩⟩
  · intro b pair hp
    obtain ⟨j,g,he⟩ := hsrc pair hp
    apply FramePoint.real_no_map d ref (B.point b) pair.1
    intro f h
    obtain ⟨hj,ht⟩ := tie (B.point b) j f g (B.point_domain b) (h.trans he.symm)
    exact B.point_fresh b ⟨j,hj⟩ ht
  · intro a ha
    have hfix (b : Internal L typ w × Bool) : a.forward ref (B.point b) = B.point b :=
      (FramePoint.fixes_real ref (B.point b) a).mp (ha b)
    have hl (j : Internal L typ w) : a.forward ref (B.lower j) = B.lower j := hfix (j,false)
    have hr (j : Internal L typ w) : a.forward ref (B.upper j) = B.upper j := hfix (j,true)
    have hd (j : Internal L typ w) : L.Domain (typ j.val) (a.forward (typ j.val) (w j.val)) := by
      have hp := H.parent t q ref _ (B.lower_domain j)
      have he := C.forward_value a hp
      rw [hl j,hp] at he
      have hq : C.action.act a q = q := (Option.some.inj he).symm
      exact ((H.motion t q q a hq).domain _ _).mpr j.property
    exact fun j => ⟨hd j,B.preserve a hl hr hd j⟩

end Protect

section Native
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {Y T : Type v} {C : Chart A Y} {q₀ : Y}
variable (R : T → SelectedRank C q₀) (trans : Hom.Transitive C.action)
variable (hd : DistinctTypes R hom trans normal nonhard)

noncomputable abbrev coherent := coherentAtlas (nativeAtlas R hom trans normal nonhard hd) q₀ trans

/-- Equality of native child readings is independent of the transported
    orientation; hence the native tie lemmas apply to the coherent atlas. -/
theorem coherent_tie (t : T) (q : Y) {s u : S} {x : X s} {y : X u}
    (hx : ((coherent hom normal nonhard R trans hd).chart t q).Domain s x)
    (h : ((R t).localChart hom trans normal nonhard q).Domain u y ∧
      ((R t).localChart hom trans normal nonhard q).value s x =
        ((R t).localChart hom trans normal nonhard q).value u y) :
    ((coherent hom normal nonhard R trans hd).chart t q).Domain u y ∧
      ((coherent hom normal nonhard R trans hd).chart t q).value s x =
        ((coherent hom normal nonhard R trans hd).chart t q).value u y := by
  let H := nativeAtlas R hom trans normal nonhard hd
  have hy := (coherent_domain H q₀ trans t q u y).mpr h.1
  refine ⟨hy,?_⟩
  by_contra hn
  exact ((chartAt_distinct H q₀ trans t q hx hy).mp hn) h.2

end Native

section Instances
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {T I : Type v} [Finite I] (typ : I → S) (w : ∀ i, X (typ i))
variable (d : CutIndex A) (bad : List (d.Point × d.Point))

/-- Coherent proper-chart protection uses the original native geometry
    and actual owner ties, even when raw chart orientations disagree. -/
theorem protect_coherent_canonical (p : CutIndex A) {r₀ : p.Point}
    (R : T → SelectedRank (SafeParentChart.chart p.invariant) r₀)
    (hd : DistinctTypes R hom (parentTrans p hom) normal nonhard)
    (t : T) (q : p.Point) (hn : ¬ CutIndex.Ancestor p d)
    (hsrc : DisplayedSources typ w d bad) :
    let H := coherent hom normal nonhard R (parentTrans p hom) hd;
    ∀ lo hi : I → H.Value t q,
      (∀ i : Internal (H.chart t q) typ w,
        lo i.val < (H.chart t q).value (typ i.val) (w i.val) ∧
          (H.chart t q).value (typ i.val) (w i.val) < hi i.val) →
      Nonempty (Protection d bad (KeepsBands H t q typ w lo hi)) := by
  let H := nativeAtlas R hom (parentTrans p hom) normal nonhard hd
  let H' := coherentAtlas H r₀ (parentTrans p hom)
  dsimp only
  intro lo hi inside
  apply protect_chart H' t q (R t).ref typ w d bad
    (coherentGeometry H r₀ (parentTrans p hom) t q (R t).ref
      (canonicalGeometry p (R t) hom normal nonhard r₀)) ?_ hsrc lo hi inside
  intro x j f g hx he
  exact coherent_tie hom normal nonhard R (parentTrans p hom) hd t q hx
    (canonical_owner_tie hom normal nonhard p (R t) q (typ j) x (w j)
      ((coherent_domain H r₀ (parentTrans p hom) t q _ _).mp hx) d f g hn he)

/-- The root chart needs no proper-parent comparison. -/
theorem protect_coherent_root {r₀ : ULift.{v} Unit}
    (R : T → SelectedRank (rootChart A) r₀)
    (hd : DistinctTypes R hom (root_trans A) normal nonhard)
    (t : T) (q : ULift.{v} Unit) (hsrc : DisplayedSources typ w d bad) :
    let H := coherent hom normal nonhard R (root_trans A) hd;
    ∀ lo hi : I → H.Value t q,
      (∀ i : Internal (H.chart t q) typ w,
        lo i.val < (H.chart t q).value (typ i.val) (w i.val) ∧
          (H.chart t q).value (typ i.val) (w i.val) < hi i.val) →
      Nonempty (Protection d bad (KeepsBands H t q typ w lo hi)) := by
  let H := nativeAtlas R hom (root_trans A) normal nonhard hd
  let H' := coherentAtlas H r₀ (root_trans A)
  dsimp only
  intro lo hi inside
  apply protect_chart H' t q (R t).ref typ w d bad
    (coherentGeometry H r₀ (root_trans A) t q (R t).ref
      (rootGeometry (R t) hom normal nonhard r₀)) ?_ hsrc lo hi inside
  intro x j f g hx he
  exact coherent_tie hom normal nonhard R (root_trans A) hd t q hx
    (root_owner_tie hom normal nonhard (R t) q (typ j) x (w j)
      ((coherent_domain H r₀ (root_trans A) t q _ _).mp hx) d f g he)

end Instances

section FiniteProtection
variable (d : CutIndex A) (bad : List (d.Point × d.Point))

/-- Combining the conditions does not add any hypothetical frame entries. -/
def mapProtection {P Q : Relabelling A → Prop} (H : Protection d bad P)
    (imp : ∀ a, P a → Q a) : Protection d bad Q where
  Index := H.Index
  finite := H.finite
  point := H.point
  safe := H.safe
  preserve a ha := imp a (H.preserve a ha)

/-- A finite family of actual frames gives one finite frame. -/
noncomputable def familyProtection {K : Type v} [Finite K]
    (P : K → Relabelling A → Prop) (hP : ∀ k, Nonempty (Protection d bad (P k))) :
    Protection d bad (fun a => ∀ k, P k a) := by
  classical
  let H (k : K) := (hP k).some
  let : ∀ k, Finite (H k).Index := fun k => (H k).finite
  let : Fintype K := Fintype.ofFinite K
  let (k : K) : Fintype (H k).Index := Fintype.ofFinite _
  exact ⟨Σ k : K, (H k).Index,Finite.of_fintype _,fun i => (H i.1).point i.2,
    fun i => (H i.1).safe i.2,fun a ha k => (H k).preserve a (fun i => ha ⟨k,i⟩)⟩

/-- Join two frames, retaining both conditions. -/
def andProtection {P Q : Relabelling A → Prop}
    (H : Protection d bad P) (J : Protection d bad Q) :
    Protection d bad (fun a => P a ∧ Q a) where
  Index := H.Index ⊕ J.Index
  finite := let _ := H.finite; let _ := J.finite; inferInstance
  point := Sum.elim H.point J.point
  safe := by
    intro i p hp
    cases i with
    | inl i => exact H.safe i p hp
    | inr i => exact J.safe i p hp
  preserve a ha := ⟨H.preserve a (fun i => ha (Sum.inl i)),J.preserve a (fun i => ha (Sum.inr i))⟩

end FiniteProtection

section ParentValues
variable {Y I : Type v} (C : Chart A Y) (typ : I → S) (w : ∀ i, X (typ i))

/-- Only actually displayed coordinate values are included, even when
    some real sorts do not carry the coordinate. -/
abbrev Values := {q : Y // ∃ i : I, C.value (typ i) (w i) = some q}

theorem finite_values [Finite I] : Finite (Values C typ w) := by
  classical
  apply Finite.of_injective (fun q : Values C typ w => q.property.choose)
  intro x y he
  apply Subtype.ext
  have hx := x.property.choose_spec
  have hy := y.property.choose_spec
  change x.property.choose = y.property.choose at he
  rw [he] at hx
  exact Option.some.inj (hx.symm.trans hy)

def KeepsParents (a : Relabelling A) : Prop :=
  ∀ i, C.value (typ i) (a.forward (typ i) (w i)) = C.value (typ i) (w i)

/-- Fixing the actual finite set of parent values preserves every optional
    readout, including the absence of a map on an unselected sort. -/
theorem keepsParents_of_fixed (a : Relabelling A)
    (hf : ∀ q : Values C typ w, C.action.act a q.val = q.val) : KeepsParents C typ w a := by
  intro i
  rw [C.equivariant]
  cases he : C.value (typ i) (w i) with
  | none => rfl
  | some q => exact congrArg some (hf ⟨q,i,he⟩)

end ParentValues

section OwnerProtection
variable {I : Type v} [Finite I] (typ : I → S) (w : ∀ i, X (typ i))
variable (d : CutIndex A) (bad : List (d.Point × d.Point))

/-- All earlier actual owner coordinates form a finite safe frame. -/
def ownerProtection (p : CutIndex A) (hn : ¬ CutIndex.Ancestor p d) :
    Protection d bad (KeepsParents (SafeParentChart.chart p.invariant) typ w) where
  Index := Values (SafeParentChart.chart p.invariant) typ w
  finite := finite_values _ typ w
  point := fun q => FramePoint.owner p q.val
  safe := fun q pair _ => FramePoint.owner_no_map p d q.val pair.1 hn
  preserve a ha := keepsParents_of_fixed _ typ w a ha

end OwnerProtection

section AtlasProtection
variable {Y T I : Type v} {C : Chart A Y} (H : Atlas C T)
variable (typ : I → S) (w : ∀ i, X (typ i))
variable {n : T → Nat} (labels : ∀ t, I → Fin (n t))
variable (lo hi : ∀ t q, Fin (n t) → H.Value t q)

/-- Forward preservation is enough for each nonempty represented chart;
    the separately fixed parent readouts exclude new internal points. -/
def KeepsLevel (a : Relabelling A) : Prop :=
  ∀ t q, KeepsBands H t q typ w (fun i => lo t q (labels t i)) (fun i => hi t q (labels t i)) a

/-- The actual membership in every chart is unchanged if the actual
    parent readings are unchanged. This includes empty charts. -/
theorem keeps_domain (a : Relabelling A) (hp : KeepsParents C typ w a) (t : T) (q : Y) (i : I) :
    (H.chart t q).Domain (typ i) (w i) ↔
      (H.chart t q).Domain (typ i) (a.forward (typ i) (w i)) := by
  by_cases hq : C.value (typ i) (w i) = some q
  · have hm := C.forward_value a hq
    have he := hp i
    rw [hq,hm] at he
    exact ((H.motion t q q a (Option.some.inj he)).domain _ _).symm
  · exact ⟨fun h => (hq (H.parent t q _ _ h)).elim,
      fun h => (hq ((hp i).symm.trans (H.parent t q _ _ h))).elim⟩

variable (d : CutIndex A) (bad : List (d.Point × d.Point))
variable [Finite T] [Finite I]

/-- Enumerate only actual parents of the moving diagram, then all types
    at those parents. No infinite collection of brackets is pinned. -/
noncomputable def levelProtection
    (hP : ∀ t q, Nonempty (Protection d bad
      (KeepsBands H t q typ w (fun i => lo t q (labels t i)) (fun i => hi t q (labels t i))))) :
    Protection d bad (KeepsLevel H typ w labels lo hi) := by
  let : Finite (Values C typ w) := finite_values C typ w
  let K := T × Values C typ w
  let P (k : K) := KeepsBands H k.1 k.2.val typ w
    (fun i => lo k.1 k.2.val (labels k.1 i)) (fun i => hi k.1 k.2.val (labels k.1 i))
  let B := familyProtection d bad P (fun k => hP k.1 k.2.val)
  apply mapProtection d bad B
  intro a ha t q i
  let r : Values C typ w := ⟨q,i.val,H.parent t q _ _ i.property⟩
  exact ha (t,r) i

end AtlasProtection

section CoherentLevels
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {T I : Type v} [Finite T] [Finite I] (typ : I → S) (w : ∀ i, X (typ i))
variable (d : CutIndex A) (bad : List (d.Point × d.Point))
variable {n : T → Nat} (labels : ∀ t, I → Fin (n t))

/-- Protect all common intervals of a previously placed proper level,
    and keep its actual parent readouts unchanged. -/
theorem protect_canonical_level (p : CutIndex A) {r₀ : p.Point}
    (R : T → SelectedRank (SafeParentChart.chart p.invariant) r₀)
    (hd : DistinctTypes R hom (parentTrans p hom) normal nonhard)
    (hn : ¬ CutIndex.Ancestor p d) (hsrc : DisplayedSources typ w d bad) :
    let H := coherent hom normal nonhard R (parentTrans p hom) hd;
    ∀ lo hi : ∀ t q, Fin (n t) → H.Value t q,
      (∀ t q (i : Internal (H.chart t q) typ w),
        lo t q (labels t i.val) < (H.chart t q).value (typ i.val) (w i.val) ∧
          (H.chart t q).value (typ i.val) (w i.val) < hi t q (labels t i.val)) →
      Nonempty (Protection d bad (fun a => KeepsParents (SafeParentChart.chart p.invariant) typ w a ∧
        KeepsLevel H typ w labels lo hi a)) := by
  let H := coherent hom normal nonhard R (parentTrans p hom) hd
  dsimp only
  intro lo hi inside
  let B := levelProtection H typ w labels lo hi d bad (fun t q =>
    protect_coherent_canonical hom normal nonhard typ w d bad p R hd t q hn hsrc
      (fun i => lo t q (labels t i)) (fun i => hi t q (labels t i)) (inside t q))
  exact ⟨andProtection d bad (ownerProtection typ w d bad p hn) B⟩

/-- The root is fixed independently of the moving diagram. -/
theorem protect_root_level {r₀ : ULift.{v} Unit}
    (R : T → SelectedRank (rootChart A) r₀)
    (hd : DistinctTypes R hom (root_trans A) normal nonhard)
    (hsrc : DisplayedSources typ w d bad) :
    let H := coherent hom normal nonhard R (root_trans A) hd;
    ∀ lo hi : ∀ t q, Fin (n t) → H.Value t q,
      (∀ t q (i : Internal (H.chart t q) typ w),
        lo t q (labels t i.val) < (H.chart t q).value (typ i.val) (w i.val) ∧
          (H.chart t q).value (typ i.val) (w i.val) < hi t q (labels t i.val)) →
      Nonempty (Protection d bad (fun a => KeepsParents (rootChart A) typ w a ∧
        KeepsLevel H typ w labels lo hi a)) := by
  let H := coherent hom normal nonhard R (root_trans A) hd
  dsimp only
  intro lo hi inside
  let B := levelProtection H typ w labels lo hi d bad (fun t q =>
    protect_coherent_root hom normal nonhard typ w d bad R hd t q hsrc
      (fun i => lo t q (labels t i)) (fun i => hi t q (labels t i)) (inside t q))
  exact ⟨mapProtection d bad B (fun a ha => ⟨fun _ => rfl,ha⟩)⟩

end CoherentLevels

section RealBase
variable {V : S → Type v} (base : Assignment V X)
variable (d : CutIndex A)

def baseFrame (i : Sigma V) : FramePoint A := FramePoint.real i.1 (base i.1 i.2)

/-- Infinite orbit over the shared actual real base. -/
abbrev Free (y : d.Point) := Infinite (d.action.Orbit (FramePoint.stabilizer (baseFrame (A := A) base)) y)

def FixesBase (a : Relabelling A) : Prop := ∀ s i, a.forward s (base s i) = base s i

/-- Orbits over a frame do not change under a member of its stabilizer. -/
theorem free_move_iff (a : Relabelling A) (ha : FixesBase base a) (y : d.Point) :
    Free base d (d.action.act a y) ↔ Free base d y := by
  let H := FramePoint.stabilizer (baseFrame (A := A) base)
  have hm : H.mem a := fun i => (FramePoint.fixes_real i.1 (base i.1 i.2) a).mpr (ha i.1 i.2)
  have he (x : d.Point) (g : Relabelling A) (hg : H.mem g) :
      Nonempty (d.action.Orbit H (d.action.act g x) ≃ d.action.Orbit H x) := by
    have fw (z : d.action.Orbit H (d.action.act g x)) : ∃ k, H.mem k ∧ d.action.act k x = z.val := by
      obtain ⟨k,hk,hz⟩ := z.property
      exact ⟨k*g,H.mul_mem hk hg,(d.action.mul_act k g x).trans hz⟩
    have bw (z : d.action.Orbit H x) : ∃ k, H.mem k ∧ d.action.act k (d.action.act g x) = z.val := by
      obtain ⟨k,hk,hz⟩ := z.property
      refine ⟨k*g⁻¹,H.mul_mem hk (H.inv_mem hg),?_⟩
      rw [d.action.mul_act,d.action.inv_act,hz]
    exact ⟨⟨fun z => ⟨z.val,fw z⟩,fun z => ⟨z.val,bw z⟩,
      fun z => Subtype.ext rfl,fun z => Subtype.ext rfl⟩⟩
  obtain ⟨e⟩ := he y a hm
  exact ⟨fun h => let _ := h; Infinite.of_injective e e.injective,
    fun h => let _ := h; Infinite.of_injective e.symm e.symm.injective⟩

end RealBase

section BadList
variable {I : Type v} [Finite I] (typ : I → S) (w : ∀ i, X (typ i))
variable {V : S → Type v} (base : Assignment V X)
variable (d : CutIndex A)

/-- Enumerate exactly the actual displayed values of a type. -/
theorem values_list : ∃ L : List d.Point, ∀ q,
    q ∈ L ↔ ∃ i : I, (SafeParentChart.chart d.invariant).value (typ i) (w i) = some q := by
  classical
  let C := SafeParentChart.chart d.invariant
  let : Finite (Values C typ w) := finite_values C typ w
  let : Fintype (Values C typ w) := Fintype.ofFinite _
  refine ⟨(Finset.univ : Finset (Values C typ w)).toList.map Subtype.val,?_⟩
  intro q
  constructor
  · intro h
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    exact y.property
  · intro h
    exact List.mem_map.mpr ⟨⟨q,h⟩,by simp,rfl⟩

/-- The finite list contains exactly the prohibited equalities whose
    sources are actual nonalgebraic displayed values. -/
theorem bad_list (targets : List d.Point) : ∃ bad : List (d.Point × d.Point), ∀ y z,
    (y,z) ∈ bad ↔ (∃ i : I, (SafeParentChart.chart d.invariant).value (typ i) (w i) = some y) ∧
      Free base d y ∧ z ∈ targets := by
  classical
  obtain ⟨L,hL⟩ := values_list typ w d
  let bad := (L.filter (fun y => decide (Free base d y))).flatMap (fun y => targets.map (fun z => (y,z)))
  refine ⟨bad,?_⟩
  intro y z
  constructor
  · intro h
    obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb',he⟩ := List.mem_map.mp hb
    have e₁ := congrArg Prod.fst he
    have e₂ := congrArg Prod.snd he
    change a = y at e₁
    change b = z at e₂
    subst a; subst b
    have ha' := List.mem_filter.mp ha
    exact ⟨(hL y).mp ha'.1,of_decide_eq_true ha'.2,hb'⟩
  · rintro ⟨hy,hf,hz⟩
    exact List.mem_flatMap.mpr ⟨y,List.mem_filter.mpr ⟨(hL y).mpr hy,decide_eq_true hf⟩,
      List.mem_map.mpr ⟨z,hz,rfl⟩⟩

end BadList

section ActualAvoidance
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {V : S → Type v} (base : Assignment V X) (hV : FiniteFamily V)
variable (d : CutIndex A)

include hV hom normal nonhard in
/-- One actual diagram can avoid a prescribed finite target list, fixing
    its real base and all safe protection conditions. The source list is
    derived from the display; it is not supplied as an avoidance oracle. -/
theorem avoid_diagram {I : Type v} [Finite I] (typ : I → S) (w : ∀ i, X (typ i))
    (P : Relabelling A → Prop)
    (hP : ∀ bad, DisplayedSources typ w d bad → Nonempty (Protection d bad P))
    (targets : List d.Point) :
    ∃ a : Relabelling A, FixesBase base a ∧ P a ∧
      ∀ i y, (SafeParentChart.chart d.invariant).value (typ i) (w i) = some y →
        Free base d y → ∀ z ∈ targets, d.action.act a y ≠ z := by
  let : Finite (Sigma V) := hV.to_finite
  obtain ⟨bad,hbad⟩ := bad_list typ w base d targets
  have hinf (p : d.Point × d.Point) (hp : p ∈ bad) : Free base d p.1 :=
    ((hbad p.1 p.2).mp hp).2.1
  have hsrc : DisplayedSources typ w d bad := by
    intro p hp
    obtain ⟨i,hi⟩ := ((hbad p.1 p.2).mp hp).1
    let f := (HierarchicalRankReadout.parent_map_exists d (typ i) (w i) p.1 hi).some
    rw [SafeParentChart.chart_value d.invariant (full_edge_transitive hom)
      (StandardNonhard.obstructionFree nonhard hom) d.floor f] at hi
    exact ⟨i,f,Option.some.inj hi⟩
  let B := (hP bad hsrc).some
  let : Finite B.Index := B.finite
  obtain ⟨a,ha,hb,havoid⟩ := avoid_over_extension hom normal nonhard (baseFrame base) B.point d bad hinf B.safe
  refine ⟨a,fun s i => (FramePoint.fixes_real s (base s i) a).mp (ha ⟨s,i⟩),B.preserve a hb,?_⟩
  intro i y hy hf z hz
  exact havoid (y,z) ((hbad y z).mpr ⟨⟨i,hy⟩,hf,hz⟩)

end ActualAvoidance

section FamilyAvoidance
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {V : S → Type v} (base : Assignment V X) (hV : FiniteFamily V)
variable (d : CutIndex A)
variable {K : Type v} [Finite K] {I : K → Type v} [∀ k, Finite (I k)]
variable (typ : ∀ k, I k → S) (w : ∀ k i, X (typ k i))

/-- The actual optional coordinate in a relabelled display. -/
noncomputable def movedValue (k : K) (a : Relabelling A) (i : I k) : Option d.Point :=
  (SafeParentChart.chart d.invariant).value (typ k i) (a.forward (typ k i) (w k i))

/-- A common value of distinct diagrams must be algebraic over the base. -/
def SeparatedOn (ks : List K) (a : K → Relabelling A) : Prop :=
  ∀ k ∈ ks, ∀ l ∈ ks, k ≠ l → ∀ i : I k, ∀ j : I l, ∀ y : d.Point,
    movedValue d typ w k (a k) i = some y → movedValue d typ w l (a l) j = some y → ¬ Free base d y

include hV hom normal nonhard in
/-- A finite family is treated one diagram at a time. The only prohibited
    target values are the actual readings in already treated diagrams.
    Earlier frame conditions may depend on the diagram, but are realized
    by finite safe frames for every actual source list. -/
theorem avoid_family (P : K → Relabelling A → Prop)
    (hP : ∀ k bad, DisplayedSources (typ k) (w k) d bad → Nonempty (Protection d bad (P k))) :
    ∃ a : K → Relabelling A, (∀ k, FixesBase base (a k) ∧ P k (a k)) ∧
      ∀ k l, k ≠ l → ∀ i : I k, ∀ j : I l, ∀ y : d.Point,
        movedValue d typ w k (a k) i = some y → movedValue d typ w l (a l) j = some y → ¬ Free base d y := by
  classical
  let C := SafeParentChart.chart d.invariant
  have run (ks : List K) (hn : ks.Nodup) : ∃ a : K → Relabelling A,
      (∀ k ∈ ks, FixesBase base (a k) ∧ P k (a k)) ∧ SeparatedOn base d typ w ks a := by
    induction ks with
    | nil => exact ⟨fun _ => 1,fun _ h => (List.not_mem_nil h).elim,fun _ h => (List.not_mem_nil h).elim⟩
    | cons k ks ih =>
      have hk := (List.nodup_cons.mp hn).1
      obtain ⟨a,ha,hs⟩ := ih (List.nodup_cons.mp hn).2
      let values (l : K) := values_list (typ l) (fun i => (a l).forward (typ l i) (w l i)) d
      let targets := ks.flatMap (fun l => (values l).choose)
      have mem_targets (l : K) (hl : l ∈ ks) (j : I l) (y : d.Point)
          (hy : movedValue d typ w l (a l) j = some y) : y ∈ targets :=
        List.mem_flatMap.mpr ⟨l,hl,((values l).choose_spec y).mpr ⟨j,hy⟩⟩
      obtain ⟨g,hg,hPg,havoid⟩ := avoid_diagram hom normal nonhard base hV d (typ k) (w k) (P k) (hP k) targets
      have new_sep (l : K) (hl : l ∈ ks) (i : I k) (j : I l) (y : d.Point)
          (hy : movedValue d typ w k g i = some y)
          (hz : movedValue d typ w l (a l) j = some y) : ¬ Free base d y := by
        intro hf
        change C.value (typ k i) (g.forward (typ k i) (w k i)) = some y at hy
        rw [C.equivariant] at hy
        cases hread : C.value (typ k i) (w k i) with
        | none => rw [hread] at hy; cases hy
        | some q =>
          rw [hread] at hy
          have he : d.action.act g q = y := Option.some.inj hy
          have hf' : Free base d q := (free_move_iff base d g hg q).mp (he ▸ hf)
          exact havoid i q hread hf' y (mem_targets l hl j y hz) he
      let b (l : K) := if l = k then g else a l
      have bk : b k = g := by simp [b]
      have bold (l : K) (hl : l ∈ ks) : b l = a l := by
        have hne : l ≠ k := fun he => hk (he ▸ hl)
        simp [b,hne]
      refine ⟨b,?_,?_⟩
      · intro l hl
        rcases List.mem_cons.mp hl with hlk | hl
        · subst l
          rw [bk]; exact ⟨hg,hPg⟩
        · rw [bold l hl]; exact ha l hl
      · intro l hl m hm hne i j y hy hz
        rcases List.mem_cons.mp hl with hlk | hl
        · subst l
          rcases List.mem_cons.mp hm with hmk | hm
          · subst m
            exact (hne rfl).elim
          · rw [bk] at hy
            rw [bold m hm] at hz
            exact new_sep m hm i j y hy hz
        · rcases List.mem_cons.mp hm with hmk | hm
          · subst m
            rw [bold l hl] at hy
            rw [bk] at hz
            exact new_sep l hl j i y hz hy
          · rw [bold l hl] at hy
            rw [bold m hm] at hz
            exact hs l hl m hm hne i j y hy hz
  let : Fintype K := Fintype.ofFinite K
  let ks := (Finset.univ : Finset K).toList
  obtain ⟨a,ha,hs⟩ := run ks (Finset.nodup_toList _)
  exact ⟨a,fun k => ha k (by simp [ks]),fun k l h => hs k (by simp [ks]) l (by simp [ks]) h⟩

end FamilyAvoidance

section CommonBands
variable {Y T K : Type v} {C : Chart A Y} (H : Atlas C T)
variable {W : K → S → Type v} {V : S → Type v} {n : T → Nat}
variable (labels : ∀ t k, Sigma (W k) → Fin (n t))
variable (base : Assignment V X) (baseLabels : ∀ t, Sigma V → Fin (n t))

/-- A common system of bands is chosen once, for all diagrams, at every
    parent. It records the actual interval witnesses, not a placement
    oracle. Later avoidance protects these very intervals. -/
structure CommonBands where
  lower : ∀ t q, Fin (n t) → H.Value t q
  upper : ∀ t q, Fin (n t) → H.Value t q
  ordered : ∀ t q b, lower t q b < upper t q b
  separated : ∀ t q b c, b < c → upper t q b ≤ lower t q c
  base_inside : ∀ t q (i : InChart (H.chart t q) base),
    lower t q (baseLabels t i.val) < (H.chart t q).value i.val.1 (base i.val.1 i.val.2) ∧
      (H.chart t q).value i.val.1 (base i.val.1 i.val.2) < upper t q (baseLabels t i.val)

variable {H base baseLabels}

/-- All current diagrams lie inside the previously chosen common bands. -/
def CommonBands.Inside (B : CommonBands H base baseLabels) (w : Lifts (W := W) (X := X)) : Prop :=
  ∀ k t q (i : InChart (H.chart t q) (w k)),
    B.lower t q (labels t k i.val) < (H.chart t q).value i.val.1 (w k i.val.1 i.val.2) ∧
      (H.chart t q).value i.val.1 (w k i.val.1 i.val.2) < B.upper t q (labels t k i.val)

/-- Choose the interval witnesses supplied by the actual level placement. -/
theorem commonBands_of_placed (w : Lifts (W := W) (X := X))
    (hp : ∀ t q, Placed (H.chart t q) (labels t) w base (baseLabels t)) :
    ∃ B : CommonBands H base baseLabels, B.Inside labels w := by
  classical
  let lo (t : T) (q : Y) := (hp t q).choose
  let hi (t : T) (q : Y) := (hp t q).choose_spec.choose
  let B : CommonBands H base baseLabels := ⟨lo,hi,fun t q => (hp t q).choose_spec.choose_spec.1,
    fun t q => (hp t q).choose_spec.choose_spec.2.1,fun t q => (hp t q).choose_spec.choose_spec.2.2.1⟩
  exact ⟨B,fun k t q => (hp t q).choose_spec.choose_spec.2.2.2 k⟩

/-- The same interval witnesses certify common placement after movement. -/
theorem CommonBands.placed (B : CommonBands H base baseLabels)
    {w : Lifts (W := W) (X := X)} (h : B.Inside labels w) :
    ∀ t q, Placed (H.chart t q) (labels t) w base (baseLabels t) := by
  intro t q
  exact ⟨B.lower t q,B.upper t q,B.ordered t q,B.separated t q,B.base_inside t q,fun k => h k t q⟩

/-- Exact earlier parent readings and bracket protection imply that all
    points remain in the common intervals, including charts which were
    empty in some of the diagrams. -/
theorem CommonBands.inside_move (B : CommonBands H base baseLabels)
    (w : Lifts (W := W) (X := X)) (a : K → Relabelling A)
    (h : ∀ k, KeepsParents C (fun i : Sigma (W k) => i.1) (fun i => w k i.1 i.2) (a k) ∧
      KeepsLevel H (fun i : Sigma (W k) => i.1) (fun i => w k i.1 i.2)
        (fun t => labels t k) B.lower B.upper (a k)) :
    B.Inside labels (moved a w) := by
  intro k t q i
  have hd := (keeps_domain H (fun j : Sigma (W k) => j.1) (fun j => w k j.1 j.2)
    (a k) (h k).1 t q i.val).mpr i.property
  exact ((h k).2 t q ⟨i.val,hd⟩).2

end CommonBands

section NativeBands
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {Y K : Type v} {C : Chart A Y} (trans : Hom.Transitive C.action)
variable {W : K → S → Type v} {V : S → Type v} (base : Assignment V X)

/-- The placed native ranks at one level, with the original coherent
    interval witnesses. The labels and band system are fixed while the
    finite diagrams are relabelled. -/
structure NativeBands where
  TypeIndex : Type v
  finite : Finite TypeIndex
  refParent : Y
  ranks : TypeIndex → SelectedRank C refParent
  distinct : DistinctTypes ranks hom trans normal nonhard
  size : TypeIndex → Nat
  labels : ∀ t k, Sigma (W k) → Fin (size t)
  baseLabels : ∀ t, Sigma V → Fin (size t)
  bands : CommonBands (coherent hom normal nonhard ranks trans distinct) base baseLabels

variable {hom normal nonhard trans base}
variable (B : NativeBands (W := W) hom normal nonhard trans base)

noncomputable abbrev NativeBands.atlas := coherent hom normal nonhard B.ranks trans B.distinct

def NativeBands.Inside (w : Lifts (W := W) (X := X)) : Prop := B.bands.Inside B.labels w

def NativeBands.Keeps (w : Lifts (W := W) (X := X)) (k : K) (a : Relabelling A) : Prop :=
  KeepsParents C (fun i : Sigma (W k) => i.1) (fun i => w k i.1 i.2) a ∧
  KeepsLevel B.atlas (fun i : Sigma (W k) => i.1) (fun i => w k i.1 i.2)
    (fun t => B.labels t k) B.bands.lower B.bands.upper a

theorem NativeBands.kept (w : Lifts (W := W) (X := X)) (a : K → Relabelling A)
    (h : ∀ k, B.Keeps w k (a k)) : B.Inside (moved a w) :=
  B.bands.inside_move B.labels w a h

end NativeBands

section NativeFamily
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {K : Type v} [Finite K] {W : K → S → Type v} {V : S → Type v}
variable (base : Assignment V X) (hV : FiniteFamily V)
variable (w : Lifts (W := W) (X := X)) (hW : ∀ k, FiniteFamily (W k))
variable (d : CutIndex A)

include hV hW in
/-- The native avoidance step of the hierarchy: simultaneously keep
    all earlier represented coordinate values and all earlier common
    root/proper bands, using only the actual finite safe frames.
    The index families may be empty. -/
theorem native_avoidance {J L U : Type v} [Finite J] [Finite L] [Finite U]
    (old : L → CutIndex A) (hOld : ∀ l, ¬ CutIndex.Ancestor (old l) d)
    (p : J → CutIndex A) (hp : ∀ j, ¬ CutIndex.Ancestor (p j) d)
    (B : ∀ j, NativeBands (W := W) hom normal nonhard (parentTrans (p j) hom) base)
    (hB : ∀ j, (B j).Inside w)
    (R : U → NativeBands (W := W) hom normal nonhard (root_trans A) base)
    (hR : ∀ u, (R u).Inside w) :
    ∃ a : K → Relabelling A, (∀ k, FixesBase base (a k)) ∧
      (∀ l k, KeepsParents (SafeParentChart.chart (old l).invariant)
        (fun i : Sigma (W k) => i.1) (fun i => w k i.1 i.2) (a k)) ∧
      (∀ j k, KeepsParents (SafeParentChart.chart (p j).invariant)
        (fun i : Sigma (W k) => i.1) (fun i => w k i.1 i.2) (a k)) ∧
      (∀ j, (B j).Inside (moved a w)) ∧ (∀ u, (R u).Inside (moved a w)) ∧
      ∀ k l, k ≠ l → ∀ i : Sigma (W k), ∀ j : Sigma (W l), ∀ y : d.Point,
        (SafeParentChart.chart d.invariant).value i.1 (moved a w k i.1 i.2) = some y →
        (SafeParentChart.chart d.invariant).value j.1 (moved a w l j.1 j.2) = some y → ¬ Free base d y := by
  let (k : K) : Finite (Sigma (W k)) := (hW k).to_finite
  let P (k : K) (a : Relabelling A) :=
    (∀ l, KeepsParents (SafeParentChart.chart (old l).invariant)
      (fun i : Sigma (W k) => i.1) (fun i => w k i.1 i.2) a) ∧
    (∀ j, (B j).Keeps w k a) ∧ (∀ u, (R u).Keeps w k a)
  have protect (k : K) (bad : List (d.Point × d.Point))
      (hsrc : DisplayedSources (fun i : Sigma (W k) => i.1) (fun i => w k i.1 i.2) d bad) :
      Nonempty (Protection d bad (P k)) := by
    let O := familyProtection d bad (fun l a => KeepsParents (SafeParentChart.chart (old l).invariant)
      (fun i : Sigma (W k) => i.1) (fun i => w k i.1 i.2) a)
      (fun l => ⟨ownerProtection (fun i : Sigma (W k) => i.1) (fun i => w k i.1 i.2) d bad (old l) (hOld l)⟩)
    let L' := familyProtection d bad (fun j => (B j).Keeps w k) (fun j => by
      let E := B j
      let : Finite E.TypeIndex := E.finite
      exact protect_canonical_level hom normal nonhard (fun i : Sigma (W k) => i.1) (fun i => w k i.1 i.2)
        d bad (fun t => E.labels t k) (p j) E.ranks E.distinct (hp j) hsrc E.bands.lower E.bands.upper (hB j k))
    let R' := familyProtection d bad (fun u => (R u).Keeps w k) (fun u => by
      let E := R u
      let : Finite E.TypeIndex := E.finite
      exact protect_root_level hom normal nonhard (fun i : Sigma (W k) => i.1) (fun i => w k i.1 i.2)
        d bad (fun t => E.labels t k) E.ranks E.distinct hsrc E.bands.lower E.bands.upper (hR u k))
    exact ⟨andProtection d bad O (andProtection d bad L' R')⟩
  obtain ⟨a,ha,hs⟩ := avoid_family hom normal nonhard base hV d
    (fun _ (i : Sigma _) => i.1) (fun k i => w k i.1 i.2) P protect
  refine ⟨a,fun k => (ha k).1,fun l k => (ha k).2.1 l,fun j k => ((ha k).2.2.1 j).1,
    fun j => (B j).kept w a (fun k => (ha k).2.2.1 j),
    fun u => (R u).kept w a (fun k => (ha k).2.2.2 u),?_⟩
  exact hs

end NativeFamily

end NspFormalization.HierarchicalCoherentAvoidance
