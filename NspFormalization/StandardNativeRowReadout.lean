import NspFormalization.StandardNativeRowCompleteness

namespace NspFormalization.StandardNativeRowReadout

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardParentQueries (Values All)
open StandardRowStateSize (ChildState)
open StandardNativeRowCompleteness
open HierarchicalProjectionReadout SafeBandCharts SafeBandCorrespondence SafeBandProjectedAP
open BinaryExtraction Cslib.Complexity
open Cslib.Logic.PL hiding occurrences
attribute [local instance] Atlas.order

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)

/-- The order on each chart is the transported native orientation. -/
noncomputable def orderedAtlas : (p : Level (A := A)) → Atlas (levelChart H p) (Component H p)
  | none => coherentAtlas H.rootAtlas H.rootBase (SafeBandGeometry.root_trans A)
  | some p => coherentAtlas (H.properAtlas p) (H.properBase p) (SafeBandGeometry.parentTrans (H.rep p) hom)

theorem together_iff (p : Level (A := A)) (k : Component H p) {s t : S} (x : X s) (y : X t) :
    TogetherAt (orderedAtlas H p) k x y ↔ H.Together (atRank H p k) x y := by
  cases p with
  | none => exact coherent_togetherAt H.rootAtlas H.rootBase (SafeBandGeometry.root_trans A) k x y
  | some p => exact coherent_togetherAt (H.properAtlas p) (H.properBase p) (SafeBandGeometry.parentTrans (H.rep p) hom) k x y

theorem strict_iff (p : Level (A := A)) (k : Component H p) {s t : S} (x : X s) (y : X t) :
    StrictAt (orderedAtlas H p) k x y ↔ H.Strict (atRank H p k) x y := by
  cases p with
  | none => exact coherent_strictAt H.rootAtlas H.rootBase (SafeBandGeometry.root_trans A) k x y
  | some p => exact coherent_strictAt (H.properAtlas p) (H.properBase p) (SafeBandGeometry.parentTrans (H.rep p) hom) k x y

theorem oriented_iff (p : Level (A := A)) (k : Component H p) {s t : S} (x : X s) (y : X t) :
    LtAt (orderedAtlas H p) k x y ↔ H.Oriented (atRank H p k) x y := by
  cases p <;> rfl

variable (p : Level (A := A))

theorem chart_strict_iff {k j : Component H p} {q : Parent H p} {s t : S} {x : X s} {y : X t}
    (hx : ((orderedAtlas H p).chart k q).Domain s x) (hy : ((orderedAtlas H p).chart k q).Domain t y) :
    H.Strict (atRank H p j) x y ↔ j = k ∧
      ((orderedAtlas H p).chart k q).value s x ≠ ((orderedAtlas H p).chart k q).value t y := by
  rw [← strict_iff H p j x y]
  constructor
  · rintro ⟨r,hx',_,hn,_⟩
    obtain ⟨hk,hq⟩ := (orderedAtlas H p).same_chart hx' hx
    change j = k at hk
    change r = q at hq
    subst j
    subst r
    exact ⟨rfl,hn⟩
  · rintro ⟨rfl,hn⟩
    exact ⟨q,hx,hy,hn,rfl⟩

theorem chart_oriented_iff {k j : Component H p} {q : Parent H p} {s t : S} {x : X s} {y : X t}
    (hx : ((orderedAtlas H p).chart k q).Domain s x) (hy : ((orderedAtlas H p).chart k q).Domain t y) :
    H.Oriented (atRank H p j) x y ↔ j = k ∧
      ((orderedAtlas H p).chart k q).value s x < ((orderedAtlas H p).chart k q).value t y := by
  rw [← oriented_iff H p j x y]
  constructor
  · rintro ⟨r,hx',_,hl⟩
    obtain ⟨hk,hq⟩ := (orderedAtlas H p).same_chart hx' hx
    subst j
    subst r
    exact ⟨rfl,hl⟩
  · rintro ⟨rfl,hl⟩
    exact ⟨q,hx,hy,hl⟩

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]

/-- A positive inhabited display belongs to one actual oriented chart. -/
theorem common_display {d : Nat} (P I : Packet A)
    (hv : valid (d+1) (P.1 ++ P.2) = true) (extra : Input A)
    (hc : valid d (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
    (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
    (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)
    (g : Values X) (hg : All g I.2) (D : Nat) (hD : D ≠ 0)
    (a : Tag S) (ha : a ∈ occurrences I) (hd : display a.2 = D) :
    ∃ (k : Component H p) (q : Parent H p), ∀ b ∈ occurrences I, display b.2 = D →
      ((orderedAtlas H p).chart k q).Domain b.1 (g b.1 b.2) := by
  have hpos : display a.2 ≠ 0 := fun h => hD (hd.symm.trans h)
  obtain ⟨k,hk⟩ := display_together H p I P hv extra hc he hs g hg a a ha ha hpos rfl
  obtain ⟨q,hx,_⟩ := (together_iff H p k _ _).mpr hk
  refine ⟨k,q,?_⟩
  intro b hb hbd
  obtain ⟨j,hj⟩ := display_together H p I P hv extra hc he hs g hg a b ha hb hpos (hd.trans hbd.symm)
  obtain ⟨r,hx',hy⟩ := (together_iff H p j _ _).mpr hj
  obtain ⟨hk',hq'⟩ := (orderedAtlas H p).same_chart hx' hx
  subst j
  subst r
  exact hy

/-- Literal child labels are tied at the current level. -/
def ChildTies (I : Packet A) (g : Values X) : Prop :=
  ∀ k : Component H p, ∀ a ∈ occurrences I, ∀ b ∈ occurrences I,
    display a.2 = display b.2 → child a.2 = child b.2 →
    ¬ H.Strict (atRank H p k) (g a.1 a.2) (g b.1 b.2)

/-- A common actual chart and a readout of every child label. Labels not
    represented in this display can use any value of this same chart. -/
structure DisplayRead (I : Packet A) (g : Values X) (D : Nat) where
  k : Component H p
  q : Parent H p
  domain : ∀ a ∈ occurrences I, display a.2 = D →
    ((orderedAtlas H p).chart k q).Domain a.1 (g a.1 a.2)
  read : (c : Nat) → (orderedAtlas H p).Value k q
  agrees : ∀ a ∈ occurrences I, display a.2 = D →
    read (child a.2) = ((orderedAtlas H p).chart k q).value a.1 (g a.1 a.2)

/-- Real readouts exist independently of any arbitrary representative choices. -/
theorem display_read {d : Nat} (P I : Packet A)
    (hv : valid (d+1) (P.1 ++ P.2) = true) (extra : Input A)
    (hc : valid d (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
    (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
    (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)
    (g : Values X) (hg : All g I.2) (ht : ChildTies H p I g) (D : Nat) (hD : D ≠ 0)
    (a : Tag S) (ha : a ∈ occurrences I) (hd : display a.2 = D) :
    Nonempty (DisplayRead H p I g D) := by
  classical
  obtain ⟨k,q,hall⟩ := common_display H p P I hv extra hc he hs g hg D hD a ha hd
  let pick (c : Nat) : Tag S := if h : ∃ b ∈ occurrences I, display b.2 = D ∧ child b.2 = c then
    Classical.choose h else a
  have pm (c : Nat) : pick c ∈ occurrences I ∧ display (pick c).2 = D := by
    unfold pick
    split
    · rename_i h
      exact ⟨(Classical.choose_spec h).1,(Classical.choose_spec h).2.1⟩
    · exact ⟨ha,hd⟩
  have pc (b : Tag S) (hb : b ∈ occurrences I) (hbd : display b.2 = D) :
      child (pick (child b.2)).2 = child b.2 := by
    unfold pick
    split
    · rename_i h
      exact (Classical.choose_spec h).2.2
    · rename_i h
      exact (h ⟨b,hb,hbd,rfl⟩).elim
  let value (c : Nat) := ((orderedAtlas H p).chart k q).value (pick c).1 (g (pick c).1 (pick c).2)
  refine ⟨⟨k,q,hall,value,?_⟩⟩
  intro b hb hbd
  let e := pick (child b.2)
  have hem : e ∈ occurrences I := (pm _).1
  have hed : display e.2 = D := (pm _).2
  have hec : child e.2 = child b.2 := pc b hb hbd
  change ((orderedAtlas H p).chart k q).value e.1 (g e.1 e.2) =
    ((orderedAtlas H p).chart k q).value b.1 (g b.1 b.2)
  by_contra hn
  exact ht k e hem b hb (hed.trans hbd.symm) hec
    ((chart_strict_iff H p (hall e hem hed) (hall b hb hbd)).mpr ⟨rfl,hn⟩)

namespace DisplayRead
variable {I : Packet A} {g : Values X} {D : Nat} (R : DisplayRead H p I g D)

omit [Finite H.RootType] [∀ k, Finite (H.ProperType k)] in
theorem read_eq_iff (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (had : display a.2 = D) (hbd : display b.2 = D) :
    R.read (child a.2) = R.read (child b.2) ↔
      ∀ k : Component H p, ¬ H.Strict (atRank H p k) (g a.1 a.2) (g b.1 b.2) := by
  rw [R.agrees a ha had,R.agrees b hb hbd]
  constructor
  · intro he k hn
    exact ((chart_strict_iff H p (R.domain a ha had) (R.domain b hb hbd)).mp hn).2 he
  · intro hn
    by_contra he
    exact hn R.k ((chart_strict_iff H p (R.domain a ha had) (R.domain b hb hbd)).mpr ⟨rfl,he⟩)

omit [Finite H.RootType] [∀ k, Finite (H.ProperType k)] in
theorem read_lt_iff (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (had : display a.2 = D) (hbd : display b.2 = D) :
    R.read (child a.2) < R.read (child b.2) ↔
      ∃ k : Component H p, H.Oriented (atRank H p k) (g a.1 a.2) (g b.1 b.2) := by
  rw [R.agrees a ha had,R.agrees b hb hbd]
  constructor
  · intro hl
    exact ⟨R.k,(chart_oriented_iff H p (R.domain a ha had) (R.domain b hb hbd)).mpr ⟨rfl,hl⟩⟩
  · rintro ⟨k,hk⟩
    exact ((chart_oriented_iff H p (R.domain a ha had) (R.domain b hb hbd)).mp hk).2

/-- The order on literal labels is the order of the actual child values. -/
noncomputable def sign (x y : Nat) : Ordering := by
  classical
  exact if R.read x < R.read y then .lt else if R.read y < R.read x then .gt else .eq

omit [Finite H.RootType] [∀ k, Finite (H.ProperType k)] in
theorem sign_lt (x y : Nat) : sign H p R x y = .lt ↔ R.read x < R.read y := by
  classical
  by_cases h : R.read x < R.read y
  · simp [sign,h]
  · by_cases h' : R.read y < R.read x <;> simp [sign,h,h']

omit [Finite H.RootType] [∀ k, Finite (H.ProperType k)] in
theorem sign_eq (x y : Nat) : sign H p R x y = .eq ↔ R.read x = R.read y := by
  classical
  rcases lt_trichotomy (R.read x) (R.read y) with h | h | h
  · rw [sign,ite_eq_left h]; simp [ne_of_lt h]
  · rw [sign,h]; simp
  · rw [sign,ite_eq_right (not_lt_of_ge h.le),ite_eq_left h]; simp [ne_of_gt h]

omit [Finite H.RootType] [∀ k, Finite (H.ProperType k)] in
theorem sign_weak (x y : Nat) : sign H p R x y ≠ .gt ↔ R.read x ≤ R.read y := by
  classical
  rcases lt_trichotomy (R.read x) (R.read y) with h | h | h
  · rw [sign,ite_eq_left h]; simp [h.le]
  · rw [sign,h]; simp
  · rw [sign,ite_eq_right (not_lt_of_ge h.le),ite_eq_left h]; simp [not_le_of_gt h]

end DisplayRead
end NspFormalization.StandardNativeRowReadout
