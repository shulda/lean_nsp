import NspFormalization.HierarchicalPlacementMotion

namespace NspFormalization.HierarchicalLevelPlacement
open SafeBandCharts SafeBandGeometry HierarchicalPlacementMotion
open TopSlice CutGeometry CoordinateForest OrbitAvoidance RankTransversal BinaryExtraction
open OrderPlacement OrderPlacement.LocalOrder SafeBandUniform Cslib.Complexity
open ActualCutForest TopCuts SafeComponentOrder SafeComponentIndependence SafeNativeRowCompiler

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Labels
variable {J V W : S → Type v} {e : Assignment J X} {Q : Type v} [LinearOrder Q]
variable (L : LocalOrder A e Q) {n : Nat}
variable (labels : Sigma W → Fin n) (w : Assignment W X)

/-- The order on the bands is respected on the actual displayed children.
    Membership, child equality and block names are read afresh from the chart. -/
def Eligible : Prop := ∀ i j : InChart L w, labels i.val < labels j.val →
  L.value i.val.1 (w i.val.1 i.val.2) < L.value j.val.1 (w j.val.1 j.val.2)

def move (a : Relabelling A) (w : Assignment W X) : Assignment W X := fun s i => a.forward s (w s i)

/-- A relative local move neither creates nor deletes displayed members. -/
theorem domain_move (a : Relabelling A) (h : LocalMove L w a) (s : S) (i : W s) :
    L.Domain s (w s i) ↔ L.Domain s (move a w s i) := by
  refine ⟨h.interior s i,fun hi => ?_⟩
  by_contra hn
  exact hn ((h.exterior s i hn) ▸ hi)

/-- Eligibility can be read after movement in the same actual chart. -/
theorem eligible_move (a : Relabelling A) (h : LocalMove L w a) (hw : Eligible L labels w) :
    Eligible L labels (move a w) := by
  intro i j hij
  have hi := (domain_move L w a h i.val.1 i.val.2).mpr i.property
  have hj := (domain_move L w a h j.val.1 j.val.2).mpr j.property
  apply (L.reads _ _ _ _ i.property j.property).mpr
  dsimp only [move]
  rw [a.preserves]
  exact (L.reads _ _ _ _ hi hj).mp (hw ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij)

theorem eligible_kept (a : Relabelling A) (h : KeepsReadout L w a) (hw : Eligible L labels w) :
    Eligible L labels (move a w) := by
  intro i j hij
  have hi := (h i.val.1 i.val.2).1.mpr i.property
  have hj := (h j.val.1 j.val.2).1.mpr j.property
  change L.value i.val.1 (a.forward i.val.1 (w i.val.1 i.val.2)) <
    L.value j.val.1 (a.forward j.val.1 (w j.val.1 j.val.2))
  rw [← (h i.val.1 i.val.2).2 hi,← (h j.val.1 j.val.2).2 hj]
  exact hw ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij

/-- Actual represented values, with repetitions collapsed. -/
abbrev Block := {q : Q // ∃ i : InChart L w, L.value i.val.1 (w i.val.1 i.val.2) = q}

def group (i : InChart L w) : Block L w := ⟨L.value i.val.1 (w i.val.1 i.val.2),⟨i,rfl⟩⟩

theorem finite_blocks (hW : FiniteFamily W) : Finite (Block L w) := by
  let : Finite (Sigma W) := hW.to_finite
  apply Finite.of_surjective (group L w)
  rintro ⟨q,i,hi⟩
  exact ⟨i,Subtype.ext hi⟩

noncomputable def blockBand (b : Block L w) : Fin n := labels b.property.choose.val

theorem block_band (hw : Eligible L labels w) (i : InChart L w) (b : Block L w)
    (he : L.value i.val.1 (w i.val.1 i.val.2) = b.val) : blockBand L labels w b = labels i.val := by
  have hr := b.property.choose_spec
  rcases lt_trichotomy (blockBand L labels w b) (labels i.val) with h | h | h
  · exact (ne_of_lt (hw b.property.choose i h) (hr.trans he.symm)).elim
  · exact h
  · exact (ne_of_lt (hw i b.property.choose h) (he.trans hr.symm)).elim

variable (base : Assignment V X) (baseLabels : Sigma V → Fin n)
variable (idx : ∀ s, V s → W s)

/-- Build the local placement input from labels on the finite real display.
    No block partition or inter-diagram order needs to be supplied. -/
noncomputable def display (hW : FiniteFamily W) (hw : Eligible L labels w)
    (hbase : ∀ s i, w s (idx s i) = base s i)
    (htag : ∀ s i, labels ⟨s,idx s i⟩ = baseLabels ⟨s,i⟩) :
    BandDisplay L base w n (fun i => baseLabels i.val) where
  Block := Block L w
  finite := finite_blocks L w hW
  group := group L w
  pos := Subtype.val
  band := blockBand L labels w
  reads := fun _ => rfl
  injective := Subtype.val_injective
  ordered := fun b c h => by
    have hb := b.property.choose_spec
    have hc := c.property.choose_spec
    rw [← hb,← hc]
    exact hw b.property.choose c.property.choose h
  left := fun b f h => by
    let i : InChart L w := ⟨⟨f.val.1,idx f.val.1 f.val.2⟩,by rw [hbase]; exact f.property⟩
    have hi : labels i.val = baseLabels f.val := htag _ _
    have hb := b.property.choose_spec
    rw [← hi] at h
    rw [← hb]
    change L.value f.val.1 (base f.val.1 f.val.2) < _
    rw [← hbase f.val.1 f.val.2]
    exact hw i b.property.choose h
  right := fun b f h => by
    let i : InChart L w := ⟨⟨f.val.1,idx f.val.1 f.val.2⟩,by rw [hbase]; exact f.property⟩
    have hi : labels i.val = baseLabels f.val := htag _ _
    have hb := b.property.choose_spec
    rw [← hi] at h
    rw [← hb]
    change _ < L.value f.val.1 (base f.val.1 f.val.2)
    rw [← hbase f.val.1 f.val.2]
    exact hw b.property.choose i h

end Labels

section Chart
variable {J V : S → Type v} {e : Assignment J X} {Q : Type v} [LinearOrder Q]
variable {K : Type v} {W : K → S → Type v}
variable (L : LocalOrder A e Q) {n : Nat}
variable (labels : ∀ k, Sigma (W k) → Fin n) (w : ∀ k, Assignment (W k) X)
variable (base : Assignment V X) (baseLabels : Sigma V → Fin n)

/-- The placed diagram family has one common system of bands. -/
def Placed : Prop := ∃ lo hi : Fin n → Q,
  (∀ b, lo b < hi b) ∧ (∀ b c, b < c → hi b ≤ lo c) ∧
  (∀ i : InChart L base, lo (baseLabels i.val) < L.value i.val.1 (base i.val.1 i.val.2) ∧
    L.value i.val.1 (base i.val.1 i.val.2) < hi (baseLabels i.val)) ∧
  ∀ k (i : InChart L (w k)), lo (labels k i.val) < L.value i.val.1 (w k i.val.1 i.val.2) ∧
    L.value i.val.1 (w k i.val.1 i.val.2) < hi (labels k i.val)

/-- Moves preserving the exact old chart readout preserve its common bands. -/
theorem placed_kept (a : K → Relabelling A) (ha : ∀ k, KeepsReadout L (w k) (a k))
    (hp : Placed L labels w base baseLabels) :
    Placed L labels (fun k => move (a k) (w k)) base baseLabels := by
  obtain ⟨lo,hi,hlt,hsep,hb,hw⟩ := hp
  refine ⟨lo,hi,hlt,hsep,hb,?_⟩
  intro k i
  have h := (ha k i.val.1 i.val.2).1.mpr i.property
  change lo (labels k i.val) < L.value i.val.1 ((a k).forward i.val.1 (w k i.val.1 i.val.2)) ∧
    L.value i.val.1 ((a k).forward i.val.1 (w k i.val.1 i.val.2)) < hi (labels k i.val)
  rw [← (ha k i.val.1 i.val.2).2 h]
  exact hw k ⟨i.val,h⟩

variable [Finite S] [Finite K] [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q] [Nonempty Q]
variable (ref : S) (G : Geometry L ref) (D : DomainReader L)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (idx : ∀ k s, V s → W k s)

include G D hom normal in
/-- The one-chart step requires only the actual labels and eligibility.
    Every diagram uses its own automorphism, with the shared base fixed. -/
theorem place_labels (hV : FiniteFamily V) (hW : ∀ k, FiniteFamily (W k))
    (hb : Eligible L baseLabels base) (hw : ∀ k, Eligible L (labels k) (w k))
    (hbase : ∀ k s i, w k s (idx k s i) = base s i)
    (htag : ∀ k s i, labels k ⟨s,idx k s i⟩ = baseLabels ⟨s,i⟩) :
    ∃ a : K → Relabelling A, (∀ k s i, (a k).forward s (base s i) = base s i) ∧
      (∀ k, LocalMove L (w k) (a k)) ∧ Placed L labels (fun k => move (a k) (w k)) base baseLabels := by
  let T (k : K) := display L (labels k) (w k) base baseLabels (idx k) (hW k) (hw k) (hbase k) (htag k)
  obtain ⟨lo,hi,hlt,hsep,hb',a,hfix,hm,hpoint⟩ :=
    place_family L base ref G D hom normal hV hW w (fun f => baseLabels f.val) hb T
  refine ⟨a,hfix,hm,lo,hi,hlt,hsep,hb',?_⟩
  intro k i
  let j : InChart L (w k) := ⟨i.val,(domain_move L (w k) (a k) (hm k) i.val.1 i.val.2).mpr i.property⟩
  have he : (T k).band ((T k).group j) = labels k i.val := block_band L (labels k) (w k) (hw k) j (group L (w k) j) rfl
  have hh := hpoint k j
  rw [he] at hh
  exact hh

end Chart

section Atlas
variable {V : S → Type v} {K T : Type v} {W : K → S → Type v}
variable {J : T → S → Type v} {e : ∀ t, Assignment (J t) X} {Q : T → Type v}
variable [∀ t, LinearOrder (Q t)]
variable (L : ∀ t, LocalOrder A (e t) (Q t)) {n : T → Nat}
variable (labels : ∀ t k, Sigma (W k) → Fin (n t))
variable (base : Assignment V X) (baseLabels : ∀ t, Sigma V → Fin (n t))
variable (idx : ∀ k s, V s → W k s)
abbrev Lifts := ∀ k, Assignment (W k) X

def moved (a : K → Relabelling A) (w : Lifts (W := W) (X := X)) : Lifts (W := W) (X := X) :=
  fun k => move (a k) (w k)

def Good (w : Lifts (W := W) (X := X)) : Prop := ∀ t k, Eligible (L t) (labels t k) (w k)

def Shared (w : Lifts (W := W) (X := X)) : Prop := ∀ k s i, w k s (idx k s i) = base s i

def PlacedAt (w : Lifts (W := W) (X := X)) (t : T) : Prop := Placed (L t) (labels t) w base (baseLabels t)

/-- A trace uses actual relative chart motions. It records no abstract
    placement hypotheses on other levels of the hierarchy. -/
inductive Trace : Lifts (W := W) (X := X) → Lifts (W := W) (X := X) → Prop
  | refl (w) : Trace w w
  | step {w z} (t : T) (a : K → Relabelling A) (prev : Trace w z)
      (hm : ∀ k, LocalMove (L t) (z k) (a k)) : Trace w (moved a z)

/-- Any property of one diagram invariant under each actual chart motion
    is invariant along the trace, also when the family is empty. -/
theorem Trace.invariant {w z : Lifts (W := W) (X := X)} (h : Trace L w z)
    (P : Lifts (W := W) (X := X) → Prop)
    (step : ∀ t u a, P u → (∀ k, LocalMove (L t) (u k) (a k)) → P (moved a u))
    (hw : P w) : P z := by
  induction h with
  | refl => exact hw
  | step t a _ hl ih => exact step t _ a ih hl

variable [Finite S] [Finite K] [∀ t, DenselyOrdered (Q t)] [∀ t, NoMinOrder (Q t)]
variable [∀ t, NoMaxOrder (Q t)] [∀ t, Nonempty (Q t)]
variable (ref : T → S) (G : ∀ t, Geometry (L t) (ref t)) (D : ∀ t, DomainReader (L t))
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hsep : ∀ t u, t ≠ u → ∀ s x, (L t).Domain s x → ¬ (L u).Domain s x)
variable (hV : FiniteFamily V) (hW : ∀ k, FiniteFamily (W k))

include G D hom normal hV hW hsep in
/-- Place all charts in a finite disjoint atlas, maintaining actual
    eligibility and all earlier common bands in this atlas. -/
theorem place_list (ks : List T) (w : Lifts (W := W) (X := X)) (hw : Good L labels w)
    (hb : ∀ t, Eligible (L t) (baseLabels t) base)
    (hs : Shared base idx w)
    (htag : ∀ t k s i, labels t k ⟨s,idx k s i⟩ = baseLabels t ⟨s,i⟩) :
    ∃ a : K → Relabelling A, (∀ k s i, (a k).forward s (base s i) = base s i) ∧
      Good L labels (moved a w) ∧ Trace L w (moved a w) ∧
      ∀ t ∈ ks, PlacedAt L labels base baseLabels (moved a w) t := by
  classical
  induction ks with
  | nil => exact ⟨fun _ => Relabelling.id A,fun _ _ _ => rfl,hw,Trace.refl _,by simp⟩
  | cons t ts ih =>
    obtain ⟨a,ha,hgood,htrace,hplaced⟩ := ih
    have hs' : Shared base idx (moved a w) := by
      intro k s i
      change (a k).forward s (w k s (idx k s i)) = base s i
      rw [hs k s i,ha]
    obtain ⟨b,hbfix,hm,hp⟩ := place_labels (L t) (labels t) (moved a w) base (baseLabels t)
      (ref t) (G t) (D t) hom normal idx hV hW (hb t) (hgood t) hs' (htag t)
    have he (u : T) (hne : t ≠ u) (k : K) : KeepsReadout (L u) (moved a w k) (b k) :=
      disjoint_move (L t) (L u) (moved a w k) (b k) (hm k) (hsep t u hne)
    refine ⟨fun k => (a k).thenMove (b k),?_,?_,Trace.step t b htrace hm,?_⟩
    · intro k s i
      exact congrArg ((b k).forward s) (ha k s i) |>.trans (hbfix k s i)
    · intro u k
      by_cases eq : u = t
      · subst u
        exact eligible_move (L t) (labels t k) (moved a w k) (b k) (hm k) (hgood t k)
      · exact eligible_kept (L u) (labels u k) (moved a w k) (b k) (he u (Ne.symm eq) k) (hgood u k)
    · intro u hu
      by_cases eq : u = t
      · subst u
        exact hp
      · exact placed_kept (L u) (labels u) (moved a w) base (baseLabels u) b
          (he u (Ne.symm eq)) (hplaced u ((List.mem_cons.mp hu).resolve_left eq))

include G D hom normal hV hW hsep in
/-- Same-level placement for a finite atlas of actual charts. -/
theorem place_atlas [Finite T] (w : Lifts (W := W) (X := X)) (hw : Good L labels w)
    (hb : ∀ t, Eligible (L t) (baseLabels t) base)
    (hs : Shared base idx w)
    (htag : ∀ t k s i, labels t k ⟨s,idx k s i⟩ = baseLabels t ⟨s,i⟩) :
    ∃ a : K → Relabelling A, (∀ k s i, (a k).forward s (base s i) = base s i) ∧
      Good L labels (moved a w) ∧ Trace L w (moved a w) ∧
      ∀ t, PlacedAt L labels base baseLabels (moved a w) t := by
  classical
  let : Fintype T := Fintype.ofFinite T
  obtain ⟨a,ha,hg,ht,hp⟩ := place_list L labels base baseLabels idx ref G D hom normal hsep hV hW
    (Finset.univ : Finset T).toList w hw hb hs htag
  exact ⟨a,ha,hg,ht,fun t => hp t (by simp)⟩

end Atlas

section NativeAtlas
variable {Y : Type v} {C : Chart A Y} {q₀ : Y}
variable {K T : Type v} {W : K → S → Type v}
variable (w₀ : Lifts (W := W) (X := X))

/-- The actual parent values currently represented in a finite family.
    The enumeration can be rebuilt after an avoidance step. -/
abbrev Parents (C : Chart A Y) := {q : Y // ∃ (k : K) (i : Sigma (W k)),
  C.value i.1 (w₀ k i.1 i.2) = some q}

theorem finite_parents [Finite K] (hW : ∀ k, FiniteFamily (W k)) : Finite (Parents w₀ C) := by
  classical
  let : ∀ k, Finite (Sigma (W k)) := fun k => (hW k).to_finite
  let J := {i : Σ k : K, Sigma (W k) // ∃ q, C.value i.2.1 (w₀ i.1 i.2.1 i.2.2) = some q}
  let : Finite J := inferInstanceAs (Finite {i : Σ k : K, Sigma (W k) // ∃ q,
    C.value i.2.1 (w₀ i.1 i.2.1 i.2.2) = some q})
  let f (i : J) : Parents w₀ C := ⟨i.property.choose,⟨i.val.1,i.val.2,i.property.choose_spec⟩⟩
  apply Finite.of_surjective f
  rintro ⟨q,k,i,hi⟩
  let j : J := ⟨⟨k,i⟩,⟨q,hi⟩⟩
  exact ⟨j,Subtype.ext (Option.some.inj (j.property.choose_spec.symm.trans hi))⟩

abbrev NativeIndex (C : Chart A Y) (T : Type v) := T × Parents w₀ C
variable (R : T → SelectedRank C q₀)
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (trans : Hom.Transitive C.action)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

noncomputable abbrev NativeValue (i : NativeIndex w₀ C T) := (R i.1).Value hom trans normal nonhard i.2.val
noncomputable abbrev nativeOrder (i : NativeIndex w₀ C T) :
    LinearOrder (NativeValue w₀ R hom trans normal nonhard i) :=
  (R i.1).chartOrder hom trans normal nonhard i.2.val

noncomputable def nativeCharts (i : NativeIndex w₀ C T) :
    let _ := nativeOrder w₀ R hom trans normal nonhard i;
    LocalOrder A (unaryAssignment ((R i.1).representative trans i.2.val).val)
      (NativeValue w₀ R hom trans normal nonhard i) :=
  (R i.1).localChart hom trans normal nonhard i.2.val

/-- Native component separation holds for the entire current atlas. -/
theorem native_disjoint (hd : DistinctTypes R hom trans normal nonhard)
    (i j : NativeIndex w₀ C T) (hne : i ≠ j) (s : S) (x : X s)
    (hx : (nativeCharts w₀ R hom trans normal nonhard i).Domain s x) :
    ¬ (nativeCharts w₀ R hom trans normal nonhard j).Domain s x := by
  intro hy
  have hp := (R i.1).parent_of_domain hom trans normal nonhard i.2.val s x hx
  have hq := (R j.1).parent_of_domain hom trans normal nonhard j.2.val s x hy
  have he : i.2 = j.2 := Subtype.ext (Option.some.inj (hp.symm.trans hq))
  have ht : i.1 ≠ j.1 := fun ht => hne (Prod.ext ht he)
  obtain ⟨a,ha⟩ := trans i.2.val q₀
  have hm := (R i.1).motion hom trans normal nonhard i.2.val q₀ a ha
  have hn := (R j.1).motion hom trans normal nonhard j.2.val q₀ a (by rw [← he]; exact ha)
  exact disjoint_at_base R hom trans normal nonhard hd i.1 j.1 ht s (a.forward s x)
    ((hm.domain s x).mpr hx) ((hn.domain s x).mpr hy)

/-- A relative chart move keeps all actual parent readings, including
    exterior points and sorts without a map to this parent. -/
theorem local_parent {w z : Lifts (W := W) (X := X)}
    (h : let _ := nativeOrder w₀ R hom trans normal nonhard;
      Trace (nativeCharts w₀ R hom trans normal nonhard) w z) :
    ∀ k s i, C.value s (z k s i) = C.value s (w k s i) := by
  let (i : NativeIndex w₀ C T) := nativeOrder w₀ R hom trans normal nonhard i
  apply Trace.invariant _ h (fun u => ∀ k s i, C.value s (u k s i) = C.value s (w k s i))
  · intro j u a hu ha k s i
    by_cases hx : (nativeCharts w₀ R hom trans normal nonhard j).Domain s (u k s i)
    · have h₁ := (R j.1).parent_of_domain hom trans normal nonhard j.2.val s _ hx
      have h₂ := (R j.1).parent_of_domain hom trans normal nonhard j.2.val s _ ((ha k).interior s i hx)
      exact h₂.trans (h₁.symm.trans (hu k s i))
    · change C.value s ((a k).forward s (u k s i)) = _
      rw [(ha k).exterior s i hx,hu k s i]
  · intro k s i; rfl

/-- The finite atlas formed from the original values of this step still
    covers every participating point after any sequence of its local moves. -/
theorem cover_after {z : Lifts (W := W) (X := X)}
    (h : let _ := nativeOrder w₀ R hom trans normal nonhard;
      Trace (nativeCharts w₀ R hom trans normal nonhard) w₀ z)
    (t : T) (q : Y) (k : K) (i : Sigma (W k))
    (hi : ((R t).localChart hom trans normal nonhard q).Domain i.1 (z k i.1 i.2)) :
    ∃ j : NativeIndex w₀ C T, j.1 = t ∧ j.2.val = q ∧
      (nativeCharts w₀ R hom trans normal nonhard j).Domain i.1 (z k i.1 i.2) := by
  have hp := (R t).parent_of_domain hom trans normal nonhard q _ _ hi
  have hp₀ := (local_parent w₀ R hom trans normal nonhard h k i.1 i.2).symm.trans hp
  exact ⟨⟨t,⟨q,⟨k,i,hp₀⟩⟩⟩,rfl,rfl,hi⟩

end NativeAtlas

section NativePlacement
variable {Y : Type v} {C : Chart A Y} {q₀ : Y}
variable {K T : Type v} {W : K → S → Type v} {V : S → Type v}
variable [Finite K] [Finite T]
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (trans : Hom.Transitive C.action)
variable (R : T → SelectedRank C q₀)
variable (w₀ : Lifts (W := W) (X := X)) (base : Assignment V X)
variable {n : T → Nat} (labels : ∀ t k, Sigma (W k) → Fin (n t))
variable (baseLabels : ∀ t, Sigma V → Fin (n t))

/-- The placed level is a finite collection of native charts indexed by
    the actual current parent values, not by an abstract parent palette. -/
def LevelPlaced (w : Lifts (W := W) (X := X)) : Prop :=
  let _ := nativeOrder w₀ R hom trans normal nonhard;
  ∀ j : NativeIndex w₀ C T, Placed (nativeCharts w₀ R hom trans normal nonhard j)
    (labels j.1) w base (baseLabels j.1)

def LevelEligible : Prop :=
  let _ := nativeOrder w₀ R hom trans normal nonhard;
  (∀ j : NativeIndex w₀ C T, Eligible (nativeCharts w₀ R hom trans normal nonhard j)
    (baseLabels j.1) base) ∧
  ∀ j : NativeIndex w₀ C T, ∀ k, Eligible (nativeCharts w₀ R hom trans normal nonhard j)
    (labels j.1 k) (w₀ k)

/-- One complete level of placement, with exact finite-step motion
    certificates. Native instances supply the geometry below. -/
theorem place_native_level (hV : FiniteFamily V) (hW : ∀ k, FiniteFamily (W k))
    (hd : DistinctTypes R hom trans normal nonhard)
    (G : ∀ j : NativeIndex w₀ C T, let _ := nativeOrder w₀ R hom trans normal nonhard j;
      Geometry (nativeCharts w₀ R hom trans normal nonhard j) (R j.1).ref)
    (idx : ∀ k s, V s → W k s) (hs : Shared base idx w₀)
    (htag : ∀ t k s i, labels t k ⟨s,idx k s i⟩ = baseLabels t ⟨s,i⟩)
    (hw : LevelEligible hom normal nonhard trans R w₀ base labels baseLabels) :
    ∃ a : K → Relabelling A, (∀ k s i, (a k).forward s (base s i) = base s i) ∧
      (let _ := nativeOrder w₀ R hom trans normal nonhard;
        Trace (nativeCharts w₀ R hom trans normal nonhard) w₀ (moved a w₀)) ∧
      LevelPlaced hom normal nonhard trans R w₀ base labels baseLabels (moved a w₀) := by
  let (j : NativeIndex w₀ C T) := nativeOrder w₀ R hom trans normal nonhard j
  let : ∀ j : NativeIndex w₀ C T, DenselyOrdered (NativeValue w₀ R hom trans normal nonhard j) :=
    fun j => completion_dense (R j.1) hom trans normal nonhard j.2.val
  let : ∀ j : NativeIndex w₀ C T, NoMinOrder (NativeValue w₀ R hom trans normal nonhard j) :=
    fun j => completion_noMin (R j.1) hom trans normal nonhard j.2.val
  let : ∀ j : NativeIndex w₀ C T, NoMaxOrder (NativeValue w₀ R hom trans normal nonhard j) :=
    fun j => completion_noMax (R j.1) hom trans normal nonhard j.2.val
  let : ∀ j : NativeIndex w₀ C T, Nonempty (NativeValue w₀ R hom trans normal nonhard j) :=
    fun j => completion_nonempty (R j.1) hom trans normal nonhard j.2.val
  let : Finite (Parents w₀ C) := finite_parents w₀ hW
  obtain ⟨a,ha,_,ht,hp⟩ := place_atlas (nativeCharts w₀ R hom trans normal nonhard)
    (fun j => labels j.1) base (fun j => baseLabels j.1) idx (fun j => (R j.1).ref)
    G (fun j => (R j.1).reader hom trans normal nonhard j.2.val) hom normal
    (native_disjoint w₀ R hom trans normal nonhard hd) hV hW w₀ hw.2 hw.1 hs
    (fun j => htag j.1)
  exact ⟨a,ha,ht,hp⟩

end NativePlacement

section NativeInstances
variable {K T : Type v} {W : K → S → Type v} {V : S → Type v}
variable [Finite K] [Finite T]
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (w₀ : Lifts (W := W) (X := X)) (base : Assignment V X)
variable {n : T → Nat} (labels : ∀ t k, Sigma (W k) → Fin (n t))
variable (baseLabels : ∀ t, Sigma V → Fin (n t))
variable (hV : FiniteFamily V) (hW : ∀ k, FiniteFamily (W k))
variable (idx : ∀ k s, V s → W k s) (hs : Shared base idx w₀)
variable (htag : ∀ t k s i, labels t k ⟨s,idx k s i⟩ = baseLabels t ⟨s,i⟩)

include hV hW hs htag in
/-- All components at all currently represented parents of one genuine
    proper coordinate kind can be placed simultaneously. -/
theorem canonical_place_level (d : CutIndex A) {r₀ : d.Point}
    (R : T → SelectedRank (SafeParentChart.chart d.invariant) r₀)
    (hd : DistinctTypes R hom (parentTrans d hom) normal nonhard)
    (hw : LevelEligible hom normal nonhard (parentTrans d hom) R w₀ base labels baseLabels) :
    ∃ a : K → Relabelling A, (∀ k s i, (a k).forward s (base s i) = base s i) ∧
      (let _ := nativeOrder w₀ R hom (parentTrans d hom) normal nonhard;
        Trace (nativeCharts w₀ R hom (parentTrans d hom) normal nonhard) w₀ (moved a w₀)) ∧
      LevelPlaced hom normal nonhard (parentTrans d hom) R w₀ base labels baseLabels (moved a w₀) :=
  place_native_level hom normal nonhard (parentTrans d hom) R w₀ base labels baseLabels hV hW hd
    (fun j => canonicalGeometry d (R j.1) hom normal nonhard j.2.val) idx hs htag hw

include hV hW hs htag in
/-- The same finite-atlas step at the singleton root. -/
theorem root_place_level {r₀ : ULift.{v} Unit}
    (R : T → SelectedRank (rootChart A) r₀)
    (hd : DistinctTypes R hom (root_trans A) normal nonhard)
    (hw : LevelEligible hom normal nonhard (root_trans A) R w₀ base labels baseLabels) :
    ∃ a : K → Relabelling A, (∀ k s i, (a k).forward s (base s i) = base s i) ∧
      (let _ := nativeOrder w₀ R hom (root_trans A) normal nonhard;
        Trace (nativeCharts w₀ R hom (root_trans A) normal nonhard) w₀ (moved a w₀)) ∧
      LevelPlaced hom normal nonhard (root_trans A) R w₀ base labels baseLabels (moved a w₀) :=
  place_native_level hom normal nonhard (root_trans A) R w₀ base labels baseLabels hV hW hd
    (fun j => rootGeometry (R j.1) hom normal nonhard j.2.val) idx hs htag hw

end NativeInstances

end NspFormalization.HierarchicalLevelPlacement
