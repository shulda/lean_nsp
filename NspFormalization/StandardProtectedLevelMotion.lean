import NspFormalization.StandardWindowAudit
import NspFormalization.HierarchicalPlacementMotion

namespace NspFormalization.StandardProtectedLevelMotion
open StandardIndexEncoding StandardHierarchyPrefix HierarchicalProjectionReadout
open StandardParentQueries (Values Annotated All)
open StandardSearchRecursion (RankConfig)
open StandardWindowAudit
open BinaryExtraction ActualCutForest CoordinateForest SafeBandCorrespondence
open SafeBandProjectedAP SafeBandGeometry HierarchicalPlacementMotion
open TopSlice OrderPlacement Cslib.Complexity

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Local
variable {Y T : Type v} {C : Chart A Y} (B : Atlas C T)
attribute [local instance] Atlas.order

/-- The actual local read, including nonparticipation, has not changed. -/
def SameRead (k : T) (q : Y) {s : S} (x y : X s) : Prop :=
  ((B.chart k q).Domain s x ↔ (B.chart k q).Domain s y) ∧
  ((B.chart k q).Domain s x → (B.chart k q).value s x = (B.chart k q).value s y)

theorem sameRead_refl (k : T) (q : Y) {s : S} (x : X s) : SameRead B k q x x :=
  ⟨Iff.rfl,fun _ => rfl⟩

/-- The coherent choice of orientation does not change the readout equivalence. -/
theorem sameRead_coherent (q₀ : Y) (trans : Hom.Transitive C.action)
    (k : T) (q : Y) {s : S} {x y : X s} (h : SameRead B k q x y) :
    SameRead (coherentAtlas B q₀ trans) k q x y := by
  refine ⟨(coherent_domain B q₀ trans k q s x).trans
    (h.1.trans (coherent_domain B q₀ trans k q s y).symm),?_⟩
  intro hx
  have hy := (coherent_domain B q₀ trans k q s y).mpr (h.1.mp ((coherent_domain B q₀ trans k q s x).mp hx))
  by_contra hn
  exact ((chartAt_distinct B q₀ trans k q hx hy).mp hn) (h.2 ((coherent_domain B q₀ trans k q s x).mp hx))

theorem together_kept (k : T) {s t : S} {x x' : X s} {y y' : X t}
    (hx : ∀ q, SameRead B k q x x') (hy : ∀ q, SameRead B k q y y') :
    TogetherAt B k x y ↔ TogetherAt B k x' y' := by
  unfold TogetherAt
  exact exists_congr fun q => and_congr (hx q).1 (hy q).1

theorem strict_kept (k : T) {s t : S} {x x' : X s} {y y' : X t}
    (hx : ∀ q, SameRead B k q x x') (hy : ∀ q, SameRead B k q y y') :
    StrictAt B k x y ↔ StrictAt B k x' y' := by
  unfold StrictAt Atlas.HiddenAt
  apply exists_congr
  intro q
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨(hx q).1.mp h₁,(hy q).1.mp h₂,by rw [← (hx q).2 h₁,← (hy q).2 h₂]; exact h₃,h₄⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    have h₁' := (hx q).1.mpr h₁
    have h₂' := (hy q).1.mpr h₂
    exact ⟨h₁',h₂',by rw [(hx q).2 h₁',(hy q).2 h₂']; exact h₃,h₄⟩

theorem lt_kept (k : T) {s t : S} {x x' : X s} {y y' : X t}
    (hx : ∀ q, SameRead B k q x x') (hy : ∀ q, SameRead B k q y y') :
    LtAt B k x y ↔ LtAt B k x' y' := by
  unfold LtAt
  apply exists_congr
  intro q
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨(hx q).1.mp h₁,(hy q).1.mp h₂,by rw [← (hx q).2 h₁,← (hy q).2 h₂]; exact h₃⟩
  · rintro ⟨h₁,h₂,h₃⟩
    have h₁' := (hx q).1.mpr h₁
    have h₂' := (hy q).1.mpr h₂
    exact ⟨h₁',h₂',by rw [(hx q).2 h₁',(hy q).2 h₂']; exact h₃⟩

end Local

section Native
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
attribute [local instance] Atlas.order

/-- A point either stays fixed, or moves within a genuine current parent.
    Equality of two absent values alone does not permit movement. -/
def Within (p : Level (A := A)) {s : S} (x y : X s) : Prop :=
  x = y ∨ SameParent (levelChart H p) x y

theorem within_refl (p : Level (A := A)) {s : S} (x : X s) : Within H p x x := Or.inl rfl

theorem within_symm {p : Level (A := A)} {s : S} {x y : X s} (h : Within H p x y) : Within H p y x := by
  rcases h with he | ⟨q,hx,hy⟩
  · exact Or.inl he.symm
  · exact Or.inr ⟨q,hy,hx⟩

theorem within_trans {p : Level (A := A)} {s : S} {x y z : X s}
    (h : Within H p x y) (h' : Within H p y z) : Within H p x z := by
  rcases h with rfl | ⟨q,hx,hy⟩
  · exact h'
  rcases h' with rfl | ⟨r,hy',hz⟩
  · exact Or.inr ⟨q,hx,hy⟩
  have he : q = r := Option.some.inj (hy.symm.trans hy')
  exact Or.inr ⟨q,hx,he ▸ hz⟩

theorem within_parent {p : Level (A := A)} {s : S} {x y : X s} (h : Within H p x y) :
    (levelChart H p).value s x = (levelChart H p).value s y := by
  rcases h with rfl | ⟨q,hx,hy⟩
  · rfl
  · exact hx.trans hy.symm

/-- A proper current-parent motion gives an actual map, not a relation on
    absent parent symbols. -/
theorem within_proper {p : CutIndex.Kind A} {s : S} {x y : X s}
    (h : Within H (some p) x y) : x = y ∨
    ∃ f : SafeParentChart.ParentMap (H.rep p).invariant s, f x = f y := by
  rcases h with he | ⟨q,hx,hy⟩
  · exact Or.inl he
  let d := H.rep p
  let hh := full_edge_transitive hom
  let hn := StandardNonhard.obstructionFree nonhard hom
  let f := (HierarchicalRankReadout.parent_map_exists d s x q hx).some
  change (SafeParentChart.chart d.invariant).value s x = some q at hx
  change (SafeParentChart.chart d.invariant).value s y = some q at hy
  rw [SafeParentChart.chart_value d.invariant hh hn d.floor f x] at hx
  rw [SafeParentChart.chart_value d.invariant hh hn d.floor f y] at hy
  exact Or.inr ⟨f,Option.some.inj (hx.trans hy.symm)⟩

theorem before_rep {p q : CutIndex.Kind A} (h : Before (some q) (some p)) :
    ¬ CutIndex.Ancestor (H.rep q) (H.rep p) := by
  intro he
  change (H.rep q).kind ≤ (H.rep p).kind at he
  rw [H.repKind,H.repKind] at he
  exact h he

/-- Exact earlier parent values survive; absent earlier values stay absent. -/
theorem earlier_parent {p q : Level (A := A)} (hb : Before q p) {s : S} {x y : X s}
    (h : Within H p x y) : (levelChart H q).value s x = (levelChart H q).value s y := by
  cases p with
  | none => cases q <;> contradiction
  | some p =>
    cases q with
    | none => rfl
    | some q =>
      rcases within_proper H h with rfl | ⟨f,hf⟩
      · rfl
      let d := H.rep p
      let c := H.rep q
      by_cases hg : Nonempty (SafeParentChart.ParentMap c.invariant s)
      · let g := hg.some
        have he := earlier_owner (full_edge_transitive hom) (StandardNonhard.obstructionFree nonhard hom)
          d c f g (Or.inr (before_rep H hb)) hf
        change (SafeParentChart.chart c.invariant).value s x = (SafeParentChart.chart c.invariant).value s y
        rw [SafeParentChart.chart_value c.invariant (full_edge_transitive hom) (StandardNonhard.obstructionFree nonhard hom) c.floor g x,
          SafeParentChart.chart_value c.invariant (full_edge_transitive hom) (StandardNonhard.obstructionFree nonhard hom) c.floor g y,he]
      · change (SafeParentChart.chart c.invariant).value s x = (SafeParentChart.chart c.invariant).value s y
        rw [SafeParentChart.chart_absent c.invariant hg x,SafeParentChart.chart_absent c.invariant hg y]

/-- Actual earlier component membership and child values are unchanged. -/
theorem earlier_read {p q : Level (A := A)} (hb : Before q p) (k : Component H q)
    (r : Parent H q) {s : S} {x y : X s} (h : Within H p x y) :
    SameRead (levelAtlas H q) k r x y := by
  cases p with
  | none => cases q <;> contradiction
  | some p =>
    rcases within_proper H h with rfl | ⟨f,hf⟩
    · exact sameRead_refl _ _ _ _
    cases q with
    | none => exact earlier_root hom normal nonhard (H.rep p) (H.rootRanks k) r s x y f hf
    | some q =>
      exact earlier_chart hom normal nonhard (H.rep q) (H.rep p) (H.properRanks q k)
        r s x y f (before_rep H hb) hf

/-- A processed rank's exact pair predicates are preserved by both moves. -/
theorem earlier_pair {p : Level (A := A)} (k : H.Rank) (hb : Before (rankLevel H k) p)
    {s t : S} {x x' : X s} {y y' : X t} (hx : Within H p x x') (hy : Within H p y y') :
    (H.Together k x y ↔ H.Together k x' y') ∧
    (H.Strict k x y ↔ H.Strict k x' y') ∧
    (H.Oriented k x y ↔ H.Oriented k x' y') := by
  cases k with
  | inl k =>
    have h₁ (r : Parent H none) := earlier_read H hb k r hx
    have h₂ (r : Parent H none) := earlier_read H hb k r hy
    exact ⟨together_kept H.rootAtlas k h₁ h₂,strict_kept H.rootAtlas k h₁ h₂,
      lt_kept _ k (fun r => sameRead_coherent H.rootAtlas H.rootBase (root_trans A) k r (h₁ r))
        (fun r => sameRead_coherent H.rootAtlas H.rootBase (root_trans A) k r (h₂ r))⟩
  | inr k =>
    rcases k with ⟨q,k⟩
    have h₁ (r : Parent H (some q)) := earlier_read H hb k r hx
    have h₂ (r : Parent H (some q)) := earlier_read H hb k r hy
    exact ⟨together_kept (H.properAtlas q) k h₁ h₂,strict_kept (H.properAtlas q) k h₁ h₂,
      lt_kept _ k (fun r => sameRead_coherent (H.properAtlas q) (H.properBase q) (parentTrans (H.rep q) hom) k r (h₁ r))
        (fun r => sameRead_coherent (H.properAtlas q) (H.properBase q) (parentTrans (H.rep q) hom) k r (h₂ r))⟩

theorem earlier_fits {p q : Level (A := A)} (hb : Before q p) (o : Ordering)
    {s t : S} {x x' : X s} {y y' : X t} (hx : Within H p x x') (hy : Within H p y y') :
    FitsLevel H q o x y ↔ FitsLevel H q o x' y' := by
  have read (k : H.Rank) (hk : rankLevel H k = q) : FitsRank H k o x y ↔ FitsRank H k o x' y' := by
    have h := earlier_pair H k (hk ▸ hb) hx hy
    have h' := earlier_pair H k (hk ▸ hb) hy hx
    unfold FitsRank
    rw [h.1,h.2.1,h.2.2,h'.1,h'.2.2]
  exact ⟨fun h k hk => (read k hk).mp (h k hk),fun h k hk => (read k hk).mpr (h k hk)⟩

/-- The exact native prefix mask is unchanged by current-parent motions. -/
theorem earlier_mask {d : Nat} (ls : Fin d → Level (A := A)) {p : Level (A := A)}
    (hb : ∀ i, Before (ls i) p) (pat : Pattern d)
    {s t : S} {x x' : X s} {y y' : X t} (hx : Within H p x x') (hy : Within H p y y') :
    mask H ls s t pat (A.colour s t x y) ↔ mask H ls s t pat (A.colour s t x' y') := by
  rw [mask_iff,mask_iff]
  exact ⟨fun h i => (earlier_fits H (hb i) (pat i) hx hy).mp (h i),
    fun h i => (earlier_fits H (hb i) (pat i) hx hy).mpr (h i)⟩

/-- The actual native rank data for the grouped parent schedule. -/
noncomputable def config [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
    (p : Level (A := A)) : RankConfig.{v,v} A where
  Parent := Option (Parent H p)
  scope := levelScope H p
  component := levelComponent H p

/-- The same pointwise movement invariant works for any family of names,
    in particular the total semantic assignments of the native compiler. -/
def WithinValues (p : Level (A := A)) (g h : Values X) : Prop :=
  ∀ s a, Within H p (g s a) (h s a)

theorem withinValues_trans {p : Level (A := A)} {g h j : Values X}
    (hg : WithinValues H p g h) (hh : WithinValues H p h j) : WithinValues H p g j :=
  fun s a => within_trans H (hg s a) (hh s a)

theorem annotated_kept {d : Nat} (ls : Fin d → Level (A := A)) {p : Level (A := A)}
    (hb : ∀ i, Before (ls i) p) {g h : Values X} (hm : WithinValues H p g h)
    (F : Input A) : Annotated (mask H ls) g F ↔ Annotated (mask H ls) h F := by
  constructor <;> intro ha a ha' b hb'
  · exact (earlier_mask H ls hb _ (hm a.1 a.2) (hm b.1 b.2)).mp (ha a ha' b hb')
  · exact (earlier_mask H ls hb _ (hm a.1 a.2) (hm b.1 b.2)).mpr (ha a ha' b hb')

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]

@[simp] theorem config_value (q : Level (A := A)) (s : S)
    (hs : (config H q).scope.active s = true) (x : X s) :
    (config H q).scope.value s hs x = (levelChart H q).value s x := rfl

theorem keeps_parent_tests {p : Level (A := A)} (done : List (Level (A := A)))
    (hb : ∀ q ∈ done, Before q p) {g h : Values X} (hm : WithinValues H p g h) :
    KeepsParents ((p :: done).map (config H)) g h := by
  intro r hr s a hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  rw [config_value H,config_value H]
  rcases List.mem_cons.mp hq with hqp | hq
  · rw [hqp]
    exact within_parent H (hm s a)
  · exact earlier_parent H (hb q hq) (hm s a)

/-- Both old mask comparisons and all current/earlier parent tests survive
    the very same motion. No constraint on arbitrary hard binary lists is used. -/
theorem scheduled_preservation {d : Nat} (ls : Fin d → Level (A := A))
    {p : Level (A := A)} (done todo : List (Level (A := A)))
    (horder : (done ++ p :: todo).Pairwise Before) (hprefix : ∀ i, ls i ∈ done)
    {g h : Values X} (hm : WithinValues H p g h) (I : StandardParentQueries.Packet A)
    (hI : Protected ((p :: done).map (config H)) I) (F : Input A) :
    (Annotated (mask H ls) g F ↔ Annotated (mask H ls) h F) ∧
    (All g I.2 ↔ All h I.2) := by
  have hb (q : Level (A := A)) (hq : q ∈ done) : Before q p :=
    (List.pairwise_append.mp horder).2.2 q hq p List.mem_cons_self
  exact ⟨annotated_kept H ls (fun i => hb _ (hprefix i)) hm F,
    protected_all _ (keeps_parent_tests H done hb hm) I hI⟩

omit [Finite H.RootType] [∀ k, Finite (H.ProperType k)] in
/-- In a native local chart a relative automorphism, fixing every exterior
    occurrence, is a genuine current-parent motion. -/
theorem within_local_move (p : Level (A := A)) (k : Component H p) (q : Parent H p)
    (g : Values X) (a : Relabelling A)
    (he : ∀ s i, ¬ ((levelAtlas H p).chart k q).Domain s (g s i) → a.forward s (g s i) = g s i)
    (hi : ∀ s i, ((levelAtlas H p).chart k q).Domain s (g s i) →
      ((levelAtlas H p).chart k q).Domain s (a.forward s (g s i))) :
    WithinValues H p g (fun s i => a.forward s (g s i)) := by
  intro s i
  by_cases hx : ((levelAtlas H p).chart k q).Domain s (g s i)
  · exact Or.inr ⟨q,(levelAtlas H p).parent k q s _ hx,
      (levelAtlas H p).parent k q s _ (hi s i hx)⟩
  · exact Or.inl (he s i hx).symm

end Native

end NspFormalization.StandardProtectedLevelMotion
