import NspFormalization.HierarchicalSelfRecurrence
import NspFormalization.SafeBandSelfDiagram
import NspFormalization.ExteriorRankMenu

set_option maxHeartbeats 2000000

namespace NspFormalization.HierarchicalSelfRankKit
open TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalNormalization HierarchicalSelfRecurrence
open HierarchicalRankReadout CutGeometry TopCuts RankTransversal CoordinateForest OrbitAvoidance
open SafeBandCharts SafeBandCorrespondence SafeBandProjectedAP SafeBandGeometry SafeBandUniform
open SafeBandSelfComparison SafeBandSelfRefinement SafeBandSelfDiagram SafeBandProfiles ExteriorProfiles
open OrderPlacement OrderPlacement.LocalOrder RankOrdered RankMenuGeometry TwoBlockRepair

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- The actual adjacent rank of a participating real sort, including the
    two triangle rules needed when its child classes are reordered. -/
structure CutKit (s : S) (strict : X s → X s → Prop) where
  lower : Setoid (X s)
  upper : Setoid (X s)
  adjacent : Adjacent (A := A) lower upper
  floor : AboveFloor A s lower
  strict_iff : ∀ x y, strict x y ↔ upper.r x y ∧ ¬ lower.r x y
  square : ∀ p : A.Colour s s, RankColour lower upper p →
    ∀ x y, lower.r x y → Triangle A s s s (A.colour s s x y) p p
  exterior : ∀ p : A.Colour s s, RankColour lower upper p →
    ∀ x y z, upper.r x y → ¬ upper.r x z →
      Triangle A s s s p (A.colour s s y z) (A.colour s s x z)

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
attribute [local instance] Atlas.order

section Native
variable {Y T : Type v} {C : Chart A Y} {q₀ : Y}
variable (R : T → SelectedRank C q₀) (trans : Hom.Transitive C.action)
variable (distinct : DistinctTypes R hom trans normal nonhard)

/-- Re-reference the selected component at the participating sort itself.
    Its ambient ordered rank supplies the exterior rule without assuming
    anything about the projected one-sort structure. -/
theorem native_cut_kit (r : T) {s : S} {x y : X s}
    (hs : StrictAt (nativeAtlas R hom trans normal nonhard distinct) r x y) :
    Nonempty (CutKit (A := A) s (StrictAt (nativeAtlas R hom trans normal nonhard distinct) r)) := by
  let N := nativeAtlas R hom trans normal nonhard distinct
  obtain ⟨q,hx,hy,hne,_⟩ := hs
  change ((R r).localChart hom trans normal nonhard q).Domain s x at hx
  obtain ⟨B,hB,_⟩ := exists_reref (R r) hom normal nonhard trans q s x hx
  subst s
  obtain ⟨E,hE,_,hread⟩ := participating_rank (R r) hom normal nonhard trans q B.ref x hx
  have hadj : Adjacent (A := A) B.lower (C.kernel B.ref) := by
    rw [B.kernel hom]
    exact B.adjacent
  have eq := lower_unique hE hadj
  subst E
  refine ⟨⟨B.lower,B.upper,B.adjacent,B.floor,?_,?_,?_⟩⟩
  · intro a b
    constructor
    · rintro ⟨u,ha,hb,hn,_⟩
      have hp := (R r).parent_of_domain hom trans normal nonhard u B.ref a ha
      have hp' := (R r).parent_of_domain hom trans normal nonhard u B.ref b hb
      refine ⟨?_,fun h => hn ((hread u a b ha hb).mpr h)⟩
      rw [← B.kernel hom]
      exact hp.trans hp'.symm
    · rintro ⟨hab,hn⟩
      obtain ⟨u,ha,ha'⟩ := N.domain_of_sort (full_edge_transitive hom) (t := r) (q := q) hx a
      have hb : C.value B.ref b = some u := by
        rw [← B.kernel hom] at hab
        exact hab.symm.trans ha
      have hb' := N.domain_at_parent (full_edge_transitive hom) hx hb
      exact ⟨u,ha',hb',fun h => hn ((hread u a b ha' hb').mp h),rfl⟩
  · intro p hp a b hab
    let o := B.anchor.val
    let : Infinite (RankTransversal.Point B.adjacent.upper o) :=
      RankTransversal.class_infinite hom nonhard B.adjacent o B.floor
    let : Infinite (X B.ref) := Infinite.of_injective
      (fun z : RankTransversal.Point B.adjacent.upper o => z.val) Subtype.val_injective
    obtain ⟨u,w,he,_,hne⟩ := hp
    obtain ⟨z,haz,hbz⟩ := TransversalCuts.square_contains normal hom nonhard
      B.adjacent.lower B.floor hne a b hab
    exact ⟨a,b,z,rfl,hbz.trans he,haz.trans he⟩
  · intro p hp a b z hab hn
    let : Infinite (RankTransversal.Point B.adjacent.upper a) :=
      RankTransversal.class_infinite hom nonhard B.adjacent a B.floor
    let : Infinite (X B.ref) := Infinite.of_injective
      (fun w : RankTransversal.Point B.adjacent.upper a => w.val) Subtype.val_injective
    let D := Classical.choice (ordered_rank normal hom nonhard B.adjacent a B.floor
      B.colour B.rank B.acyclic)
    exact ExteriorRankMenu.exterior_full normal hom nonhard B.adjacent B.floor D hab hn hp
end Native

variable (H : Hierarchy hom normal nonhard)

/-- The cut kit exists at both kinds of hierarchy levels. -/
theorem cut_kit (k : H.Rank) {s : S} {x y : X s} (hs : H.Strict k x y) :
    Nonempty (CutKit (A := A) s (H.Strict k)) := by
  cases k with
  | inl r => exact native_cut_kit H.rootRanks (root_trans A) H.rootDistinct r hs
  | inr k =>
    obtain ⟨p,r⟩ := k
    exact native_cut_kit (H.properRanks p) (parentTrans (H.rep p) hom) (H.properDistinct p) r hs

/-- The allowed colours are precisely the actual fine colours of the
    participant's adjacent interval. -/
theorem allowed_iff_rank {k : H.Rank} {s : S} (K : CutKit (A := A) s (H.Strict k))
    (p : A.Colour s s) : RankAllowed H k p ↔ RankColour K.lower K.upper p := by
  constructor
  · intro hp
    have ex : ∃ x y : X s, A.colour s s x y = p := by
      cases k with
      | inl r =>
        obtain ⟨x,y,_,_,_,h⟩ := (strict_iff_sign _).mpr hp
        exact ⟨x,y,h⟩
      | inr k =>
        obtain ⟨a,r⟩ := k
        obtain ⟨x,y,_,_,_,h⟩ := (strict_iff_sign _).mpr hp
        exact ⟨x,y,h⟩
    obtain ⟨x,y,he⟩ := ex
    exact ⟨x,y,he,(K.strict_iff x y).mp ((rank_allowed_iff H k x y).mp (he.symm ▸ hp))⟩
  · rintro ⟨x,y,h,hxy⟩
    exact h ▸ (rank_allowed_iff H k x y).mpr ((K.strict_iff x y).mpr hxy)


/-- The two safe orientations and their common maximal profile. -/
structure SafeData (s : S) (allowed maximal : A.Colour s s → Prop)
    (profile : A.Colour s s → Set (Entry A s s)) where
  colour : A.Colour s s
  allowed_pos : allowed colour
  allowed_neg : allowed (A.converse s s colour)
  maximal_pos : maximal colour
  maximal_neg : maximal (A.converse s s colour)
  mono : Triangle A s s s colour colour colour
  profiles : ∀ p, allowed p → maximal p →
    profile p = profile colour ∧ profile p = profile (A.converse s s colour)

section Atlas
variable {Y T : Type v} {C : Chart A Y} (B : Atlas C T)

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
/-- A safe chart colour gives one uniform maximal profile, both signs,
    and all consistently oriented strict triangles. -/
theorem atlas_safe_data (r : T) (q : Y) {s : S} {d : A.Colour s s}
    (hd : (B.chart r q).Forward d) (hs : (B.chart r q).SafeMenu d)
    (ht : (B.chart r q).TriangleFreedom s)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) :
    Nonempty (SafeData (A := A) s (fun p => ∃ b, SignRealized (B.chart r q) b p)
      (BlockPair.Maximal (C := B.chart r q) (R := exteriorRule (B.chart r q) (B.reader r q)) (level := ()))
      (B.profile (r,q))) := by
  let L := B.chart r q
  let D := B.reader r q
  have hm := safe_maximal L D hh hs
  refine ⟨⟨d,⟨true,hd⟩,(strict_iff_sign L).mp (strict_converse L hd),hm.1,hm.2,
    ht d d d hd hd hd,?_⟩⟩
  intro p hp hmax
  have hi := safe_profile L D hh hd hs ((strict_iff_sign L).mpr hp) hmax
  exact ⟨Set.ext (fun e => ⟨hi.1 e,hi.2.1 e⟩),Set.ext (fun e => ⟨hi.2.2.1 e,hi.2.2.2 e⟩)⟩

variable {q₀ : Y} (R : T → SelectedRank C q₀) (trans : Hom.Transitive C.action)
variable (distinct : DistinctTypes R hom trans normal nonhard)

/-- Move a genuine participating real point to the source parent to use
    the uniform coherently transported safe chart data. -/
theorem native_safe_data (d : ∀ s, A.Colour s s)
    (hu : UniformInputs (coherentAtlas (nativeAtlas R hom trans normal nonhard distinct) q₀ trans) d)
    (r : T) {s : S} {x y : X s}
    (hst : StrictAt (nativeAtlas R hom trans normal nonhard distinct) r x y) :
    let N := coherentAtlas (nativeAtlas R hom trans normal nonhard distinct) q₀ trans
    Nonempty (SafeData (A := A) s (fun p => ∃ b, SignRealized (N.chart r q₀) b p)
      (BlockPair.Maximal (C := N.chart r q₀) (R := exteriorRule (N.chart r q₀) (N.reader r q₀)) (level := ()))
      (N.profile (r,q₀))) := by
  let N := nativeAtlas R hom trans normal nonhard distinct
  let B := coherentAtlas N q₀ trans
  obtain ⟨q,hx,_,_,_⟩ := hst
  obtain ⟨a,ha⟩ := trans q q₀
  have hx' := ((N.motion r q q₀ a ha).domain s x).mpr hx
  have hb : (B.chart r q₀).Domain s (a.forward s x) := (coherent_domain N q₀ trans r q₀ s _).mpr hx'
  obtain ⟨hf,hs,_,ht⟩ := hu r q₀ s (a.forward s x) hb
  exact atlas_safe_data B r q₀ hf hs ht hom
end Atlas

/-- The hierarchy has safe uniform fine-colour choices for every realized
    self rank. The profile is read at the same fixed rankRule as projection. -/
theorem safe_data (k : H.Rank) {s : S} {x y : X s} (hs : H.Strict k x y) :
    Nonempty (SafeData (A := A) s (RankAllowed H k) (RankMaximal H k)
      (fun p => {e | (rankRule H).Profile k p e})) := by
  cases k with
  | inl r =>
    obtain ⟨d,hd⟩ := root_uniform hom normal nonhard H.rootBase H.rootRanks H.rootDistinct
    exact native_safe_data H.rootRanks (root_trans A) H.rootDistinct d hd r hs
  | inr k =>
    obtain ⟨p,r⟩ := k
    obtain ⟨d,hd⟩ := canonical_uniform hom normal nonhard (H.rep p) (H.properBase p)
      (H.properRanks p) (H.properDistinct p)
    exact native_safe_data (H.properRanks p) (parentTrans (H.rep p) hom) (H.properDistinct p) d hd r hs

/-- The combined interface uses the same native rank in the cut and
    profile data. All premises follow from an actual strict self pair. -/
structure Kit (k : H.Rank) (s : S) where
  cuts : CutKit (A := A) s (H.Strict k)
  safe : SafeData (A := A) s (RankAllowed H k) (RankMaximal H k)
    (fun p => {e | (rankRule H).Profile k p e})

theorem exists_kit (k : H.Rank) {s : S} {x y : X s} (hs : H.Strict k x y) :
    Nonempty (Kit H k s) := by
  obtain ⟨C⟩ := cut_kit H k hs
  obtain ⟨D⟩ := safe_data H k hs
  exact ⟨⟨C,D⟩⟩

namespace Kit
variable {H} {k : H.Rank} {s : S} (K : Kit H k s)

/-- Arbitrary coherent numerical orders of child classes choose a genuine
    fine orientation, with no dependency on the parent representative. -/
def orientedColour (a b : Nat) : A.Colour s s := oriented K.safe.colour a b

theorem oriented_allowed (a b : Nat) : RankAllowed H k (K.orientedColour a b) := by
  by_cases h : a < b
  · simpa [orientedColour,oriented,h] using K.safe.allowed_pos
  · simpa [orientedColour,oriented,h] using K.safe.allowed_neg

theorem oriented_maximal (a b : Nat) : RankMaximal H k (K.orientedColour a b) := by
  by_cases h : a < b
  · simpa [orientedColour,oriented,h] using K.safe.maximal_pos
  · simpa [orientedColour,oriented,h] using K.safe.maximal_neg

theorem oriented_rank (a b : Nat) : RankColour K.cuts.lower K.cuts.upper (K.orientedColour a b) :=
  (allowed_iff_rank H K.cuts _).mp (K.oriented_allowed a b)

theorem oriented_profile {p : A.Colour s s} (hp : RankAllowed H k p)
    (hm : RankMaximal H k p) (a b : Nat) :
    {e | (rankRule H).Profile k p e} = {e | (rankRule H).Profile k (K.orientedColour a b) e} := by
  obtain ⟨h₁,h₂⟩ := K.safe.profiles p hp hm
  by_cases h : a < b
  · simpa [orientedColour,oriented,h] using h₁
  · simpa [orientedColour,oriented,h] using h₂

theorem oriented_flip {a b : Nat} (hne : a ≠ b) :
    K.orientedColour b a = A.converse s s (K.orientedColour a b) := by
  obtain ⟨x,y,h,_,_⟩ := (allowed_iff_rank H K.cuts _).mp K.safe.allowed_pos
  exact oriented_converse ⟨x,y,h⟩ hne

theorem oriented_transversal {a b c : Nat} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Triangle A s s s (K.orientedColour a b) (K.orientedColour b c) (K.orientedColour a c) :=
  oriented_triangle K.safe.mono hab hbc hac

theorem oriented_square {p : A.Colour s s} {x y : X s} (hp : A.colour s s x y = p)
    (hxy : K.cuts.lower.r x y) (a b : Nat) :
    Triangle A s s s p (K.orientedColour a b) (K.orientedColour a b) :=
  hp ▸ K.cuts.square _ (K.oriented_rank a b) x y hxy

theorem oriented_exterior {x y z : X s} (hxy : K.cuts.upper.r x y)
    (hxz : ¬ K.cuts.upper.r x z) (a b : Nat) :
    Triangle A s s s (K.orientedColour a b) (A.colour s s y z) (A.colour s s x z) :=
  K.cuts.exterior _ (K.oriented_rank a b) x y z hxy hxz
end Kit

end NspFormalization.HierarchicalSelfRankKit
