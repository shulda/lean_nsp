import NspFormalization.ProjectedSupportDescent
import NspFormalization.ProjectedComparisonCuts

set_option maxHeartbeats 3000000

namespace NspFormalization.ProjectedSupportCutRepresentatives
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge
open ProjectedComparisonMasks ProjectedComparisonLimit ProjectedComparisonCuts
open ProjectedSupportDescent ProjectedSupportComparisonWitness
open SafeBandCorrespondence CutGeometry TopCuts RankTransversal
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n) {c e : Copy P} (p : ProjectedComparisonMasks.Site H P c e)
variable (M N : Model.{0,v,0} (copyLanguage P A))
variable (haM : ExactAge H P M) (haN : ExactComparisonAge H P p N) (d : Copy P)

/-- Actual invariant cuts on the original fine sort, including both ends. -/
abbrev Cut (s : S) := {D : Setoid (X s) // ColourInvariant (A.colour s s) D}

variable (A) in
def bottom (s : S) : Cut (A := A) s :=
  ⟨Setoid.ker id,fun x y u z he => by
    change x = y ↔ u = z
    rw [← A.identity_iff s x y,← A.identity_iff s u z,he]⟩

variable (A) in
def top (s : S) : Cut (A := A) s := ⟨⟨fun _ _ => True,⟨fun _ => trivial,id,fun _ _ => trivial⟩⟩,
  fun _ _ _ _ _ => Iff.rfl⟩

theorem bottom_refines (D : Cut (A := A) d.1) : Refines (bottom A d.1).val D.val := by
  intro x y he
  change x = y at he
  subst y
  exact D.val.refl x

theorem top_refined (D : Cut (A := A) d.1) : Refines D.val (top A d.1).val := by
  intro _ _ _; trivial

theorem antisymm {α : Type v} {D E : Setoid α} (h : Refines D E) (k : Refines E D) : D = E :=
  Setoid.ext (fun x y => ⟨h x y,k x y⟩)

def read (D : Cut (A := A) d.1) : Setoid (N.Point d) :=
  inherited H P p M N d haM haN D.val D.property

theorem read_invariant (D : Cut (A := A) d.1) : ColourInvariant (N.colour d d) (read H P p M N haM haN d D) :=
  inherited_invariant H P p M N d haM haN D.val D.property

theorem read_mono (hd : d = c ∨ d = e) {D E : Cut (A := A) d.1} (h : Refines D.val E.val) :
    Refines (read H P p M N haM haN d D) (read H P p M N haM haN d E) :=
  (inherited_refines_iff H P p M N d haM haN hd D.property E.property).mpr (fun x y _ => h x y)

theorem read_surjective (hd : d = c ∨ d = e) (Q : Setoid (N.Point d))
    (hQ : ColourInvariant (N.colour d d) Q) : ∃ D : Cut (A := A) d.1, read H P p M N haM haN d D = Q := by
  obtain ⟨D,hD,he⟩ := cuts_exhausted H P p M N d haM haN hd Q hQ
  exact ⟨⟨D,hD⟩,he⟩

section Extremal
variable {s : S}

include hom nonhard in
omit [∀ s, Countable (X s)] in
theorem comparable (D E : Cut (A := A) s) : Refines D.val E.val ∨ Refines E.val D.val :=
  StandardNonhard.comparable nonhard hom D.val E.val D.property E.property

include hom nonhard in
omit [∀ s, Countable (X s)] in
/-- A nonempty predicate on the finite chain of actual cuts has both endpoints. -/
theorem extrema (Good : Cut (A := A) s → Prop) (h : ∃ D, Good D) :
    ∃ L U : Cut (A := A) s, Good L ∧ Good U ∧
      ∀ D, Good D → Refines L.val D.val ∧ Refines D.val U.val := by
  classical
  obtain ⟨D₀,h₀⟩ := h
  let : Finite (Cut (A := A) s) := CutChain.finite_cuts _
  let : Fintype (Cut (A := A) s) := Fintype.ofFinite _
  have choose (l : List (Cut (A := A) s)) : ∃ L U : Cut (A := A) s, Good L ∧ Good U ∧
      ∀ D ∈ l, Good D → Refines L.val D.val ∧ Refines D.val U.val := by
    induction l with
    | nil => exact ⟨D₀,D₀,h₀,h₀,by simp⟩
    | cons E l ih =>
      obtain ⟨L,U,hL,hU,hlu⟩ := ih
      by_cases he : Good E
      · have lo : ∃ K : Cut (A := A) s, Good K ∧ Refines K.val L.val ∧ Refines K.val E.val := by
          rcases comparable (hom := hom) (nonhard := nonhard) L E with h | h
          · exact ⟨L,hL,fun _ _ e => e,h⟩
          · exact ⟨E,he,h,fun _ _ e => e⟩
        have hi : ∃ K : Cut (A := A) s, Good K ∧ Refines U.val K.val ∧ Refines E.val K.val := by
          rcases comparable (hom := hom) (nonhard := nonhard) U E with h | h
          · exact ⟨E,he,h,fun _ _ e => e⟩
          · exact ⟨U,hU,fun _ _ e => e,h⟩
        obtain ⟨K,hK,hKL,hKE⟩ := lo
        obtain ⟨J,hJ,hUJ,hEJ⟩ := hi
        refine ⟨K,J,hK,hJ,fun F hF hf => ?_⟩
        rcases List.mem_cons.mp hF with rfl | hF
        · exact ⟨hKE,hEJ⟩
        · exact ⟨fun x y h => (hlu F hF hf).1 x y (hKL x y h),
            fun x y h => hUJ x y ((hlu F hF hf).2 x y h)⟩
      · refine ⟨L,U,hL,hU,fun F hF hf => ?_⟩
        rcases List.mem_cons.mp hF with rfl | hF
        · exact (he hf).elim
        · exact hlu F hF hf
  obtain ⟨L,U,hL,hU,hm⟩ := choose Finset.univ.toList
  exact ⟨L,U,hL,hU,fun D hD => hm D (by simp) hD⟩
end Extremal

/-- The actual closed interval of representatives of a comparison cut at or
    above an already retained original cut. -/
structure Interval (F : Cut (A := A) d.1) (Q : Setoid (N.Point d)) where
  fine : Cut (A := A) d.1
  coarse : Cut (A := A) d.1
  above : Refines F.val fine.val
  fine_read : read H P p M N haM haN d fine = Q
  coarse_read : read H P p M N haM haN d coarse = Q
  bounds : ∀ D : Cut (A := A) d.1, Refines F.val D.val → read H P p M N haM haN d D = Q →
    Refines fine.val D.val ∧ Refines D.val coarse.val

variable {F : Cut (A := A) d.1} {Q R : Setoid (N.Point d)}

theorem Interval.refines (I : Interval H P p M N haM haN d F Q) : Refines I.fine.val I.coarse.val :=
  (I.bounds I.fine I.above I.fine_read).2

theorem Interval.coarse_above (I : Interval H P p M N haM haN d F Q) : Refines F.val I.coarse.val :=
  fun x y h => (Interval.refines H P p M N haM haN d I) x y (I.above x y h)

/-- A non-strict comparison coarsening always has an actual representative
    at or above the currently retained cut. A strict one cannot use a cut below it. -/
theorem above_exists (hd : d = c ∨ d = e) (hQ : ColourInvariant (N.colour d d) Q)
    (hFQ : Refines (read H P p M N haM haN d F) Q) :
    ∃ D : Cut (A := A) d.1, Refines F.val D.val ∧ read H P p M N haM haN d D = Q := by
  obtain ⟨D,hD⟩ := read_surjective H P p M N haM haN d hd Q hQ
  rcases comparable (hom := hom) (nonhard := nonhard) F D with h | h
  · exact ⟨D,h,hD⟩
  · have h' := read_mono H P p M N haM haN d hd h
    rw [hD] at h'
    exact ⟨F,fun _ _ e => e,antisymm hFQ h'⟩

theorem exists_interval (hd : d = c ∨ d = e) (hQ : ColourInvariant (N.colour d d) Q)
    (hFQ : Refines (read H P p M N haM haN d F) Q) :
    Nonempty (Interval H P p M N haM haN d F Q) := by
  obtain ⟨L,U,hL,hU,hm⟩ := extrema (hom := hom) (nonhard := nonhard)
    (fun D => Refines F.val D.val ∧ read H P p M N haM haN d D = Q)
    (above_exists H P p M N haM haN d hd hQ hFQ)
  exact ⟨⟨L,U,hL.1,hL.2,hU.2,fun D hD h => hm D ⟨hD,h⟩⟩⟩

/-- Exact interval, not merely an extremal bound. -/
theorem interval_iff (hd : d = c ∨ d = e) (I : Interval H P p M N haM haN d F Q)
    (D : Cut (A := A) d.1) :
    (Refines F.val D.val ∧ read H P p M N haM haN d D = Q) ↔
      Refines I.fine.val D.val ∧ Refines D.val I.coarse.val := by
  constructor
  · rintro ⟨hD,h⟩; exact I.bounds D hD h
  · rintro ⟨hL,hU⟩
    have hl := read_mono H P p M N haM haN d hd hL
    have hu := read_mono H P p M N haM haN d hd hU
    rw [I.fine_read] at hl
    rw [I.coarse_read] at hu
    exact ⟨fun x y h => hL x y (I.above x y h),antisymm hu hl⟩

/-- In a strict comparison descent the lower bound is not active: every
    original representative of the target lies strictly above the old cut. -/
theorem strict_above (hd : d = c ∨ d = e) (hn : ¬ Refines Q (read H P p M N haM haN d F))
    {D : Cut (A := A) d.1} (hD : read H P p M N haM haN d D = Q) :
    Refines F.val D.val ∧ ¬ Refines D.val F.val := by
  have hnot : ¬ Refines D.val F.val := by
    intro h
    have h' := read_mono H P p M N haM haN d hd h
    rw [hD] at h'
    exact hn h'
  exact ⟨(comparable (hom := hom) (nonhard := nonhard) F D).resolve_right hnot,hnot⟩

/-- The finest representative of a strict coarsening is above the coarsest
    representative of the old comparison cut, regardless of either lower bound. -/
theorem interval_strict (hd : d = c ∨ d = e) {G : Cut (A := A) d.1}
    (I : Interval H P p M N haM haN d F Q) (J : Interval H P p M N haM haN d G R)
    (hn : ¬ Refines R Q) : Refines I.coarse.val J.fine.val ∧ ¬ Refines J.fine.val I.coarse.val := by
  have hn' : ¬ Refines R (read H P p M N haM haN d I.coarse) := by rwa [I.coarse_read]
  exact strict_above H P p M N haM haN d hd hn' J.fine_read

/-- A strict original pair at a deleted adjacent interval is not related by
    any finest representative of that merged comparison cut, provided the
    current lower bound does not already lie above the child. -/
theorem merged_not_related (hd : d = c ∨ d = e)
    {T U : Cut (A := A) d.1} (hTU : Adjacent (A := A) T.val U.val)
    (hdel : Deleted H P p d T.val U.val) (hFT : Refines F.val T.val)
    (I : Interval H P p M N haM haN d F Q)
    (hQ : Q = read H P p M N haM haN d U) {x y : X d.1} (hn : ¬ T.val.r x y) :
    ¬ I.fine.val.r x y := by
  have eq : read H P p M N haM haN d T = read H P p M N haM haN d U :=
    (adjacent_collapse_iff H P p M N d haM haN hd hTU).mpr hdel
  exact fun h => hn ((I.bounds T hFT (eq.trans hQ.symm)).1 x y h)

/-- If the retained finest cut agrees across a deleted strict pair, the
    comparison descent leaves the entire merged interval, not merely one rank. -/
theorem agreement_above_merged (hd : d = c ∨ d = e)
    {T U : Cut (A := A) d.1} (hTU : Adjacent (A := A) T.val U.val)
    (hdel : Deleted H P p d T.val U.val)
    (I : Interval H P p M N haM haN d F Q)
    (hbound : Refines F.val T.val ∨ ¬ Refines Q (read H P p M N haM haN d F))
    {x y : X d.1} (hnT : ¬ T.val.r x y) (hxy : I.fine.val.r x y)
    (B : Cut (A := A) d.1) (hB : read H P p M N haM haN d B = read H P p M N haM haN d U) :
    Refines B.val I.fine.val ∧ ¬ Refines I.fine.val B.val := by
  have hUI : Refines U.val I.fine.val := by
    rcases comparable (hom := hom) (nonhard := nonhard) U I.fine with h | h
    · exact h
    · by_contra hn
      exact hnT (hTU.maximal I.fine.val I.fine.property h hn x y hxy)
  have hUQ : Refines (read H P p M N haM haN d U) Q := by
    have h := read_mono H P p M N haM haN d hd hUI
    rwa [I.fine_read] at h
  have hn : ¬ Refines Q (read H P p M N haM haN d U) := by
    intro h
    have eq := antisymm h hUQ
    rcases hbound with hFT | hstrict
    · exact merged_not_related H P p M N haM haN d hd hTU hdel hFT I eq hnT hxy
    · have hFT : Refines F.val T.val := (strict_above H P p M N haM haN d hd hstrict
        ((adjacent_collapse_iff H P p M N d haM haN hd hTU).mpr hdel |>.trans eq.symm)).1
      exact merged_not_related H P p M N haM haN d hd hTU hdel hFT I eq hnT hxy
  rw [← hB] at hn
  exact strict_above H P p M N haM haN d hd hn I.fine_read

section Slots
open ProjectedOwnerReadout ProjectedSelfCutExhaustion

/-- The nonidentity proper fine cut is a genuine owner index; its own sort
    participates by the actual quotient map. -/
def selfIndex (D : Cut (A := A) d.1) (hf : AboveFloor A d.1 D.val) (hp : Proper D.val) : CutIndex A :=
  ⟨⟨d.1,D⟩,hf,hp⟩

theorem self_participates (D : Cut (A := A) d.1) (hf : AboveFloor A d.1 D.val) (hp : Proper D.val) :
    Nonempty (SafeParentChart.ParentMap (selfIndex H P d D hf hp).invariant d.1) :=
  ⟨toCut D.val D.property⟩

theorem self_parent_iff (D : Cut (A := A) d.1) (hf : AboveFloor A d.1 D.val) (x y : X d.1) :
    SameParent (SafeParentChart.chart D.property) x y ↔ D.val.r x y := by
  unfold SameParent
  rw [SafeParentChart.self_value D.property (full_edge_transitive hom)
    (StandardNonhard.obstructionFree nonhard hom) hf x,
    SafeParentChart.self_value D.property (full_edge_transitive hom)
    (StandardNonhard.obstructionFree nonhard hom) hf y]
  constructor
  · rintro ⟨q,hx,hy⟩
    exact Quotient.exact ((Option.some.inj hx).trans (Option.some.inj hy).symm)
  · intro h
    exact ⟨_,rfl,congrArg some (Quotient.sound h).symm⟩

/-- One actual original slot, with exact equality on both the ambient and
    comparison models. The fine witnesses may be arbitrary representatives
    of the projected labels. -/
structure Represented (D : Cut (A := A) d.1) where
  slot : Slot H P d
  ambient : ∀ {x y : X d.1} {a b : M.Point d},
    pairProject H (copyLabels P d) (copyLabels P d) x y = M.colour d d a b →
    (agrees H P M haM slot a b ↔ D.val.r x y)
  comparison : ∀ {x y : X d.1} {a b : N.Point d},
    pairProject H (copyLabels P d) (copyLabels P d) x y = N.colour d d a b →
    (compAgrees H P p N haN slot a b ↔ D.val.r x y)

/-- Equality, universal and proper nonidentity cuts have the intended real,
    omitted and original-owner representatives, respectively. No extra
    coordinate type is introduced by merging cuts in the comparison. -/
theorem represented_exists (D : Cut (A := A) d.1) :
    Nonempty (Represented H P p M N haM haN d D) := by
  classical
  by_cases heq : ∀ x y, D.val.r x y ↔ x = y
  · refine ⟨⟨.real,?_,?_⟩⟩
    · intro x y a b he
      change a = b ↔ D.val.r x y
      exact (M.identity_iff d a b).symm.trans
        ((show M.colour d d a b = M.palette.identity d ↔ x = y from by
          rw [← he]; exact pairProject_identity H _ _ x y).trans (heq x y).symm)
    · intro x y a b he
      change a = b ↔ D.val.r x y
      exact (N.identity_iff d a b).symm.trans
        ((show N.colour d d a b = N.palette.identity d ↔ x = y from by
          rw [← he]; exact pairProject_identity H _ _ x y).trans (heq x y).symm)
  by_cases hp : Proper D.val
  · have hn : ∃ x y, D.val.r x y ∧ x ≠ y := by
      by_contra hn
      apply heq
      intro x y
      exact ⟨fun h => by by_contra hne; exact hn ⟨x,y,h,hne⟩,fun h => h ▸ D.val.refl x⟩
    have hf : AboveFloor A d.1 D.val := fun F hF hm =>
      CutChain.matching_least (StandardNonhard.obstructionFree nonhard hom) F D.val hF D.property
        (BinarySections.pointAlign_of_homogeneous hom d.1) hm hn
    let k := selfIndex H P d D hf hp
    let hi := self_participates H P d D hf hp
    refine ⟨⟨.owner k hi,?_,?_⟩⟩
    · intro x y a b he
      change copyOwner H P M haM k d hi a = copyOwner H P M haM k d hi b ↔ _
      exact (owner_eq H P M haM k ⟨⟨d,a⟩,hi⟩ ⟨⟨d,b⟩,hi⟩).trans
        ((ProjectedOwnerReadout.read_iff H P M k (p := ⟨d,a⟩) (q := ⟨d,b⟩) he).trans
          (self_parent_iff H P d D hf x y))
    · intro x y a b he
      change comparisonCopyOwner H P p N haN k d hi a = comparisonCopyOwner H P p N haN k d hi b ↔ _
      exact (comparisonOwner_eq H P p N haN k ⟨⟨d,a⟩,hi⟩ ⟨⟨d,b⟩,hi⟩).trans
        ((ProjectedOwnerReadout.read_iff H P N k (p := ⟨d,a⟩) (q := ⟨d,b⟩) he).trans
          (self_parent_iff H P d D hf x y))
  · have hall (x y : X d.1) : D.val.r x y := by
      by_contra h; exact hp ⟨x,y,h⟩
    refine ⟨⟨.omitted,?_,?_⟩⟩
    · intro _ _ _ _ _; exact ⟨fun _ => hall _ _,fun _ => trivial⟩
    · intro _ _ _ _ _; exact ⟨fun _ => hall _ _,fun _ => trivial⟩

/-- The selected original representative realizes exactly the inherited
    comparison cut on actual points, not only on a proposed fine diagram. -/
theorem represented_comparison {D : Cut (A := A) d.1}
    (r : Represented H P p M N haM haN d D) (a b : N.Point d) :
    compAgrees H P p N haN r.slot a b ↔ (read H P p M N haM haN d D).r a b := by
  let I := ULift.{v} Bool
  obtain ⟨f,_,hcol⟩ := lift_allowed H P p N d haN (fun i : I => if i.down then a else b)
  have he : Corresponds H P N d (f ⟨true⟩) (f ⟨false⟩) (N.colour d d a b) := hcol ⟨true⟩ ⟨false⟩
  obtain ⟨u,z,_,hg,hp⟩ := he
  have he' : Corresponds H P N d u z (N.colour d d a b) := ⟨u,z,Or.inl rfl,hg,hp⟩
  exact (r.comparison hp).trans (inherited_read H P p M N d haM haN D.property he').symm

end Slots

end NspFormalization.ProjectedSupportCutRepresentatives
