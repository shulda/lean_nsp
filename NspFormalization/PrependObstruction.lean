import NspFormalization.OrderNAE
import NspFormalization.CoordinateInjection

namespace NspFormalization.OrderPlacement
universe u v a
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {J : S → Type v} {g : Assignment J X} {s : S} {α : Type a} [LinearOrder α]

/-- One actual reference element is used for each Boolean codeword. -/
abbrev RefSlot (s t : S) := ULift.{v} (PLift (s = t))

def unaryAssignment (x : X s) : Assignment (RefSlot.{u,v} s) X := fun _ p => p.down.down ▸ x

def entry (t : Assignment (RefSlot.{u,v} s) X) : X s := t s ⟨⟨rfl⟩⟩

@[simp] theorem entry_unary (x : X s) : entry (unaryAssignment x) = x := rfl

theorem refSlot_finite (s : S) : FiniteFamily (RefSlot.{u,v} s) := by
  refine ⟨[⟨s,⟨⟨rfl⟩⟩⟩],?_⟩
  rintro ⟨t,⟨⟨h⟩⟩⟩
  subst t
  simp

namespace Reference
variable (R : Reference A g s α)

def originFrame (o : R.Point) : Assignment (FrameAnd J (RefSlot.{u,v} s)) X := withFrame g (unaryAssignment o.val)

theorem origin_pins {n : Nat} {f : Operation X n} (o : R.Point) (hp : Pins (R.originFrame o) f) :
    Pins g f ∧ f s (fun _ => o.val) = o.val :=
  ⟨fun t j => hp t (.inl j),hp s (.inr ⟨⟨rfl⟩⟩)⟩

theorem origin_fixed {n : Nat} {f : Operation X n} (o : R.Point) (hf : ListPreserving A f)
    (hp : Pins (R.originFrame o) f) : R.op f hf (R.origin_pins o hp).1 (fun _ => o) = o :=
  Subtype.ext (R.origin_pins o hp).2

/-- Both sides of a pinned origin occur in the dense reference fibre. -/
def sideCode [NoMinOrder α] [NoMaxOrder α] (o : R.Point) : BooleanCode X (RefSlot.{u,v} s) where
  domain t := R.Domain (entry t) ∧ R.value (entry t) ≠ R.val o
  bit t := decide (R.val o < R.value (entry t))
  onto b := by
    cases b
    · obtain ⟨x,hx⟩ := R.point_below (R.val o)
      exact ⟨unaryAssignment x.val,⟨x.property,ne_of_lt hx⟩,by change decide (R.val o < R.val x) = false; exact decide_eq_false (not_lt_of_ge (le_of_lt hx))⟩
    · obtain ⟨x,hx⟩ := R.point_above (R.val o)
      exact ⟨unaryAssignment x.val,⟨x.property,ne_of_gt hx⟩,by change decide (R.val o < R.val x) = true; exact decide_eq_true hx⟩

theorem side_invariant [NoMinOrder α] [NoMaxOrder α] (o : R.Point) :
    (R.sideCode o).Invariant A (R.originFrame o) := by
  intro a ha t ht
  have hg (r : S) (j : J r) : a.forward r (g r j) = g r j := ha r (.inl j)
  have ho : a.forward s o.val = o.val := ha s (.inr ⟨⟨rfl⟩⟩)
  let x : R.Point := ⟨entry t,ht.1⟩
  have hfix : R.relabel a hg o = o := Subtype.ext ho
  have hlow := R.lt_relabel a hg x o
  have hhigh := R.lt_relabel a hg o x
  rw [hfix] at hlow hhigh
  refine ⟨⟨(R.relabel a hg x).property,?_⟩,?_⟩
  · change R.val (R.relabel a hg x) ≠ R.val o
    rcases lt_or_gt_of_ne ht.2 with h | h
    · exact ne_of_lt (hlow.mpr h)
    · exact ne_of_gt (hhigh.mpr h)
  · change decide (R.val o < R.val (R.relabel a hg x)) = decide (R.val o < R.val x)
    by_cases h : R.val o < R.val x
    · simp [h,hhigh.mpr h]
    · rw [decide_eq_false h,decide_eq_false (fun h' => h (hhigh.mp h'))]

/-- An operation preserving the two opposite clauses and fixing the origin
    preserves the actual NAE relation, even for repeated code terminals. -/
theorem side_nae_preserved [NoMinOrder α] [NoMaxOrder α] (o : R.Point)
    {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (hp : Pins (R.originFrame o) f)
    (hmax : R.MaxClosed (R.op f hf (R.origin_pins o hp).1))
    (hmin : R.MinClosed (R.op f hf (R.origin_pins o hp).1)) : PreservesRelation f (R.sideCode o).NAERelation := by
  intro ts hts
  let F := R.op f hf (R.origin_pins o hp).1
  let pts (r : Fin n) (i : Fin 3) : R.Point := ⟨entry (BooleanCode.component (ts r) i),(hts r).1 i |>.1⟩
  have valid (r : Fin n) : R.Mixed o (pts r 0) (pts r 1) (pts r 2) :=
    (R.mixed_bits o (pts r)).mpr ⟨fun i => (hts r).1 i |>.2,(hts r).2⟩
  have out := R.side_closed (R.between_closed hmax hmin) o (R.origin_fixed o hf hp)
    (fun r => pts r 0) (fun r => pts r 1) (fun r => pts r 2) (fun r => R.side_complete (valid r))
  let res (i : Fin 3) := F (fun r => pts r i)
  have hmix : R.Mixed o (res 0) (res 1) (res 2) := R.side_sound out
  obtain ⟨hne,hnae⟩ := (R.mixed_bits o res).mp hmix
  exact ⟨fun i => ⟨(res i).property,hne i⟩,hnae⟩

/-- The order-theoretic obstruction is a genuine finite pp definition on
    the original real structure, using the checked finite-power theorem. -/
theorem obstruction_of_clauses [NoMinOrder α] [NoMaxOrder α]
    [Countable S] [∀ t, Countable (X t)] [∀ t u, Finite (A.Colour t u)]
    (hJ : FiniteFamily J) (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (o : R.Point)
    (hmax : ∀ (n : Nat) (f : Operation X n) (hf : ListPreserving A f) (hp : Pins g f), R.MaxClosed (R.op f hf hp))
    (hmin : ∀ (n : Nat) (f : Operation X n) (hf : ListPreserving A f) (hp : Pins g f), R.MinClosed (R.op f hf hp)) :
    CoordinateCharts.Coordinate.HasNAEObstruction A := by
  refine ⟨_,_,R.originFrame o,hJ.sum (refSlot_finite s),refSlot_finite s,R.sideCode o,?_⟩
  apply finite_power_definition (R.originFrame o) (hJ.sum (refSlot_finite s))
    (BooleanCode.copies_finite (refSlot_finite s) 3) hh (relocates_of_homogeneous hh)
    (R.sideCode o).NAERelation ((R.sideCode o).nae_invariant _ (R.side_invariant o)) (R.sideCode o).nae_nonempty
  intro n _ f hp hf
  exact R.side_nae_preserved o hf hp (hmax n f hf (R.origin_pins o hp).1) (hmin n f hf (R.origin_pins o hp).1)

/-- A failure in a real test, with all demanded comparisons disjoint from
    the centre. Both orientations will use the same reference fibre. -/
structure FailedTest where
  B : Type v
  finite : Finite B
  V : S → Type v
  display : RealDisplay R B V
  centre : B
  comparisons : List (B × B)
  avoids : ∀ c ∈ comparisons, c.1 ≠ centre ∧ c.2 ≠ centre
  first : ∃ w, display.test.valid w ∧ display.test.First w centre
  order : ∃ w, (display.test.restrict comparisons).valid w
  fail : ¬ ∃ w, (display.test.restrict comparisons).valid w ∧ display.test.First w centre

/-- The first-element rule for all finite real tests on this reference
    fibre, not a separately chosen direction for each test. -/
def PrependRule : Prop := ∀ (B : Type v) [Finite B] (V : S → Type v) (D : RealDisplay R B V)
    (x : B) (cs : List (B × B)),
    (∀ c ∈ cs, c.1 ≠ x ∧ c.2 ≠ x) →
    (∃ w, D.test.valid w ∧ D.test.First w x) →
    (∃ w, (D.test.restrict cs).valid w) → ∃ w, (D.test.restrict cs).valid w ∧ D.test.First w x

theorem rule_of_no_failure (h : ¬ Nonempty R.FailedTest) : R.PrependRule := by
  intro B hB V D x cs hc hf ho
  by_contra hn
  exact h ⟨⟨B,hB,V,D,x,cs,hc,hf,ho,hn⟩⟩

/-- The uniform rule applies to the complete order induced on any subset
    of the display not containing the centre. This is the form needed by
    the strict-row assembly and the three-list triangle argument. -/
theorem prepend_order (h : R.PrependRule) {B : Type v} [Finite B] {V : S → Type v}
    (D : RealDisplay R B V) (x : B) (w : Assignment V X) (hw : D.test.valid w)
    (hf : ∃ a, D.test.valid a ∧ D.test.First a x) :
    ∃ a, D.test.valid a ∧ D.test.First a x ∧ ∀ i j, i ≠ x → j ≠ x →
      (D.test.pos a i < D.test.pos a j ↔ D.test.pos w i < D.test.pos w j) := by
  classical
  let : Fintype B := Fintype.ofFinite B
  let pairs := (Finset.univ : Finset (B × B)).toList
  let cs := pairs.filter (fun c => decide (c.1 ≠ x ∧ c.2 ≠ x ∧ D.test.Comparison w c))
  have mem (i j : B) : (i,j) ∈ cs ↔ i ≠ x ∧ j ≠ x ∧ D.test.pos w i < D.test.pos w j := by
    simp only [cs,List.mem_filter,pairs,Finset.mem_toList,Finset.mem_univ,true_and]
    change decide ((i,j).1 ≠ x ∧ (i,j).2 ≠ x ∧ D.test.Comparison w (i,j)) = true ↔ _
    exact Iff.of_eq (@decide_eq_true_eq ((i,j).1 ≠ x ∧ (i,j).2 ≠ x ∧ D.test.Comparison w (i,j)) _)
  obtain ⟨a,ha,hfirst⟩ := h B V D x cs
    (fun c hc => ⟨((mem c.1 c.2).mp hc).1,((mem c.1 c.2).mp hc).2.1⟩) hf
    ⟨w,hw,fun c hc => ((mem c.1 c.2).mp hc).2.2⟩
  refine ⟨a,ha.1,hfirst,?_⟩
  intro i j hi hj
  constructor
  · intro hlt
    rcases lt_trichotomy (D.test.pos w i) (D.test.pos w j) with hh | hh | hh
    · exact hh
    · have he := D.test.distinct w hw hh
      exact ((lt_irrefl _) (he ▸ hlt)).elim
    · have hrev : D.test.pos a j < D.test.pos a i := ha.2 (j,i) ((mem j i).mpr ⟨hj,hi,hh⟩)
      exact (lt_asymm hlt hrev).elim
  · intro hlt
    exact ha.2 (i,j) ((mem i j).mpr ⟨hi,hj,hlt⟩)

theorem FailedTest.max_closed [DenselyOrdered α] [NoMinOrder α] (F : R.FailedTest)
    (n : Nat) (f : Operation X n) (hf : ListPreserving A f) (hp : Pins g f) : R.MaxClosed (R.op f hf hp) := by
  let := F.finite
  exact F.display.failure_max F.centre F.comparisons F.avoids F.first F.order F.fail hf hp

/-- A failed rule in each orientation yields an actual pp-NAE obstruction.
    In its absence one common orientation works simultaneously for every
    finite real test admitting the stated interval placement. -/
theorem uniform_orientation [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    [Countable S] [∀ t, Countable (X t)] [∀ t u, Finite (A.Colour t u)]
    (hJ : FiniteFamily J) (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (o : R.Point) :
    R.PrependRule ∨ R.reverse.PrependRule ∨ CoordinateCharts.Coordinate.HasNAEObstruction A := by
  classical
  by_cases h : Nonempty R.FailedTest
  · by_cases h' : Nonempty R.reverse.FailedTest
    · obtain ⟨F⟩ := h
      obtain ⟨G⟩ := h'
      apply Or.inr ∘ Or.inr
      apply R.obstruction_of_clauses hJ hh o (F.max_closed (R := R))
      intro n f hf hp
      exact G.max_closed (R := R.reverse) n f hf hp
    · exact Or.inr (Or.inl (R.reverse.rule_of_no_failure h'))
  · exact Or.inl (R.rule_of_no_failure h)

end Reference
end NspFormalization.OrderPlacement
