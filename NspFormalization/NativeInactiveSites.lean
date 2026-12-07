import NspFormalization.RelativeBottomSites
import NspFormalization.RelativeResetDriver

namespace NspFormalization.NativeInactiveSites
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerSiteOrbit OwnerRootedSlices
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open NativeBottomFamily CanonicalCutOperations Cslib.Complexity

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable (D : ∀ t, Data A t)

/-- Inactivity is exact constancy of a realized fine colour under changes
    of the first real endpoint inside its selected bottom class. -/
def LeftInactive {s t : S} (c : A.Colour s t) : Prop :=
  ∀ (x x' : X s) (y : X t), (D s).cut.r x x' →
    A.colour s t x y = c → A.colour s t x' y = c

def RightInactive {s t : S} (c : A.Colour s t) : Prop :=
  LeftInactive D (A.converse s t c)

/-- Inactivity is relative to the actual selected cuts, not an
    abstract quotient label. -/
def Inactive {s t : S} (c : A.Colour s t) : Prop :=
  LeftInactive D c ∧ RightInactive D c

theorem right_inactive {s t : S} {c : A.Colour s t} (hc : RightInactive D c)
    (x : X s) (y y' : X t) (h : (D t).cut.r y y')
    (he : A.colour s t x y = c) : A.colour s t x y' = c := by
  have he' : A.colour t s y x = A.converse s t c :=
    (A.colour_converse _ _ _ _).trans (congrArg (A.converse s t) he)
  have he'' := hc y y' x h he'
  rw [← he'] at he''
  calc
    A.colour s t x y' = A.converse t s (A.colour t s y' x) := A.colour_converse t s y' x
    _ = A.converse t s (A.colour t s y x) := congrArg (A.converse t s) he''
    _ = A.colour s t x y := (A.colour_converse t s y x).symm
    _ = c := he

/-- A single actual edge is sufficient to check inactivity at its
    first endpoint, by genuine fine edge transitivity. -/
theorem left_of_at {s t : S} (ht : (full A).EdgeTransitive)
    (a : X s) (b : X t)
    (h : ∀ a', (D s).cut.r a a' → A.colour s t a' b = A.colour s t a b) :
    LeftInactive D (A.colour s t a b) := by
  intro x x' y hx he
  obtain ⟨g,_,hg⟩ := ht s t (a,b) (x,y) he.symm
  have h1 : g.forward s a = x := congrArg Prod.fst hg
  have h2 : g.forward t b = y := congrArg Prod.snd hg
  let z := g.backward s x'
  have hz : g.forward s z = x' := g.forward_backward s x'
  have hz' : (D s).cut.r a z := (D s).invariant a z x x'
    (by rw [← h1,← hz]; exact (g.preserves s s a z).symm) |>.mpr hx
  rw [← hz,← h2,g.preserves s t z b]
  exact h z hz'

theorem left_iff_at {s t : S} (ht : (full A).EdgeTransitive) (a : X s) (b : X t) :
    LeftInactive D (A.colour s t a b) ↔
      ∀ a', (D s).cut.r a a' → A.colour s t a' b = A.colour s t a b :=
  ⟨fun h a' ha => h a a' b ha rfl,left_of_at D ht a b⟩

theorem self_left {s : S} (a b : X s) (hab : ¬ (D s).cut.r a b) :
    LeftInactive D (A.colour s s a b) := by
  intro x x' y hx he
  have hxy : ¬ (D s).cut.r x y := fun h =>
    hab ((D s).invariant _ _ _ _ he |>.mp h)
  have hx'y : ¬ (D s).cut.r x' y := fun h =>
    hxy ((D s).cut.iseqv.trans hx h)
  apply (Eq.trans ?_ he)
  apply (D s).readExternal x' y x y hx'y hxy
  rw [← (D s).coord.reads, ← (D s).coord.reads, (D s).kernel x x' |>.mp hx]

theorem self_inactive {s : S} (a b : X s) (hab : ¬ (D s).cut.r a b) :
    Inactive D (A.colour s s a b) := by
  refine ⟨self_left D a b hab,?_⟩
  unfold RightInactive
  rw [← A.colour_converse]
  exact self_left D b a (fun h => hab ((D s).cut.iseqv.symm h))

/-- Right inactivity is exactly the corresponding condition on the
    second real endpoint, for a realized colour. -/
theorem right_iff_at {s t : S} (ht : (full A).EdgeTransitive) (a : X s) (b : X t) :
    RightInactive D (A.colour s t a b) ↔
      ∀ b', (D t).cut.r b b' → A.colour s t a b' = A.colour s t a b := by
  constructor
  · intro h b' hb
    exact right_inactive D h a b b' hb rfl
  · intro h
    unfold RightInactive
    rw [← A.colour_converse]
    apply left_of_at D ht b a
    intro b' hb
    rw [A.colour_converse s t a b', A.colour_converse s t a b, h b' hb]

theorem inactive_iff_at {s t : S} (ht : (full A).EdgeTransitive) (a : X s) (b : X t) :
    Inactive D (A.colour s t a b) ↔
      (∀ a', (D s).cut.r a a' → A.colour s t a' b = A.colour s t a b) ∧
      (∀ b', (D t).cut.r b b' → A.colour s t a b' = A.colour s t a b) :=
  and_congr (left_iff_at D ht a b) (right_iff_at D ht a b)

theorem inactive_converse {s t : S} (a : X s) (b : X t) :
    Inactive D (A.colour t s b a) ↔ Inactive D (A.colour s t a b) := by
  unfold Inactive RightInactive
  rw [← A.colour_converse s t a b,← A.colour_converse t s b a]
  exact and_comm

/-- Identity bottoms have no active endpoint colours. -/
theorem inactive_of_identity {s t : S} (h : ∀ x y, (D s).cut.r x y ↔ x = y)
    (c : A.Colour s t) : LeftInactive D c := by
  intro x y z hxy hc
  rw [(h x y).mp hxy] at hc
  exact hc

/-- The selected packet action and inactivity are the same condition,
    also for unrealized potential palette entries. -/
theorem left_iff_swap {s t : S} (P : PacketSwaps.Packet A s)
    (hd : ∀ x y, P.Domain x y ↔ (D s).cut.r x y)
    (ht : (full A).EdgeTransitive) (c : A.Colour s t) :
    LeftInactive D c ↔ P.swap ht c = c := by
  constructor
  · intro h
    classical
    by_cases hr : PacketSwaps.Packet.Realized (A := A) c
    · obtain ⟨x,y,rfl⟩ := hr
      rw [P.swap_actual]
      exact h x (P.mate x) y ((hd _ _).mp (Or.inr rfl)) rfl
    · simp [PacketSwaps.Packet.swap,hr]
  · intro h x x' y hx hc
    rcases (hd _ _).mpr hx with he | he
    · rwa [he]
    · rw [he,← P.swap_actual ht,hc,h]

/-- At each infinite endpoint, nonhardness permits at most one
    two-element active pair. If one active colour exists the pair
    is exact, with no unrealized entries. -/
theorem left_active_pair {s t : S} (hi : Infinite (X s))
    (ht : (full A).EdgeTransitive) (hno : ¬ Coordinate.HasNAEObstruction A)
    (c : A.Colour s t) (ha : ¬ LeftInactive D c) :
    ∃ d : A.Colour s t, c ≠ d ∧
      ∀ e : A.Colour s t, ¬ LeftInactive D e ↔ e = c ∨ e = d := by
  rcases (D s).bottom hi with hTwo | ⟨he,_⟩
  · let : Infinite (X s) := hi
    let o : X s := Classical.choice (inferInstance : Nonempty (X s))
    let P := PacketSwaps.Packet.ofCut hTwo (D s).invariant ht o
    have hd (x y : X s) : P.Domain x y ↔ (D s).cut.r x y :=
      PacketSwaps.Packet.ofCut_domain_iff hTwo (D s).invariant ht o x y
    have hm : P.swap ht c ≠ c :=
      fun h => ha ((left_iff_swap D P hd ht c).mpr h)
    refine ⟨P.swap ht c,Ne.symm hm,?_⟩
    intro e
    rw [left_iff_swap D P hd ht e]
    constructor
    · intro he
      exact P.single_transposition ht c e o hno hm he
    · rintro (rfl | he)
      · exact hm
      · rw [he,P.swap_involutive]
        exact Ne.symm hm
  · exact (ha (inactive_of_identity D he c)).elim

variable (p : Word A)

/-- A pair of inactive fine colours gives a state-faithful projection
    on the actual two bottom quotients. -/
def projection (hfirst : Inactive D p.first) (hsecond : Inactive D p.second) :
    Projection p where
  left := (D p.s).cut
  right := (D p.t).cut
  left_inv := (D p.s).invariant
  right_inv := (D p.t).invariant
  inactive x y hx hy := by
    apply (state_eq x y).mpr
    have hc : Inactive D (colour A x.val) := by
      rcases x.property with h | h
      · rw [h]; exact hfirst
      · rw [h]; exact hsecond
    exact (right_inactive D hc.2 y.val.1 x.val.2 y.val.2 hy
      (hc.1 x.val.1 y.val.1 x.val.2 hx rfl)).symm

variable (hfirst : Inactive D p.first) (hsecond : Inactive D p.second)
variable (hs : Infinite (X p.s)) (ht : Infinite (X p.t))

include hs ht in
/-- The selected quotient has the real floor and is infinite at
    each of the two infinite endpoint sorts. -/
theorem cuts : Cuts (projection D p hfirst hsecond) where
  leftFloor := (D p.s).floor
  rightFloor := (D p.t).floor
  leftProper := (D p.s).proper hs
  rightProper := (D p.t).proper ht
  leftInfinite := (D p.s).index_infinite hs
  rightInfinite := (D p.t).index_infinite ht

def bottomSpec (s : S) (hi : Infinite (X s)) :
    BottomSpec (fun t => (D t).coord) s where
  cut := (D s).cut
  invariant := (D s).invariant
  kernel := (D s).kernel
  bottom := (D s).bottom hi

variable [∀ s t, Finite (A.Colour s t)]
variable (htrans : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
variable {b : Bool} (o : StateFibre (projection D p hfirst hsecond) b)

local notation "Q" => projection D p hfirst hsecond
local notation "C" => cuts D p hfirst hsecond hs ht
local notation "Z" => NativeSite Q C htrans hfree o

/-- Neither original slot needs an alignment premise: the spoke is
    already constant on the selected bottom fibre. -/
theorem left_ready (z : Z) :
    AnchorReady (rightIndex Q C) (leftIndex Q C)
      (nativeRep Q C htrans hfree o z).val.2 (nativeRep Q C htrans hfree o z).val.1 := by
  right
  let a := nativeRep Q C htrans hfree o z
  have h : Inactive D (colour A a.val) := by
    rcases a.property with h | h
    · rw [h]; exact hfirst
    · rw [h]; exact hsecond
  intro x y hx he
  exact h.1 x a.val.1 y ((D p.s).cut.iseqv.symm hx) he

theorem right_ready (z : Z) :
    AnchorReady (leftIndex Q C) (rightIndex Q C)
      (nativeRep Q C htrans hfree o z).val.1 (nativeRep Q C htrans hfree o z).val.2 := by
  right
  let a := nativeRep Q C htrans hfree o z
  have h : Inactive D (colour A a.val) := by
    rcases a.property with h | h
    · rw [h]; exact hfirst
    · rw [h]; exact hsecond
  intro x y hx he
  change A.colour p.t p.s x y = A.colour p.t p.s a.val.2 a.val.1 at he
  change A.colour p.t p.s a.val.2 y = A.colour p.t p.s a.val.2 a.val.1
  rw [A.colour_converse p.s p.t a.val.1 a.val.2] at he ⊢
  exact h.2 x a.val.2 y ((D p.t).cut.iseqv.symm hx) he

variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)]

/-- Use the actual chosen bottom cuts and the common real operation.
    The two original anchor inputs are no longer hypotheses. -/
theorem ordered_of_alignment
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)
    (hforest : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f))
    (z : Z)
    (higher : ∀ E : Setoid (X p.s), ColourInvariant (A.colour p.s p.s) E →
      Refines (D p.s).cut E → ¬ Refines E (D p.s).cut →
      TopCuts.Proper E → HiddenSpokeRepresentatives.Aligns A E) :
    OwnerOrderedKernel.Ordered Q C htrans hfree o z := by
  have hi (t : S) : Function.Injective ((D t).coord.induced f ()) :=
    (D t).induced_injective htrans hfree hf hforest
  exact OwnerRootedSlices.native_ordered (fun t => (D t).coord) hn hh hno hf hc hi
    Q C htrans hfree o z (bottomSpec D p.s hs) (bottomSpec D p.t ht)
    (left_ready D p hfirst hsecond hs ht htrans hfree o z)
    (right_ready D p hfirst hsecond hs ht htrans hfree o z)
    higher hforest

end

noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerSiteOrbit OwnerRootedSlices
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open NativeBottomFamily CanonicalCutOperations Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Selected
open NativeSiteRecurrence
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ t, Countable (X t)]

/-- The selected original bottom index has the required actual strict
    higher alignment, now without a slice or rotation premise. -/
theorem selected_higher
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hre : RecurrentRanks A) (s : S) (hi : Infinite (X s)) :
    HigherAlign ((chooseData s hh hno).index hi) := by
  intro E hE href hstrict _
  exact RelativeResetDriver.native_alignment hn hh hno hre s E hE href hstrict

variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (p : Word A)
variable (hfirst : Inactive (fun t => chooseData t hh hno) p.first)
variable (hsecond : Inactive (fun t => chooseData t hh hno) p.second)
variable (hs : Infinite (X p.s)) (ht : Infinite (X p.t))

abbrev selectedProjection : Projection p :=
  projection (fun t => chooseData t hh hno) p hfirst hsecond

omit [∀ t, Countable (X t)] in
include hs ht in
theorem selectedCuts : Cuts (selectedProjection hh hno p hfirst hsecond) :=
  cuts (fun t => chooseData t hh hno) p hfirst hsecond hs ht

/-- In the actual nonhard recurrent-ranks branch, the largest kernel
    on either state of an inactive pair has its ordered support.
    Neither rooted alignment nor an injection is an additional input. -/
theorem selected_ordered
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hre : RecurrentRanks A)
    {b : Bool} (o : StateFibre (selectedProjection hh hno p hfirst hsecond) b)
    (z : NativeSite (selectedProjection hh hno p hfirst hsecond)
      (selectedCuts hh hno p hfirst hsecond hs ht)
      (full_edge_transitive hh) (StandardNonhard.obstructionFree hno hh) o) :
    OwnerOrderedKernel.Ordered (selectedProjection hh hno p hfirst hsecond)
      (selectedCuts hh hno p hfirst hsecond hs ht)
      (full_edge_transitive hh) (StandardNonhard.obstructionFree hno hh) o z := by
  obtain ⟨f,hf,hc,hforest,_⟩ := NativeBottomFamily.common_of_recurrentRanks hh hno hre
  exact ordered_of_alignment (fun t => chooseData t hh hno) p hfirst hsecond hs ht
    (full_edge_transitive hh) (StandardNonhard.obstructionFree hno hh) o
    hn hh hno hf hc hforest z
    (fun E hE href hstrict _ =>
      RelativeResetDriver.alignment_of_common hn hh hno hre hf hc hforest p.s E hE href hstrict)

end Selected

end
end NspFormalization.NativeInactiveSites
