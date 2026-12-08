import NspFormalization.PacketStateTransport
import NspFormalization.RelativeFamilyPins
import NspFormalization.PacketLocalMinority

namespace NspFormalization.PacketPinAlignment
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open TernaryObstructionTransport CanonicalCutOperations ActualCutForest
open OwnerSupportStabilizers CutGeometry TransportQuotient
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable (K : AmbientClone A) (p : Word A)

/-- The iterated tuple encoding belongs to the same ambient clone. -/
theorem iterated_allowed {j : Operation X 2} (hj : K.allowed 2 j) (n : Nat) :
    K.allowed (n+1) (iteratedOp j n) := by
  induction n with
  | zero => exact K.projections 1 0
  | succ n ih =>
    let g : Operation X (n+2) := compose (iteratedOp j n) (fun i => projection i.succ)
    have hg : K.allowed (n+2) g := K.compose _ _ _ _ ih (fun i => K.projections _ i.succ)
    have hs (i : Fin 2) : K.allowed (n+2) (two (projection 0) g i) := by
      rcases fin2_cases i with rfl | rfl
      · exact K.projections _ 0
      · simpa only [two_one] using hg
    have he : iteratedOp j (n+1) = compose j (two (projection 0) g) := by
      funext s x
      change j s (two (x 0) (iteratedOp j n s (fun i => x i.succ))) =
        j s (fun i => two (projection 0) g i s x)
      congr 1
      funext i
      rcases fin2_cases i with rfl | rfl <;> simp only [two_zero,two_one] <;> rfl
    rw [he]
    exact K.compose _ _ _ _ hj hs

theorem enhance_allowed {j : Operation X 2} (hj : K.allowed 2 j) (n : Nat)
    {f : Operation X (n+1)} (hf : K.allowed (n+1) f) :
    K.allowed (n+1) (enhance j n f) := by
  apply K.compose _ _ _ _ hj
  intro i
  rcases fin2_cases i with rfl | rfl
  · exact hf
  · simpa only [two_one] using iterated_allowed K hj n

/-- Projection on the two states is a statement about actual sites. -/
def ProjectsFirst (j : Operation X 2) (hj : K.allowed 2 j) : Prop :=
  ∀ x y : Domain p, state (op K p j hj (two x y)) = state x

/-- The enhanced operation keeps every original bit, not only the pinned
    bits of a particular deletion witness. -/
theorem enhance_state {j : Operation X 2} (hj : K.allowed 2 j)
    (hproj : ProjectsFirst K p j hj) (n : Nat) {f : Operation X (n+1)}
    (hf : K.allowed (n+1) f) (z : Fin (n+1) → Domain p) :
    state (op K p (enhance j n f) (enhance_allowed K hj n hf) z) =
      state (op K p f hf z) := by
  let g := iteratedOp j n
  have hg := iterated_allowed K hj n
  have h : op K p (enhance j n f) (enhance_allowed K hj n hf) z =
      op K p j hj (two (op K p f hf z) (op K p g hg z)) := by
    apply Subtype.ext
    apply Prod.ext
    · change j p.s (fun i => two f g i p.s (fun r => (z r).val.1)) =
        j p.s (fun i => (two (op K p f hf z) (op K p g hg z) i).val.1)
      congr 1
      funext i
      rcases fin2_cases i with rfl | rfl <;> simp only [two_zero,two_one] <;> rfl
    · change j p.t (fun i => two f g i p.t (fun r => (z r).val.2)) =
        j p.t (fun i => (two (op K p f hf z) (op K p g hg z) i).val.2)
      congr 1
      funext i
      rcases fin2_cases i with rfl | rfl <;> simp only [two_zero,two_one] <;> rfl
  rw [h]
  exact hproj _ _

theorem enhance_hits {j : Operation X 2} (hj : K.allowed 2 j)
    (hproj : ProjectsFirst K p j hj) {f : Operation X 3} (hf : K.allowed 3 f)
    (b : BooleanTerms.Op (Fin 3)) (z : Triple p) :
    Hits p b (enhance j 2 f) z ↔ Hits p b f z := by
  rw [hits_iff p K b (enhance_allowed K hj 2 hf),hits_iff p K b hf,
    enhance_state K p hj hproj 2 hf]

/-- A deletion witness can be made injective on every canonical infinite
    cut type without changing any of its output bits. -/
theorem enhanced_deletion {j : Operation X 2} (hj : K.allowed 2 j)
    (hproj : ProjectsFirst K p j hj)
    (hinj : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) j))
    (b : BooleanTerms.Op (Fin 3)) [DecidableEq (Triple p)]
    (M : Finset (Triple p)) (hM : MinimalBad p K b M) (u : Triple p) (hu : u ∈ M) :
    ∃ f : Operation X 3, K.allowed 3 f ∧
      (∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f)) ∧
      ∀ z ∈ M.erase u, Hits p b f z := by
  obtain ⟨f,hf,hr⟩ := hM.erased u hu
  refine ⟨enhance j 2 f, enhance_allowed K hj 2 hf, ?_, ?_⟩
  · intro k
    exact enhance_injective_on_kind (K.preserves 2 j hj) 2 f k (hinj k)
  · intro z hz
    exact (enhance_hits K p hj hproj hf b z).mpr (hr z hz)

end
end NspFormalization.PacketPinAlignment

namespace NspFormalization.PacketPinAlignment
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open TernaryObstructionTransport CanonicalCutOperations ActualCutForest
open OwnerSupportStabilizers CutGeometry TransportQuotient
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- The selected common injection also injects on each actual infinite
    cut, not only the representative of its equivariant isomorphism kind. -/
theorem injective_at_cut [∀ s t, Finite (A.Colour s t)]
    (ht : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
    (c : CutIndex A) (hi : Infinite c.Point) {n : Nat} {f : Operation X n}
    (hf : ListPreserving A f)
    (hinj : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f)) :
    Function.Injective (induced c f) := by
  have hk := (CutIndex.kind_eq_iff c (pick c.kind)).mp (pick_kind c.kind).symm
  let e := CutIndex.cutEquiv_of_maps ht hfree hk.1.some hk.2.some
  let k : InfiniteKind A := ⟨c.kind, @Infinite.of_injective _ _ hi e.equiv e.equiv.injective⟩
  exact (injective_of_alias ht e.hom e.equiv.bijective hf).mpr (hinj k)

variable (K : AmbientClone A) (p : Word A)
variable (E : Setoid (X p.s)) (hE : ColourInvariant (A.colour p.s p.s) E)

abbrev cutIndex (hfloor : TopCuts.AboveFloor A p.s E) (hproper : TopCuts.Proper E) : CutIndex A :=
  ⟨⟨p.s,⟨E,hE⟩⟩,⟨hfloor,hproper⟩⟩

/-- This is exactly the cut readback needed from matched stabilizers.
    It applies to both same-state and opposite-state output pairs. -/
def MatchedRead : Prop :=
  ∀ x y : Domain p,
    (∀ a : Action K, (kernel K p).r (act K p a x) x ↔
      (kernel K p).r (act K p a y) y) → E.r x.val.1 y.val.1

/-- All input positions of a test lie in the same cut classes as the
    corresponding positions of the chosen reference test. -/
def Aligned (M : Finset (Triple p)) (t : Triple p) : Prop :=
  ∀ z ∈ M, ∀ i, E.r (z i).val.1 (t i).val.1

variable [∀ s t, Finite (A.Colour s t)]

include hE in
/-- Any two distinct tests in a minimal bad family have equal input
    cut vectors, using actual transport and the enhanced deletion witness. -/
theorem pair_alignment
    (ht : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
    (hfloor : TopCuts.AboveFloor A p.s E) (hproper : TopCuts.Proper E)
    (hi : Infinite (Quotient E)) (hread : MatchedRead K p E)
    (htrans : (FinitaryImplications.binary K).EdgeTransitive)
    (hp : Nonempty (Test p)) (hr : Recurrent K p)
    (U : FinitaryImplications.Witness K p (opposite p))
    (V : FinitaryImplications.Witness K (opposite p) p)
    {j : Operation X 2} (hj : K.allowed 2 j) (hproj : ProjectsFirst K p j hj)
    (hinj : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) j))
    (b : BooleanTerms.Op (Fin 3)) [DecidableEq (Triple p)]
    (M : Finset (Triple p)) (hM : MinimalBad p K b M)
    (t u : Triple p) (htM : t ∈ M) (huM : u ∈ M) (hne : t ≠ u) :
    ∀ i, E.r (t i).val.1 (u i).val.1 := by
  obtain ⟨f,hf,hfi,hrest⟩ := enhanced_deletion K p hj hproj hinj b M hM u huM
  have hm := matched_deletion p K b M hM t u htM huM hne htrans hp hr U V f hf hrest
  have hout := hread (op K p f hf t) (op K p f hf u) hm
  let c := cutIndex p E hE hfloor hproper
  have hfc := injective_at_cut ht hfree c hi (K.preserves 3 f hf) hfi
  have he : induced c f (fun i => Quotient.mk c.cut (t i).val.1) =
      induced c f (fun i => Quotient.mk c.cut (u i).val.1) := by
    exact (induced_eq c (K.preserves 3 f hf) (fun i => (t i).val.1)).trans
      ((Quotient.sound hout).trans (induced_eq c (K.preserves 3 f hf) (fun i => (u i).val.1)).symm)
  intro i
  exact Quotient.exact (s := E) (congrFun (hfc he) i)

include hE in
/-- A reference test aligns the entire minimal obstruction, not just
    pairs having the same prescribed bit. -/
theorem family_alignment
    (ht : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
    (hfloor : TopCuts.AboveFloor A p.s E) (hproper : TopCuts.Proper E)
    (hi : Infinite (Quotient E)) (hread : MatchedRead K p E)
    (htrans : (FinitaryImplications.binary K).EdgeTransitive)
    (hp : Nonempty (Test p)) (hr : Recurrent K p)
    (U : FinitaryImplications.Witness K p (opposite p))
    (V : FinitaryImplications.Witness K (opposite p) p)
    {j : Operation X 2} (hj : K.allowed 2 j) (hproj : ProjectsFirst K p j hj)
    (hinj : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) j))
    (b : BooleanTerms.Op (Fin 3)) [DecidableEq (Triple p)]
    (M : Finset (Triple p)) (hM : MinimalBad p K b M) (t : Triple p) (htM : t ∈ M) :
    Aligned p E M t := by
  intro z hz
  by_cases he : z = t
  · subst z
    exact fun _ => E.iseqv.refl _
  · exact pair_alignment K p E hE ht hfree hfloor hproper hi hread htrans hp hr U V
      hj hproj hinj b M hM z t hz htM he

omit [∀ s t, Finite (A.Colour s t)] in
include hE in
/-- Independent preautomorphisms move the whole aligned family into one
    chosen class. The same actual local rule then realizes every pin. -/
theorem realize_aligned (b : BooleanTerms.Op (Fin 3))
    (M : Finset (Triple p)) (t : Triple p) (hal : Aligned p E M t)
    (a : X p.s) (hmoves : ∀ x : X p.s, ∃ g : Action K, g.val.forward p.s x = a)
    (f : Operation X 3) (hf : K.allowed 3 f)
    (hlocal : ∀ z : Triple p, (∀ i, E.r (z i).val.1 a) → Hits p b f z) :
    Feasible p K b M := by
  classical
  choose gs hgs using hmoves
  let k (i : Fin 3) := gs (t i).val.1
  let f' := RelativeFamilyPins.movedOp K f k
  have hf' := RelativeFamilyPins.moved_allowed K hf k
  refine ⟨f',hf',?_⟩
  intro z hz
  let z' : Triple p := fun i => act K p (k i) (z i)
  have he (i : Fin 3) : E.r (z' i).val.1 a := by
    have h := (hE _ _ _ _ ((k i).val.preserves p.s p.s (z i).val.1 (t i).val.1)).mpr (hal z hz i)
    change E.r ((k i).val.forward p.s (z i).val.1) ((k i).val.forward p.s (t i).val.1) at h
    change E.r ((gs (t i).val.1).val.forward p.s (z i).val.1)
      ((gs (t i).val.1).val.forward p.s (t i).val.1) at h
    rw [hgs (t i).val.1] at h
    exact h
  have h := (hits_iff p K b hf z').mp (hlocal z' he)
  apply (hits_iff p K b hf' z).mpr
  rw [RelativeFamilyPins.moved_output K p hf k z]
  have hb : desired p b z' = desired p b z := by
    unfold desired
    congr 1
    funext i
    exact act_state K p (k i) (z i)
  exact h.trans hb

omit [∀ s t, Finite (A.Colour s t)] in
/-- If every minimal bad family can be aligned and then realized in a
    smaller class, all finite pin families are feasible. -/
theorem finite_of_alignment (b : BooleanTerms.Op (Fin 3)) (hb : BooleanTerms.Idempotent b)
    (align : ∀ [DecidableEq (Triple p)] (M : Finset (Triple p)), MinimalBad p K b M →
      ∀ t ∈ M, Aligned p E M t)
    (realize : ∀ (M : Finset (Triple p)) (t : Triple p), Aligned p E M t → Feasible p K b M) :
    ∀ M : Finset (Triple p), Feasible p K b M := by
  classical
  intro M
  by_contra hn
  obtain ⟨B,_,hB⟩ := exists_minimal p K b M hn
  obtain ⟨t,ht,_,_,_⟩ := minimal_has_pair p K b B hB hb
  exact hB.bad (realize B t (align B hB t ht))

end
end NspFormalization.PacketPinAlignment

namespace NspFormalization.PacketPinAlignment
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open TernaryObstructionTransport TransportQuotient
open PacketSwaps BooleanTerms
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (P : Packet A s) (a : X s)

/-- The state of an actual internal edge is the difference of its two
    phase bits in any chosen packet. -/
theorem colour_difference {x y : X s} (hx : P.Domain a x) (hy : P.Domain a y) :
    A.colour s s x y = if Bool.xor (PacketLocalMinority.phase a x)
      (PacketLocalMinority.phase a y) then P.m else A.identity s := by
  have h (b c : Bool) : A.colour s s (PacketLocalMinority.rep P a b)
      (PacketLocalMinority.rep P a c) = if Bool.xor b c then P.m else A.identity s := by
    cases b <;> cases c
    · exact (A.identity_iff _ _ _).mpr rfl
    · exact (P.reads _ _).mpr rfl
    · exact (P.reads _ _).mpr (P.involutive a).symm
    · exact (A.identity_iff _ _ _).mpr rfl
  exact (by simpa only [PacketLocalMinority.rep_phase P a hx,
    PacketLocalMinority.rep_phase P a hy] using h (PacketLocalMinority.phase a x) (PacketLocalMinority.phase a y))

/-- Three-place parity commutes with coordinatewise phase differences. -/
theorem minority_difference (x y : Fin 3 → Bool) :
    minority (fun i => Bool.xor (x i) (y i)) = Bool.xor (minority x) (minority y) := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    cases k0 : y 0 <;> cases k1 : y 1 <;> cases k2 : y 2 <;>
    simp [minority,h0,h1,h2,k0,k1,k2]

/-- The checked local phase minority supplies the required equality/mate
    edge table on its entire packet, rather than only on selected tests. -/
theorem local_edge_rule {f : Operation X 3}
    (hf : Induces (P.code a) f minority) (x y : Fin 3 → X s)
    (hx : ∀ i, P.Domain a (x i)) (hy : ∀ i, P.Domain a (y i)) :
    A.colour s s (f s x) (f s y) = if minority (fun i =>
      Bool.xor (PacketLocalMinority.phase a (x i)) (PacketLocalMinority.phase a (y i)))
      then P.m else A.identity s := by
  have h₁ := hf (fun i => OrderPlacement.unaryAssignment (x i)) hx
  have h₂ := hf (fun i => OrderPlacement.unaryAssignment (y i)) hy
  change P.Domain a (f s x) ∧ PacketLocalMinority.phase a (f s x) =
    minority (fun i => PacketLocalMinority.phase a (x i)) at h₁
  change P.Domain a (f s y) ∧ PacketLocalMinority.phase a (f s y) =
    minority (fun i => PacketLocalMinority.phase a (y i)) at h₂
  rw [colour_difference P a h₁.1 h₂.1,h₁.2,h₂.2,minority_difference]

end
end NspFormalization.PacketPinAlignment

namespace NspFormalization.PacketPinAlignment
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open TernaryObstructionTransport TransportQuotient
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable (K : AmbientClone A) (p : Word A)

/-- If the largest same-state kernel identifies all sites of each bit,
    every operation acts on the two states. A local table on one set of
    representatives already gives the global table. -/
theorem global_of_universal_kernel (hker : ∀ x y : Domain p,
    state x = state y → (kernel K p).r x y)
    (r : Bool → Domain p) (hr : ∀ b, state (r b) = b)
    (b : BooleanTerms.Op (Fin 3)) (f : Operation X 3) (hf : K.allowed 3 f)
    (hlocal : ∀ x : Fin 3 → Bool, Hits p b f (fun i => r (x i))) :
    ∀ z : Triple p, Hits p b f z := by
  intro z
  let w : Triple p := fun i => r (state (z i))
  have he (i : Fin 3) : (kernel K p).r (z i) (w i) := hker _ _ (hr _).symm
  have hout : (kernel K p).r (op K p f hf z) (op K p f hf w) :=
    largest_preserved 3 (op K p f hf) ⟨f,hf,rfl⟩ z w he
  have hs := largest_same_state _ _ hout
  have hw := (hits_iff p K b hf w).mp (hlocal (fun i => state (z i)))
  apply (hits_iff p K b hf z).mpr
  refine hs.trans (hw.trans ?_)
  unfold desired
  congr 1
  funext i
  exact hr _

end
end NspFormalization.PacketPinAlignment

namespace NspFormalization.PacketPinAlignment
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open TernaryObstructionTransport CanonicalCutOperations ActualCutForest
open OwnerSupportStabilizers CutGeometry TransportQuotient CoordinateForest
open PacketSwaps PacketStateTransport NativeSiteRecurrence Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (P : Packet A s) (o : X s)
local notation "p" => word P o
local notation "K" => unrestrictedClone A

/-- Use the common kernel cut except at equality, where owner equality
    is the exact readback available from matched stabilizers. -/
noncomputable def effectiveCut : Setoid (X s) := by
  classical
  exact if ∃ x y, (cut P o false).r x y ∧ x ≠ y then cut P o false else packetCut P

variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)

omit [∀ t r, Finite (A.Colour t r)] in
include ht in
theorem effective_invariant : ColourInvariant (A.colour s s) (effectiveCut P o) := by
  classical
  unfold effectiveCut
  split
  · exact cut_invariant P o ht false
  · exact packetCut_invariant P

omit [∀ t r, Finite (A.Colour t r)] in
include ht in
private theorem align_points : PointAlign (A.colour s s) := by
  intro x y
  obtain ⟨g,hg⟩ := sort_transitive ht s x y
  exact ⟨⟨g.forward s,g.backward s,g.backward_forward s,g.forward_backward s⟩,hg,g.preserves s s⟩

omit [∀ t r, Finite (A.Colour t r)] in
include ht hfree in
theorem packet_refines_effective : Refines (packetCut P) (effectiveCut P o) := by
  classical
  unfold effectiveCut
  split
  · rename_i h
    exact CutChain.matching_least hfree _ _ (packetCut_invariant P)
      (cut_invariant P o ht false) (align_points ht) (packetCut_two P) h
  · exact fun _ _ h => h

omit [∀ t r, Finite (A.Colour t r)] in
include ht hfree in
theorem effective_floor : TopCuts.AboveFloor A s (effectiveCut P o) := by
  intro F hF hm
  have he := CutChain.matching_unique hfree F (packetCut P) hF (packetCut_invariant P)
    (align_points ht) hm (packetCut_two P)
  rw [he]
  exact packet_refines_effective P o ht hfree

include ht hfree in
/-- Actual transport supplies the matched-cut readback for all pairs of
    outputs in the unrestricted clone, including same-state pairs. -/
theorem effective_read (hcommon : cut P o false = cut P o true) :
    MatchedRead K p (effectiveCut P o) := by
  intro x y hm
  have hk (b : Bool) : cut P o b = cut P o false := by cases b; rfl; exact hcommon.symm
  have hst (g : Relabelling A) : (cut P o false).r (g.forward s x.val.1) x.val.1 ↔
      (cut P o false).r (g.forward s y.val.1) y.val.1 := by
    have he := hm ⟨g,trivial⟩
    rw [kernel_read P o, kernel_read P o,act_state,act_state] at he
    change (state x = state x ∧ (cut P o (state x)).r (g.forward s x.val.1) x.val.1) ↔
      (state y = state y ∧ (cut P o (state y)).r (g.forward s y.val.1) y.val.1) at he
    rw [hk (state x), hk (state y)] at he
    simpa only [true_and] using he
  have hread := stab_agrees_or_packet P ht hfree _ (cut_invariant P o ht false) _ _ hst
  classical
  change (effectiveCut P o).r x.val.1 y.val.1
  unfold effectiveCut
  by_cases hn : ∃ x y, (cut P o false).r x y ∧ x ≠ y
  · rw [ite_eq_left hn]
    exact hread.elim id (CutChain.matching_least hfree _ _ (packetCut_invariant P)
      (cut_invariant P o ht false) (align_points ht) (packetCut_two P) hn _ _)
  · rw [ite_eq_right hn]
    rcases hread with h | h
    · have he : x.val.1 = y.val.1 := by by_contra he; exact hn ⟨_,_,h,he⟩
      exact Or.inl he.symm
    · exact h

omit [∀ t r, Finite (A.Colour t r)] in
include ht hfree in
/-- A proper effective cut has infinitely many values on an infinite sort. -/
theorem effective_infinite [Infinite (X s)] (hp : TopCuts.Proper (effectiveCut P o)) :
    Infinite (Quotient (effectiveCut P o)) :=
  TopCuts.proper_quotient_infinite hfree (align_points ht) _ (effective_invariant P o ht) hp

omit [∀ t r, Finite (A.Colour t r)] in
/-- The selected common canonical injection can be oriented to project on
    the equality/mate pair while retaining every infinite-cut injection. -/
theorem projecting_common {j : Operation X 2} (hj : ListPreserving A j) (hc : Canonical A j)
    (hinj : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) j)) :
    ∃ (f : Operation X 2) (hf : (unrestrictedClone A).allowed 2 f), ProjectsFirst K p f hf ∧
      ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f) := by
  have hproj (f : Operation X 2) (hf : ListPreserving A f)
      (h0 : ∀ t : Test p, t.chooses f 0) (h1 : ∀ t : Test (opposite p), t.chooses f 0) :
      ProjectsFirst K p f hf := by
    intro x y
    apply (state_eq _ _).mpr
    have he : (op K p f hf (two x y)).val = applyEdge f x.val y.val := by
      apply Prod.ext
      · change f s (fun i => (two x y i).val.1) = f s (two x.val.1 y.val.1)
        congr 1
        funext i
        rcases fin2_cases i with rfl | rfl <;> simp only [two_zero,two_one] <;> rfl
      · change f s (fun i => (two x y i).val.2) = f s (two x.val.2 y.val.2)
        congr 1
        funext i
        rcases fin2_cases i with rfl | rfl <;> simp only [two_zero,two_one] <;> rfl
    rw [he]
    cases hx : state x <;> cases hy : state y
    · exact (output_choice hf x.val y.val).elim id (fun h => h.trans (((state_false y).mp hy).trans ((state_false x).mp hx).symm))
    · exact h0 ⟨x.val,y.val,(state_false x).mp hx,(state_true y).mp hy⟩ |>.trans ((state_false x).mp hx).symm
    · exact h1 ⟨x.val,y.val,(state_true x).mp hx,(state_false y).mp hy⟩ |>.trans ((state_true x).mp hx).symm
    · exact (output_choice hf x.val y.val).elim id (fun h => h.trans (((state_true y).mp hy).trans ((state_true x).mp hx).symm))
  obtain ⟨r,hr⟩ := RelativeNativeTransport.canonical_choices p hj hc (actual P o)
  obtain ⟨t,ht'⟩ := RelativeNativeTransport.canonical_choices (opposite p) hj hc (opposite_actual (actual P o))
  rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases t with rfl | rfl
  · exact ⟨j,hj,hproj j hj hr ht',hinj⟩
  · exact ((rigid P o j hj).1 ⟨hr,ht'⟩).elim
  · exact ((rigid P o j hj).2 ⟨hr,ht'⟩).elim
  · have hs := RelativeNativeTransport.swapped_preserves_list hj
    refine ⟨swapped j,hs,hproj (swapped j) hs ?_ ?_,fun k => RelativeNativeTransport.swapped_induced_injective hj k (hinj k)⟩
    · intro z
      have he := ht' ⟨z.second,z.first,z.second_colour,z.first_colour⟩
      change colour A (applyEdge j z.second z.first) = (opposite p).pick 1 at he
      rw [Word.at_one] at he
      change colour A (applyEdge j z.second z.first) = (word P o).first at he
      change colour A (applyEdge (swapped j) z.first z.second) = (word P o).first
      simpa only [swapped,applyEdge,swapTuple,two_zero,two_one] using he
    · intro z
      have he := hr ⟨z.second,z.first,z.second_colour,z.first_colour⟩
      change colour A (applyEdge j z.second z.first) = (word P o).pick 1 at he
      rw [Word.at_one] at he
      change colour A (applyEdge j z.second z.first) = (opposite p).first at he
      change colour A (applyEdge (swapped j) z.first z.second) = (opposite p).first
      simpa only [swapped,applyEdge,swapTuple,two_zero,two_one] using he

end
end NspFormalization.PacketPinAlignment

namespace NspFormalization.PacketPinAlignment
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open TernaryObstructionTransport CanonicalCutOperations ActualCutForest
open OwnerSupportStabilizers CutGeometry TransportQuotient CoordinateForest
open PacketSwaps PacketStateTransport NativeSiteRecurrence Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (P : Packet A s) (o : X s)
local notation "p" => word P o
local notation "K" => unrestrictedClone A

variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)] [Infinite (X s)]

/-- Actual minimal bad families align on the proper effective cut.
    No readback, transport or common injection oracle remains. -/
theorem native_family_alignment
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hre : RecurrentRanks A) (hproper : TopCuts.Proper (effectiveCut P o))
    (b : BooleanTerms.Op (Fin 3)) [DecidableEq (Triple p)]
    (M : Finset (Triple p)) (hM : MinimalBad p K b M) (t : Triple p) (htM : t ∈ M) :
    Aligned p (effectiveCut P o) M t := by
  let ht := full_edge_transitive hh
  let hfree := StandardNonhard.obstructionFree hno hh
  obtain ⟨U,V,htr⟩ := native_transport P o hn hh hno hre
  have hcommon := common_cut P o ht hfree htr
  have htrans : (FinitaryImplications.binary K).EdgeTransitive := by
    intro r q e d he
    obtain ⟨g,_,hg⟩ := ht r q e d he
    exact ⟨g,trivial,hg⟩
  let : Infinite (X (word P o).s) := (inferInstance : Infinite (X s))
  let : Infinite (X (word P o).t) := (inferInstance : Infinite (X s))
  have hr : Recurrent K p := FinitaryOwnerTransport.full_recurrent hn hh hno hre p
  obtain ⟨j,hj,hc,hi,_⟩ := NativeBottomFamily.common_of_recurrentRanks hh hno hre
  obtain ⟨f,hf,hproj,hfi⟩ := projecting_common P o hj hc hi
  exact family_alignment K p (effectiveCut P o) (effective_invariant P o ht) ht hfree
    (effective_floor P o ht hfree) hproper (effective_infinite P o ht hfree hproper)
    (effective_read P o ht hfree hcommon) htrans (actual P o) hr U V hf hproj hfi b M hM t htM

end
end NspFormalization.PacketPinAlignment
