import NspFormalization.PacketNativeActive
import NspFormalization.InactiveGlobalCyclic
import NspFormalization.StandardNonhard

namespace NspFormalization.RecurrentPairTables
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open NativeBottomFamily NativeInactiveSites NativeSiteRecurrence RelativeNativeTransport
open ParityNetworks Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)]
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

abbrev FiniteKind (X : S → Type v) := {s : S // Finite (X s) ∧ Nonempty (X s)}

def finitePalette (A : Palette.{0,v,0} S X) : Palette (FiniteKind X) (fun s => X s.val) where
  Colour s t := A.Colour s.val t.val
  colour s t := A.colour s.val t.val
  identity s := A.identity s.val
  identity_iff s := A.identity_iff s.val
  converse s t := A.converse s.val t.val
  colour_converse s t := A.colour_converse s.val t.val

def finiteRelabelling (a : Relabelling A) : Relabelling (finitePalette A) where
  forward s := a.forward s.val
  backward s := a.backward s.val
  backward_forward s := a.backward_forward s.val
  forward_backward s := a.forward_backward s.val
  preserves s t := a.preserves s.val t.val

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] in
theorem finite_transitive (hp : PointTransitive A) : PointTransitive (finitePalette A) := by
  intro s x y
  obtain ⟨a,ha⟩ := hp s.val x y
  exact ⟨finiteRelabelling a,ha⟩

include hh hno in
def finiteCode (s : FiniteKind X) : SmallSort (X s.val) := by
  letI : Finite (X s.val) := s.property.1
  letI : Nonempty (X s.val) := s.property.2
  exact Classical.choice (FiniteSortDetachment.finite_small (StandardNonhard.detachmentFree hno hh) s.val)

/-- Extend the finite-sort operation on the original carriers. -/
def finiteOp : Operation X 3 := by
  classical
  exact fun s x => if hs : Finite (X s) ∧ Nonempty (X s) then
    (finiteCode hh hno ⟨s,hs⟩).xor3 (x 0) (x 1) (x 2) else x 0

theorem finite_pair [∀ s t, DecidableEq (A.Colour s t)] (s t : S) (hs : Finite (X s) ∧ Nonempty (X s))
    (ht : Finite (X t) ∧ Nonempty (X t)) (x : Fin 3 → X s) (y : Fin 3 → X t) :
    A.colour s t (finiteOp hh hno s x) (finiteOp hh hno t y) =
      ParityNetworks.minority (A.colour s t (x 0) (y 0))
        (A.colour s t (x 1) (y 1)) (A.colour s t (x 2) (y 2)) := by
  let : ∀ s t : FiniteKind X, DecidableEq ((finitePalette A).Colour s t) :=
    fun s t => inferInstanceAs (DecidableEq (A.Colour s.val t.val))
  let E := finiteCode hh hno
  have he := ParityNetworks.xor3_pair (A := finitePalette A) E
    (finite_transitive (point_transitive (full_edge_transitive hh))) ⟨s,hs⟩ ⟨t,ht⟩
    (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)
  simp only [finitePalette,E] at he
  simp only [finiteOp,dite_eq_left hs,dite_eq_left ht]
  by_cases h01 : A.colour s t (x 0) (y 0) = A.colour s t (x 1) (y 1)
  · simpa [ParityNetworks.minority,h01] using he
  · by_cases h02 : A.colour s t (x 0) (y 0) = A.colour s t (x 2) (y 2)
    · simpa [ParityNetworks.minority,h01,h02] using he
    · simpa [ParityNetworks.minority,h01,h02] using he

include hh hno in
theorem mixed_no_test (p : Word A) (hp : Nonempty (Test p))
    (hs : Infinite (X p.s)) (ht : Finite (X p.t)) : False := by
  let : Infinite (X p.s) := hs
  let : Finite (X p.t) := ht
  obtain ⟨test⟩ := hp
  let : Nonempty (X p.t) := ⟨test.first.2⟩
  exact p.distinct (test.first_colour.symm.trans ((StandardNonhard.mixed_constant hno hh p.s p.t
    test.first.1 test.second.1 test.first.2 test.second.2).trans test.second_colour))

include hh hno in
theorem mixed_no_test_converse (p : Word A) (hp : Nonempty (Test p))
    (hs : Finite (X p.s)) (ht : Infinite (X p.t)) : False := by
  let : Finite (X p.s) := hs
  let : Infinite (X p.t) := ht
  obtain ⟨test⟩ := hp
  let : Nonempty (X p.s) := ⟨test.first.1⟩
  exact p.distinct (test.first_colour.symm.trans ((FiniteSortDetachment.mixed_constant_converse
    (StandardNonhard.detachmentFree hno hh) (full_edge_transitive hh) p.s p.t
    test.first.1 test.second.1 test.first.2 test.second.2).trans test.second_colour))

include hh hno in
theorem finiteOp_preserves : ListPreserving A (finiteOp hh hno) := by
  classical
  rintro ⟨⟨s,x⟩,⟨t,y⟩⟩
  let : Nonempty (X s) := ⟨x 0⟩
  let : Nonempty (X t) := ⟨y 0⟩
  by_cases hs : Finite (X s)
  · by_cases ht : Finite (X t)
    · have he := finite_pair hh hno s t ⟨hs,inferInstance⟩ ⟨ht,inferInstance⟩ x y
      rcases ParityNetworks.minority_conservative (A.colour s t (x 0) (y 0))
        (A.colour s t (x 1) (y 1)) (A.colour s t (x 2) (y 2)) with h | h | h
      · exact ⟨0,he.trans h⟩
      · exact ⟨1,he.trans h⟩
      · exact ⟨2,he.trans h⟩
    · let : Finite (X s) := hs
      let : Infinite (X t) := not_finite_iff_infinite.mp ht
      exact ⟨0,FiniteSortDetachment.mixed_constant_converse (StandardNonhard.detachmentFree hno hh)
        (full_edge_transitive hh) s t _ _ _ _⟩
  · by_cases ht : Finite (X t)
    · let : Infinite (X s) := not_finite_iff_infinite.mp hs
      let : Finite (X t) := ht
      exact ⟨0,StandardNonhard.mixed_constant hno hh s t _ _ _ _⟩
    · refine ⟨0,?_⟩
      change A.colour s t (finiteOp hh hno s x) (finiteOp hh hno t y) = _
      simp [finiteOp,hs,ht]

include hh hno in
theorem finite_cyclic (p : Word A) (hp : Nonempty (Test p))
    (hs : Finite (X p.s)) (ht : Finite (X p.t)) :
    CyclicTable (unrestrictedClone A) p := by
  classical
  let test := Classical.choice hp
  let : Nonempty (X p.s) := ⟨test.first.1⟩
  let : Nonempty (X p.t) := ⟨test.first.2⟩
  let f := finiteOp hh hno
  have hf : (unrestrictedClone A).allowed 3 f := finiteOp_preserves hh hno
  refine ⟨f,hf,BooleanTerms.minority,BooleanTerms.minority_idempotent,BooleanTerms.minority_cyclic,?_⟩
  intro xs
  have he := finite_pair hh hno p.s p.t ⟨hs,inferInstance⟩ ⟨ht,inferInstance⟩
    (fun i => (xs i).val.1) (fun i => (xs i).val.2)
  let read (b : Bool) := if b then p.second else p.first
  have hr (e : Domain p) : colour A e.val = read (state e) := by
    cases h : state e
    · exact (state_false e).mp h
    · exact (state_true e).mp h
  have hout : colour A (FinitarySiteTransport.op (unrestrictedClone A) p f hf xs).val =
      read (BooleanTerms.minority (fun i => state (xs i))) := by
    change colour A (edgeOp f (fun i => (xs i).val)) = _
    change colour A (edgeOp f (fun i => (xs i).val)) =
      ParityNetworks.minority (colour A (xs 0).val) (colour A (xs 1).val) (colour A (xs 2).val) at he
    rw [he,hr,hr,hr,ParityNetworks.minority_read]
    rfl
  have hinj : Function.Injective read := by
    intro a b hab
    cases a <;> cases b <;> simp [read,p.distinct,Ne.symm p.distinct] at hab ⊢
  exact hinj ((hr _).symm.trans hout)


omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] in
theorem cyclic_nonprojection {w : BooleanTerms.Op (Fin 3)} (hc : BooleanTerms.Cyclic w) :
    ¬ BooleanTerms.Projection w := by
  rintro ⟨i,hi⟩
  rcases BooleanTerms.fin3_cases i with rfl | rfl | rfl
  · have h := hc true false false
    rw [hi,hi] at h
    contradiction
  · have h := hc false true false
    rw [hi,hi] at h
    contradiction
  · have h := hc false false true
    rw [hi,hi] at h
    contradiction

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] in
theorem table_nonprojection (p : Word A) (hp : Nonempty (Test p))
    (f : Operation X 3) (hf : (unrestrictedClone A).allowed 3 f)
    (w : BooleanTerms.Op (Fin 3)) (hc : BooleanTerms.Cyclic w)
    (hw : ∀ xs : Fin 3 → Domain p,
      state (FinitarySiteTransport.op (unrestrictedClone A) p f hf xs) = w (fun i => state (xs i)))
    (i : Fin 3) : ∃ xs : Fin 3 → Domain p,
      state (FinitarySiteTransport.op (unrestrictedClone A) p f hf xs) ≠ state (xs i) := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨test⟩ := hp
  let e (b : Bool) : Domain p := if b then ⟨test.second,Or.inr test.second_colour⟩
    else ⟨test.first,Or.inl test.first_colour⟩
  have he (b : Bool) : state (e b) = b := by
    cases b
    · exact (state_false _).mpr test.first_colour
    · exact (state_true _).mpr test.second_colour
  apply cyclic_nonprojection hc
  refine ⟨i,fun x => ?_⟩
  have h := hn (fun j => e (x j))
  rw [hw] at h
  simpa only [he] using h

variable [∀ s, Countable (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hre : RecurrentRanks A)
include hn hh hno hre in
theorem infinite_cyclic (p : Word A) (hp : Nonempty (Test p))
    (hs : Infinite (X p.s)) (ht : Infinite (X p.t)) :
    CyclicTable (unrestrictedClone A) p := by
  by_cases ha : Inactive (fun t => chooseData t hh hno) p.first ∧
      Inactive (fun t => chooseData t hh hno) p.second
  · exact InactiveGlobalCyclic.native_inactive hn hh hno hre p ha.1 ha.2 hs ht hp
  · exact PacketNativeActive.native_active hn hh hno hre p hp hs ht (not_and_or.mp ha)

include hn hh hno hre in
/-- Each realized two-colour word has a cyclic table in the original clone. -/
theorem all_pairs (p : Word A) (hp : Nonempty (Test p)) :
    CyclicTable (unrestrictedClone A) p := by
  classical
  by_cases hs : Finite (X p.s)
  · by_cases ht : Finite (X p.t)
    · exact finite_cyclic hh hno p hp hs ht
    · exact (mixed_no_test_converse hh hno p hp hs (not_finite_iff_infinite.mp ht)).elim
  · by_cases ht : Finite (X p.t)
    · exact (mixed_no_test hh hno p hp (not_finite_iff_infinite.mp hs) ht).elim
    · exact infinite_cyclic hh hno hn hre p hp (not_finite_iff_infinite.mp hs) (not_finite_iff_infinite.mp ht)

end
end NspFormalization.RecurrentPairTables
