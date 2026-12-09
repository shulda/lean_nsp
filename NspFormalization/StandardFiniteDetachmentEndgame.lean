import NspFormalization.StandardFiniteDetachment
import NspFormalization.StandardParity
import NspFormalization.StandardSortRestriction

namespace NspFormalization.StandardFiniteDetachmentEndgame

open Cslib.Complexity
open Cslib.Encoding (encBool)
open Turing.MultiTapeTM

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- The actual finite/infinite partition is fixed with the template, not
    computed from any input instance. -/
noncomputable def finiteSide (X : S → Type v) (s : S) : Bool := by
  classical
  exact decide (Finite (X s))

@[simp] theorem finiteSide_true (s : S) : finiteSide X s = true ↔ Finite (X s) := by
  classical
  simp [finiteSide]

@[simp] theorem finiteSide_false (s : S) : finiteSide X s = false ↔ Infinite (X s) := by
  classical
  simp [finiteSide,not_finite_iff_infinite]

abbrev Side (X : S → Type v) (b : Bool) := StandardFiniteDetachment.Side (finiteSide X) b
abbrev sidePalette (A : Palette S X) (b : Bool) :=
  StandardSortRestriction.palette A (fun s => finiteSide X s = b)

/-- Both restriction constructions have exactly the same palette. -/
theorem sidePalette_eq (b : Bool) : sidePalette A b = StandardFiniteDetachment.palette A (finiteSide X) b := rfl

variable [Finite S] [∀ s t, Finite (A.Colour s t)] [DecidableEq S]
variable [∀ s, Nonempty (X s)]

/-- The finite side is in P, without an additional tractability premise,
    even when there are no finite sorts. -/
theorem finite_mem_P
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) :
    StandardNetwork.problem (sidePalette A true) ∈ P (StandardNetwork.encoding (sidePalette A true)) := by
  let E (s : Side X true) : ParityNetworks.SmallSort (X s.val) := by
    let : Finite (X s.val) := (finiteSide_true s.val).mp s.property
    exact Classical.choice (ParityNetworks.SmallSort.exists_smallSort (StandardNonhard.finite_no_three hno hh s.val))
  have hs : ∀ J : Side X true → Type v, ExtendsFiniteIsomorphisms (sidePalette A true) J :=
    StandardSortRestriction.homogeneous hh
  exact StandardParity.mem_P (A := sidePalette A true) E
    (ParityNetworks.point_transitive (BinaryExtraction.full_edge_transitive hs))

/-- The nonempty infinite part inherits the exact hypotheses required in
    the all-infinite problem, not merely a semantic restriction. -/
theorem infinite_hypotheses
    (hne : Nonempty (Side X false))
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) :
    (∀ s : Side X false, Infinite (X s.val)) ∧
    (∀ I : Side X false → Type v, TriangleNormal (sidePalette A false) I) ∧
    (∀ I : Side X false → Type v, ExtendsFiniteIsomorphisms (sidePalette A false) I) ∧
    ¬ NPHard (StandardNetwork.encoding (sidePalette A false)) (StandardNetwork.problem (sidePalette A false)) := by
  let s := Classical.choice hne
  exact ⟨fun t => (finiteSide_false t.val).mp t.property,
    StandardSortRestriction.normal hn,StandardSortRestriction.homogeneous hh,
    StandardSortRestriction.nonhard (A := A) ⟨s,Classical.choice (inferInstance : Nonempty (X s.val))⟩ hno⟩

/-- Under native nonhardness, solving the actual retained infinite sorts
    suffices. Empty sides require no call to an infinite-sort solver. -/
theorem native_mem_P
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hi : Nonempty (Side X false) →
      StandardNetwork.problem (sidePalette A false) ∈ P (StandardNetwork.encoding (sidePalette A false))) :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) := by
  apply StandardFiniteDetachment.native_mem_P (finiteSide X) hno hh
    (fun s hs => (finiteSide_false s).mp hs) (fun s hs => (finiteSide_true s).mp hs)
  intro b hne
  cases b
  · exact hi hne
  · exact finite_mem_P hno hh

/-- For a nonhard homogeneous template, P membership is equivalent to P
    membership of its actual infinite part. The empty infinite carrier
    gives the empty native decision problem. -/
theorem mem_P_iff
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) :
    (StandardNetwork.problem A ∈ P (StandardNetwork.encoding A)) ↔
    (StandardNetwork.problem (sidePalette A false) ∈ P (StandardNetwork.encoding (sidePalette A false))) := by
  classical
  constructor
  · intro hp
    by_cases hne : Nonempty (Side X false)
    · let s := Classical.choice hne
      exact (StandardSortRestriction.reducible (A := A)
        ⟨s,Classical.choice (inferInstance : Nonempty (X s.val))⟩).mem_P hp
    · have hEmpty : ¬ Nonempty (Sigma (fun s : Side X false => X s.val)) :=
        fun ⟨s⟩ => hne ⟨s.1⟩
      refine ⟨fun _ => false,ComputableInPolyTime.const false,fun F => ?_⟩
      rw [StandardNetwork.empty_problem hEmpty]
      simp
  · intro hp
    exact native_mem_P hno hh (fun _ => hp)

/-- The remaining P theorem may be assumed only for the actual all-infinite
    restriction with inherited structural hypotheses. The hard alternative
    is NP-complete by the existing native NP certificate. -/
theorem dichotomy_of_infinite
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hi : Nonempty (Side X false) →
      (∀ s : Side X false, Infinite (X s.val)) →
      (∀ I : Side X false → Type v, TriangleNormal (sidePalette A false) I) →
      (∀ I : Side X false → Type v, ExtendsFiniteIsomorphisms (sidePalette A false) I) →
      (¬ NPHard (StandardNetwork.encoding (sidePalette A false)) (StandardNetwork.problem (sidePalette A false))) →
      StandardNetwork.problem (sidePalette A false) ∈ P (StandardNetwork.encoding (sidePalette A false))) :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) ∨
    NPComplete (StandardNetwork.encoding A) (StandardNetwork.problem A) := by
  classical
  by_cases h : NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)
  · exact Or.inr ⟨StandardCertificateTime.mem_NP A hn,h⟩
  · apply Or.inl (native_mem_P h hh ?_)
    intro hne
    obtain ⟨hinf,hn',hh',hno'⟩ := infinite_hypotheses hne h hn hh
    exact hi hne hinf hn' hh' hno'

end NspFormalization.StandardFiniteDetachmentEndgame
