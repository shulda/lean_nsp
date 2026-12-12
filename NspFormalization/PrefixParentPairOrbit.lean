import NspFormalization.PrefixParentOrbitalReturn

namespace NspFormalization.PrefixParentOrbitalReturn

open ActualCutForest AgeExtensionSchedule BinaryExtraction DirectedWalks
open AlternatingWalks
open HierarchicalCopiedAge HierarchicalRankCoverage PrefixProjectedAge
open ProjectedOwnerReadout Cslib.Complexity OrbitAvoidance
open SafeBandProjectedAge (Scheme Copy copyLanguage)

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (keep : Option (CutIndex.Kind A) → Prop)
variable {n : (restrict (allHierarchy hom normal nonhard) keep).Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable (ha : ExactAge (restrict (allHierarchy hom normal nonhard) keep) P M)
variable (d : CutIndex A)
variable (c e : Copy P)
variable (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1))
variable (he : Nonempty (SafeParentChart.ParentMap d.invariant e.1))

local notation "K" => restrict (allHierarchy hom normal nonhard) keep
local notation "T" => ownerAction K P M ha d

variable (a₀ a : ParentImage keep P M ha d c hc)
variable (b₀ b : ParentImage keep P M ha d e he)

/-- An ordered pair of copied parents moves by one ambient automorphism. -/
abbrev SimultaneousOrbit : Prop := PairOrbit (T).act a₀.val b₀.val a.val b.val

theorem simultaneousOrbit_iff :
    SimultaneousOrbit keep P M ha d c e hc he a₀ a b₀ b ↔
      ∃ g, parentMove keep P M ha d c hc g a₀ = a ∧ parentMove keep P M ha d e he g b₀ = b :=
  ⟨fun ⟨g,hg,hg'⟩ => ⟨g,Subtype.ext hg,Subtype.ext hg'⟩,
    fun ⟨g,hg,hg'⟩ => ⟨g,congrArg Subtype.val hg,congrArg Subtype.val hg'⟩⟩

theorem simultaneousOrbit_self : SimultaneousOrbit keep P M ha d c e hc he a₀ a₀ b₀ b₀ :=
  ⟨1,(T).one_act _,(T).one_act _⟩

theorem simultaneousOrbit_move (g : Relabelling M.palette)
    (h : SimultaneousOrbit keep P M ha d c e hc he a₀ a b₀ b) :
    SimultaneousOrbit keep P M ha d c e hc he a₀ (parentMove keep P M ha d c hc g a)
      b₀ (parentMove keep P M ha d e he g b) := by
  obtain ⟨r,hr,hr'⟩ := h
  refine ⟨g*r,?_,?_⟩
  · change (T).act (g*r) a₀.val = (T).act g a.val
    rw [(T).mul_act,hr]
  · change (T).act (g*r) b₀.val = (T).act g b.val
    rw [(T).mul_act,hr']

end NspFormalization.PrefixParentOrbitalReturn
