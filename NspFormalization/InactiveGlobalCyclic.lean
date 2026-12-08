import NspFormalization.InactiveFamilyPins
import NspFormalization.InactiveSupportOrbits
import NspFormalization.InactiveReferenceRule

namespace NspFormalization.InactiveGlobalCyclic
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open InactiveSupportReadout InactiveCommonPattern InactiveOrbitCode InactiveAlignment InactiveFamilyPins
open NativeInactiveSites NativeBottomFamily NativeSiteRecurrence RelativeNativeTransport Cslib.Complexity
open TernaryObstructionTransport
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : RecurrentRanks A)
local notation "K" => (unrestrictedClone A)
local notation "tr" => (full_edge_transitive hh)
local notation "free" => (StandardNonhard.obstructionFree hno hh)

variable (p : Word A) (hfirst : Inactive (fun t => chooseData t hh hno) p.first)
variable (hsecond : Inactive (fun t => chooseData t hh hno) p.second)
variable (hs : Infinite (X p.s)) (ht : Infinite (X p.t))
local notation "NQ" => (selectedProjection hh hno p hfirst hsecond)
local notation "ND" => (selectedCuts hh hno p hfirst hsecond hs ht)

include hn hh hno hre hfirst hsecond hs ht in
/-- Native inactive pair cyclic rule, including the mixed-constant case.
    No reference or support geometry is an additional hypothesis. -/
theorem native_inactive (hp : Nonempty (Test p)) : CyclicTable K p := by
  classical
  rcases InactiveSupportOrbits.native_orbits hn hh hno hre p hfirst hsecond hs ht hp with hc | ⟨rigid,L,common,red,orb⟩
  · exact hc
  · have onto := InactiveNativeTransport.owner_onto NQ hp
    rcases orb with horb | ⟨ord,rev⟩
    · let test := Classical.choice hp
      let a : Domain p := ⟨test.first,Or.inl test.first_colour⟩
      obtain ⟨f,b,hf,hi,hc,hrule⟩ := InactiveReferenceRule.reference_rule tr free L hh hno onto horb common a
      exact InactiveFamilyPins.cyclic_of_aligned hn hh hno hre L common red hp hs ht rigid b hi hc
        (fun M t hal => common_family tr free L horb ((NQ).project a) f hf b hrule M t hal)
    · exact InactiveFamilyPins.cyclic_of_aligned hn hh hno hre L common red hp hs ht rigid BooleanTerms.majority
        BooleanTerms.majority_idempotent BooleanTerms.majority_cyclic
        (fun M t hal => distinct_family tr free L M t hal onto ord rev)

end
end NspFormalization.InactiveGlobalCyclic
