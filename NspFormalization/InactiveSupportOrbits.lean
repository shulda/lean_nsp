import NspFormalization.InactiveCommonPattern
import NspFormalization.InactiveOrbitCode

namespace NspFormalization.InactiveSupportOrbits
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open InactiveSupportReadout InactiveOrbitCode InactiveCommonPattern NativeInactiveSites NativeBottomFamily
open NativeSiteRecurrence RelativeNativeTransport Cslib.Complexity
open BooleanTerms
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : RecurrentRanks A)
variable (p : Word A)
variable (hfirst : Inactive (fun t => chooseData t hh hno) p.first)
variable (hsecond : Inactive (fun t => chooseData t hh hno) p.second)
variable (hs : Infinite (X p.s)) (ht : Infinite (X p.t))
local notation "NQ" => (selectedProjection hh hno p hfirst hsecond)
local notation "ND" => (selectedCuts hh hno p hfirst hsecond hs ht)
local notation "tr" => (full_edge_transitive hh)
local notation "free" => (StandardNonhard.obstructionFree hno hh)
local notation "K" => (unrestrictedClone A)

include hn hre in
/-- The selected native pattern is a common kernel on all actual owner
    sites, with irredundant readouts and the complete ordered-orbit alternative. -/
theorem selected_orbits (hp : Nonempty (Test p)) (rigid : ¬ MixedConstant K p) :
    ∃ L : Pattern NQ ND, CommonKernel L ∧ (∀ x, IrredundantAt tr free L x) ∧
      OrbitAlternative L tr free := by
  obtain ⟨L,hk,hr,x,y,hx,hy,_,he⟩ :=
    selected_reduced_common hn hh hno hre p hfirst hsecond hs ht hp rigid
  exact ⟨L,hk,hr,orbit_alternative L tr free x y hx hy he⟩

include hn hre in
/-- In the non-rigid case a global cyclic table already exists; the
    other case retains an actual irredundant common support and its orbit
    classification, with no additional geometry premise. -/
theorem native_orbits (hp : Nonempty (Test p)) :
    CyclicTable K p ∨ (¬ MixedConstant K p ∧
      ∃ L : Pattern NQ ND, CommonKernel L ∧ (∀ x, IrredundantAt tr free L x) ∧
        OrbitAlternative L tr free) := by
  classical
  by_cases h : MixedConstant K p
  · exact Or.inl (cyclic_of_mixed K p h)
  · exact Or.inr ⟨h,selected_orbits hn hh hno hre p hfirst hsecond hs ht hp h⟩

/-- A common ordered orbit of the native support gives an actual
    local cyclic table, allowing every additional finite real pin. -/
theorem selected_local_cyclic (hp : Nonempty (Test p)) (L : Pattern NQ ND)
    (common : CommonKernel L) (horb : ∀ x y : (NQ).Sites, Ordered L tr free x y)
    (a : Domain p) {J : S → Type v} (g : Assignment J X) (hJ : FiniteFamily J) :
    ∃ (f : Operation X 3) (b : Op (Fin 3)),
      Pins (withFrame g (pairAssignment.{0,v,v} a.val)) f ∧ ListPreserving A f ∧
        Induces ((realSupport tr free L a).code (real_both tr free L a
          (InactiveNativeTransport.owner_onto NQ hp) horb)) f b ∧ Idempotent b ∧ Cyclic b :=
  local_cyclic tr free L hh hno a (InactiveNativeTransport.owner_onto NQ hp) horb common g hJ

end
end NspFormalization.InactiveSupportOrbits
