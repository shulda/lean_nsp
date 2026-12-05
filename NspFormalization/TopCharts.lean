import NspFormalization.TopLocalization
import NspFormalization.TopSlice

namespace NspFormalization.TopCharts
open TopCuts TopLocalization TopSlice CutGeometry BinaryExtraction CoordinateForest OrbitAvoidance
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X} {s : S}
variable {T : Setoid (X s)} (hT : IsTop A s T)

/-- A real sort carrying the target top action. All data are on actual cuts. -/
structure Match (hT : IsTop A s T) (t : S) where
  cut : Setoid (X t)
  top : IsTop A t cut
  iso : CutEquiv top.invariant hT.invariant

def identityMatch : Match hT s where
  cut := T
  top := hT
  iso := ⟨Equiv.refl _,fun _ _ => rfl⟩

/-- Every matched sort is infinite when the target sort is infinite. -/
theorem Match.infinite [Infinite (X s)] (hh : (full A).EdgeTransitive)
    (hno : CutChain.ObstructionFree A) {t : S} (m : Match hT t) : Infinite (X t) :=
  infinite_source_of_equiv hh hno hT.invariant hT.proper m.iso.equiv.symm

/-- A common coordinate on all sorts with isomorphic top actions. There is
    no chosen value on a sort outside this component. -/
noncomputable def chart : Chart A (Quotient T) := by
  classical
  exact {
    action := RootedMaps.cutAction T hT.invariant
    value := fun t x => if h : Nonempty (Match hT t) then
      some (h.some.iso.equiv (Quotient.mk h.some.cut x)) else none
    equivariant := by
      intro a t x
      split
      · rename_i h
        simp only [Option.map_some]
        exact congrArg some (h.some.iso.equivariant a (Quotient.mk h.some.cut x))
      · rfl }

theorem chart_absent {t : S} (h : ¬ Nonempty (Match hT t)) (x : X t) :
    (chart hT).value t x = none := by
  classical
  simp [chart,h]

/-- Any top identification gives the chosen chart's readout, by rigidity.
    In particular the arbitrary choice of a witness in the chart is harmless. -/
theorem chart_value [Finite (A.Colour s s)] [Infinite (X s)]
    (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    {t : S} (m : Match hT t) (x : X t) :
    (chart hT).value t x = some (m.iso.equiv (Quotient.mk m.cut x)) := by
  classical
  have h : Nonempty (Match hT t) := ⟨m⟩
  simp only [chart,h,dite_true]
  let n := h.some
  change some (n.iso.equiv (Quotient.mk n.cut x)) = _
  obtain ⟨E,hE,e⟩ := n
  obtain ⟨F,hF,f⟩ := m
  have he := top_unique hE hF
  subst F
  have hu := top_transport_unique hh hno hE hT e f
  rw [hu]

theorem target_value [Finite (A.Colour s s)] [Infinite (X s)]
    (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A) (x : X s) :
    (chart hT).value s x = some (Quotient.mk T x) := chart_value hT hh hno (identityMatch hT) x

theorem chart_transitive (hh : (full A).EdgeTransitive) : Hom.Transitive (chart hT).action :=
  quotient_transitive hh T hT.invariant

/-- The selected top fibre contains the target real point. -/
noncomputable def targetPoint [Finite (A.Colour s s)] [Infinite (X s)]
    (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A) (x : X s) :
    (chart hT).Point (Quotient.mk T x) s := ⟨x,target_value hT hh hno x⟩

theorem target_kernel [Finite (A.Colour s s)] [Infinite (X s)]
    (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A) : (chart hT).kernel s = T := by
  apply Setoid.ext
  intro x y
  change (chart hT).value s x = (chart hT).value s y ↔ T.r x y
  rw [target_value hT hh hno x,target_value hT hh hno y]
  exact ⟨fun h => Quotient.exact (Option.some.inj h),fun h => congrArg some (Quotient.sound h)⟩

/-- An indispensable anchor is in the common top fibre whenever its top
    identification matches the given target value. -/
theorem matched_point [Finite (A.Colour s s)] [Infinite (X s)]
    (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    {t : S} {U : Setoid (X t)} (hU : IsTop A t U) (d : CutEquiv hT.invariant hU.invariant)
    (x : X s) (b : X t) (hd : d.equiv (Quotient.mk T x) = Quotient.mk U b) :
    (chart hT).value t b = some (Quotient.mk T x) := by
  rw [chart_value hT hh hno (⟨U,hU,d.symm⟩ : Match hT t) b,← hd]
  exact congrArg some (d.equiv.symm_apply_apply _)

/-- The actual top fibre has strictly fewer cuts in the sum over the sorts. -/
theorem descent [∀ t, Finite (A.Colour t t)] [Infinite (X s)]
    (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    (L : List S) (hs : s ∈ L) (x : X s) :
    Chart.totalCutCount ((chart hT).palette (Quotient.mk T x)) L < Chart.totalCutCount A L := by
  apply (chart hT).totalCutCount_decreases hh _ L hs (targetPoint hT hh hno x)
  obtain ⟨a,b,hab⟩ := hT.proper
  refine ⟨a,b,?_⟩
  rw [target_value hT hh hno a,target_value hT hh hno b]
  exact fun e => hab (Quotient.exact (Option.some.inj e))

end NspFormalization.TopCharts
