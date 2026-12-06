import NspFormalization.HiddenSpokeRepresentatives
import NspFormalization.OwnerFrameAlgebraicity

namespace NspFormalization.HiddenFrameRealization
open BinaryExtraction CutGeometry RootedSquares CoordinateCharts RootedMaps OrbitAvoidance OwnerFrameAlgebraicity
universe u v w y
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

/-- A literal real parameter has the alignment property without any
    higher-cut rotation input. -/
theorem literal_aligns {s : S} {E : Setoid (X s)}
    (eq : ∀ x y, E.r x y ↔ x = y)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) :
    HiddenSpokeRepresentatives.Aligns A E := by
  intro J g hJ x y record
  have root : SameRoot (A := A) g x y := by
    intro t j
    obtain ⟨a,b,c,he,hp,hq⟩ := record t j
    have h : A.colour s t x (g t j) = A.colour s t y (g t j) := by
      rw [← hp,← hq,(eq a b).mp he]
    rw [A.colour_converse s t x (g t j),A.colour_converse s t y (g t j),h]
  obtain ⟨a,ha,he⟩ := (sameRoot_iff_orbit g hJ (fun I => relocates_of_homogeneous (J := I) hh) x y).mp root
  exact ⟨a,ha,(eq _ _).mpr he⟩

variable {I : Type v} (σ : I → S) (E : ∀ i, Setoid (X (σ i)))
variable (hE : ∀ i, ColourInvariant (A.colour (σ i) (σ i)) (E i)) (o : ∀ i, X (σ i))

/-- Actual stabilizer of the named quotient frame. -/
abbrev stabilizer : SubgroupData (Relabelling A) :=
  fixingTuple (fun i => cutAction (E i) (hE i)) (fun i => Quotient.mk (E i) (o i))

/-- If two points are in the same actual hidden-frame orbit, their
    one-sided records at each named hidden value agree. -/
theorem record_of_move {s : S} {x y : X s} (a : Relabelling A)
    (ha : (stabilizer σ E hE o).mem a) (hy : a.forward s x = y) (i : I) :
    OneSidedSpokes.Lift (E i) (A.colour (σ i) s (o i) x) (A.colour (σ i) s (o i) y) := by
  have hf : Quotient.mk (E i) (a.forward (σ i) (o i)) = Quotient.mk (E i) (o i) := ha i
  refine ⟨a.forward (σ i) (o i),o i,y,Quotient.exact hf,?_,rfl⟩
  rw [← hy]
  exact a.preserves _ _ _ _

/-- Represent a finite dependent tuple as actual sorted frame slots. -/
def Slots (t : S) := {i : I // σ i = t}

def assignment (b : ∀ i, X (σ i)) : Assignment (Slots σ) X :=
  fun _ i => i.property ▸ b i.val

theorem slots_finite [Finite I] : FiniteFamily (Slots σ) := by
  classical
  let : Finite (Sigma (Slots σ)) := Finite.of_injective (fun z => z.2.val) (by
    rintro ⟨s,a,ha⟩ ⟨t,b,hb⟩ h
    change a = b at h
    subst b
    subst s
    subst t
    rfl)
  let : Fintype (Sigma (Slots σ)) := Fintype.ofFinite _
  exact ⟨Finset.univ.toList,by simp⟩

/-- Fixing any actual choice of representatives fixes their hidden values. -/
theorem fixer_inclusion (b : ∀ i, X (σ i)) (hb : ∀ i, (E i).r (o i) (b i))
    (a : Relabelling A) (ha : ∀ t j, a.forward t (assignment σ b t j) = assignment σ b t j) :
    (stabilizer σ E hE o).mem a := by
  intro i
  have hf : a.forward (σ i) (b i) = b i := ha (σ i) ⟨i,rfl⟩
  have he : (E i).r (a.forward (σ i) (o i)) (a.forward (σ i) (b i)) :=
    (hE i _ _ _ _ (a.preserves _ _ _ _)).mpr (hb i)
  rw [hf] at he
  exact Quotient.sound ((E i).iseqv.trans he ((E i).iseqv.symm (hb i)))

section Native
variable [Finite I] [∀ t r, Finite (A.Colour t r)]
variable {Y : S → Type y} {B : ∀ t, Palette Unit (fun _ => Y t)}
variable (Q : ∀ t, Coordinate A t (B t))
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)

include hn hh hf hc in
/-- The actual hidden frame can be replaced by real representatives over
    any finite tuple of points of its one-point orbit with distinct bottom
    owners (or repeated identical real points). The real frame stabilizer
    is contained in the original one. -/
theorem real_frame {s : S} {L : Type v} [Finite L] (g : L → X s) (k : L)
    (orbit : ∀ j, ∃ a : Relabelling A, (stabilizer σ E hE o).mem a ∧ a.forward s (g k) = g j)
    (hext : ∀ i j, g i ≠ g j → (Q s).value (g i) ≠ (Q s).value (g j))
    (hi : ∀ t, Function.Injective ((Q t).induced f ()))
    (align : ∀ i, HiddenSpokeRepresentatives.Aligns A (E i)) :
    ∃ (J : S → Type v) (frame : Assignment J X), FiniteFamily J ∧
      (∀ a : Relabelling A, (∀ t j, a.forward t (frame t j) = frame t j) →
        (stabilizer σ E hE o).mem a) ∧
      ∀ j, SameRoot (A := A) frame (g j) (g k) := by
  classical
  have rep (i : I) : ∃ b : X (σ i), (E i).r (o i) b ∧
      ∀ j, A.colour (σ i) s b (g j) = A.colour (σ i) s b (g k) := by
    let q := A.colour (σ i) s (o i) (g k)
    have record (j : L) : OneSidedSpokes.Lift (E i) q (A.colour (σ i) s (o i) (g j)) := by
      obtain ⟨a,ha,hy⟩ := orbit j
      exact record_of_move σ E hE o a ha hy i
    obtain ⟨p,_,_,b,hb,hp⟩ := HiddenSpokeRepresentatives.coordinate_representative
      (hE i) hn hh (Q (σ i)) (Q s) hf hc (hi (σ i)) (hi s) (q := q) ⟨o i,g k,rfl⟩ (o i) g record hext (align i)
    exact ⟨b,hb,fun j => (hp j).trans (hp k).symm⟩
  let b (i : I) := Classical.choose (rep i)
  have hb (i : I) := Classical.choose_spec (rep i)
  refine ⟨Slots σ,assignment σ b,slots_finite σ,fun a ha => fixer_inclusion σ E hE o b (fun i => (hb i).1) a ha,?_⟩
  intro j t slot
  rcases slot with ⟨i,rfl⟩
  exact (hb i).2 j

end Native
end NspFormalization.HiddenFrameRealization
