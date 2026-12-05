import NspFormalization.RealAlgebraicity
import NspFormalization.RootedMaps

namespace NspFormalization.RealFrameActions
open OrbitAvoidance CoordinateForest CutGeometry RootedMaps RealAlgebraicity
universe u v w i
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

/-- The orbit definition on a finite real frame agrees with the actual
    group-action orbit whenever the subgroup is its pointwise stabilizer. -/
theorem alg_iff_orbit (L : Frame X) {s : S} (E : Setoid (X s))
    (hE : ColourInvariant (A.colour s s) E) (a : X s)
    (H : SubgroupData (Relabelling A)) (hH : ∀ g, H.mem g ↔ Fixes L g) :
    Alg A L E a ↔ Finite ((cutAction E hE).Orbit H (Quotient.mk E a)) := by
  let T := cutAction E hE
  let O := T.Orbit H (Quotient.mk E a)
  let V := RealAlgebraicity.Orbit A L E a
  constructor
  · intro alg
    let f (z : O) : V := ⟨z.val,by
      obtain ⟨g,hg,hz⟩ := z.property
      exact ⟨g,(hH g).mp hg,hz⟩⟩
    exact @Finite.of_injective O V alg f
      (fun _ _ h => Subtype.ext (congrArg (fun z : V => z.val) h))
  · intro alg
    let f (z : V) : O := ⟨z.val,by
      obtain ⟨g,hg,hz⟩ := z.property
      exact ⟨g,(hH g).mpr hg,hz⟩⟩
    exact @Finite.of_injective V O alg f
      (fun _ _ h => Subtype.ext (congrArg (fun z : O => z.val) h))

variable {I : Type i} [Finite I]

/-- A finite family of representatives gives an actual finite real frame.
    Repetitions, including repeated positions of one sort, disappear. -/
noncomputable def tupleFrame (σ : I → S) (b : ∀ i, X (σ i)) : Frame X := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  exact Finset.univ.image (fun i => (⟨σ i,b i⟩ : Sigma X))

theorem mem_tupleFrame (σ : I → S) (b : ∀ i, X (σ i)) (p : Sigma X) :
    p ∈ tupleFrame σ b ↔ ∃ i, (⟨σ i,b i⟩ : Sigma X) = p := by
  classical
  simp [tupleFrame]

theorem fixes_tupleFrame (σ : I → S) (b : ∀ i, X (σ i)) (g : Relabelling A) :
    Fixes (tupleFrame σ b) g ↔ ∀ i, g.forward (σ i) (b i) = b i := by
  constructor
  · intro h i
    exact h ⟨σ i,b i⟩ ((mem_tupleFrame σ b _).mpr ⟨i,rfl⟩)
  · intro h p hp
    obtain ⟨i,rfl⟩ := (mem_tupleFrame σ b p).mp hp
    exact h i

/-- The full real-frame unary theorem, once proved, supplies the finite
    tuple version used by arbitrary owner frames. This does not assume
    that the owner frame itself admits a quotient colour table. -/
theorem tuple_unary (σ : I → S) (b : ∀ i, X (σ i))
    {s : S} (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (a : X s)
    (H : SubgroupData (Relabelling A)) (hH : ∀ g, H.mem g ↔ ∀ i, g.forward (σ i) (b i) = b i)
    (unary : ∀ L : Frame X, Alg A L E a → Alg A ∅ E a ∨ ∃ p ∈ L, Alg A {p} E a)
    (alg : Finite ((cutAction E hE).Orbit H (Quotient.mk E a))) :
    Finite ((cutAction E hE).Orbit SubgroupData.top (Quotient.mk E a)) ∨
      ∃ i, Finite ((cutAction E hE).Orbit ((sortAction A (σ i)).stabilizer (b i)) (Quotient.mk E a)) := by
  have ha := (alg_iff_orbit (tupleFrame σ b) E hE a H
    (fun g => (hH g).trans (fixes_tupleFrame σ b g).symm)).mpr alg
  rcases unary _ ha with h | ⟨p,hp,h⟩
  · exact Or.inl ((alg_iff_orbit ∅ E hE a SubgroupData.top (by intro g; simp [SubgroupData.top,Fixes])).mp h)
  · obtain ⟨i,rfl⟩ := (mem_tupleFrame σ b p).mp hp
    refine Or.inr ⟨i,(alg_iff_orbit {⟨σ i,b i⟩} E hE a ((sortAction A (σ i)).stabilizer (b i)) ?_).mp h⟩
    intro g
    change g.forward (σ i) (b i) = b i ↔ Fixes {⟨σ i,b i⟩} g
    simp [Fixes]

end NspFormalization.RealFrameActions
