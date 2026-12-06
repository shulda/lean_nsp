import NspFormalization.ReferenceRankPlacement

namespace NspFormalization.IndependentParentMotion
open CutGeometry RankTransversal RankOrdered ReferenceRankPlacement TopCuts
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {E F : Setoid (X s)} {h : Adjacent (A := A) E F} {o : X s}
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] [Infinite (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (floor : AboveFloor A s E)
variable (D : Data h o)

include hn hh hno floor in
/-- A pivot can move to either side of a bound in its base ray. All
    fixed frame entries within the parent must be the real base point. -/
theorem move_ray {I : Type v} [Finite I] (e : I → X s) {a p q : X s}
    (hp : F.r o p) (hq : F.r o q)
    (he : ∀ i, F.r o (e i) → e i = a) (high : Bool) :
    let _ := D.ownerOrder
    value h o a < value h o p → value h o a < value h o q →
    ∃ b : Relabelling A, (∀ i, b.forward s (e i) = e i) ∧ F.r o (b.forward s p) ∧
      (if high then value h o q < value h o (b.forward s p) else value h o (b.forward s p) < value h o q) := by
  let _ := D.ownerOrder
  let _ := D.dense
  let _ := D.noMax
  dsimp only
  intro hap haq
  obtain ⟨z,hz⟩ : ∃ z : Owner h o, if high then value h o q < z else z < value h o q := by
    cases high
    · obtain ⟨z,_,hz⟩ := exists_between haq
      exact ⟨z,hz⟩
    · exact exists_gt (value h o q)
  have hne : z ≠ value h o q := by
    cases high
    · exact ne_of_lt hz
    · exact ne_of_gt hz
  let B := ULift.{v} Unit
  obtain ⟨b,hb,hm⟩ := move_reference D hn hh hno floor e (fun _ : B => p) (fun _ : B => q) (fun _ => z)
    (fun _ => hp) (fun _ => hq)
    (fun i j _ => Subsingleton.elim i j) (fun i j _ => Subsingleton.elim i j)
    (fun _ _ => ⟨fun h => (lt_irrefl _ h).elim,fun h => (lt_irrefl _ h).elim⟩)
    (fun _ _ => hne) (by intro i _ _ hi; rw [he i hi]; exact Or.inl ⟨hap,haq⟩)
  have hm' := hm ⟨()⟩ ⟨()⟩
  refine ⟨b,hb,hm'.1,?_⟩
  cases high
  · exact hm'.2.1.mpr hz
  · exact hm'.2.2.mpr hz

private def frame3 (a b c : X s) (i : ULift.{v} (Fin 3)) : X s :=
  if i.down = 0 then a else if i.down = 1 then b else c

omit [Finite S] [DecidableEq S] [∀ t, Countable (X t)] [Infinite (X s)] in
private theorem frame_first {a b c : X s} (hb : ¬ F.r o b) (hc : ¬ F.r o c) (i : ULift.{v} (Fin 3))
    (hi : F.r o (frame3 a b c i)) : frame3 a b c i = a := by
  by_cases h0 : i.down = 0
  · simp [frame3,h0]
  · by_cases h1 : i.down = 1
    · exact (hb (by simpa [frame3,h0,h1] using hi)).elim
    · exact (hc (by simpa [frame3,h0,h1] using hi)).elim

include hn hh hno floor in
/-- Real motion of two pivots in different named parents is independent.
    The first motion fixes the second original pivot, and the second fixes
    the first moved pivot. The bases themselves are fixed throughout. -/
theorem move_two_rays {o' : X s} (D' : Data h o') {a b p p' q q' : X s}
    (hsep : ¬ F.r o o') (ha : F.r o a) (hb : F.r o' b)
    (hp : F.r o p) (hp' : F.r o' p') (hq : F.r o q) (hq' : F.r o' q') (high high' : Bool) :
    let _ := D.ownerOrder
    let _ := D'.ownerOrder
    value h o a < value h o p → value h o a < value h o q →
    value h o' b < value h o' p' → value h o' b < value h o' q' →
    ∃ e : Relabelling A, e.forward s a = a ∧ e.forward s b = b ∧
      F.r o (e.forward s p) ∧ F.r o' (e.forward s p') ∧
      (if high then value h o q < value h o (e.forward s p) else value h o (e.forward s p) < value h o q) ∧
      (if high' then value h o' q' < value h o' (e.forward s p') else value h o' (e.forward s p') < value h o' q') := by
  let _ := D.ownerOrder
  let _ := D'.ownerOrder
  dsimp only
  intro hap haq hbp hbq
  have disj₁ {x : X s} (hx : F.r o' x) : ¬ F.r o x := fun he => hsep (F.iseqv.trans he (F.iseqv.symm hx))
  have disj₂ {x : X s} (hx : F.r o x) : ¬ F.r o' x := fun he => disj₁ he hx
  obtain ⟨e,he,hp₁,hlt₁⟩ := move_ray hn hh hno floor D (frame3 a b p') hp hq
    (frame_first (disj₁ hb) (disj₁ hp')) high hap haq
  have hea : e.forward s a = a := he ⟨0⟩
  have heb : e.forward s b = b := he ⟨1⟩
  have hep' : e.forward s p' = p' := he ⟨2⟩
  obtain ⟨f,hf,hp₂,hlt₂⟩ := move_ray hn hh hno floor D' (frame3 b a (e.forward s p)) hp' hq'
    (frame_first (disj₂ ha) (disj₂ hp₁)) high' hbp hbq
  have hfb : f.forward s b = b := hf ⟨0⟩
  have hfa : f.forward s a = a := hf ⟨1⟩
  have hfp : f.forward s (e.forward s p) = e.forward s p := hf ⟨2⟩
  refine ⟨e.thenMove f,?_,?_,?_,?_,?_,?_⟩
  · change f.forward s (e.forward s a) = a; rw [hea,hfa]
  · change f.forward s (e.forward s b) = b; rw [heb,hfb]
  · change F.r o (f.forward s (e.forward s p)); rwa [hfp]
  · change F.r o' (f.forward s (e.forward s p')); rwa [hep']
  · change (if high then value h o q < value h o (f.forward s (e.forward s p)) else value h o (f.forward s (e.forward s p)) < value h o q)
    rwa [hfp]
  · change (if high' then value h o' q' < value h o' (f.forward s (e.forward s p')) else value h o' (f.forward s (e.forward s p')) < value h o' q')
    rwa [hep']

end NspFormalization.IndependentParentMotion
