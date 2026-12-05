import NspFormalization.BinarySections
import NspFormalization.LargeSections
import NspFormalization.ParityNetworks

namespace NspFormalization.FiniteSortDetachment
open CutGeometry BinaryExtraction ParityNetworks
open CoordinateCharts.Coordinate (HasNAEObstruction)

universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

/-- The excluded finite obstructions already have explicit list reductions. -/
structure ObstructionFree (A : Palette S X) : Prop where
  noNAE : ¬ HasNAEObstruction A
  noColouring : ¬ LargeSections.HasColouringObstruction A

/-- A finite real carrier cannot contain three distinct points in the
    absence of the finite colouring obstruction. -/
theorem finite_no_three (h : ObstructionFree A) (s : S) [Finite (X s)]
    (a b c : X s) : a = b ∨ a = c ∨ b = c := by
  classical
  by_contra hn
  push Not at hn
  exact h.noColouring (LargeSections.obstruction_of_three_points (A := A)
    a (fun _ => True) ⟨a,trivial⟩ ⟨b,trivial⟩ ⟨c,trivial⟩
    (fun e => hn.1 (congrArg Subtype.val e))
    (fun e => hn.2.2 (congrArg Subtype.val e))
    (fun e => hn.2.1 (congrArg Subtype.val e)))

theorem finite_small (h : ObstructionFree A) (s : S) [Finite (X s)] [Nonempty (X s)] :
    Nonempty (SmallSort (X s)) := SmallSort.exists_smallSort (finite_no_three h s)

/-- Equality of the complete row of colours into a second real sort. -/
def profileSetoid (A : Palette S X) (s t : S) : Setoid (X s) where
  r x z := ∀ y : X t, A.colour s t x y = A.colour s t z y
  iseqv := ⟨fun _ _ => rfl, fun h y => (h y).symm, fun h k y => (h y).trans (k y)⟩

theorem profile_relabel (s t : S) (a : Relabelling A) (x z : X s) :
    (profileSetoid A s t).r (a.forward s x) (a.forward s z) ↔ (profileSetoid A s t).r x z := by
  change (∀ y : X t, A.colour s t (a.forward s x) y = A.colour s t (a.forward s z) y) ↔ _
  constructor
  · intro h y
    simpa only [a.preserves] using h (a.forward t y)
  · intro h y
    have hy := h (a.backward t y)
    rw [← a.preserves s t x (a.backward t y), ← a.preserves s t z (a.backward t y),
      a.forward_backward] at hy
    exact hy

theorem profile_invariant (hh : (full A).EdgeTransitive) (s t : S) :
    ColourInvariant (A.colour s s) (profileSetoid A s t) := by
  intro x z x' z' h
  obtain ⟨a,_,ha⟩ := hh s s (x,z) (x',z') h
  have hx : a.forward s x = x' := congrArg Prod.fst ha
  have hz : a.forward s z = z' := congrArg Prod.snd ha
  simpa only [hx,hz] using (profile_relabel (A := A) s t a x z).symm

theorem pointAlign (hp : PointTransitive A) (s : S) : PointAlign (A.colour s s) := by
  intro a b
  obtain ⟨f,hf⟩ := hp s a b
  exact ⟨⟨f.forward s,f.backward s,f.backward_forward s,f.forward_backward s⟩,hf,f.preserves s s⟩

/-- An automorphism of a two-point carrier either fixes both representatives
    or interchanges them. -/
theorem two_permutation {T : Type v} {a b : T} (hne : a ≠ b)
    (cover : ∀ y : T, y = a ∨ y = b) (f : T → T) (inj : Function.Injective f) :
    (f a = a ∧ f b = b) ∨ (f a = b ∧ f b = a) := by
  rcases cover (f a) with ha | ha <;> rcases cover (f b) with hb | hb
  · exact (hne (inj (ha.trans hb.symm))).elim
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact (hne (inj (ha.trans hb.symm))).elim

/-- Two distinct colours in one row into a two-point sort yield a genuine
    two-class cut on the infinite source sort. -/
theorem two_profiles_obstruction (hh : (full A).EdgeTransitive) (s t : S)
    [Infinite (X s)] (a b : X t) (hab : a ≠ b) (cover : ∀ y : X t, y = a ∨ y = b)
    (o : X s) (hcol : A.colour s t o a ≠ A.colour s t o b) : HasNAEObstruction A := by
  classical
  let E := profileSetoid A s t
  let F : Setoid (X s) := ⟨fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩⟩
  have hE : ColourInvariant (A.colour s s) E := profile_invariant hh s t
  have hF : ColourInvariant (A.colour s s) F := fun _ _ _ _ _ => Iff.rfl
  have hp := point_transitive hh
  have finj (f : Relabelling A) : Function.Injective (f.forward t) := by
    intro x y he
    simpa only [f.backward_forward] using congrArg (f.backward t) he
  have pat (f : Relabelling A) :
      ((A.colour s t (f.forward s o) a = A.colour s t o a) ∧
        (A.colour s t (f.forward s o) b = A.colour s t o b)) ∨
      ((A.colour s t (f.forward s o) a = A.colour s t o b) ∧
        (A.colour s t (f.forward s o) b = A.colour s t o a)) := by
    rcases two_permutation hab cover (f.forward t) (finj f) with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Or.inl ⟨by simpa only [ha] using f.preserves s t o a,
        by simpa only [hb] using f.preserves s t o b⟩
    · exact Or.inr ⟨by simpa only [hb] using f.preserves s t o b,
        by simpa only [ha] using f.preserves s t o a⟩
  obtain ⟨g,hg⟩ := hp t a b
  have hgb : g.forward t b = a := by
    rcases two_permutation hab cover (g.forward t) (finj g) with h | h
    · exact (hab (h.1.symm.trans hg)).elim
    · exact h.2
  let z := g.forward s o
  have hza : A.colour s t z a = A.colour s t o b := by
    simpa only [z,hgb] using g.preserves s t o b
  have hzb : A.colour s t z b = A.colour s t o a := by
    simpa only [z,hg] using g.preserves s t o a
  have hne : ¬ E.r o z := fun h => hcol ((h a).trans hza)
  have hcover (x : X s) : E.r o x ∨ E.r z x := by
    obtain ⟨f,hf⟩ := hp s o x
    have h := pat f
    rw [hf] at h
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · left; intro y; rcases cover y with rfl | rfl
      · exact ha.symm
      · exact hb.symm
    · right; intro y; rcases cover y with rfl | rfl
      · exact hza.trans ha.symm
      · exact hzb.trans hb.symm
  have hn : ∃ x y, E.r x y ∧ x ≠ y := by
    by_contra hn
    have eq (x y : X s) (h : E.r x y) : x = y := by
      by_contra he; exact hn ⟨x,y,h,he⟩
    have surj : Function.Surjective (fun p : Bool => if p then z else o) := by
      intro x
      rcases hcover x with h | h
      · exact ⟨false,eq o x h⟩
      · exact ⟨true,eq z x h⟩
    exact Infinite.not_finite (Finite.of_surjective _ surj)
  exact BinarySections.obstruction_of_cuts E F hE hF (fun _ _ _ => trivial)
    o z trivial hne (fun x _ => hcover x) (pointAlign hp s) hn

/-- For a singleton or two-point target, every row into it is constant,
    and transitivity of the source then makes the entire mixed palette
    constant. -/
theorem mixed_constant_small (h : ObstructionFree A) (hh : (full A).EdgeTransitive)
    (s t : S) [Infinite (X s)] (B : SmallSort (X t)) :
    ∀ (x x' : X s) (y y' : X t), A.colour s t x y = A.colour s t x' y' := by
  classical
  have row (x : X s) (y y' : X t) : A.colour s t x y = A.colour s t x y' := by
    by_cases hd : B.double = true
    · have hcover (z : X t) : z = B.rep false ∨ z = B.rep true := by
        have he := B.rep_bit z
        cases hbit : B.bit z
        · left; simpa only [hbit] using he.symm
        · right; simpa only [hbit] using he.symm
      have he : A.colour s t x (B.rep false) = A.colour s t x (B.rep true) := by
        by_contra hn
        exact h.noNAE (two_profiles_obstruction hh s t (B.rep false) (B.rep true)
          (B.rep_distinct hd) hcover x hn)
      rcases hcover y with rfl | rfl <;> rcases hcover y' with rfl | rfl
      · rfl
      · exact he
      · exact he.symm
      · rfl
    · rw [B.singleton_eq (Bool.eq_false_of_not_eq_true hd) y y']
  intro x x' y y'
  obtain ⟨f,hf⟩ := point_transitive hh s x x'
  calc
    A.colour s t x y = A.colour s t (f.forward s x) (f.forward t y) := (f.preserves s t x y).symm
    _ = A.colour s t x' (f.forward t y) := by rw [hf]
    _ = A.colour s t x' y' := row x' _ _

theorem mixed_constant (h : ObstructionFree A) (hh : (full A).EdgeTransitive)
    (s t : S) [Infinite (X s)] [Finite (X t)] [Nonempty (X t)] :
    ∀ (x x' : X s) (y y' : X t), A.colour s t x y = A.colour s t x' y' := by
  obtain ⟨B⟩ := finite_small h t
  exact mixed_constant_small h hh s t B

theorem mixed_constant_converse (h : ObstructionFree A) (hh : (full A).EdgeTransitive)
    (s t : S) [Finite (X s)] [Nonempty (X s)] [Infinite (X t)] :
    ∀ (x x' : X s) (y y' : X t), A.colour s t x y = A.colour s t x' y' := by
  intro x x' y y'
  rw [A.colour_converse t s y x,A.colour_converse t s y' x',mixed_constant h hh t s y y' x x']


section Networks
variable (N : FiniteListNetwork A) (side : S → Bool) (b : Bool)

abbrev RestrictedVar (s : S) := {_x : N.Var s // side s = b}

def keepVar (x : Sigma N.Var) : Option (Sigma (RestrictedVar N side b)) :=
  if h : side x.1 = b then some ⟨x.1,⟨x.2,h⟩⟩ else none

def keepConstraint (c : BinaryConstraint A N.Var) : Option (BinaryConstraint A (RestrictedVar N side b)) :=
  if h : side c.s = b ∧ side c.t = b then
    some ⟨c.s,c.t,⟨c.left,h.1⟩,⟨c.right,h.2⟩,c.allowed⟩
  else none

def restrict : FiniteListNetwork A where
  Var := RestrictedVar N side b
  varEnum := N.varEnum.filterMap (keepVar N side b)
  covers := by
    rintro ⟨s,x,h⟩
    apply List.mem_filterMap.mpr
    exact ⟨⟨s,x⟩,N.covers _,by simp [keepVar,h]⟩
  constraints := N.constraints.filterMap (keepConstraint N side b)

theorem restrict_witness (f : Assignment N.Var X) (hf : ∀ c ∈ N.constraints, c.Holds f) :
    (restrict N side b).Sat := by
  refine ⟨fun s x => f s x.val,?_⟩
  intro c hc
  change c ∈ N.constraints.filterMap (keepConstraint N side b) at hc
  obtain ⟨d,hd,he⟩ := List.mem_filterMap.mp hc
  unfold keepConstraint at he
  split at he
  · cases he
    exact hf d hd
  · contradiction

/-- Mixed constraints have no shared choice of values to make when all
    realized cross colours are constant. -/
def MixedOK : Prop := ∀ c ∈ N.constraints, side c.s ≠ side c.t →
  ∃ (x : X c.s) (y : X c.t), c.allowed (A.colour c.s c.t x y)

def MixedConstant (A : Palette S X) (side : S → Bool) : Prop :=
  ∀ s t, side s ≠ side t → ∀ (x x' : X s) (y y' : X t), A.colour s t x y = A.colour s t x' y'

theorem restrict_sat_iff (hm : MixedConstant A side) :
    N.Sat ↔ (restrict N side false).Sat ∧ (restrict N side true).Sat ∧ MixedOK N side := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨restrict_witness N side false f hf,restrict_witness N side true f hf,
      fun c hc _ => ⟨f c.s c.left,f c.t c.right,hf c hc⟩⟩
  · rintro ⟨⟨f,hf⟩,⟨g,hg⟩,hcross⟩
    let a : Assignment N.Var X := fun s x =>
      if h : side s = false then f s ⟨x,h⟩ else g s ⟨x,Bool.eq_true_of_not_eq_false h⟩
    refine ⟨a,?_⟩
    intro c hc
    by_cases h : side c.s = side c.t
    · cases hs : side c.s
      · have ht : side c.t = false := h.symm.trans hs
        let d : BinaryConstraint A (RestrictedVar N side false) :=
          ⟨c.s,c.t,⟨c.left,hs⟩,⟨c.right,ht⟩,c.allowed⟩
        have hd : d ∈ (restrict N side false).constraints := by
          apply List.mem_filterMap.mpr
          exact ⟨c,hc,by simp [keepConstraint,hs,ht,d]⟩
        simpa [BinaryConstraint.Holds,a,d,hs,ht] using hf d hd
      · have ht : side c.t = true := h.symm.trans hs
        let d : BinaryConstraint A (RestrictedVar N side true) :=
          ⟨c.s,c.t,⟨c.left,hs⟩,⟨c.right,ht⟩,c.allowed⟩
        have hd : d ∈ (restrict N side true).constraints := by
          apply List.mem_filterMap.mpr
          exact ⟨c,hc,by simp [keepConstraint,hs,ht,d]⟩
        simpa [BinaryConstraint.Holds,a,d,hs,ht] using hg d hd
    · obtain ⟨x,y,hxy⟩ := hcross c hc h
      change c.allowed (A.colour c.s c.t (a c.s c.left) (a c.t c.right))
      rw [hm c.s c.t h _ x _ y]
      exact hxy

/-- The two complementary finite networks and the independent mixed list
    test are sufficient for the actual obstruction-free palette. -/
theorem finite_infinite_sat_iff (h : ObstructionFree A) (hh : (full A).EdgeTransitive)
    (hn : ∀ s, side s = false → Infinite (X s))
    (hf : ∀ s, side s = true → Finite (X s))
    (hpoint : ∀ s, side s = true → Nonempty (X s)) :
    N.Sat ↔ (restrict N side false).Sat ∧ (restrict N side true).Sat ∧ MixedOK N side := by
  apply restrict_sat_iff
  intro s t hst x x' y y'
  cases hs : side s <;> cases ht : side t
  · exact (hst (hs.trans ht.symm)).elim
  · let _ := hn s hs
    let _ := hf t ht
    let _ := hpoint t ht
    exact mixed_constant h hh s t x x' y y'
  · let _ := hf s hs
    let _ := hpoint s hs
    let _ := hn t ht
    exact mixed_constant_converse h hh s t x x' y y'
  · exact (hst (hs.trans ht.symm)).elim

end Networks

end NspFormalization.FiniteSortDetachment
