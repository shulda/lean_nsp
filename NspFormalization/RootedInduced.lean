import NspFormalization.StandardRootedCuts

namespace NspFormalization.RootedInduced
open RootedSquares RootedCuts OwnerQuotient CutGeometry
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {J : S → Type v} (g : Assignment J X) {s : S} (o : X s)

/-- The actual one-sort induced palette on a realized rooted type. -/
abbrev palette : Palette Unit (fun _ => Root (A := A) g o) where
  Colour _ _ := A.Colour s s
  colour _ _ x y := A.colour s s x.val y.val
  identity _ := A.identity s
  identity_iff _ x y := (A.identity_iff s x.val y.val).trans ⟨Subtype.ext,congrArg Subtype.val⟩
  converse _ _ := A.converse s s
  colour_converse _ _ x y := A.colour_converse s s x.val y.val

instance finiteColour [Finite (A.Colour s s)] (t u : Unit) : Finite ((palette (A := A) g o).Colour t u) :=
  inferInstanceAs (Finite (A.Colour s s))

def point : Root (A := A) g o := ⟨o,fun _ _ => rfl⟩

/-- Frame-fixing relabellings restrict to genuine automorphisms of the type. -/
def restrict (a : Relabelling A) (ha : ∀ t j, a.forward t (g t j) = g t j) :
    Relabelling (palette (A := A) g o) where
  forward _ x := ⟨a.forward s x.val,by
    intro t j
    calc
      A.colour t s (g t j) (a.forward s x.val) = A.colour t s (a.forward t (g t j)) (a.forward s x.val) :=
        congrArg (fun z => A.colour t s z (a.forward s x.val)) (ha t j).symm
      _ = _ := (a.preserves t s _ _).trans (x.property t j)⟩
  backward _ x := ⟨a.backward s x.val,by
    intro t j
    have h := a.preserves t s (g t j) (a.backward s x.val)
    rw [ha t j,a.forward_backward] at h
    exact h.symm.trans (x.property t j)⟩
  backward_forward _ x := Subtype.ext (a.backward_forward s x.val)
  forward_backward _ x := Subtype.ext (a.forward_backward s x.val)
  preserves _ _ x y := a.preserves s s x.val y.val

/-- Triangle normality of a rooted type follows by copying a real finite
    diagram with the common actual frame spokes. -/
theorem normal (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (I : Unit → Type v) : TriangleNormal (palette (A := A) g o) I := by
  intro d hI hd hs
  have hd' : Admissible (StandardSortFactors.selfPalette A s) d := by
    refine ⟨hd.diagonal,hd.converse,?_⟩
    intro a b c i j k
    obtain ⟨x,y,z,hxy,hyz,hxz⟩ := hd.triangles a b c i j k
    exact ⟨x.val,y.val,z.val,hxy,hyz,hxz⟩
  obtain ⟨f,hf⟩ := StandardSortFactors.self_normal hn I d hI hd' hs
  let : Finite (Sigma I) := hI.to_finite
  let : Finite (I ()) := Finite.of_injective (fun i : I () => (⟨(),i⟩ : Sigma I))
    (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
  have hav (i j : I ()) : ∃ a b : X s, SameRoot (A := A) g a o ∧ SameRoot (A := A) g b o ∧
      A.colour s s a b = A.colour s s (f () i) (f () j) := by
    obtain ⟨a,b,c,hab,_,_⟩ := hd.triangles () () () i j j
    exact ⟨a.val,b.val,a.property,b.property,hab.trans (hf () () i j).symm⟩
  obtain ⟨t,ht,hr⟩ := RootedCopy.copy_single g hJ hn hh (f ()) o hav
  refine ⟨fun u i => by cases u; exact ⟨t i,hr i⟩,?_⟩
  intro u w i j
  cases u; cases w
  exact (ht i j).trans (hf () () i j)

/-- Every finite partial isomorphism extends by an ambient relabelling
    fixing the original frame, including when the tuples have repetitions. -/
theorem homogeneous (hJ : FiniteFamily J)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (I : Unit → Type v) : ExtendsFiniteIsomorphisms (palette (A := A) g o) I := by
  intro hI f t _ _ he
  let l := onlyAssignment (fun i : I () => (f () i).val)
  let r := onlyAssignment (fun i : I () => (t () i).val)
  have hD : frameDiagram A g l = frameDiagram A g r := by
    funext a b i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · rcases j with ⟨j,⟨⟨hb⟩⟩⟩; subst b
      exact ((f () j).property a i).trans ((t () j).property a i).symm
    · rcases i with ⟨i,⟨⟨ha⟩⟩⟩; subst a
      change A.colour s b (f () i).val (g b j) = A.colour s b (t () i).val (g b j)
      rw [A.colour_converse b s (g b j) (f () i).val,A.colour_converse b s (g b j) (t () i).val,
        (f () i).property b j,(t () i).property b j]
    · rcases i with ⟨i,⟨⟨ha⟩⟩⟩; rcases j with ⟨j,⟨⟨hb⟩⟩⟩; subst a; subst b
      exact he () () i j
  obtain ⟨a,ha,hm⟩ := align_frame_tuple g hJ (only_finite (s := s) hI)
    (relocates_of_homogeneous hh) hD
  refine ⟨restrict g o a ha,?_⟩
  intro u i; cases u
  exact Subtype.ext (hm s (slot _ i))

/-- If every nontrivial ambient invariant cut is universal, then the same
    holds on the actual rooted type. The rooted cut theorem supplies the
    ambient cut; no normality on any quotient is required. -/
theorem primitive [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [Countable (X s)]
    (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hp : ∀ E : Setoid (X s), ColourInvariant (A.colour s s) E →
      (∃ a b, E.r a b ∧ a ≠ b) → ∀ a b, E.r a b)
    (K : Setoid (Root (A := A) g o)) (hK : ColourInvariant ((palette (A := A) g o).colour () ()) K)
    (he : ∃ a b, K.r a b ∧ a ≠ b) : ∀ a b, K.r a b := by
  have hroot : RootInvariant g K := by
    intro a b e _ c d hc hd hab
    apply (hK a b c d ?_).mp hab
    change A.colour s s a.val b.val = A.colour s s c.val d.val
    rw [← hc,← hd,e.preserves]
  obtain ⟨E,hE,hcut⟩ := StandardRootedCuts.rooted_cut g hJ hn hh h K hroot
  obtain ⟨a,b,hab,hne⟩ := he
  have hu := hp E hE ⟨a.val,b.val,(hcut a b).mp hab,fun he => hne (Subtype.ext he)⟩
  exact fun a b => (hcut a b).mpr (hu _ _)

end NspFormalization.RootedInduced
