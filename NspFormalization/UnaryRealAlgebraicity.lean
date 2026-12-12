import NspFormalization.RealAlgebraicity

namespace NspFormalization.UnaryRealAlgebraicity
open CutGeometry RealAlgebraicity TopCuts TopSlice BinaryExtraction
open RootedSquares BipartiteComponents
open Cslib.Complexity

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S}

/-- The left component cut of the fine spoke from a point to a real anchor. -/
def componentAt (a : X s) (b : Sigma X) : Setoid (X s) :=
  components (orbital (A.colour s b.1 a b.2))

private theorem componentAt_invariant (he : (full A).EdgeTransitive)
    (a : X s) (b : Sigma X) :
    ColourInvariant (A.colour s s) (componentAt (A := A) a b) :=
  left_colourInvariant _ he

private theorem coarsest_component (he : (full A).EdgeTransitive)
    (hob : CutChain.ObstructionFree A) (ha : PointAlign (A.colour s s))
    (a : X s) (K : Frame X) (hK : K.Nonempty) :
    ∃ z ∈ K, ∀ w ∈ K, Refines (componentAt (A := A) a w) (componentAt (A := A) a z) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := hK
    simp at hx
  | @insert b K hb ih =>
    by_cases hk : K.Nonempty
    · obtain ⟨z,hz,hmax⟩ := ih hk
      rcases CutChain.comparable hob _ _ (componentAt_invariant he a b)
          (componentAt_invariant he a z) ha with h | h
      · refine ⟨z,Finset.mem_insert_of_mem hz,?_⟩
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact h
        · exact hmax w hw
      · refine ⟨b,Finset.mem_insert_self _ _,?_⟩
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact fun _ _ e => e
        · exact fun x y e => h x y (hmax w hw x y e)
    · have hK0 := Finset.not_nonempty_iff_eq_empty.mp hk
      subst K
      refine ⟨b,Finset.mem_insert_self _ _,?_⟩
      intro w hw
      have hw' : w = b := by simpa using hw
      subst w
      exact fun _ _ e => e

private theorem component_of_fixed_anchor (a : X s) (w : Sigma X)
    (g : Relabelling A) (hw : g.forward w.1 w.2 = w.2) :
    (componentAt (A := A) a w).r a (g.forward s a) := by
  change Connected (orbital (A.colour s w.1 a w.2)) a (g.forward s a)
  refine Connected.step (z := w.2) rfl ?_
  simpa only [orbital, hw] using g.preserves s w.1 a w.2

variable [Finite S] [DecidableEq S]

section
variable [∀ s t, Finite (A.Colour s t)]

/-- If the frame fixes a cut value, an anchor whose component cut is
    coarsest can be dropped as long as a second anchor remains. -/
theorem fixed_without_coarsest [Countable (X s)]
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (K : Frame X) (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (a : X s) (hfixed : Fixed A K E a) (z w : Sigma X) (hw : w ∈ without K z)
    (href : Refines (componentAt (A := A) a w) (componentAt (A := A) a z)) :
    Fixed A (without K z) E a := by
  let L := without K z
  let p := A.colour s z.1 a z.2
  obtain ⟨f,hread⟩ := RootedMaps.map_of_fixed (assignment L) (family_finite L) hh a z.2 E hE
    (fun g hg hz => hfixed g (fixes_without K z g ((fixes_iff L g).mpr hg) hz))
  have hcomp : Refines
      (components (RootedMaps.rootedOrbital (assignment L) (a := a) (b := z.2) p))
      (RootedMaps.restrictedCut (A := A) (assignment L) a E) :=
    components_least _ (fun x y l hx hy => Quotient.exact ((hread x l hx).symm.trans (hread y l hy)))
  intro g hg
  let x : Root (A := A) (assignment L) a := ⟨a, fun _ _ => rfl⟩
  let y : Root (A := A) (assignment L) a := ⟨g.forward s a, by
    intro t b
    have hc := g.preserves t s (assignment L t b) a
    rw [(fixes_iff L g).mp hg t b] at hc
    exact hc⟩
  have hc : Connected (orbital p) x.val y.val :=
    href _ _ (component_of_fixed_anchor a w g (hg w hw))
  have hbridge := (StandardRootedBridge.rooted_bridge (assignment L) (family_finite L) hn hh hno
    (p := p) (a := a) (b := z.2) rfl).1
  exact hcomp x y ((hbridge x y).mpr hc)

end

/-- Unary algebraicity on actual invariant cut quotients over finite real
    frames in a countable homogeneous triangle-normal nonhard template. -/
theorem unary_algebraicity (A : Palette.{0,v,0} S X)
    [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (L : Frame X) (s : S) (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (a : X s) (ha : Alg A L E a) : Alg A ∅ E a ∨ ∃ b ∈ L, Alg A {b} E a := by
  classical
  have he := full_edge_transitive hh
  have hob := StandardNonhard.obstructionFree hno hh
  have hpa := BinarySections.pointAlign_of_homogeneous hh s
  by_cases hfinX : Finite (X s)
  · let : Finite (X s) := hfinX
    exact Or.inl (alg_of_finite_quotient E a)
  let : Infinite (X s) := not_finite_iff_infinite.mp hfinX
  have above (F : Setoid (X s)) (hF : ColourInvariant (A.colour s s) F)
      (floor : AboveFloor A s F) (h : Alg A L F a) :
      Alg A ∅ F a ∨ ∃ b ∈ L, Alg A {b} F a := by
    obtain ⟨K,hKL,hK,hessential⟩ := minimal_frame h
    by_cases hk : K.Nonempty
    · obtain ⟨z,hz,hmax⟩ := coarsest_component he hob hpa a K hk
      have hfixed := fixed_of_alg hn hh hno K F hF floor a hK
      have hsingleton : K = {z} := by
        ext w
        constructor
        · intro hw
          apply Finset.mem_singleton.mpr
          by_contra hwz
          have hw' : w ∈ without K z := by
            simpa only [without, Finset.mem_erase] using And.intro hwz hw
          exact hessential z hz (alg_of_fixed
            (fixed_without_coarsest hn hh hno K F hF a hfixed z w hw' (hmax w hw)))
        · intro hw
          have eq := Finset.mem_singleton.mp hw
          subst w
          exact hz
      exact Or.inr ⟨z,hKL hz,hsingleton ▸ hK⟩
    · have eq := Finset.not_nonempty_iff_eq_empty.mp hk
      exact Or.inl (eq ▸ hK)
  by_cases hfloor : AboveFloor A s E
  · exact above E hE hfloor ha
  · have hbad : ∃ F : Setoid (X s), ColourInvariant (A.colour s s) F ∧
        PacketSwaps.TwoPointClasses F ∧ ¬ Refines F E := by
      by_contra hbad
      apply hfloor
      intro F hF hm
      by_contra hnref
      exact hbad ⟨F,hF,hm,hnref⟩
    obtain ⟨F,hF,hmatch,hnref⟩ := hbad
    have href : Refines E F := (CutChain.comparable hob E F hE hF hpa).resolve_right hnref
    have hFfloor : AboveFloor A s F := by
      intro G hG hGmatch
      have heq := CutChain.matching_unique hob G F hG hF hpa hGmatch hmatch
      subst G
      exact fun _ _ h => h
    rcases above F hF hFfloor (alg_coarser href ha) with hzero | ⟨b,hb,hbAlg⟩
    · exact Or.inl (alg_finer_finite href (packet_fibre_finite hmatch) hzero)
    · exact Or.inr ⟨b,hb,alg_finer_finite href (packet_fibre_finite hmatch) hbAlg⟩

/-- The version of unary algebraicity with a total cut count bound. -/
theorem bounded (ls : List S) (_hls : ∀ s : S, s ∈ ls) (n : Nat) :
    ∀ (X : S → Type v) (A : Palette.{0,v,0} S X)
      [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)],
    Chart.totalCutCount A ls ≤ n →
    (∀ I : S → Type v, TriangleNormal A I) →
    (∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) →
    ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A) →
    ∀ (L : Frame X) (s : S) (E : Setoid (X s)),
      ColourInvariant (A.colour s s) E → ∀ a : X s, Alg A L E a →
      Alg A ∅ E a ∨ ∃ b ∈ L, Alg A {b} E a := by
  intro X A _ _ _ hn hh hno
  exact unary_algebraicity A hn hh hno

end NspFormalization.UnaryRealAlgebraicity
