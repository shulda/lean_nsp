import NspFormalization.RealAlgebraicity
import NspFormalization.TopCharts
import NspFormalization.StandardTopSlice

namespace NspFormalization.UnaryRealAlgebraicity
open CutGeometry RealAlgebraicity TopCuts TopSlice BinaryExtraction
open Cslib.Complexity
universe v
private theorem forget_mem {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
    {Y : Type v} (C : Chart A Y) (q : Y) {K : Frame (C.Point q)}
    {z : Sigma (C.Point q)} (hz : z ∈ K) : forgetPoint C q z ∈ forgetFrame C q K := by
  classical
  exact Finset.mem_image_of_mem _ hz

variable {S : Type} [Finite S] [DecidableEq S]

/-- The induction bound is the total number of actual invariant cuts,
    including those on empty or finite sorts. -/
theorem bounded (ls : List S) (hls : ∀ s : S, s ∈ ls) (n : Nat) :
    ∀ (X : S → Type v) (A : Palette.{0,v,0} S X)
      [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)],
    Chart.totalCutCount A ls ≤ n →
    (∀ I : S → Type v, TriangleNormal A I) →
    (∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) →
    ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A) →
    ∀ (L : Frame X) (s : S) (E : Setoid (X s)),
      ColourInvariant (A.colour s s) E → ∀ a : X s, Alg A L E a →
      Alg A ∅ E a ∨ ∃ b ∈ L, Alg A {b} E a := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X A hfin hcount hnBound hn hh hno L s E hE a ha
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
      by_cases hproper : Proper F
      · let : Infinite (Quotient F) := proper_quotient_infinite hob hpa F hF hproper
        obtain ⟨K,hKL,hK,hessential⟩ := minimal_frame h
        have hKne : K.Nonempty := by
          by_contra hne
          have hempty : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          exact not_alg_empty he F a (hempty ▸ hK)
        obtain ⟨b,hb⟩ := hKne
        obtain ⟨T,hT⟩ := exists_top hob hpa (by
          obtain ⟨x,y,hxy⟩ := hproper
          exact ⟨x,y,fun eq => hxy (eq ▸ F.iseqv.refl x)⟩)
        let C := TopCharts.chart hT
        let q := Quotient.mk T a
        let a' : C.Point q s := TopCharts.targetPoint hT he hob a
        have hKval : ∀ z ∈ K, C.value z.1 z.2 = some q := by
          intro z hz
          obtain ⟨_,U,hU,d,hd⟩ := matched_essential hn hh hno K F hF floor a hT hK z (hessential z hz)
          exact TopCharts.matched_point hT he hob hU d a z.2 hd
        let K' := liftFrame C q K hKval
        have hforget : forgetFrame C q K' = K := forget_lift C q K hKval
        have hsubalg : Alg (C.palette q) K' (fibreCut C q F) a' :=
          alg_in_slice C q hh K' F a' (hforget.symm ▸ hK)
        have hmeasure : Chart.totalCutCount (C.palette q) ls < n :=
          lt_of_lt_of_le (TopCharts.descent hT he hob ls (hls s) a) hnBound
        have hsubnormal := C.triangleNormal (TopCharts.chart_transitive hT he) hn he q
        have hsubhom := C.homogeneous hh q
        have hsubno := StandardTopSlice.nonhard C q a' he hno
        have hsub := ih (Chart.totalCutCount (C.palette q) ls) hmeasure
          (C.Point q) (C.palette q) (le_refl _) hsubnormal hsubhom hsubno
          K' s (fibreCut C q F) (fibreCut_invariant C q hF) a' hsubalg
        rcases hsub with hzero | ⟨z,hz,hzalg⟩
        · let b' : C.Point q b.1 := ⟨b.2,hKval b hb⟩
          have hout := alg_out_slice C q ∅ {b} (by simp [forgetFrame]) b' (by simp [b']) F a' hzero
          exact Or.inr ⟨b,hKL hb,hout⟩
        · have hzK : forgetPoint C q z ∈ K := by
            rw [← hforget]
            exact forget_mem C q hz
          have hout := alg_out_slice C q {z} {forgetPoint C q z}
            (by rw [forget_singleton]) z.2 (by simp [forgetPoint]) F a' hzalg
          exact Or.inr ⟨forgetPoint C q z,hKL hzK,hout⟩
      · exact Or.inl (alg_of_fixed (by intro g _; by_contra hne; exact hproper ⟨a,g.forward s a,hne⟩))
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

/-- Unary algebraicity on actual invariant cut quotients over finite real
    frames in a countable homogeneous triangle-normal nonhard template. -/
theorem unary_algebraicity {X : S → Type v} (A : Palette.{0,v,0} S X)
    [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (L : Frame X) (s : S) (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (a : X s) (h : Alg A L E a) : Alg A ∅ E a ∨ ∃ b ∈ L, Alg A {b} E a := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let ls := (Finset.univ : Finset S).toList
  have hls (t : S) : t ∈ ls := by simp [ls]
  exact bounded ls hls (Chart.totalCutCount A ls) X A (le_refl _) hn hh hno L s E hE a h

end NspFormalization.UnaryRealAlgebraicity
