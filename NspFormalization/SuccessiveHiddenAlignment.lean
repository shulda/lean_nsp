import NspFormalization.SuccessiveHiddenSpokes
import NspFormalization.NativeBottomFamily

namespace NspFormalization.SuccessiveHiddenAlignment

open BinaryExtraction CutGeometry RootedSquares RootedGrid CoordinateCharts
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [∀ t r, Finite (A.Colour t r)] {s : S}
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)

omit [∀ t r, Finite (A.Colour t r)] in
private theorem fine_triangle (D : NativeBottomFamily.Data A s)
    {f : Operation X 2} (hf : ListPreserving A f) (hi : Function.Injective (D.coord.induced f ()))
    {x y : X s} (hne : ¬ D.cut.r x y) :
    ∃ l : Fin 3 → X s, MonoLine (A.colour s s x y) l := by
  let a := combine f s x x
  let b := combine f s x y
  let c := combine f s y y
  have hex := (DominantSpokeLifts.external_iff D.coord D.kernel x y).mpr hne
  have hc := MixedSpokeSquares.coordinate_copies D.coord hf hi
  have hab : A.colour s s a b = A.colour s s x y := hc.right x y x hex
  have hbc : A.colour s s b c = A.colour s s x y := hc.left x y y hex
  have hac : A.colour s s a c = A.colour s s x y := SelfSquares.combine_same hf rfl rfl
  let l (i : Fin 3) := if i = 0 then a else if i = 1 then b else c
  refine ⟨l,?_⟩
  intro i j hij
  have h : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simpa [l] using hab
  · simpa [l] using hac
  · simpa [l] using hbc

include hn hh in
/-- A grid on the actual bottom coordinates exhibits all external colours
    of the given class in one real frame type. The line witnesses are
    built in the real template and read down to the coordinate. -/
theorem grid_of_bottom_injection (D : NativeBottomFamily.Data A s)
    {f : Operation X 2} (hf : ListPreserving A f) (hi : Function.Injective (D.coord.induced f ()))
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (href : Refines D.cut E)
    {J : S → Type v} (g : Assignment J X) (hJ : FiniteFamily J) (o : X s) :
    ∃ z, E.r o z ∧ ∀ r, OneSidedSpokes.Internal (A := A) E D.cut r →
      ∃ a b : X s, SameRoot (A := A) g a z ∧ SameRoot (A := A) g b z ∧
        A.colour s s a b = r := by
  classical
  let C := {r : A.Colour s s // OneSidedSpokes.Internal (A := A) E D.cut r}
  let : Fintype C := Fintype.ofFinite C
  let e := Fintype.equivFin C
  let c (j : Fin (Fintype.card C)) := (e.symm j).val
  let r (j : Fin (Fintype.card C)) := D.coord.read (c j)
  have hext (j : Fin (Fintype.card C)) : r j ≠ D.palette.identity () := by
    obtain ⟨x,y,_,hF,hcol⟩ := (e.symm j).property
    change A.colour s s x y = c j at hcol
    change D.coord.read (c j) ≠ D.palette.identity ()
    rw [← hcol]
    exact (DominantSpokeLifts.external_iff D.coord D.kernel x y).mpr hF
  have hline (j : Fin (Fintype.card C)) (n : Nat) :
      ∃ l : Fin n → D.carrier, MonoLine (A := D.palette) (s := ()) (r j) l ∧
        ∀ i, (D.higherCut E).r (D.coord.value o) (l i) := by
    obtain ⟨x,y,hxy,hF,hcol⟩ := (e.symm j).property
    change A.colour s s x y = c j at hcol
    obtain ⟨l,hl⟩ := fine_triangle D hf hi hF
    have hr : c j ≠ A.identity s := fun h =>
      hF (by
        have he := (A.identity_iff _ _ _).mp (hcol.trans h)
        simpa only [he] using D.cut.iseqv.refl y)
    have hreal : MonoLine (A := StandardSortFactors.selfPalette A s) (s := ()) (c j) l :=
      fun i k hik => (hl i k hik).trans hcol
    obtain ⟨line,hm,hinside⟩ := class_monoLine_of_triangle
      (A := StandardSortFactors.selfPalette A s) (s := ())
      (StandardSortFactors.self_normal hn) hE
      (PointAlign.of_pair (RootedCuts.pair_align (StandardSortFactors.self_homogeneous hh))
        (fun a b => ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)))
      o hr hreal ⟨x,y,hxy,hcol⟩ n
    refine ⟨fun i => D.coord.value (line i),?_,fun i => (D.higherCut_iff E href _ _).mp (hinside i)⟩
    intro i k hik
    rw [D.coord.reads]
    exact congrArg D.coord.read (hm i k hik)
  let : Finite (RootProfile A J s) := rootProfile_finite hJ s
  obtain ⟨a,ha,hgrid⟩ := class_grid_of_lines (A := D.palette) (s := ())
    (D.coord.induced_preserves hf) hi (D.higherCut_invariant E href hE)
    (D.coord.point_align (full_edge_transitive hh)) (D.coord.value o)
    (fun p => rootProfile (A := A) g (D.coord.rep p)) r hext hline
  have ho : E.r o (D.coord.rep a) := by
    apply (D.higherCut_iff E href _ _).mpr
    rwa [D.coord.value_rep]
  refine ⟨D.coord.rep a,ho,?_⟩
  intro p hp
  let j := e ⟨p,hp⟩
  have hj : c j = p := congrArg Subtype.val (e.symm_apply_apply ⟨p,hp⟩)
  obtain ⟨b,d,_,_,hb,hd,hbd⟩ := hgrid j
  obtain ⟨x,y,_,hF,hcol⟩ := hp
  have hread :
      D.coord.read (A.colour s s (D.coord.rep b) (D.coord.rep d)) =
        D.coord.read (A.colour s s x y) := by
    rw [← D.coord.reads (D.coord.rep b) (D.coord.rep d), D.coord.value_rep,D.coord.value_rep,hcol,hbd]
    exact congrArg D.coord.read hj
  have hsep : ¬ D.cut.r (D.coord.rep b) (D.coord.rep d) := by
    apply (DominantSpokeLifts.external_iff D.coord D.kernel _ _).mp
    rw [hread,hcol,← hj]
    exact hext j
  exact ⟨D.coord.rep b,D.coord.rep d,(rootProfile_eq_iff g _ _).mp hb,
    (rootProfile_eq_iff g _ _).mp hd,
    (D.readExternal _ _ _ _ hsep hF hread).trans hcol⟩

include hn hh in
/-- Geometric alignment for a higher cut from a bottom-coordinate injection. -/
theorem alignment (D : NativeBottomFamily.Data A s)
    {f : Operation X 2} (hf : ListPreserving A f) (hi : Function.Injective (D.coord.induced f ()))
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (href : Refines D.cut E) (hstrict : ¬ Refines E D.cut) :
    HiddenSpokeRepresentatives.Aligns A E :=
  SuccessiveHiddenSpokes.align_of_good hn hh hE D.invariant (D.internal_nonempty E hstrict)
    (fun _ g hJ o => grid_of_bottom_injection hn hh D hf hi E hE href g hJ o)

variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)]

include hn in
/-- Native higher-cut alignment, with the same hypotheses as the reset
    driver. The proof uses the bottom injection and a grid, and needs
    no height induction on the cut. -/
theorem native_alignment (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hre : NativeSiteRecurrence.RecurrentRanks A) (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (href : Refines (NativeBottomFamily.chooseData s hh hno).cut E)
    (hstrict : ¬ Refines E (NativeBottomFamily.chooseData s hh hno).cut) :
    HiddenSpokeRepresentatives.Aligns A E := by
  obtain ⟨f,hf,_,_,hi⟩ := NativeBottomFamily.common_of_recurrentRanks hh hno hre
  exact alignment hn hh (NativeBottomFamily.chooseData s hh hno) hf (hi s) E hE href hstrict

end NspFormalization.SuccessiveHiddenAlignment
