import NspFormalization.MixedSpokeSquares
import NspFormalization.OneSidedSpokes

namespace NspFormalization.DominantSpokeLifts
open BinaryExtraction CutGeometry CoordinateCharts RootedGrid
open MixedSpokeSquares
universe u v w y
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {s t : S}

/-- A dominant fine lift of its actual one-sided record: both repeated
    squares are maximal, outside the two indicated bottom cuts. -/
def Dominant (E : Setoid (X s)) (C : A.Colour s s → Prop) (D : A.Colour t t → Prop)
    (p : A.Colour s t) : Prop :=
  Occurs p ∧ ∀ q, OneSidedSpokes.Lift E p q → Dominates C D p q

variable {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E)
variable (hh : (full A).EdgeTransitive)
variable {f : Operation X 2} {C : A.Colour s s → Prop} {D : A.Colour t t → Prop}
variable (hf : ListPreserving A f) (hc : Canonical A f) (hs : Copies f C) (ht : Copies f D)

include hE hh hf hc hs ht in
/-- Every realized one-sided record has an actual dominant fine lift. -/
theorem exists_lift [Finite (A.Colour s t)] {p : A.Colour s t} (hp : Occurs p) :
    ∃ d, OneSidedSpokes.Lift E p d ∧ Dominant E C D d := by
  obtain ⟨L,hL⟩ := OneSidedSpokes.finite_lifts (A := A) E p
  have hreal : ∀ q ∈ L, Occurs q := fun q hq => (OneSidedSpokes.realized ((hL q).mp hq)).2
  have hmem : p ∈ L := (hL p).mpr (OneSidedSpokes.refl hp)
  have hne : L ≠ [] := fun h => by rw [h] at hmem; exact List.not_mem_nil hmem
  obtain ⟨d,hd,hmax⟩ := list_dominant hf hs ht hc L hne hreal
  have hpd := (hL d).mp hd
  refine ⟨d,hpd,hreal d hd,?_⟩
  intro q hq
  exact hmax q ((hL q).mpr (OneSidedSpokes.trans hE hh hpd hq))

include hE hh hf hc hs ht in
/-- The actual one-sided record of a real spoke can be represented by a
    dominant lift at its given cut value and real anchor. -/
theorem exists_representative [Finite (A.Colour s t)] (x : X s) (z : X t) :
    ∃ y : X s, E.r x y ∧ Dominant E C D (A.colour s t y z) := by
  obtain ⟨d,hd,hdom⟩ := exists_lift hE hh hf hc hs ht (p := A.colour s t x z) ⟨x,z,rfl⟩
  obtain ⟨y,hy,hc'⟩ := (OneSidedSpokes.lift_iff hE hh x z).mp (OneSidedSpokes.symm hd)
  exact ⟨y,hy,hc' ▸ hdom⟩

include hf hc hs ht in
/-- Any mixed menu from two lifts in a dominant record is absorbed by
    that dominant repeated square, on both endpoint sorts. -/
theorem absorbs_record {d p q : A.Colour s t} (hd : Dominant E C D d)
    (hp : OneSidedSpokes.Lift E d p) (hq : OneSidedSpokes.Lift E d q) :
    Absorbs C D d p q := by
  rcases selects_one hf hc (OneSidedSpokes.realized hp).2 (OneSidedSpokes.realized hq).2 with h | h
  · have h' := absorbs_left hf hs ht h
    exact ⟨fun r hr => (hd.2 p hp).out r (h'.out r hr),fun r hr => (hd.2 p hp).inn r (h'.inn r hr)⟩
  · have h' := absorbs_right hf hs ht h
    exact ⟨fun r hr => (hd.2 q hq).out r (h'.out r hr),fun r hr => (hd.2 q hq).inn r (h'.inn r hr)⟩

variable {F : Setoid (X s)}
include hh hf hc hs ht in
/-- Saturation of the one-sided record supplies all internal external
    colours in each dominant repeated square. -/
theorem repeated_covers {d : A.Colour s t} (hd : Dominant E C D d)
    (hsep : ∀ x y : X s, C (A.colour s s x y) ↔ ¬ F.r x y) :
    OneSidedSpokes.RepeatedCovers E F d := by
  intro r hr
  obtain ⟨p,q,hp,hq,x,y,z,_,hn,hcol,hp',hq'⟩ := OneSidedSpokes.union_covers hh hd.1 hr
  have hOut : Out C p q r := ⟨hcol ▸ (hsep x y).mpr hn,x,y,z,hcol,hp',hq'⟩
  exact ((absorbs_record hf hc hs ht hd hp hq).out r hOut).2

include hE hh hf hc hs ht in
/-- Nonempty external mixed menus follow from dominance, without an
    assumed nonempty-menu condition. -/
theorem menu_nonempty {p q : A.Colour s t} (hd : Dominant E C D p)
    (hpq : OneSidedSpokes.Lift E p q)
    (hF : ColourInvariant (A.colour s s) F)
    (hsep : ∀ x y : X s, C (A.colour s s x y) ↔ ¬ F.r x y)
    (hne : ∃ r, OneSidedSpokes.Internal (A := A) E F r) :
    ∃ r, OneSidedSpokes.Menu E F p q r :=
  OneSidedSpokes.menu_nonempty hE hh hF hpq (repeated_covers hh hf hc hs ht hd hsep) hne

include hE hh hs ht in
/-- If a dominant lift is the first input, selecting the other lift of
    its record leaves the repeated-square vector maximal. -/
theorem selected_dominant {p q d : A.Colour s t} (hp : Dominant E C D p)
    (hq : OneSidedSpokes.Lift E p q) (hsel : Selects f p q d)
    (hd : d = p ∨ d = q) : Dominant E C D d := by
  rcases hd with h | h
  · rw [h]; exact hp
  · rw [h] at hsel ⊢
    refine ⟨(OneSidedSpokes.realized hq).2,?_⟩
    intro r hr
    exact dominates_trans (dominates_right hs ht (OneSidedSpokes.realized hq).2 hsel)
      (hp.2 r (OneSidedSpokes.trans hE hh hq hr))

include hE hh hf hc hs ht in
/-- The actual selected colour on a pair of edges of the same record is
    dominant when the first edge has a dominant colour. -/
theorem output_dominant {x y : X s} {a b : X t}
    (hp : Dominant E C D (A.colour s t x a))
    (hq : OneSidedSpokes.Lift E (A.colour s t x a) (A.colour s t y b)) :
    Dominant E C D (A.colour s t (combine f s x y) (combine f t a b)) := by
  rcases selects_one hf hc (p := A.colour s t x a) (q := A.colour s t y b) ⟨x,a,rfl⟩ ⟨y,b,rfl⟩ with h | h
  · rw [h x y a b rfl rfl]; exact hp
  · rw [h x y a b rfl rfl]
    exact selected_dominant hE hh hs ht hp hq h (Or.inr rfl)

include hE hh hf hc hs ht in
/-- The same preservation holds with the dominant lift in the second
    input, without any commutativity assumption on the operation. -/
theorem output_dominant_right {x y : X s} {a b : X t}
    (hq : Dominant E C D (A.colour s t y b))
    (hp : OneSidedSpokes.Lift E (A.colour s t y b) (A.colour s t x a)) :
    Dominant E C D (A.colour s t (combine f s x y) (combine f t a b)) := by
  rcases selects_one hf hc (p := A.colour s t x a) (q := A.colour s t y b) ⟨x,a,rfl⟩ ⟨y,b,rfl⟩ with h | h
  · rw [h x y a b rfl rfl]
    refine ⟨(OneSidedSpokes.realized hp).2,?_⟩
    intro r hr
    exact dominates_trans (dominates_left hs ht (OneSidedSpokes.realized hp).2 h)
      (hq.2 r (OneSidedSpokes.trans hE hh hp hr))
  · rw [h x y a b rfl rfl]; exact hq

section Coordinates
variable {α β : Type y} {B : Palette Unit (fun _ => α)} {B' : Palette Unit (fun _ => β)}

/-- External separation is exact on the bottom coordinate, with no
    injectivity assumption on its real representatives. -/
theorem external_iff (Q : Coordinate A s B)
    (hF : ∀ x y : X s, F.r x y ↔ Q.value x = Q.value y) (x y : X s) :
    Q.read (A.colour s s x y) ≠ B.identity () ↔ ¬ F.r x y := by
  rw [← Q.reads]
  exact not_congr ((B.identity_iff () _ _).trans (hF x y).symm)

/-- Actual invariant bottom cut from the same exact coordinate readout. -/
theorem invariant_of_kernel (Q : Coordinate A s B)
    (hF : ∀ x y : X s, F.r x y ↔ Q.value x = Q.value y) : ColourInvariant (A.colour s s) F := by
  intro x y z w h
  rw [hF,hF,← B.identity_iff,← B.identity_iff,Q.reads,Q.reads,h]

/-- Specialization to the native common canonical binary owner injection. -/
theorem coordinate_representative [Finite (A.Colour s t)]
    (Q : Coordinate A s B) (R : Coordinate A t B')
    (hf : ListPreserving A f) (hc : Canonical A f)
    (hi : Function.Injective (Q.induced f ())) (hj : Function.Injective (R.induced f ()))
    (hE : ColourInvariant (A.colour s s) E) (hh : (full A).EdgeTransitive) (x : X s) (z : X t) :
    ∃ y : X s, E.r x y ∧ Dominant E (fun c => Q.read c ≠ B.identity ())
      (fun c => R.read c ≠ B'.identity ()) (A.colour s t y z) :=
  exists_representative hE hh hf hc (coordinate_copies Q hf hi) (coordinate_copies R hf hj) x z

/-- All internal external colours are covered by any actual dominant
    lift, using only the actual bottom-coordinate kernel. -/
theorem coordinate_coverage (Q : Coordinate A s B) (R : Coordinate A t B')
    (hf : ListPreserving A f) (hc : Canonical A f)
    (hi : Function.Injective (Q.induced f ())) (hj : Function.Injective (R.induced f ()))
    (hh : (full A).EdgeTransitive) (hF : ∀ x y : X s, F.r x y ↔ Q.value x = Q.value y)
    {p : A.Colour s t} (hp : Dominant E (fun c => Q.read c ≠ B.identity ())
      (fun c => R.read c ≠ B'.identity ()) p) : OneSidedSpokes.RepeatedCovers E F p :=
  repeated_covers hh hf hc (coordinate_copies Q hf hi) (coordinate_copies R hf hj) hp (external_iff Q hF)

/-- In particular, actual dominant lifts of one record have a nonempty
    internal external mixed menu whenever the internal palette is nonempty. -/
theorem coordinate_menu_nonempty (Q : Coordinate A s B) (R : Coordinate A t B')
    (hf : ListPreserving A f) (hc : Canonical A f)
    (hi : Function.Injective (Q.induced f ())) (hj : Function.Injective (R.induced f ()))
    (hh : (full A).EdgeTransitive) (hE : ColourInvariant (A.colour s s) E)
    (hF : ∀ x y : X s, F.r x y ↔ Q.value x = Q.value y)
    {p q : A.Colour s t} (hp : Dominant E (fun c => Q.read c ≠ B.identity ())
      (fun c => R.read c ≠ B'.identity ()) p) (hpq : OneSidedSpokes.Lift E p q)
    (hne : ∃ r, OneSidedSpokes.Internal (A := A) E F r) :
    ∃ r, OneSidedSpokes.Menu E F p q r :=
  menu_nonempty hE hh hf hc (coordinate_copies Q hf hi) (coordinate_copies R hf hj) hp hpq
    (invariant_of_kernel Q hF) (external_iff Q hF) hne

end Coordinates
end NspFormalization.DominantSpokeLifts
