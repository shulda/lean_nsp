import NspFormalization.CombineInjections
import NspFormalization.CutGeometry

namespace NspFormalization.OneSidedSpokes
open BinaryExtraction CutGeometry
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {s t : S}

/-- The actual fine lifts of one projected spoke. The anchor is a real
    point; only the source coordinate is quotiented. -/
def Lift (E : Setoid (X s)) (p q : A.Colour s t) : Prop :=
  ∃ x y : X s, ∃ z : X t, E.r x y ∧ A.colour s t x z = p ∧ A.colour s t y z = q

def Occurs (p : A.Colour s t) : Prop := ∃ x y, A.colour s t x y = p

theorem realized {E : Setoid (X s)} {p q : A.Colour s t} (h : Lift E p q) : Occurs p ∧ Occurs q := by
  obtain ⟨x,y,z,_,hp,hq⟩ := h
  exact ⟨⟨x,z,hp⟩,⟨y,z,hq⟩⟩

theorem refl {E : Setoid (X s)} {p : A.Colour s t} (h : Occurs p) : Lift E p p := by
  obtain ⟨x,z,hz⟩ := h
  exact ⟨x,x,z,E.iseqv.refl x,hz,hz⟩

theorem symm {E : Setoid (X s)} {p q : A.Colour s t} (h : Lift E p q) : Lift E q p := by
  obtain ⟨x,y,z,hxy,hp,hq⟩ := h
  exact ⟨y,x,z,E.iseqv.symm hxy,hq,hp⟩

variable {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E)
variable (hh : (full A).EdgeTransitive)
include hh hE in
/-- Every realization of the target fine colour admits the other lift
    with precisely its actual owner and anchor. -/
theorem lift_iff {p : A.Colour s t} (x : X s) (z : X t) :
    Lift E p (A.colour s t x z) ↔ ∃ y : X s, E.r x y ∧ A.colour s t y z = p := by
  constructor
  · rintro ⟨a,b,c,hab,ha,hb⟩
    obtain ⟨g,_,hg⟩ := hh s t (b,c) (x,z) hb
    have hx : g.forward s b = x := congrArg Prod.fst hg
    have hz : g.forward t c = z := congrArg Prod.snd hg
    refine ⟨g.forward s a,?_,?_⟩
    · rw [← hx]
      exact (hE _ _ _ _ (g.preserves s s b a)).mpr (E.iseqv.symm hab)
    · rw [← hz,g.preserves,ha]
  · rintro ⟨y,hy,hp⟩
    exact ⟨y,x,z,E.iseqv.symm hy,hp,rfl⟩

include hh hE in
theorem trans {p q r : A.Colour s t} (hp : Lift E p q) (hq : Lift E q r) : Lift E p r := by
  obtain ⟨y,z,a,hyz,hy,hz⟩ := hq
  have hp' : Lift E p (A.colour s t y a) := hy ▸ hp
  obtain ⟨x,hxy,hx⟩ := (lift_iff hE hh y a).mp hp'
  exact ⟨x,z,a,E.iseqv.trans (E.iseqv.symm hxy) hyz,hx,hz⟩

include hh hE in
/-- The lift record is exactly the actual pair orbit of a cut value and a
    real point, not just a list satisfying a formal compatibility test. -/
theorem orbit_iff (x y : X s) (z w : X t) :
    Lift E (A.colour s t x z) (A.colour s t y w) ↔
    ∃ a : Relabelling A, E.r (a.forward s x) y ∧ a.forward t z = w := by
  constructor
  · intro h
    obtain ⟨v,hv,hc⟩ := (lift_iff hE hh y w).mp h
    obtain ⟨a,_,ha⟩ := hh s t (x,z) (v,w) hc.symm
    exact ⟨a,by rw [show a.forward s x = v from congrArg Prod.fst ha]; exact E.iseqv.symm hv,congrArg Prod.snd ha⟩
  · rintro ⟨a,ha,hw⟩
    refine ⟨a.forward s x,y,w,ha,?_,rfl⟩
    rw [← hw,a.preserves]

include hh hE in
theorem records_eq {p q : A.Colour s t} (h : Lift E p q) :
    ∀ r, Lift E p r ↔ Lift E q r :=
  fun r => ⟨trans hE hh (r := r) (symm h),trans hE hh (r := r) h⟩

/-- This saturated list has a finite enumeration in the given fine palette. -/
theorem finite_lifts [Finite (A.Colour s t)] (E : Setoid (X s)) (p : A.Colour s t) :
    ∃ L : List (A.Colour s t), ∀ q, q ∈ L ↔ Lift E p q := by
  classical
  let : Fintype (A.Colour s t) := Fintype.ofFinite _
  exact ⟨(Finset.univ.filter (Lift E p)).toList,fun q => by simp⟩

include hh in
theorem serial {p : A.Colour s t} (hp : Occurs p) (x : X s) : ∃ z : X t, A.colour s t x z = p := by
  obtain ⟨a,b,hab⟩ := hp
  have hc : colour A (a,a) = colour A (x,x) :=
    ((A.identity_iff s _ _).mpr rfl).trans (((A.identity_iff s _ _).mpr rfl).symm)
  obtain ⟨g,_,hg⟩ := hh s s (a,a) (x,x) hc
  refine ⟨g.forward t b,?_⟩
  rw [← (show g.forward s a = x from congrArg Prod.fst hg),g.preserves,hab]

include hh hE in
/-- Saturation on the source side holds for an arbitrary real anchor. -/
theorem saturated {p : A.Colour s t} {x y : X s} {z : X t}
    (hxy : E.r x y) (hx : Lift E p (A.colour s t x z)) : Lift E p (A.colour s t y z) := by
  obtain ⟨a,b,c,hab,ha,hb⟩ := hx
  -- A single transport of the witnessing pair supplies a representative at x.
  obtain ⟨g,_,hg⟩ := hh s t (b,c) (x,z) hb
  have hx' : g.forward s b = x := congrArg Prod.fst hg
  have hz : g.forward t c = z := congrArg Prod.snd hg
  refine ⟨g.forward s a,y,z,?_,?_,rfl⟩
  · apply E.iseqv.trans _ hxy
    rw [← hx']
    exact (hE _ _ _ _ (g.preserves s s a b)).mpr hab
  · rw [← hz,g.preserves,ha]

include hh in
/-- The saturated preimage has a common anchor witnessing every pair in
    a class of E. Both fine spokes in the witness belong to the record. -/
theorem covers_class {p : A.Colour s t} (hp : Occurs p) {x y : X s} (hxy : E.r x y) :
    ∃ z : X t, Lift E p (A.colour s t x z) ∧ Lift E p (A.colour s t y z) := by
  obtain ⟨z,hz⟩ := serial hh hp x
  refine ⟨z,?_,⟨x,y,z,hxy,hz,rfl⟩⟩
  rw [hz]
  exact refl hp

/-- The internal external palette is read on actual pairs, so unused
    fine colours do not enter the menu argument. -/
def Internal (E F : Setoid (X s)) (r : A.Colour s s) : Prop :=
  ∃ a b : X s, E.r a b ∧ ¬ F.r a b ∧ A.colour s s a b = r

def RepeatedCovers (E F : Setoid (X s)) (p : A.Colour s t) : Prop :=
  ∀ r, Internal (A := A) E F r → ∃ x y : X s, ∃ z : X t,
    A.colour s s x y = r ∧ A.colour s t x z = p ∧ A.colour s t y z = p

def Menu (E F : Setoid (X s)) (p q : A.Colour s t) (r : A.Colour s s) : Prop :=
  ∃ x y : X s, ∃ z : X t, E.r x y ∧ ¬ F.r x y ∧ A.colour s s x y = r ∧
    A.colour s t x z = p ∧ A.colour s t y z = q

include hh in
/-- Every internal external colour is witnessed by some mixed menu of
    the one-sided lift list. -/
theorem union_covers {F : Setoid (X s)} {p : A.Colour s t} (hp : Occurs p)
    {r : A.Colour s s} (hr : Internal (A := A) E F r) :
    ∃ a b : A.Colour s t, Lift E p a ∧ Lift E p b ∧ Menu E F a b r := by
  obtain ⟨x,y,hxy,hF,hr⟩ := hr
  obtain ⟨z,hx,hy⟩ := covers_class hh hp hxy
  exact ⟨_,_,hx,hy,x,y,z,hxy,hF,hr,rfl,rfl⟩

variable {F : Setoid (X s)} (hF : ColourInvariant (A.colour s s) F)
include hE hh hF in
/-- If the two lifts are initially witnessed inside one bottom fibre,
    duplicate the first neighbour using its external repeated square.
    No independence or phase-insensitivity of mixed spokes is required. -/
theorem menu_nonempty {p q : A.Colour s t} (hpq : Lift E p q)
    (hc : RepeatedCovers E F p) (hne : ∃ r, Internal (A := A) E F r) :
    ∃ r, Menu E F p q r := by
  classical
  obtain ⟨x,y,z,hxy,hp,hq⟩ := hpq
  by_cases h : F.r x y
  · obtain ⟨r,a,b,hab,hnab,hr⟩ := hne
    obtain ⟨c,d,w,hcd,hcw,hdw⟩ := hc r ⟨a,b,hab,hnab,hr⟩
    obtain ⟨g,_,hg⟩ := hh s t (c,w) (x,z) (hcw.trans hp.symm)
    have hx : g.forward s c = x := congrArg Prod.fst hg
    have hz : g.forward t w = z := congrArg Prod.snd hg
    have hcol : A.colour s s x (g.forward s d) = A.colour s s a b := by rw [← hx,g.preserves,hcd,hr]
    have he : E.r x (g.forward s d) := (hE _ _ _ _ hcol).mpr hab
    have hn : ¬ F.r x (g.forward s d) := fun h' => hnab ((hF _ _ _ _ hcol).mp h')
    refine ⟨_,g.forward s d,y,z,E.iseqv.trans (E.iseqv.symm he) hxy,?_,rfl,?_,hq⟩
    · intro hd
      exact hn (F.iseqv.trans h (F.iseqv.symm hd))
    · rw [← hz,g.preserves,hdw]
  · exact ⟨_,x,y,z,hxy,h,rfl,hp,hq⟩

include hh hE hF in
/-- A covered internal colour can be followed at a prescribed real spoke
    without changing the anchor or leaving the class. -/
theorem repeated_forward {p : A.Colour s t} (hc : RepeatedCovers E F p)
    {r : A.Colour s s} (hr : Internal (A := A) E F r) {x : X s} {z : X t}
    (hx : A.colour s t x z = p) :
    ∃ y : X s, E.r x y ∧ ¬ F.r x y ∧ A.colour s s x y = r ∧ A.colour s t y z = p := by
  obtain ⟨a,b,hab,hnab,hc'⟩ := hr
  obtain ⟨c,d,w,hcd,hcw,hdw⟩ := hc r ⟨a,b,hab,hnab,hc'⟩
  obtain ⟨g,_,hg⟩ := hh s t (c,w) (x,z) (hcw.trans hx.symm)
  have he : g.forward s c = x := congrArg Prod.fst hg
  have hz : g.forward t w = z := congrArg Prod.snd hg
  have hcol : A.colour s s x (g.forward s d) = A.colour s s a b := by rw [← he,g.preserves,hcd,hc']
  exact ⟨g.forward s d,(hE _ _ _ _ hcol).mpr hab,fun h => hnab ((hF _ _ _ _ hcol).mp h),hcol.trans hc',by rw [← hz,g.preserves,hdw]⟩

include hh hE hF in
/-- The backward step uses the second endpoint of the same actual square,
    so it does not require the colour to be symmetric. -/
theorem repeated_backward {p : A.Colour s t} (hc : RepeatedCovers E F p)
    {r : A.Colour s s} (hr : Internal (A := A) E F r) {x : X s} {z : X t}
    (hx : A.colour s t x z = p) :
    ∃ y : X s, E.r y x ∧ ¬ F.r y x ∧ A.colour s s y x = r ∧ A.colour s t y z = p := by
  obtain ⟨a,b,hab,hnab,hc'⟩ := hr
  obtain ⟨c,d,w,hcd,hcw,hdw⟩ := hc r ⟨a,b,hab,hnab,hc'⟩
  obtain ⟨g,_,hg⟩ := hh s t (d,w) (x,z) (hdw.trans hx.symm)
  have he : g.forward s d = x := congrArg Prod.fst hg
  have hz : g.forward t w = z := congrArg Prod.snd hg
  have hcol : A.colour s s (g.forward s c) x = A.colour s s a b := by rw [← he,g.preserves,hcd,hc']
  exact ⟨g.forward s c,(hE _ _ _ _ hcol).mpr hab,fun h => hnab ((hF _ _ _ _ hcol).mp h),hcol.trans hc',by rw [← hz,g.preserves,hcw]⟩

include hh hE hF in
/-- A menu witness can be placed in any actual E-class, carrying the real
    anchor with it. -/
theorem menu_in_class {p q : A.Colour s t} {r : A.Colour s s}
    (hr : Menu E F p q r) (o : X s) :
    ∃ y : X s, ∃ z : X t, E.r o y ∧ ¬ F.r o y ∧ A.colour s s o y = r ∧
      A.colour s t o z = p ∧ A.colour s t y z = q := by
  obtain ⟨x,y,z,hxy,hnxy,hr,hp,hq⟩ := hr
  have hc : colour A (x,x) = colour A (o,o) :=
    ((A.identity_iff s _ _).mpr rfl).trans (((A.identity_iff s _ _).mpr rfl).symm)
  obtain ⟨g,_,hg⟩ := hh s s (x,x) (o,o) hc
  have ho : g.forward s x = o := congrArg Prod.fst hg
  have hcol : A.colour s s o (g.forward s y) = A.colour s s x y := by rw [← ho,g.preserves]
  refine ⟨g.forward s y,g.forward t z,(hE _ _ _ _ hcol).mpr hxy,fun h => hnxy ((hF _ _ _ _ hcol).mp h),hcol.trans hr,?_,?_⟩
  · rw [← ho,g.preserves,hp]
  · rw [g.preserves,hq]

end NspFormalization.OneSidedSpokes
