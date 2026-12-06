import NspFormalization.ResetThreeTests
import NspFormalization.DominantSpokeLifts

namespace NspFormalization.ResetCommonMenu
open BinaryExtraction CutGeometry CoordinateCharts RelativeOperations
universe u v w y
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {s : S} {E F : Setoid (X s)}
variable (hE : ColourInvariant (A.colour s s) E) (hF : ColourInvariant (A.colour s s) F)
variable (hh : (full A).EdgeTransitive)

include hE hF hh in
/-- The two covered colours provide the actual repeated steps required by
    the three-test construction, inside the prescribed real class. -/
theorem steps {t : S} (o : X s) {p : A.Colour s t} (z : X t)
    {a b : A.Colour s s} (ha : OneSidedSpokes.Internal (A := A) E F a)
    (hb : OneSidedSpokes.Internal (A := A) E F b)
    (hp : OneSidedSpokes.RepeatedCovers E F p) :
    ResetThreeTests.Steps (E.r o) z p a b := by
  have internal (r : A.Colour s s) (h : r = a ∨ r = b) : OneSidedSpokes.Internal (A := A) E F r := by
    rcases h with rfl | rfl
    · exact ha
    · exact hb
  constructor
  · intro r hr x hx hxz
    obtain ⟨y,hy,_,hcol,hp'⟩ := OneSidedSpokes.repeated_forward hE hh hF hp (internal r hr) hxz
    exact ⟨y,E.iseqv.trans hx hy,hcol,hp'⟩
  · intro r hr x hx hxz
    obtain ⟨y,hy,_,hcol,hp'⟩ := OneSidedSpokes.repeated_backward hE hh hF hp (internal r hr) hxz
    exact ⟨y,E.iseqv.trans hx (E.iseqv.symm hy),hcol,hp'⟩

include hE hF hh in
/-- Every actual mixed external menu may be witnessed in the one chosen
    class, carrying its real anchor along. -/
theorem local_menu {t : S} (o : X s) {p q : A.Colour s t} {r : A.Colour s s}
    (h : OneSidedSpokes.Menu E F p q r) : ResetThreeTests.Menu (E.r o) p q r := by
  obtain ⟨y,z,hy,_,hc,hp,hq⟩ := OneSidedSpokes.menu_in_class hE hh hF h o
  exact ⟨o,y,z,E.iseqv.refl o,hy,hc,hp,hq⟩

include hF in
/-- A local menu for an internal external colour is an actual mixed menu
    in the original palette. -/
theorem global_menu {t : S} (o : X s) {p q : A.Colour s t} {r : A.Colour s s}
    (hr : OneSidedSpokes.Internal (A := A) E F r)
    (h : ResetThreeTests.Menu (E.r o) p q r) : OneSidedSpokes.Menu E F p q r := by
  obtain ⟨a,b,_,hab,hr⟩ := hr
  obtain ⟨x,y,z,hx,hy,hc,hp,hq⟩ := h
  exact ⟨x,y,z,E.iseqv.trans (E.iseqv.symm hx) hy,
    fun he => hab ((hF _ _ _ _ (hc.trans hr.symm)).mp he),hc,hp,hq⟩

variable (C : ∀ t, A.Colour t t → Prop)

/-- Index the actual dominant same-record mixed menus, allowing arbitrary
    real anchor sorts and retaining both fine colours. -/
structure Index (E : Setoid (X s)) (C : ∀ t, A.Colour t t → Prop) where
  t : S
  p : A.Colour s t
  q : A.Colour s t
  hp : DominantSpokeLifts.Dominant E (C s) (C t) p
  hq : DominantSpokeLifts.Dominant E (C s) (C t) q
  record : OneSidedSpokes.Lift E p q

variable {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)
variable (copies : ∀ t, MixedSpokeSquares.Copies f (C t))

include hE hF hh hf hc copies in
/-- The common internal colour is valid for all actual dominant menus.
    Only the finite-simulation property on the chosen real class remains
    as a relative-operation input. -/
theorem common [Finite (A.Colour s s)] (o : X s)
    (hsep : ∀ x y : X s, C s (A.colour s s x y) ↔ ¬ F.r x y)
    (hne : ∃ r, OneSidedSpokes.Internal (A := A) E F r)
    (sim : ∀ a b, OneSidedSpokes.Internal (A := A) E F a → OneSidedSpokes.Internal (A := A) E F b →
      a ≠ b → ∃ d, (d = a ∨ d = b) ∧ ResetThreeTests.Simulation (A := A) (E.r o) a b d) :
    ∃ d, OneSidedSpokes.Internal (A := A) E F d ∧ ∀ t (p q : A.Colour s t),
      DominantSpokeLifts.Dominant E (C s) (C t) p →
      DominantSpokeLifts.Dominant E (C s) (C t) q → OneSidedSpokes.Lift E p q →
      OneSidedSpokes.Menu E F p q d := by
  classical
  let : Fintype (A.Colour s s) := Fintype.ofFinite _
  let L : List (A.Colour s s) := (Finset.univ.filter (OneSidedSpokes.Internal (A := A) E F)).toList
  have hL (r : A.Colour s s) : r ∈ L ↔ OneSidedSpokes.Internal (A := A) E F r := by simp [L]
  have hLne : L ≠ [] := by
    obtain ⟨r,hr⟩ := hne
    intro h
    have hm := (hL r).mpr hr
    rw [h] at hm
    exact List.not_mem_nil hm
  let I := Index E C
  have nonempty (i : I) : ∃ r ∈ L, ResetThreeTests.Menu (E.r o) i.p i.q r := by
    obtain ⟨r,hr⟩ := DominantSpokeLifts.menu_nonempty hE hh hf hc (copies s) (copies i.t)
      i.hp i.record hF hsep hne
    have hi : OneSidedSpokes.Internal (A := A) E F r := by
      obtain ⟨x,y,z,hxy,hnxy,hcol,_,_⟩ := hr
      exact ⟨x,y,hxy,hnxy,hcol⟩
    exact ⟨r,(hL r).mpr hi,local_menu hE hF hh o hr⟩
  have step (a : A.Colour s s) (ha : a ∈ L) (b : A.Colour s s) (hb : b ∈ L)
      (i : I) (z : X i.t) : ResetThreeTests.Steps (E.r o) z i.p a b ∧
        ResetThreeTests.Steps (E.r o) z i.q a b := by
    have hp := DominantSpokeLifts.repeated_covers hh hf hc (copies s) (copies i.t) i.hp hsep
    have hq := DominantSpokeLifts.repeated_covers hh hf hc (copies s) (copies i.t) i.hq hsep
    exact ⟨steps hE hF hh o z ((hL a).mp ha) ((hL b).mp hb) hp,
      steps hE hF hh o z ((hL a).mp ha) ((hL b).mp hb) hq⟩
  obtain ⟨d,hd,hdmenu⟩ := ResetThreeTests.common_colour (I := I) (E.r o)
    Index.t Index.p Index.q L hLne nonempty step
    (fun a ha b hb hab => sim a b ((hL a).mp ha) ((hL b).mp hb) hab)
  exact ⟨d,(hL d).mp hd,fun t p q hp hq hpq => global_menu hF o ((hL d).mp hd) (hdmenu ⟨t,p,q,hp,hq,hpq⟩)⟩

section Coordinate
variable {Y : S → Type y} {B : ∀ t, Palette Unit (fun _ => Y t)}
variable (Q : ∀ t, Coordinate A t (B t))

include hE hh in
/-- A common owner-injective canonical operation and the local rotation
    table on one actual owner class suffice for the native common menu.
    The bottom readout only has to separate distinct internal external
    colours, not the two real points of a matching packet. -/
theorem coordinate_common [Finite (A.Colour s s)] (o : X s)
    (hf : ListPreserving A f) (hc : Canonical A f)
    (hi : ∀ t, Function.Injective ((Q t).induced f ()))
    (hF : ∀ x y : X s, F.r x y ↔ (Q s).value x = (Q s).value y)
    (K : Setoid (Y s)) (hK : ∀ x y : X s, E.r x y ↔ K.r ((Q s).value x) ((Q s).value y))
    (hne : ∃ r, OneSidedSpokes.Internal (A := A) E F r)
    (hinj : ∀ a b, OneSidedSpokes.Internal (A := A) E F a → OneSidedSpokes.Internal (A := A) E F b →
      (Q s).read a = (Q s).read b → a = b)
    (cl : AmbientClone A)
    (rot : ∀ a b, OneSidedSpokes.Internal (A := A) E F a → OneSidedSpokes.Internal (A := A) E F b → a ≠ b →
      ∃ d, (d = a ∨ d = b) ∧ ∃ h : Operation (fun _ : Unit => CutClass K ((Q s).value o)) 3,
        ((Q s).classChart K ((Q s).value o)).Local cl h ∧
        ∀ x y : Fin 3 → CutClass K ((Q s).value o),
          ResetThreeTests.Rotations ((Q s).read a) ((Q s).read b)
            (fun i => (B s).colour () () (x i).val (y i).val) →
          (B s).colour () () (h () x).val (h () y).val = (Q s).read d) :
    ∃ d, OneSidedSpokes.Internal (A := A) E F d ∧ ∀ t (p q : A.Colour s t),
      DominantSpokeLifts.Dominant E (fun c => (Q s).read c ≠ (B s).identity ())
        (fun c => (Q t).read c ≠ (B t).identity ()) p →
      DominantSpokeLifts.Dominant E (fun c => (Q s).read c ≠ (B s).identity ())
        (fun c => (Q t).read c ≠ (B t).identity ()) q → OneSidedSpokes.Lift E p q →
      OneSidedSpokes.Menu E F p q d := by
  let C (t : S) (c : A.Colour t t) : Prop := (Q t).read c ≠ (B t).identity ()
  apply common hE (DominantSpokeLifts.invariant_of_kernel (Q s) hF) hh C hf hc
    (fun t => MixedSpokeSquares.coordinate_copies (Q t) hf (hi t)) o
    (DominantSpokeLifts.external_iff (Q s) hF) hne
  intro a b ha hb hab
  obtain ⟨d,hd,h,hloc,hrot⟩ := rot a b ha hb hab
  have hsim := ResetThreeTests.simulation_of_local (Q s) K ((Q s).value o) cl hloc hd (hinj a b ha hb) hrot
  have he : (E.r o) = (fun x => K.r ((Q s).value o) ((Q s).value x)) := by
    funext x
    exact propext (hK o x)
  exact ⟨d,hd,he.symm ▸ hsim⟩

end Coordinate
end NspFormalization.ResetCommonMenu
