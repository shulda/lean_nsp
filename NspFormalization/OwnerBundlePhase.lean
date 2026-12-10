import NspFormalization.OwnerFrameAlgebraicity
import NspFormalization.BinarySections
import NspFormalization.OwnerQuotient
import NspFormalization.RankMenuGeometry

set_option maxHeartbeats 3000000

namespace NspFormalization.OwnerBundlePhase
open BinaryExtraction CutGeometry CoordinateForest OrbitAvoidance PacketSwaps
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s t : S} (P : Packet A s)

theorem packet_invariant : ColourInvariant (A.colour s s) P.setoid := by
  intro a b c d h
  change P.Domain a b ↔ P.Domain c d
  rw [P.domain_iff,P.domain_iff,h]

abbrev OwnerMap := Hom (sortAction A t) (RootedMaps.cutAction P.setoid (packet_invariant P))

variable (f : OwnerMap (t := t) P)

def Incident (x : X s) (y : X t) : Prop := P.owner x = f y

theorem incident_move (g : Relabelling A) (x : X s) (y : X t) :
    Incident P f (g.forward s x) (g.forward t y) ↔ Incident P f x y := by
  let T := RootedMaps.cutAction P.setoid (packet_invariant P)
  change T.act g (P.owner x) = f ((sortAction A t).act g y) ↔ P.owner x = f y
  rw [f.equivariant]
  change T.act g (P.owner x) = T.act g (f y) ↔ _
  exact ⟨fun h => T.act_injective g h,congrArg (T.act g)⟩

variable (hh : (full A).EdgeTransitive)
include hh in
theorem incident_colour {x a : X s} {y b : X t}
    (h : A.colour s t x y = A.colour s t a b) : Incident P f x y ↔ Incident P f a b := by
  obtain ⟨g,_,hg⟩ := hh s t (x,y) (a,b) h
  have h1 := congrArg Prod.fst hg
  have h2 := congrArg Prod.snd hg
  change g.forward s x = a at h1
  change g.forward t y = b at h2
  rw [← h1,← h2]
  exact (incident_move P f g x y).symm

theorem incident_mate (x : X s) (y : X t) : Incident P f (P.mate x) y ↔ Incident P f x y := by
  unfold Incident
  rw [(P.owner_eq_iff x (P.mate x)).mpr (Or.inr rfl)]

include hh in
/-- The actual map to a bottom owner is read by the graph of any switched
    incident colour. Such a colour determines a unique real representative. -/
theorem incident_unique_left (x : X s) (y : X t) (hi : Incident P f x y)
    (hactive : A.colour s t (P.mate x) y ≠ A.colour s t x y) :
    ∀ z : X t, ∃! a : X s, A.colour s t a z = A.colour s t x y := by
  intro z
  obtain ⟨g,hg⟩ := sort_transitive hh t y z
  change g.forward t y = z at hg
  let a := g.forward s x
  have ha : A.colour s t a z = A.colour s t x y := by rw [← hg,g.preserves]
  refine ⟨a,ha,fun b hb => ?_⟩
  have hia := (incident_colour P f hh ha).mpr hi
  have hib := (incident_colour P f hh hb).mpr hi
  have hab := (P.owner_eq_iff a b).mp (hia.trans hib.symm)
  rcases hab with he | he
  · exact he
  · have hm := P.swapped_colour_eq hh ha
    rw [he] at hb
    exact (hactive (hm.symm.trans hb)).elim

include hh in
/-- Two-point bound for the other real fibre suffices to make a switched
    incident colour an actual bijective real relation. -/
theorem incident_unique_right (x : X s) (y : X t) (hi : Incident P f x y)
    (hactive : A.colour s t (P.mate x) y ≠ A.colour s t x y)
    (hsmall : ∀ a b c : X t, f a = f b → f a = f c → a = b ∨ a = c ∨ b = c) :
    ∀ z : X s, ∃! b : X t, A.colour s t z b = A.colour s t x y := by
  intro z
  obtain ⟨g,hg⟩ := sort_transitive hh s x z
  change g.forward s x = z at hg
  let b := g.forward t y
  have hb : A.colour s t z b = A.colour s t x y := by rw [← hg,g.preserves]
  obtain ⟨k,hk⟩ := sort_transitive hh s (P.mate x) z
  change k.forward s (P.mate x) = z at hk
  let d := k.forward t y
  have hd : A.colour s t z d = A.colour s t (P.mate x) y := by rw [← hk,k.preserves]
  have hbd : b ≠ d := by
    intro he
    exact hactive (hd.symm.trans ((congrArg (A.colour s t z) he).symm.trans hb))
  refine ⟨b,hb,fun a ha => ?_⟩
  have hib := (incident_colour P f hh hb).mpr hi
  have hia := (incident_colour P f hh ha).mpr hi
  have hid := (incident_colour P f hh hd).mpr ((incident_mate P f x y).mpr hi)
  rcases hsmall b a d (hib.symm.trans hia) (hib.symm.trans hid) with he | he | he
  · exact he.symm
  · exact (hbd he).elim
  · exact (hactive (hd.symm.trans ((congrArg (A.colour s t z) he).symm.trans ha))).elim

include hh in
/-- Once an incident colour switches, the one-transposition theorem rules
    out every exterior switch. -/
theorem external_fixed_of_incident (hno : ¬ CoordinateCharts.Coordinate.HasNAEObstruction A)
    (x : X s) (y : X t) (hi : Incident P f x y)
    (hactive : A.colour s t (P.mate x) y ≠ A.colour s t x y)
    (a : X s) (b : X t) (he : ¬ Incident P f a b) :
    A.colour s t (P.mate a) b = A.colour s t a b := by
  by_contra hn
  have hm : P.swap hh (A.colour s t x y) ≠ A.colour s t x y := by
    rw [P.swap_actual]; exact hactive
  have hm' : P.swap hh (A.colour s t a b) ≠ A.colour s t a b := by
    rw [P.swap_actual]; exact hn
  rcases P.single_transposition hh _ _ x hno hm hm' with h | h
  · exact he ((incident_colour P f hh h).mpr hi)
  · rw [P.swap_actual] at h
    exact he ((incident_colour P f hh h).mpr ((incident_mate P f x y).mpr hi))


section MixedExtension
open OrderPlacement (RefSlot unaryAssignment refSlot_finite)

/-- The single-sort spoke extension also works with a new point of a
    different sort. All prescribed triples are checked over the actual frame. -/
theorem extend_mixed_spokes {I : Type v} [Finite I] [Nonempty I]
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (b : I → X t) (r : I → A.Colour s t)
    (ht : ∀ i j, Triangle A s t t (r i) (A.colour t t (b i) (b j)) (r j)) :
    ∃ x : X s, ∀ i, A.colour s t x (b i) = r i := by
  classical
  let J := RefSlot.{0,v} s
  let K (u : S) := I × RefSlot.{0,v} t u
  let L := FrameAnd J K
  let g : Assignment K X := fun u a => unaryAssignment (b a.1) u a.2
  let d : Labels A L := fun u w a c =>
    match a,c with
    | .inl j,.inl k => by
        rcases j with ⟨⟨he⟩⟩
        rcases k with ⟨⟨hf⟩⟩
        subst u; subst w
        exact A.identity s
    | .inl j,.inr k => by
        rcases j with ⟨⟨he⟩⟩
        rcases k with ⟨i,⟨⟨hf⟩⟩⟩
        subst u; subst w
        exact r i
    | .inr j,.inl k => by
        rcases j with ⟨i,⟨⟨he⟩⟩⟩
        rcases k with ⟨⟨hf⟩⟩
        subst u; subst w
        exact A.converse s t (r i)
    | .inr j,.inr k => A.colour u w (g u j) (g w k)
  -- The remaining proof is given using the two explicit role types.
  have real (i : I) : ∃ a : X s, ∃ z : X t, A.colour s t a z = r i := by
    obtain ⟨a,z,_,ha,_,_⟩ := ht i i
    exact ⟨a,z,ha⟩
  have diag (u : S) (a : L u) : d u u a a = A.identity u := by
    rcases a with a | a
    · rcases a with ⟨⟨he⟩⟩; subst u; rfl
    · exact (A.identity_iff _ _ _).mpr rfl
  have conv (u w : S) (a : L u) (c : L w) : d w u c a = A.converse u w (d u w a c) := by
    rcases a with a | a <;> rcases c with c | c
    · rcases a with ⟨⟨he⟩⟩; rcases c with ⟨⟨hf⟩⟩; subst u; subst w
      let a := (real (Classical.choice inferInstance)).choose
      have he := (A.identity_iff s a a).mpr rfl
      change A.identity s = A.converse s s (A.identity s)
      rw [← he,← A.colour_converse]
    · rcases a with ⟨⟨he⟩⟩; rcases c with ⟨i,⟨⟨hf⟩⟩⟩; subst u; subst w; rfl
    · rcases a with ⟨i,⟨⟨he⟩⟩⟩; rcases c with ⟨⟨hf⟩⟩; subst u; subst w
      exact (DiagramGlue.converse_twice (real i)).symm
    · exact A.colour_converse _ _ _ _
  let C (u w z : S) (a : L u) (c : L w) (e : L z) := Triangle A u w z (d u w a c) (d w z c e) (d u z a e)
  have sw1 (u w z : S) (a : L u) (c : L w) (e : L z) (h : C u w z a c e) : C w u z c a e := by
    unfold C at *; rw [conv u w a c]; exact h.swap12
  have sw2 (u w z : S) (a : L u) (c : L w) (e : L z) (h : C u w z a c e) : C u z w a e c := by
    unfold C at *; rw [conv w z c e]; exact h.swap23
  have lll (u w z : S) (a : J u) (c : J w) (e : J z) : C u w z (.inl a) (.inl c) (.inl e) := by
    rcases a with ⟨⟨h⟩⟩; rcases c with ⟨⟨h'⟩⟩; rcases e with ⟨⟨h''⟩⟩; subst u; subst w; subst z
    let a := (real (Classical.choice inferInstance)).choose
    exact ⟨a,a,a,(A.identity_iff _ _ _).mpr rfl,(A.identity_iff _ _ _).mpr rfl,(A.identity_iff _ _ _).mpr rfl⟩
  have llr (u w z : S) (a : J u) (c : J w) (e : K z) : C u w z (.inl a) (.inl c) (.inr e) := by
    rcases a with ⟨⟨h⟩⟩; rcases c with ⟨⟨h'⟩⟩; rcases e with ⟨i,⟨⟨h''⟩⟩⟩; subst u; subst w; subst z
    obtain ⟨a,e,he⟩ := real i
    exact ⟨a,a,e,(A.identity_iff _ _ _).mpr rfl,he,he⟩
  have lrr (u w z : S) (a : J u) (c : K w) (e : K z) : C u w z (.inl a) (.inr c) (.inr e) := by
    rcases a with ⟨⟨h⟩⟩; rcases c with ⟨i,⟨⟨h'⟩⟩⟩; rcases e with ⟨j,⟨⟨h''⟩⟩⟩; subst u; subst w; subst z
    exact ht i j
  have all (u w z : S) (a : L u) (c : L w) (e : L z) : C u w z a c e := by
    rcases a with a | a <;> rcases c with c | c <;> rcases e with e | e
    · exact lll _ _ _ a c e
    · exact llr _ _ _ a c e
    · exact sw2 u z w (.inl a) (.inl e) (.inr c) (llr _ _ _ a e c)
    · exact lrr _ _ _ a c e
    · exact sw1 w u z (.inl c) (.inr a) (.inl e) (sw2 w z u (.inl c) (.inl e) (.inr a) (llr _ _ _ c e a))
    · exact sw1 w u z (.inl c) (.inr a) (.inr e) (lrr _ _ _ c a e)
    · exact sw2 u z w (.inr a) (.inl e) (.inr c) (sw1 z u w (.inl e) (.inr a) (.inr c) (lrr _ _ _ e a c))
    · exact ⟨g u a,g w c,g z e,rfl,rfl,rfl⟩
  have hK : FiniteFamily K := by
    let : Fintype I := Fintype.ofFinite I
    refine ⟨Finset.univ.toList.map (fun i : I => ⟨t,(i,⟨⟨rfl⟩⟩)⟩),?_⟩
    rintro ⟨u,i,⟨⟨he⟩⟩⟩; subst u; simp
  obtain ⟨w,hw,hfix⟩ := realize_over_frame (show Admissible A d from ⟨diag,conv,all⟩)
    ((refSlot_finite s).sum hK) (hn _) (relocates_of_homogeneous hom) hK
    (fun _ a => .inr a) g (fun _ _ _ _ => rfl)
  refine ⟨w s (.inl ⟨⟨rfl⟩⟩),fun i => ?_⟩
  have he := hw s t (.inl ⟨⟨rfl⟩⟩) (.inr (i,⟨⟨rfl⟩⟩))
  rw [hfix t (i,⟨⟨rfl⟩⟩)] at he
  exact he

end MixedExtension

end NspFormalization.OwnerBundlePhase
