import NspFormalization.OwnerFrameAlgebraicity
import NspFormalization.BinarySections
import NspFormalization.OwnerQuotient
import NspFormalization.NativeBottomFamily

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


section Exterior
variable (x : X s) (z : X t)

/-- The domain of the two colours switched at a chosen exterior edge. -/
def ActiveDomain (y : X t) : Prop :=
  A.colour s t x y = A.colour s t x z ∨ A.colour s t x y = A.colour s t (P.mate x) z

include hh in
theorem pair_swap (y : X t) :
    (A.colour s t (P.mate x) y = A.colour s t x z ∨
      A.colour s t (P.mate x) y = A.colour s t (P.mate x) z) ↔ ActiveDomain P x z y := by
  unfold ActiveDomain
  simp only [← P.swap_actual hh]
  constructor
  · rintro (h | h)
    · right
      have he := congrArg (P.swap hh) h
      rw [P.swap_involutive] at he
      exact he
    · left
      exact (P.swap_involutive hh).injective h
  · rintro (h | h)
    · right; exact congrArg (P.swap hh) h
    · left; rw [h,P.swap_involutive]

include hh in
theorem pair_spoke (a b : X t) (ha : ActiveDomain P x z a) (hb : ActiveDomain P x z b) :
    ∃ w, P.Domain x w ∧ A.colour s t w a = A.colour s t x b := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ⟨x,Or.inl rfl,ha.trans hb.symm⟩
  · exact ⟨P.mate x,Or.inr rfl,(P.swapped_colour_eq hh ha).trans hb.symm⟩
  · refine ⟨P.mate x,Or.inr rfl,?_⟩
    rw [← P.swap_actual hh,ha,← P.swap_actual hh,P.swap_involutive,hb]
  · exact ⟨x,Or.inl rfl,ha.trans hb.symm⟩

include hh in
theorem pair_parity_mate (a b : X t) :
    A.colour s t (P.mate x) a = A.colour s t (P.mate x) b ↔ A.colour s t x a = A.colour s t x b := by
  rw [← P.swap_actual hh,← P.swap_actual hh]
  exact ⟨fun h => (P.swap_involutive hh).injective h,congrArg (P.swap hh)⟩

include hh in
/-- The union of the switched spoke colours is an anchored unary colour
    list on the other real sort, since the incident anchor fixes the owner. -/
theorem domain_invariant (y₀ : X t) (hi : Incident P f x y₀) {a b : X t}
    (he : A.colour t t y₀ a = A.colour t t y₀ b) :
    ActiveDomain P x z a ↔ ActiveDomain P x z b := by
  obtain ⟨g,_,hg⟩ := hh t t (y₀,a) (y₀,b) he
  have hy : g.forward t y₀ = y₀ := congrArg Prod.fst hg
  have hab : g.forward t a = b := congrArg Prod.snd hg
  have hi' := (incident_move P f g x y₀).mpr hi
  rw [hy] at hi'
  have heq : P.owner x = P.owner (g.forward s x) := hi.trans hi'.symm
  rcases (P.owner_eq_iff _ _).mp heq with he | he
  · have hc := g.preserves s t x a
    rw [he,hab] at hc
    simp only [ActiveDomain,hc]
  · have hc := g.preserves s t x a
    rw [he,hab] at hc
    unfold ActiveDomain at ⊢
    rw [← hc]
    exact pair_swap P hh x z b

include hh in
/-- All members of the active domain are exterior to the chosen owner. -/
theorem domain_exterior (hz : ¬ Incident P f x z) (a : X t) (ha : ActiveDomain P x z a) :
    ¬ Incident P f x a := by
  rcases ha with ha | ha
  · exact fun h => hz ((incident_colour P f hh ha).mp h)
  · exact fun h => hz ((incident_mate P f x z).mp ((incident_colour P f hh ha).mp h))

include hh in
/-- A fixed incident spoke and the three actual triangles determine the
    parity of two exterior spoke colours by the fine colour between them. -/
theorem domain_parity (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (y₀ : X t) (hi : Incident P f x y₀)
    (hfix : A.colour s t (P.mate x) y₀ = A.colour s t x y₀)
    (a b c d : X t) (ha : ActiveDomain P x z a) (hb : ActiveDomain P x z b)
    (hc : ActiveDomain P x z c) (hd : ActiveDomain P x z d)
    (he : A.colour t t a b = A.colour t t c d) :
    (A.colour s t x a = A.colour s t x b) ↔ (A.colour s t x c = A.colour s t x d) := by
  classical
  obtain ⟨u,hu,hu'⟩ := pair_spoke P hh x z a c ha hc
  obtain ⟨w,hw,hw'⟩ := pair_spoke P hh x z b d hb hd
  have fixed (v : X s) (hv : P.Domain x v) : A.colour s t v y₀ = A.colour s t x y₀ :=
    hv.elim (fun h => h ▸ rfl) (fun h => h ▸ hfix)
  have tri₁ : Triangle A s t t (A.colour s t x y₀) (A.colour t t y₀ a) (A.colour s t x c) :=
    ⟨u,y₀,a,fixed u hu,rfl,hu'⟩
  have tri₂ : Triangle A s t t (A.colour s t x y₀) (A.colour t t y₀ b) (A.colour s t x d) :=
    ⟨w,y₀,b,fixed w hw,rfl,hw'⟩
  have tri₃ : Triangle A s t t (A.colour s t x c) (A.colour t t a b) (A.colour s t x d) :=
    ⟨x,c,d,rfl,he.symm,rfl⟩
  let frame : ULift.{v} (Fin 3) → X t := fun i => if i.down = 0 then y₀ else if i.down = 1 then a else b
  let spoke : ULift.{v} (Fin 3) → A.Colour s t := fun i => if i.down = 0 then A.colour s t x y₀ else
    if i.down = 1 then A.colour s t x c else A.colour s t x d
  have diag (v e : X t) : Triangle A s t t (A.colour s t x e) (A.colour t t v v) (A.colour s t x e) :=
    ⟨x,e,e,rfl,((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm),rfl⟩
  have all (i j : ULift.{v} (Fin 3)) : Triangle A s t t (spoke i) (A.colour t t (frame i) (frame j)) (spoke j) := by
    obtain ⟨i⟩ := i; obtain ⟨j⟩ := j
    have cover (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases cover i with rfl|rfl|rfl <;> rcases cover j with rfl|rfl|rfl
    · simpa [frame,spoke] using diag y₀ y₀
    · simpa [frame,spoke] using tri₁
    · simpa [frame,spoke] using tri₂
    · simpa [frame,spoke,← A.colour_converse] using tri₁.swap23
    · simpa [frame,spoke] using diag a c
    · simpa [frame,spoke] using tri₃
    · simpa [frame,spoke,← A.colour_converse] using tri₂.swap23
    · simpa [frame,spoke,← A.colour_converse] using tri₃.swap23
    · simpa [frame,spoke] using diag b d
  obtain ⟨v,hv⟩ := extend_mixed_spokes hn hom frame spoke all
  have h0 := hv ⟨0⟩
  have h1 := hv ⟨1⟩
  have h2 := hv ⟨2⟩
  simp [frame,spoke] at h0 h1 h2
  have hivi := (incident_colour P f hh h0).mpr hi
  have heq : P.owner x = P.owner v := hi.trans hivi.symm
  rw [← h1,← h2]
  rcases (P.owner_eq_iff _ _).mp heq with he' | he'
  · rw [he']
  · rw [he',pair_parity_mate P hh x]

end Exterior


section Nonhard
variable [Finite S] [DecidableEq S] [∀ a b, Finite (A.Colour a b)]
variable (hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hom hno in
/-- A unique real point of any exterior spoke colour would define another
    equivariant map to the same actual owner sort, violating uniqueness. -/
theorem exterior_other (floor : TopCuts.AboveFloor A s P.setoid)
    (x : X s) (a : X t) (ha : ¬ Incident P f x a) :
    ∃ b : X t, A.colour s t x b = A.colour s t x a ∧ b ≠ a := by
  by_contra h
  have fix : Hom.Fixed (sortAction A s) (RootedMaps.cutAction P.setoid (packet_invariant P)) x (f a) := by
    intro g hg
    change g.forward s x = x at hg
    have hc := g.preserves s t x a
    rw [hg] at hc
    have he : g.forward t a = a := Classical.byContradiction (fun hne => h ⟨_,hc,hne⟩)
    rw [← f.equivariant]
    exact congrArg f he
  let ht := full_edge_transitive hom
  obtain ⟨k,hk⟩ := (Hom.exists_map_iff_fixed (sort_transitive ht s) x (f a)).mpr fix
  have he := OwnerFrameAlgebraicity.real_map_unique ht (StandardNonhard.obstructionFree hno hom)
    P.setoid (packet_invariant P) floor x k (TopCuts.toCut P.setoid (packet_invariant P))
  apply ha
  change (TopCuts.toCut P.setoid (packet_invariant P)) x = f a
  rw [← he,hk]

include hom hn hno in
/-- In the absence of a switched incident colour, a switched exterior
    colour creates a two-state anchored NAE section. Both state classes
    have at least two points by unary owner-map uniqueness. -/
theorem no_external_switch_of_incident_fixed (floor : TopCuts.AboveFloor A s P.setoid)
    (x : X s) (z : X t) (hz : ¬ Incident P f x z)
    (hfix : ∀ a b, Incident P f a b → A.colour s t (P.mate a) b = A.colour s t a b) :
    A.colour s t (P.mate x) z = A.colour s t x z := by
  classical
  by_contra hact
  let ht := full_edge_transitive hom
  let p := A.colour s t x z
  let q := A.colour s t (P.mate x) z
  have hpq : p ≠ q := Ne.symm hact
  obtain ⟨y₀,hy₀⟩ := f.surjective (TopCuts.quotient_transitive ht P.setoid (packet_invariant P)) z (P.owner x)
  have hi : Incident P f x y₀ := hy₀.symm
  have hi' := hfix x y₀ hi
  let D := ActiveDomain P x z
  let DL (d : A.Colour t t) := ∃ y, D y ∧ A.colour t t y₀ y = d
  let SL (d : A.Colour t t) := ∃ a b, D a ∧ D b ∧ A.colour t t a b = d ∧ A.colour s t x a = A.colour s t x b
  let bit (a : X t) := if A.colour s t x a = p then false else true
  have dl (a : X t) : DL (A.colour t t y₀ a) ↔ D a := by
    constructor
    · rintro ⟨b,hb,hc⟩
      exact (domain_invariant P f ht x z y₀ hi hc).mp hb
    · exact fun h => ⟨a,h,rfl⟩
  have sl (a b : X t) (ha : D a) (hb : D b) : SL (A.colour t t a b) ↔ A.colour s t x a = A.colour s t x b := by
    constructor
    · rintro ⟨c,d,hc,hd,he,h⟩
      exact (domain_parity P f ht x z hn hom y₀ hi hi' c d a b hc hd ha hb he).mp h
    · exact fun h => ⟨a,b,ha,hb,rfl,h⟩
  have bits (a b : X t) (ha : D a) (hb : D b) : bit a = bit b ↔ A.colour s t x a = A.colour s t x b := by
    change A.colour s t x a = p ∨ A.colour s t x a = q at ha
    change A.colour s t x b = p ∨ A.colour s t x b = q at hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [bit,ha,hb,hpq,Ne.symm hpq]
  have onto (b : Bool) : ∃ a, DL (A.colour t t y₀ a) ∧ bit a = b := by
    cases b
    · exact ⟨z,(dl z).mpr (Or.inl rfl),by simp [bit,p]⟩
    · obtain ⟨g,_,hg⟩ := ht s t (P.mate x,y₀) (x,y₀) hi'
      have hx : g.forward s (P.mate x) = x := congrArg Prod.fst hg
      have he : A.colour s t x (g.forward t z) = q := by
        rw [← hx,g.preserves]
      refine ⟨g.forward t z,(dl _).mpr (Or.inr he),?_⟩
      simp [bit,he,Ne.symm hpq]
  let B : BinarySections.Section A t := {
    anchor := y₀
    domainList := DL
    sameList := SL
    bit := bit
    onto := onto
    same_iff := fun a b ha hb => (sl a b ((dl a).mp ha) ((dl b).mp hb)).trans (bits a b ((dl a).mp ha) ((dl b).mp hb)).symm
    other := by
      intro a ha
      have hD := (dl a).mp ha
      obtain ⟨b,he,hne⟩ := exterior_other P f hom hno floor x a (domain_exterior P f ht x z hz a hD)
      have hb : D b := by
        change A.colour s t x b = p ∨ A.colour s t x b = q
        rw [he]
        exact hD
      exact ⟨b,(dl b).mpr hb,(bits b a hb hD).mpr he,hne.symm⟩ }
  exact (StandardNonhard.no_nae hno (fun _ => relocates_of_homogeneous hom)) B.obstruction

include hom hn hno in
/-- Along a genuine map to a bottom packet owner, exterior colours never
    switch. Any switched incident colour is a real alias when the other
    bottom fibre has at most two points. -/
theorem external_fixed (floor : TopCuts.AboveFloor A s P.setoid)
    (x : X s) (y : X t) (hxy : ¬ Incident P f x y) :
    A.colour s t (P.mate x) y = A.colour s t x y := by
  classical
  by_cases h : ∃ a b, Incident P f a b ∧ A.colour s t (P.mate a) b ≠ A.colour s t a b
  · obtain ⟨a,b,hi,ha⟩ := h
    exact external_fixed_of_incident P f (full_edge_transitive hom)
      (StandardNonhard.no_nae hno (fun _ => relocates_of_homogeneous hom)) a b hi ha x y hxy
  · exact no_external_switch_of_incident_fixed P f hom hn hno floor x y hxy
      (fun a b hi => Classical.byContradiction (fun hn => h ⟨a,b,hi,hn⟩))

end Nonhard


section Native
open ActualCutForest NativeBottomFamily
variable [Finite S] [DecidableEq S] [∀ a b, Finite (A.Colour a b)]
variable (hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

/-- A realized fine colour whose two endpoint projections are bijective. -/
def RealAlias (c : A.Colour s t) : Prop :=
  (∀ y : X t, ∃! x : X s, A.colour s t x y = c) ∧
  (∀ x : X s, ∃! y : X t, A.colour s t x y = c)

include hom hn hno in
/-- For the actual bottom coordinates, a change within one bottom fibre
    can affect a colour only on the common-owner graph, and then that
    colour is a bijective real alias. No phase assumption is made. -/
theorem native_bottom_phase (Ds : Data A s) (Dt : Data A t)
    (hs : Infinite (X s)) (ht : Infinite (X t))
    (k : CutIndex.Map (Dt.index ht) (Ds.index hs)) (hk : Function.Injective k)
    (x x' : X s) (y : X t) (hx : Ds.cut.r x x') :
    A.colour s t x' y = A.colour s t x y ∨
      (Quotient.mk Ds.cut x = k (Quotient.mk Dt.cut y) ∧ RealAlias (A.colour s t x y)) := by
  classical
  rcases Ds.bottom hs with htwo | ⟨he,_⟩
  · let htrans := full_edge_transitive hom
    let B := Packet.ofCut htwo Ds.invariant htrans x
    have hb (a b : X s) : B.Domain a b ↔ Ds.cut.r a b := Packet.ofCut_domain_iff htwo Ds.invariant htrans x a b
    rcases (hb x x').mpr hx with h | h
    · exact Or.inl (h ▸ rfl)
    · subst x'
      by_cases hfix : A.colour s t (B.mate x) y = A.colour s t x y
      · exact Or.inl hfix
      · right
        let q := TopCuts.toCut Ds.cut Ds.invariant
        let q' := TopCuts.toCut B.setoid (packet_invariant B)
        have qk (a b : X s) (he : q a = q b) : q' a = q' b :=
          (B.owner_eq_iff a b).mpr ((hb a b).mpr (Quotient.exact he))
        let Q := Hom.factor q q' (TopCuts.toCut_surjective Ds.cut Ds.invariant) qk
        have Qeq (a : X s) : Q (Quotient.mk Ds.cut a) = B.owner a := Hom.factor_apply q q' _ qk a
        have Qinj : Function.Injective Q := by
          intro a b he
          obtain ⟨u,rfl⟩ := Quotient.mk_surjective a
          obtain ⟨v,rfl⟩ := Quotient.mk_surjective b
          rw [Qeq u,Qeq v] at he
          exact Quotient.sound ((hb u v).mp ((B.owner_eq_iff u v).mp he))
        let f : OwnerMap (t := t) B := Q.comp (k.comp (TopCuts.toCut Dt.cut Dt.invariant))
        have hi (a : X s) (b : X t) : Incident B f a b ↔ Quotient.mk Ds.cut a = k (Quotient.mk Dt.cut b) := by
          unfold Incident
          change B.owner a = Q (k (Quotient.mk Dt.cut b)) ↔ _
          rw [← Qeq a]
          exact ⟨fun h => Qinj h,congrArg Q⟩
        have floor : TopCuts.AboveFloor A s B.setoid := by
          intro E hE hm a b he
          exact (hb a b).mpr (Ds.floor E hE hm a b he)
        have hinc : Incident B f x y := by
          by_contra he
          exact hfix (external_fixed B f hom hn hno floor x y he)
        have small (a b c : X t) (hab : f a = f b) (hac : f a = f c) : a = b ∨ a = c ∨ b = c := by
          have hb' : Dt.cut.r a b := Quotient.exact (hk (Qinj hab))
          have hc' : Dt.cut.r a c := Quotient.exact (hk (Qinj hac))
          rcases Dt.bottom ht with hTwo | ⟨he,_⟩
          · obtain ⟨u,_,_,cover⟩ := hTwo a
            rcases cover b hb' with h | h
            · exact Or.inl h.symm
            · rcases cover c hc' with h' | h'
              · exact Or.inr (Or.inl h'.symm)
              · exact Or.inr (Or.inr (h.trans h'.symm))
          · exact Or.inl ((he a b).mp hb')
        exact ⟨(hi x y).mp hinc,incident_unique_left B f htrans x y hinc hfix,
          incident_unique_right B f htrans x y hinc hfix small⟩
  · exact Or.inl ((he x x').mp hx ▸ rfl)


omit [Finite S] [DecidableEq S] [∀ a b, Finite (A.Colour a b)] in
/-- The bijective real relation is independent of the direction of reading
    the two endpoints. -/
theorem alias_converse_iff (x : X s) (y : X t) :
    RealAlias (A.colour t s y x) ↔ RealAlias (A.colour s t x y) := by
  have he (a : X s) (b : X t) : A.colour t s b a = A.colour t s y x ↔ A.colour s t a b = A.colour s t x y := by
    constructor <;> intro h
    · rw [A.colour_converse t s b a,A.colour_converse t s y x,h]
    · rw [A.colour_converse s t a b,A.colour_converse s t x y,h]
  unfold RealAlias
  constructor
  · rintro ⟨hl,hr⟩
    refine ⟨fun b => ?_,fun a => ?_⟩
    · obtain ⟨a,ha,hu⟩ := hr b
      exact ⟨a,(he a b).mp ha,fun c hc => hu c ((he c b).mpr hc)⟩
    · obtain ⟨b,hb,hu⟩ := hl a
      exact ⟨b,(he a b).mp hb,fun c hc => hu c ((he a c).mpr hc)⟩
  · rintro ⟨hl,hr⟩
    refine ⟨fun a => ?_,fun b => ?_⟩
    · obtain ⟨b,hb,hu⟩ := hr a
      exact ⟨b,(he a b).mpr hb,fun c hc => hu c ((he a c).mp hc)⟩
    · obtain ⟨a,ha,hu⟩ := hl b
      exact ⟨a,(he a b).mpr ha,fun c hc => hu c ((he c b).mp hc)⟩

include hom hn hno in
/-- At isomorphic actual bottom owners, every non-alias fine colour is
    inactive in both real phases. For an alias, its exact real endpoint
    determines the other; no representative is silently forgotten. -/
theorem common_bottom_inactive (Ds : Data A s) (Dt : Data A t)
    (hs : Infinite (X s)) (ht : Infinite (X t))
    (hkind : (Ds.index hs).kind = (Dt.index ht).kind)
    (x : X s) (y : X t) (ha : ¬ RealAlias (A.colour s t x y)) :
    (∀ x', Ds.cut.r x x' → A.colour s t x' y = A.colour s t x y) ∧
    (∀ y', Dt.cut.r y y' → A.colour s t x y' = A.colour s t x y) := by
  classical
  obtain ⟨hk,hl⟩ := (CutIndex.kind_eq_iff (Ds.index hs) (Dt.index ht)).mp hkind
  let k := hk.some
  let l := hl.some
  let e := CutIndex.cutEquiv_of_maps (full_edge_transitive hom) (StandardNonhard.obstructionFree hno hom) k l
  let d := CutIndex.cutEquiv_of_maps (full_edge_transitive hom) (StandardNonhard.obstructionFree hno hom) l k
  have ki : Function.Injective k := e.equiv.injective
  have li : Function.Injective l := d.equiv.injective
  constructor
  · intro a h
    exact (native_bottom_phase hom hn hno Ds Dt hs ht l li x a y h).resolve_right (fun h => ha h.2)
  · intro b h
    have he := (native_bottom_phase hom hn hno Dt Ds ht hs k ki y b x h).resolve_right
      (fun h => ha ((alias_converse_iff x y).mp h.2))
    rw [A.colour_converse t s b x,A.colour_converse t s y x,he]

end Native

end NspFormalization.OwnerBundlePhase
