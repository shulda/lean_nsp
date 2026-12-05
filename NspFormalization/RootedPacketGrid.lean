import NspFormalization.SelfSquares
import NspFormalization.RootedCopy
import NspFormalization.RootedComponents

namespace NspFormalization.RootedPacketGrid
open CutGeometry RootedSquares RootedGrid DirectedWalks BinaryExtraction
open CoordinateCharts.Coordinate (HasNAEObstruction)
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {s : S} {J : S → Type v} (g : Assignment J X)
variable (P : PacketSwaps.Packet A s) (hh : (full A).EdgeTransitive)
variable (hno : ¬ HasNAEObstruction A)

/-- The descended cut, with actual owner representatives. -/
noncomputable def ownerCut (E : Setoid (X s)) : Setoid P.Owner where
  r a b := E.r (P.representative a) (P.representative b)
  iseqv := ⟨fun _ => E.iseqv.refl _,fun h => E.iseqv.symm h,fun h k => E.iseqv.trans h k⟩

theorem representative_related (E : Setoid (X s)) (hle : Refines P.setoid E) (x : X s) :
    E.r x (P.representative (P.owner x)) := by
  apply hle
  exact (P.owner_eq_iff _ _).mp ((P.owner_representative _).symm)

theorem ownerCut_iff (E : Setoid (X s)) (hle : Refines P.setoid E) (x y : X s) :
    (ownerCut P E).r (P.owner x) (P.owner y) ↔ E.r x y := by
  have hx := representative_related P E hle x
  have hy := representative_related P E hle y
  exact ⟨fun h => E.iseqv.trans hx (E.iseqv.trans h (E.iseqv.symm hy)),
    fun h => E.iseqv.trans (E.iseqv.symm hx) (E.iseqv.trans h hy)⟩

theorem ownerCut_invariant (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) :
    ColourInvariant (P.qcolour hh hno) (ownerCut P E) := by
  intro a b c d h
  apply hE
  rw [← P.fine_qcolour hh hno,← P.fine_qcolour hh hno,h]

include hh hno in
/-- Distinct owners have exact fine colour, independent of both choices
    of representatives. -/
theorem external_colour {x y x' y' : X s} (hne : P.owner x ≠ P.owner y)
    (hx : P.owner x' = P.owner x) (hy : P.owner y' = P.owner y) :
    A.colour s s x y = A.colour s s x' y' := by
  have hne' : P.owner x' ≠ P.owner y' := by rw [hx,hy]; exact hne
  rw [← P.external_readback hh hno hne,← P.external_readback hh hno hne',hx,hy]

/-- All external fine colours of a cut appear in the single rooted type.
    Equality is automatic; the mate colour is deliberately not required. -/
def GoodOutside (E : Setoid (X s)) (z : X s) : Prop :=
  ∀ a b, E.r a b → P.owner a ≠ P.owner b → ∃ x y : X s,
    SameRoot (A := A) g x z ∧ SameRoot (A := A) g y z ∧ A.colour s s x y = A.colour s s a b

/-- Build the rooted grid from a local injection on the single owner sort.
    No operation on the mixed real frame or the simultaneous quotient is used. -/
theorem goodOutside_of_injection [∀ s t, Finite (A.Colour s t)]
    (hJ : FiniteFamily J) (hn : ∀ I : S → Type v, TriangleNormal A I)
    {f : Operation (fun _ : Unit => P.Owner) 2} (hf : ListPreserving (P.ownerPalette hh hno) f)
    (hi : Function.Injective (f ())) (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (hle : Refines P.setoid E) (o : X s) :
    ∃ z, E.r o z ∧ GoodOutside g P E z := by
  classical
  let B := P.ownerPalette hh hno
  let F := ownerCut P E
  have hF : ColourInvariant (B.colour () ()) F := ownerCut_invariant P hh hno E hE
  let : Finite P.Colour := P.finite_colours
  let C := {p : P.Colour // p ≠ none ∧ SelfSquares.Inside (A := B) (s := ()) F p}
  let : Fintype C := Fintype.ofFinite C
  let e := Fintype.equivFin C
  let r (j : Fin (Fintype.card C)) : P.Colour := (e.symm j).val
  have hr (j : Fin (Fintype.card C)) : r j ≠ none := (e.symm j).property.1
  have hcut (j : Fin (Fintype.card C)) : SelfSquares.Inside (A := B) (s := ()) F (r j) := (e.symm j).property.2
  have htri (j : Fin (Fintype.card C)) : ∃ l : Fin 3 → P.Owner, MonoLine (A := B) (s := ()) (r j) l :=
    SelfSquares.monoLine_three hf hi (SelfSquares.inside_occurs (hcut j))
  let Q := P.coordinate hh hno
  obtain ⟨z,hz,hg⟩ := rooted_coordinate_grid_of_triangles Q g hJ hf hi
    (OwnerQuotient.triangleNormal P hh hno hn) hF (Q.point_align hh) (P.owner o) r hr htri hcut
  refine ⟨z,(ownerCut_iff P E hle o z).mp hz,?_⟩
  intro a b hab hne
  have hcol : P.qcolour hh hno (P.owner a) (P.owner b) ≠ none := by
    intro h; exact hne ((P.qcolour_identity hh hno _ _).mp h)
  let c : C := ⟨P.qcolour hh hno (P.owner a) (P.owner b),hcol,
    P.owner a,P.owner b,(ownerCut_iff P E hle a b).mpr hab,rfl⟩
  obtain ⟨x,y,_,_,hx,hy,hxy⟩ := hg (e c)
  change P.qcolour hh hno (P.owner x) (P.owner y) = r (e c) at hxy
  have hc : r (e c) = P.qcolour hh hno (P.owner a) (P.owner b) := congrArg Subtype.val (e.symm_apply_apply c)
  have he := hxy.trans hc
  have hne' : P.owner x ≠ P.owner y := by
    intro h; exact hcol (he.symm.trans ((P.qcolour_identity hh hno _ _).mpr h))
  refine ⟨x,y,(rootProfile_eq_iff g x z).mp hx,(rootProfile_eq_iff g y z).mp hy,?_⟩
  rw [← P.external_readback hh hno hne',← P.external_readback hh hno hne,he]

/-- Choose a single representative of each packet, retaining the two
    specified endpoints when their owners differ. -/
noncomputable def pinnedSection (x y : X s) (q : P.Owner) : X s := by
  classical
  exact if q = P.owner x then x else if q = P.owner y then y else P.representative q

@[simp] theorem owner_pinnedSection (x y : X s) (q : P.Owner) :
    P.owner (pinnedSection P x y q) = q := by
  classical
  unfold pinnedSection
  split
  · rename_i h; exact h.symm
  · split
    · rename_i h; exact h.symm
    · exact P.owner_representative q

@[simp] theorem pinnedSection_left (x y : X s) : pinnedSection P x y (P.owner x) = x := by
  classical
  simp [pinnedSection]

theorem pinnedSection_right (x y : X s) (h : P.owner x ≠ P.owner y) :
    pinnedSection P x y (P.owner y) = y := by
  classical
  simp [pinnedSection,h.symm]

include hh hno in
/-- Remove steps staying inside a packet, and replace every remaining
    vertex by a fixed representative of its owner. The new walk can be
    shorter; each remaining step retains its exact fine colour. -/
theorem section_walk {R : X s → X s → Prop}
    (hinv : ∀ a b c d, A.colour s s a b = A.colour s s c d → R a b → R c d)
    (rep : P.Owner → X s) (hrep : ∀ q, P.owner (rep q) = q)
    {x y : X s} {n : Nat} (h : Directed R x n y) :
    ∃ m, Directed (fun a b => R a b ∧ rep (P.owner b) = b) (rep (P.owner x)) m (rep (P.owner y)) := by
  induction h with
  | nil x => exact ⟨0,.nil _⟩
  | @cons a b c n hab _ ih =>
    obtain ⟨m,hm⟩ := ih
    by_cases he : P.owner a = P.owner b
    · exact ⟨m,by rw [he]; exact hm⟩
    · refine ⟨m+1,.cons ⟨hinv _ _ _ _ (external_colour P hh hno he (hrep _) (hrep _)) hab,?_⟩ hm⟩
      rw [hrep]

private theorem restrict_walk {R : X s → X s → Prop} {V : X s → Prop}
    (hV : ∀ a b, R a b → V a → V b) {x y : X s} {n : Nat}
    (hw : Directed R x n y) (hx : V x) :
    ∃ hy : V y, Directed (fun a b : {a : X s // V a} => R a.val b.val) ⟨x,hx⟩ n ⟨y,hy⟩ := by
  induction hw with
  | nil x => exact ⟨hx,.nil _⟩
  | @cons x z y n h _ ih =>
    obtain ⟨hy,hw⟩ := ih (hV _ _ h hx)
    exact ⟨hy,.cons h hw⟩

include hh hno in
/-- Copy a walk with distinct endpoint owners into the good rooted type.
    Each owner appears with only one representative, so no mate chord
    is required, even if the original walk revisited a packet. -/
theorem copy_distinct_owners (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hhom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {E : Setoid (X s)} {z : X s} (hg : GoodOutside g P E z)
    {R : X s → X s → Prop} (he : ∀ a b, R a b → E.r a b)
    (hinv : ∀ a b c d, A.colour s s a b = A.colour s s c d → R a b → R c d)
    {x y : Root (A := A) g z} (hne : P.owner x.val ≠ P.owner y.val)
    {n : Nat} (hw : Directed R x.val n y.val) :
    ∃ m, Directed (fun a b : Root (A := A) g z => R a.val b.val) x m y := by
  classical
  let rep := pinnedSection P x.val y.val
  have hrep (q : P.Owner) : P.owner (rep q) = q := owner_pinnedSection P _ _ q
  have hxrep : rep (P.owner x.val) = x.val := pinnedSection_left P _ _
  have hyrep : rep (P.owner y.val) = y.val := pinnedSection_right P _ _ hne
  let R' (a b : X s) := R a b ∧ rep (P.owner b) = b
  obtain ⟨m,hpath⟩ := section_walk P hh hno hinv rep hrep hw
  rw [hxrep,hyrep] at hpath
  let V (a : X s) := E.r x.val a ∧ rep (P.owner a) = a
  obtain ⟨hy,hpath⟩ := restrict_walk (V := V) (R := R')
    (fun a b h ha => ⟨E.iseqv.trans ha.1 (he _ _ h.1),h.2⟩) hpath
    ⟨E.iseqv.refl _,hxrep⟩
  have hav (a b : X s) (ha : V a) (hb : V b) :
      ∃ c d : X s, SameRoot (A := A) g c z ∧ SameRoot (A := A) g d z ∧
        A.colour s s c d = A.colour s s a b := by
    by_cases h : P.owner a = P.owner b
    · have h' : a = b := ha.2.symm.trans ((congrArg rep h).trans hb.2)
      subst b
      exact ⟨z,z,fun _ _ => rfl,fun _ _ => rfl,
        ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)⟩
    · exact hg _ _ (E.iseqv.trans (E.iseqv.symm ha.1) hb.1) h
  have hwalk := hpath.map (R' := fun a b : {a : X s // V a} => R a.val b.val) id (fun _ _ h => h.1)
  exact ⟨m,RootedCopy.copy_walk g hJ hn hhom z hav hinv x.property y.property hwalk⟩

include hh hno in
/-- A colour-invariant cut containing an external pair contains the whole
    packet relation. Transport the edge to an arbitrary point and change
    its first endpoint to its mate, preserving the external colour. -/
theorem packet_refines_of_external (E : Setoid (X s))
    (hE : ColourInvariant (A.colour s s) E) {a b : X s}
    (hab : E.r a b) (hne : P.owner a ≠ P.owner b) : Refines P.setoid E := by
  intro x y he
  rcases he with rfl | he
  · exact E.iseqv.refl _
  · change y = P.mate x at he
    subst y
    have heq : A.colour s s a a = A.colour s s x x :=
      ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)
    obtain ⟨f,_,hf⟩ := hh s s (a,a) (x,x) heq
    have hax : f.forward s a = x := congrArg Prod.fst hf
    let z := f.forward s b
    have hc : A.colour s s x z = A.colour s s a b := by rw [← hax]; exact f.preserves s s _ _
    have hxz : E.r x z := (hE _ _ _ _ hc).mpr hab
    have hd : ¬ P.Domain x z := by
      intro hd
      apply hne
      apply (P.owner_eq_iff _ _).mpr
      apply (P.domain_iff _ _).mpr
      rw [← hc]
      exact (P.domain_iff _ _).mp hd
    have hmz : E.r (P.mate x) z := (hE _ _ _ _ (P.external_left hh hno hd)).mpr hxz
    exact E.iseqv.trans hxz (E.iseqv.symm hmz)

/-- Every point of a good rooted type has an external neighbour in its
    own cut class, if the cut has any external colour. Alignment here
    fixes the real frame, not just a quotient frame. -/
theorem external_neighbour (hJ : FiniteFamily J)
    (hhom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E)
    {z : X s} (hg : GoodOutside g P E z)
    {a b : X s} (hab : E.r a b) (hne : P.owner a ≠ P.owner b)
    (x : Root (A := A) g z) :
    ∃ y : Root (A := A) g z, E.r x.val y.val ∧ P.owner x.val ≠ P.owner y.val := by
  obtain ⟨c,d,hc,hd,hcd⟩ := hg a b hab hne
  have hcx : SameRoot (A := A) g c x.val := fun r j => (hc r j).trans (x.property r j).symm
  obtain ⟨f,hfix,hmove⟩ := (sameRoot_iff_orbit g hJ (fun _ => relocates_of_homogeneous hhom) c x.val).mp hcx
  have hroot : SameRoot (A := A) g (f.forward s d) z := by
    intro r j
    calc
      A.colour r s (g r j) (f.forward s d) = A.colour r s (f.forward r (g r j)) (f.forward s d) := by rw [hfix]
      _ = A.colour r s (g r j) d := f.preserves r s _ _
      _ = A.colour r s (g r j) z := hd r j
  have he : A.colour s s x.val (f.forward s d) = A.colour s s a b := by
    rw [← hmove,f.preserves,hcd]
  refine ⟨⟨f.forward s d,hroot⟩,?_,?_⟩
  · exact (hE _ _ _ _ he).mpr hab
  · intro hn
    apply hne
    apply (P.owner_eq_iff _ _).mpr
    apply (P.domain_iff _ _).mpr
    rw [← he]
    exact (P.domain_iff _ _).mp ((P.owner_eq_iff _ _).mp hn)

open BipartiteComponents AlternatingWalks RootedComponents

include hh hno in
/-- In a component having an external pair, a good-outside rooted type
    is good for the actual bipartite square. For endpoints in the same
    packet, route through a third rooted vertex in a different packet. -/
theorem bipartite_good_of_goodOutside (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hhom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {t : S} (p : A.Colour s t) {z a b : X s}
    (hab : Connected (orbital p) a b) (hne : P.owner a ≠ P.owner b)
    (hg : GoodOutside g P (components (orbital p)) z) :
    GoodAt (orbital p) (rootSetoid (A := A) g s) z := by
  let E := components (orbital p)
  have hE := left_colourInvariant p hh
  have he (a b : X s) (h : Step (orbital p) (orbital p) a b) : E.r a b := by
    obtain ⟨r,ha,hb⟩ := h
    exact Connected.step ha hb
  have hinv (a b c d : X s) (h : A.colour s s a b = A.colour s s c d)
      (e : Step (orbital p) (orbital p) a b) : Step (orbital p) (orbital p) c d := by
    obtain ⟨f,_,hm⟩ := hh s s (a,b) (c,d) h
    obtain ⟨r,ha,hb⟩ := e
    have h₁ : f.forward s a = c := congrArg Prod.fst hm
    have h₂ : f.forward s b = d := congrArg Prod.snd hm
    exact ⟨f.forward t r,by rw [← h₁]; exact orbital_invariant p f _ _ ha,
      by rw [← h₂]; exact orbital_invariant p f _ _ hb⟩
  have copy (x y : Root (A := A) g z) (hne : P.owner x.val ≠ P.owner y.val)
      (hw : E.r x.val y.val) : RootConnected (orbital p) (rootSetoid (A := A) g s) x.val y.val := by
    obtain ⟨n,w⟩ := hw
    obtain ⟨m,w'⟩ := copy_distinct_owners g P hh hno hJ hn hhom hg he hinv hne w.toDirected
    exact ⟨m,w'.map Subtype.val (fun a b e =>
      ⟨fun r j => (a.property r j).trans (b.property r j).symm,e⟩)⟩
  intro x y hx hy gx gy
  let x' : Root (A := A) g z := ⟨x,hx⟩
  let y' : Root (A := A) g z := ⟨y,hy⟩
  have hxy : E.r x y := gx.symm.trans gy
  by_cases h : P.owner x ≠ P.owner y
  · exact copy x' y' h hxy
  · have heq : P.owner x = P.owner y := Classical.not_not.mp h
    obtain ⟨w,hxw,hxw'⟩ := external_neighbour g P hJ hhom hE hg hab hne x'
    have hwy : P.owner w.val ≠ P.owner y := by
      rw [← heq]
      exact hxw'.symm
    exact (copy x' w hxw' hxw).trans (copy w y' hwy (E.iseqv.trans (E.iseqv.symm hxw) hxy))

include hh hno in
/-- The actual rooted component theorem on both sides of a mixed orbital
    when the left sort has two-point packets and its owner sort has a
    local list-preserving injection. No assumption on the right sort,
    canonical selection, or equality of fine self squares is needed. -/
theorem rooted_bridge [∀ s t, Finite (A.Colour s t)]
    (hJ : FiniteFamily J) (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hhom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {f : Operation (fun _ : Unit => P.Owner) 2} (hf : ListPreserving (P.ownerPalette hh hno) f)
    (hi : Function.Injective (f ())) {t : S} {p : A.Colour s t} {a : X s} {b : X t}
    (hab : orbital p a b) :
    (∀ x y : Root (A := A) g a,
      Connected (fun (x : Root (A := A) g a) (y : Root (A := A) g b) => orbital p x.val y.val) x y ↔
        Connected (orbital p) x.val y.val) ∧
    (∀ x y : Root (A := A) g b,
      Connected (fun (x : Root (A := A) g b) (y : Root (A := A) g a) => orbital p y.val x.val) x y ↔
        Connected (BipartiteComponents.flip (orbital p)) x.val y.val) := by
  classical
  apply actual_bridge g hJ hn hhom hab
  intro o ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩
  let E := components (orbital p)
  have hE : ColourInvariant (A.colour s s) E := left_colourInvariant p hh
  have hext : ∃ v, E.r o v ∧ P.owner o ≠ P.owner v := by
    by_contra h
    have hsame (v : X s) (hv : E.r o v) : P.Domain o v := by
      apply (P.owner_eq_iff _ _).mp
      by_contra hne
      exact h ⟨v,hv,hne⟩
    rcases hsame x hx with hx' | hx' <;> rcases hsame y hy with hy' | hy' <;> rcases hsame z hz with hz' | hz' <;>
      first | exact hxy (hx'.trans hy'.symm) | exact hxz (hx'.trans hz'.symm) | exact hyz (hy'.trans hz'.symm)
  obtain ⟨v,hv,hne⟩ := hext
  have hle := packet_refines_of_external P hh hno E hE hv hne
  obtain ⟨r,hr,hg⟩ := goodOutside_of_injection g P hh hno hJ hn hf hi E hE hle o
  exact ⟨r,hr,bipartite_good_of_goodOutside g P hh hno hJ hn hhom p hv hne hg⟩

end NspFormalization.RootedPacketGrid
