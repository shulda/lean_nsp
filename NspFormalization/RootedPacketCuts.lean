import NspFormalization.RootedCuts
import NspFormalization.RootedPacketGrid
import NspFormalization.PacketSquares
import NspFormalization.CutChain

namespace NspFormalization.RootedPacketCuts
open CutGeometry RootedSquares RootedTransport RootedCuts DirectedWalks BinaryExtraction
open PacketSwaps
open CoordinateCharts.Coordinate (HasNAEObstruction)
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {J : S → Type v} (g : Assignment J X) {s : S}
variable (P : Packet A s)

/-- The mate orbital generates precisely the bottom packet relation. -/
theorem generated_mate (x y : X s) : (generated P.m).r x y ↔ P.Domain x y := by
  constructor
  · exact generated_least P.m P.setoid (fun a b h => Or.inr ((P.reads a b).mp h)) x y
  · rintro (rfl | h)
    · exact (generated P.m).iseqv.refl _
    · exact generated_edge ((P.reads x y).mpr h)

omit P in
theorem generated_identity (x y : X s) : (generated (A.identity s)).r x y ↔ x = y := by
  let E : Setoid (X s) := ⟨Eq,⟨fun _ => rfl,Eq.symm,Eq.trans⟩⟩
  exact ⟨generated_least (A.identity s) E (fun a b h => (A.identity_iff s a b).mp h) x y,
    fun h => h ▸ (generated (A.identity s)).iseqv.refl x⟩

private theorem adjacent_invariant (p : A.Colour s s) (a b c d : X s)
    (h : A.colour s s a b = A.colour s s c d) (he : Adjacent p a b) : Adjacent p c d := by
  rcases he with he | he
  · exact Or.inl (h.symm.trans he)
  · apply Or.inr
    change A.colour s s b a = p at he
    change A.colour s s d c = p
    rw [A.colour_converse s s c d,← h,← A.colour_converse s s a b,he]

/-- Transport the actual quotient of an equivalence on one real rooted
    type to a good external grid. Distinct owners are joined there by
    copying an owner-section path; points in one packet are identified
    by square constancy. This does not require the mate colour in the grid. -/
theorem identifies_external_generated
    (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ HasNAEObstruction A)
    {p : A.Colour s s} {o : X s} (K : Setoid (Root (A := A) g o))
    (hsq : ∀ x y : X s, LeftSquare p x y ↔ RightSquare p x y)
    (hsub : ∀ x y : X s, Orbital p x y → LeftSquare p x y)
    (hpacket : ∀ x y : X s, P.Domain x y → LeftSquare p x y)
    (he : ∃ a b : Root (A := A) g o, Orbital p a.val b.val)
    (hk : ∀ a b : Root (A := A) g o, Orbital p a.val b.val → K.r a b)
    (good : ∃ z, (generated p).r o z ∧ RootedPacketGrid.GoodOutside g P (generated p) z) :
    ∀ x y : Root (A := A) g o, (generated p).r x.val y.val → K.r x y := by
  classical
  let f : Root (A := A) g o → Quotient K := Quotient.mk K
  have hf : SquareConstant g p f := constant_of_edges g p hJ hn hh f he (fun a b e => Quotient.sound (hk a b e))
  obtain ⟨z,⟨n,hw⟩,hg⟩ := good
  obtain ⟨h,hs,hlift,_⟩ := along g p hJ hn hh hsq hw f hf
  intro x y hxy
  obtain ⟨x',wx,hx⟩ := hlift x
  obtain ⟨y',wy,hy⟩ := hlift y
  let E := generated p
  have hxy' : E.r x'.val y'.val := E.iseqv.trans (E.iseqv.symm ⟨n,wx⟩) (E.iseqv.trans hxy ⟨n,wy⟩)
  apply Quotient.exact
  refine hx.trans (Eq.trans ?_ hy.symm)
  by_cases hne : P.owner x'.val = P.owner y'.val
  · exact hs x' y' (hpacket _ _ ((P.owner_eq_iff _ _).mp hne))
  · obtain ⟨m,ww⟩ := hxy'
    obtain ⟨k,w'⟩ := RootedPacketGrid.copy_distinct_owners g P (full_edge_transitive hh) hno hJ hn hh hg
      (fun a b e => ⟨1,.edge e⟩) (adjacent_invariant p) hne ww
    exact constant_along g p hsub h hs w'

/-- Rooted equivalences on an actual packeted sort are cut restrictions.
    Only the canonical injection on this single owner sort is used. -/
theorem rooted_cut [∀ s t, Finite (A.Colour s t)]
    (hJ : FiniteFamily J) (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hobs : CutChain.ObstructionFree A)
    {f : Operation (fun _ : Unit => P.Owner) 2}
    (hf : ListPreserving (P.ownerPalette (full_edge_transitive hh) hobs.noNAE) f)
    (hc : Canonical (P.ownerPalette (full_edge_transitive hh) hobs.noNAE) f)
    (hi : Function.Injective (f ()))
    {o : X s} (K : Setoid (Root (A := A) g o)) (hK : RootInvariant g K) :
    ∃ E : Setoid (X s), ColourInvariant (A.colour s s) E ∧
      ∀ x y : Root (A := A) g o, K.r x y ↔ E.r x.val y.val := by
  classical
  let he := full_edge_transitive hh
  let hno := hobs.noNAE
  have ha := RootedCuts.pair_align (s := s) hh
  have hp := BinarySections.pointAlign_of_homogeneous hh s
  have ho : PairAlign (P.qcolour he hno) := by
    intro a b c d h
    obtain ⟨e,ea,eb,heq⟩ := (P.coordinate he hno).pair_align he a b c d h
    exact ⟨e,ea,eb,heq⟩
  have chain (p q : A.Colour s s) : Refines (generated p) (generated q) ∨ Refines (generated q) (generated p) :=
    CutChain.comparable hobs (generated p) (generated q) (generated_invariant ha p) (generated_invariant ha q) hp
  apply classify g ha K chain
  rintro p ⟨a,b,hab,heab⟩
  have hcol := colour_invariant_of_rootInvariant g hJ hh hK
  have hk (x y : Root (A := A) g o) (h : Orbital p x.val y.val) : K.r x y :=
    (hcol a b x y (heab.trans h.symm)).mp hab
  by_cases hid : p = A.identity s
  · intro x y hxy
    rw [hid] at hxy
    have e : x = y := Subtype.ext ((generated_identity (A := A) x.val y.val).mp hxy)
    rw [e]
  by_cases hm : p = P.m
  · intro x y hxy
    rw [hm] at hxy
    rcases (generated_mate P x.val y.val).mp hxy with h | h
    · have e : x = y := Subtype.ext h.symm
      rw [e]
    · exact hk x y (((P.reads _ _).mpr h).trans hm.symm)
  let q : P.External := ⟨p,hid,hm⟩
  have hocc : SelfSquares.Occurs (A := A) q.val := ⟨a.val,b.val,heab⟩
  have hsq : ∀ x y : X s, LeftSquare p x y ↔ RightSquare p x y := by
    intro x y
    change SelfSquares.OutSquare (A := A) q.val x y ↔ SelfSquares.InSquare (A := A) q.val x y
    rw [PacketSquares.external_squares_equal P he hno hf hc hi ho hocc]
  have hsub : ∀ x y : X s, Orbital p x y → LeftSquare p x y :=
    fun x y h => PacketSquares.external_out_contains P he hno hf hi ho (p := q) h
  have hpacket : ∀ x y : X s, P.Domain x y → LeftSquare p x y :=
    PacketSquares.packet_le_out P he hno hp hocc
  have hle : Refines P.setoid (generated p) := fun x y h => square_le_generated p x y (hpacket x y h)
  have good := RootedPacketGrid.goodOutside_of_injection g P he hno hJ hn hf hi (generated p)
    (generated_invariant ha p) hle o
  exact identifies_external_generated g P hJ hn hh hno K hsq hsub hpacket ⟨a,b,heab⟩ hk good

end NspFormalization.RootedPacketCuts
