import NspFormalization.OneSidedSpokes
import NspFormalization.MixedSpokeSquares
import NspFormalization.RootedCopy

namespace NspFormalization.HiddenSpokeRepresentatives
open BinaryExtraction CutGeometry RootedSquares OrderPlacement OwnerQuotient CoordinateCharts
universe u v w y
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {s t : S} {E : Setoid (X s)}
variable {L : Type v} [Finite L]

/-- Alignment of two real representatives with identical projected pair
    records over a finite real frame. -/
def Aligns (A : Palette S X) (E : Setoid (X s)) : Prop :=
  ∀ (I : S → Type v) (g : Assignment I X), FiniteFamily I → ∀ x y : X s,
    (∀ r i, OneSidedSpokes.Lift E (A.colour s r x (g r i)) (A.colour s r y (g r i))) →
    ∃ a : Relabelling A, (∀ r i, a.forward r (g r i) = g r i) ∧ E.r (a.forward s x) y

private theorem finite_only (t : S) (L : Type v) [Finite L] : FiniteFamily (Only t L) := by
  classical
  let : Fintype L := Fintype.ofFinite L
  apply only_finite (I := fun _ : Unit => L)
  exact ⟨(Finset.univ : Finset L).toList.map (fun i => ⟨(),i⟩),by rintro ⟨⟨⟩,i⟩; simp⟩

variable (hE : ColourInvariant (A.colour s s) E)
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)

include hE hn hh in
/-- If all distinct pairs of a finite real tuple occur in the inward
    repeated square of one spoke, a real representative with that constant
    spoke can be attached. Alignment returns it to the prescribed cut value. -/
theorem representative {p q : A.Colour s t} (o : X s) (g : L → X t)
    (hpq : OneSidedSpokes.Lift E p q)
    (hrecord : ∀ i, OneSidedSpokes.Lift E q (A.colour s t o (g i)))
    (hpair : ∀ i j, i ≠ j → ∃ a b : X t, ∃ z : X s,
      A.colour t t a b = A.colour t t (g i) (g j) ∧
      A.colour s t z a = p ∧ A.colour s t z b = p)
    (halign : Aligns A E) : ∃ z : X s, E.r o z ∧ ∀ i, A.colour s t z (g i) = p := by
  classical
  have ht := full_edge_transitive (A := A) hh
  obtain ⟨b,hb⟩ := OneSidedSpokes.serial ht (OneSidedSpokes.realized hpq).1 o
  let frame := unaryAssignment o
  have same (x : X t) (hx : A.colour s t o x = p) : SameRoot (A := A) frame x b := by
    rintro r ⟨⟨hr⟩⟩
    subst r
    exact hx.trans hb.symm
  have read {x : X t} (hx : SameRoot (A := A) frame x b) : A.colour s t o x = p :=
    (hx s ⟨⟨rfl⟩⟩).trans hb
  have hav (i j : L) : ∃ x y : X t, SameRoot (A := A) frame x b ∧
      SameRoot (A := A) frame y b ∧ A.colour t t x y = A.colour t t (g i) (g j) := by
    by_cases hij : i = j
    · subst j
      exact ⟨b,b,same b hb,same b hb,
        ((A.identity_iff t _ _).mpr rfl).trans (((A.identity_iff t _ _).mpr rfl).symm)⟩
    · obtain ⟨x,y,z,hxy,hzx,hzy⟩ := hpair i j hij
      obtain ⟨a,_,ha⟩ := ht s t (z,x) (o,b) (hzx.trans hb.symm)
      have hz : a.forward s z = o := congrArg Prod.fst ha
      refine ⟨a.forward t x,a.forward t y,same _ ?_,same _ ?_,(a.preserves t t x y).trans hxy⟩
      · rw [← hz,a.preserves,hzx]
      · rw [← hz,a.preserves,hzy]
  obtain ⟨k,hk,hroot⟩ := RootedCopy.copy_single frame (refSlot_finite s) hn hh g b hav
  obtain ⟨a,ha⟩ := relocates_of_homogeneous hh (finite_only t L) (onlyAssignment k)
    (onlyAssignment g) (only_preserves k g hk)
  let z := a.forward s o
  have hsp (i : L) : A.colour s t z (g i) = p := by
    have hi : a.forward t (k i) = g i := ha t (slot L i)
    change A.colour s t (a.forward s o) (g i) = p
    rw [← hi,a.preserves]
    exact read (hroot i)
  have hrec (r : S) (i : Only t L r) : OneSidedSpokes.Lift E
      (A.colour s r z (onlyAssignment g r i)) (A.colour s r o (onlyAssignment g r i)) := by
    rcases i with ⟨i,⟨⟨hr⟩⟩⟩
    subst r
    change OneSidedSpokes.Lift E (A.colour s t z (g i)) (A.colour s t o (g i))
    rw [hsp]
    exact OneSidedSpokes.trans hE ht hpq (hrecord i)
  obtain ⟨c,hc,he⟩ := halign (Only t L) (onlyAssignment g) (finite_only t L) z o hrec
  refine ⟨c.forward s z,E.iseqv.symm he,fun i => ?_⟩
  have hfix : c.forward t (g i) = g i := hc t (slot L i)
  rw [← hfix,c.preserves,hsp]

variable {f : Operation X 2} {C : A.Colour s s → Prop} {D : A.Colour t t → Prop}
variable (hf : ListPreserving A f) (hs : MixedSpokeSquares.Copies f C)
  (ht : MixedSpokeSquares.Copies f D)

include hf hs ht in
/-- Every distinct pair of real points of one projected spoke record
    belongs to the inward repeated square of a dominant lift, provided its
    colour is external at the target. -/
theorem inward_coverage {q p : A.Colour s t} (hc : Canonical A f)
    (hmax : ∀ r, OneSidedSpokes.Lift E q r → MixedSpokeSquares.Dominates C D p r)
    (o : X s) (x y : X t) (hx : OneSidedSpokes.Lift E q (A.colour s t o x))
    (hy : OneSidedSpokes.Lift E q (A.colour s t o y)) (hext : D (A.colour t t x y)) :
    MixedSpokeSquares.In D p p (A.colour t t x y) := by
  have hxy : MixedSpokeSquares.In D (A.colour s t o x) (A.colour s t o y)
      (A.colour t t x y) := ⟨hext,x,y,o,rfl,rfl,rfl⟩
  rcases MixedSpokeSquares.selects_one hf hc (OneSidedSpokes.realized hx).2
    (OneSidedSpokes.realized hy).2 with h | h
  · exact (hmax _ hx).inn _ ((MixedSpokeSquares.absorbs_left hf hs ht h).inn _ hxy)
  · exact (hmax _ hy).inn _ ((MixedSpokeSquares.absorbs_right hf hs ht h).inn _ hxy)

include hE hn hh hf hs ht in
/-- Choose a dominant actual lift and a representative of the named cut
    value with this constant spoke to a finite tuple of distinct bottom
    owners, not just to some isomorphic copy of that tuple. -/
theorem dominant_representative [Finite (A.Colour s t)] (hc : Canonical A f)
    {q : A.Colour s t} (hq : OneSidedSpokes.Occurs q) (o : X s) (g : L → X t)
    (hrecord : ∀ i, OneSidedSpokes.Lift E q (A.colour s t o (g i)))
    (hext : ∀ i j, g i ≠ g j → D (A.colour t t (g i) (g j)))
    (halign : Aligns A E) : ∃ p : A.Colour s t, OneSidedSpokes.Lift E p q ∧
      (∀ r, OneSidedSpokes.Lift E q r → MixedSpokeSquares.Dominates C D p r) ∧
      ∃ z : X s, E.r o z ∧ ∀ i, A.colour s t z (g i) = p := by
  obtain ⟨l,hl⟩ := OneSidedSpokes.finite_lifts E q
  have hqmem : q ∈ l := (hl q).mpr (OneSidedSpokes.refl hq)
  have hne : l ≠ [] := fun h => by rw [h] at hqmem; exact List.not_mem_nil hqmem
  obtain ⟨p,hp,hmax⟩ := MixedSpokeSquares.list_dominant hf hs ht hc l hne
    (fun r hr => (OneSidedSpokes.realized ((hl r).mp hr)).2)
  have hpq := OneSidedSpokes.symm ((hl p).mp hp)
  have hm : ∀ r, OneSidedSpokes.Lift E q r → MixedSpokeSquares.Dominates C D p r :=
    fun r hr => hmax r ((hl r).mpr hr)
  refine ⟨p,hpq,hm,representative hE hn hh o g hpq hrecord ?_ halign⟩
  intro i j _
  by_cases he : g i = g j
  · obtain ⟨a,b,hab⟩ := (OneSidedSpokes.realized hpq).1
    exact ⟨b,b,a,by rw [he,(A.identity_iff t _ _).mpr rfl,(A.identity_iff t _ _).mpr rfl],hab,hab⟩
  · exact (inward_coverage hf hs ht hc hm o (g i) (g j) (hrecord i) (hrecord j) (hext i j he)).2

include hE hn hh in
/-- The native coordinate version uses only bottom-owner injection, and
    allows coincident entries in the finite real tuple. -/
theorem coordinate_representative [Finite (A.Colour s t)]
    {α β : Type y} {B : Palette Unit (fun _ => α)} {B' : Palette Unit (fun _ => β)}
    (Q : Coordinate A s B) (R : Coordinate A t B')
    (hf : ListPreserving A f) (hc : Canonical A f)
    (hi : Function.Injective (Q.induced f ())) (hj : Function.Injective (R.induced f ()))
    {q : A.Colour s t} (hq : OneSidedSpokes.Occurs q) (o : X s) (g : L → X t)
    (hrecord : ∀ i, OneSidedSpokes.Lift E q (A.colour s t o (g i)))
    (hext : ∀ i j, g i ≠ g j → R.value (g i) ≠ R.value (g j))
    (halign : Aligns A E) : ∃ p : A.Colour s t, OneSidedSpokes.Lift E p q ∧
      (∀ r, OneSidedSpokes.Lift E q r → MixedSpokeSquares.Dominates
        (fun c => Q.read c ≠ B.identity ()) (fun c => R.read c ≠ B'.identity ()) p r) ∧
      ∃ z : X s, E.r o z ∧ ∀ i, A.colour s t z (g i) = p := by
  apply dominant_representative hE hn hh hf (MixedSpokeSquares.coordinate_copies Q hf hi)
    (MixedSpokeSquares.coordinate_copies R hf hj) hc hq o g hrecord _ halign
  intro i j hne
  rw [← R.reads]
  exact fun h => hext i j hne ((B'.identity_iff () _ _).mp h)

end NspFormalization.HiddenSpokeRepresentatives
