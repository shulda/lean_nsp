import NspFormalization.PrimitiveRecurrent
import NspFormalization.RecurrentMenuGeometry

namespace NspFormalization.RankRecurrent
open CutGeometry TopCuts RankTransversal RankOrdered AgeExtensionSchedule TransversalAge
open TransversalRecurrence PrimitiveForks Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}
variable {E H : Setoid (X s)}

/-- Recurrence of all actual fine diversity colours at a rank. -/
def Recurrent (E H : Setoid (X s)) : Prop :=
  ∀ p : A.Colour s s, RankColour E H p → Returns (fun a b : X s => A.colour s s a b = p)

section Native
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (h : Adjacent (A := A) E H) (o : X s)
include hn hh hno h o

/-- The primitive recurrent classification transfers through the exact
    separated age, in the chosen actual upper class. -/
theorem signed_triangle_in_class (floor : AboveFloor A s E) (hr : Recurrent (A := A) E H)
    {p q r t : A.Colour s s} (hp : RankColour E H p)
    (hq : q = p ∨ q = A.converse s s p) (hrr : r = p ∨ r = A.converse s s p)
    (ht : t = p ∨ t = A.converse s s p) :
    Triangle (palette h.upper o) () () () q r t := by
  obtain ⟨M,hAge,hcount,hinf,hhM,hnM,hnoM,hprim,hreal,hreturn⟩ :=
    exists_rank_transversal hn hh hno h o floor
  let P := RankOrderReadout.self M
  let : Countable (M.Point ()) := hcount
  let : Infinite (M.Point ()) := hinf
  let : ∀ a b : Unit, Finite (M.palette.Colour a b) := fun _ _ => inferInstanceAs (Finite (A.Colour s s))
  let : ∀ a b : Unit, Finite (P.Colour a b) := fun _ _ => inferInstanceAs (Finite (A.Colour s s))
  have hnP : ∀ I : Unit → Type v, TriangleNormal P I := StandardSortFactors.self_normal hnM
  have hhP : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms P I := StandardSortFactors.self_homogeneous hhM
  have hnoP : ¬ NPHard (StandardNetwork.encoding P) (StandardNetwork.problem P) :=
    StandardSortFactors.self_nonhard (Infinite.natEmbedding (M.Point ()) 0) hnoM
  have hpP : Primitive P := hprim
  have hrP : PrimitiveRecurrent.WhollyRecurrent P := by
    intro c hc hne
    have hrc := (hreal c hne).mpr hc
    exact (hreturn c hrc).mp (hr c hrc)
  have ho : SelfSquares.Occurs (A := P) (s := ()) p := (hreal p (rank_ne_id hp)).mp hp
  obtain ⟨a,b,c,hab,hbc,hac⟩ := PrimitiveRecurrent.signed_triangle hnP hhP hnoP hpP hrP ho hq hrr ht
  obtain ⟨x,y,z,hxy,hyz,hxz,_⟩ := lift_triple hAge a b c
  exact ⟨x,y,z,hxy.trans hab,hyz.trans hbc,hxz.trans hac⟩

/-- All signed triangles are actual ambient triangles. -/
theorem signed_triangle (floor : AboveFloor A s E) (hr : Recurrent (A := A) E H)
    {p q r t : A.Colour s s} (hp : RankColour E H p)
    (hq : q = p ∨ q = A.converse s s p) (hrr : r = p ∨ r = A.converse s s p)
    (ht : t = p ∨ t = A.converse s s p) : Triangle A s s s q r t := by
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := signed_triangle_in_class hn hh hno h o floor hr hp hq hrr ht
  exact ⟨x.val,y.val,z.val,hxy,hyz,hxz⟩

/-- Real monochromatic transitive and cyclic directed triangles. -/
theorem mono_and_cyclic (floor : AboveFloor A s E) (hr : Recurrent (A := A) E H)
    {p : A.Colour s s} (hp : RankColour E H p) :
    Triangle A s s s p p p ∧ Triangle A s s s p p (A.converse s s p) :=
  ⟨signed_triangle hn hh hno h o floor hr hp (Or.inl rfl) (Or.inl rfl) (Or.inl rfl),
    signed_triangle hn hh hno h o floor hr hp (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)⟩

/-- The exact cyclic-rank premise in the exterior menu argument. -/
theorem cyclic_rank (floor : AboveFloor A s E) (hr : Recurrent (A := A) E H) :
    RecurrentMenuGeometry.CyclicRank (A := A) E H :=
  fun p hp => (mono_and_cyclic hn hh hno h o floor hr (p := p) hp).2

/-- Every finite signed complete diagram lifts to actual representatives
    of distinct predecessor owners in the selected upper class. -/
theorem realize_tournament (floor : AboveFloor A s E) (hr : Recurrent (A := A) E H)
    {p : A.Colour s s} (hp : RankColour E H p) {I : Type v} [Finite I]
    (d : I → I → A.Colour s s) (hdiag : ∀ i, d i i = A.identity s)
    (hconv : ∀ i j, d j i = A.converse s s (d i j))
    (hs : ∀ i j, i ≠ j → d i j = p ∨ d i j = A.converse s s p) :
    ∃ f : I → Point h.upper o, (∀ i j, E.r (f i).val (f j).val → i = j) ∧
      ∀ i j, A.colour s s (f i).val (f j).val = d i j := by
  classical
  obtain ⟨M,hAge,hcount,hinf,hhM,hnM,hnoM,hprim,hreal,hreturn⟩ :=
    exists_rank_transversal hn hh hno h o floor
  let P := RankOrderReadout.self M
  let : Countable (M.Point ()) := hcount
  let : Infinite (M.Point ()) := hinf
  let : ∀ a b : Unit, Finite (M.palette.Colour a b) := fun _ _ => inferInstanceAs (Finite (A.Colour s s))
  let : ∀ a b : Unit, Finite (P.Colour a b) := fun _ _ => inferInstanceAs (Finite (A.Colour s s))
  have hnP : ∀ J : Unit → Type v, TriangleNormal P J := StandardSortFactors.self_normal hnM
  have hhP : ∀ J : Unit → Type v, ExtendsFiniteIsomorphisms P J := StandardSortFactors.self_homogeneous hhM
  have hnoP : ¬ NPHard (StandardNetwork.encoding P) (StandardNetwork.problem P) :=
    StandardSortFactors.self_nonhard (Infinite.natEmbedding (M.Point ()) 0) hnoM
  have hpP : Primitive P := hprim
  have hrP : PrimitiveRecurrent.WhollyRecurrent P := by
    intro c hc hne
    have hrc := (hreal c hne).mpr hc
    exact (hreturn c hrc).mp (hr c hrc)
  have ho : SelfSquares.Occurs (A := P) (s := ()) p := (hreal p (rank_ne_id hp)).mp hp
  obtain ⟨f,hf,hcol⟩ := PrimitiveRecurrent.realize_tournament hnP hhP hnoP hpP hrP ho (rank_ne_id hp) d hdiag hconv hs
  let : Fintype I := Fintype.ofFinite I
  let U : Finset (M.Point ()) := Finset.univ.image f
  obtain ⟨g,hg,hsep⟩ := lift_finite hAge U
  let u (i : I) : {x : M.Point () // x ∈ U} := ⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  refine ⟨fun i => g (u i),?_,fun i j => (hg (u i) (u j)).trans (hcol i j)⟩
  intro i j he
  exact hf (congrArg Subtype.val (hsep (u i) (u j) he))

/-- Every rank above the matching floor is either recurrent or admits the
    exact ordered certificate; the cases are disjoint by its acyclicity. -/
theorem rank_cases (floor : AboveFloor A s E) :
    Recurrent (A := A) E H ∨ Nonempty (RankOrdered.Data h o) := by
  classical
  by_cases ha : ∃ p : A.Colour s s, RankColour E H p ∧ ¬ Returns (fun a b : X s => A.colour s s a b = p)
  · obtain ⟨p,hp,ha⟩ := ha
    exact Or.inr (ordered_rank hn hh hno h o floor p hp ha)
  · exact Or.inl (fun p hp => by by_contra hc; exact ha ⟨p,hp,hc⟩)

end Native

section Menu
open RankMenuGeometry
variable [Finite S] [DecidableEq S] [∀ a b, Finite (A.Colour a b)] [∀ a, Countable (X a)] [Infinite (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {F T R : Setoid (X s)} (h : Adjacent (A := A) E F) (k : Adjacent (A := A) T R)
variable (hFT : Refines F T) (floor : AboveFloor A s E)
include hn hh hno k hFT floor

/-- Full exterior menu at a lower ordered rank, in both higher-rank
    alternatives, with the cyclic premise discharged by rank transfer. -/
theorem full_menu {u v' y : X s} (Dlow : RankOrdered.Data h u)
    (huv : F.r u v') (huy : R.r u y) (hout : ¬ T.r u y)
    {r : A.Colour s s} (hrank : RankColour E F r) :
    Menu (A.colour s s u y) (A.colour s s v' y) r := by
  classical
  by_cases ha : ∃ t : A.Colour s s, RankColour T R t ∧ ¬ Returns (fun a b : X s => A.colour s s a b = t)
  · obtain ⟨t,ht,ha⟩ := ha
    exact StandardMenuReduction.ordered_full r hn hh hno floor k hFT Dlow ht ha huv huy hout hrank
  · have hr : Recurrent (A := A) T R := fun t ht => by by_contra hc; exact ha ⟨t,ht,hc⟩
    have floorT : AboveFloor A s T := fun G hG hGtwo a b hab => hFT _ _ (h.refines _ _ (floor G hG hGtwo _ _ hab))
    exact RecurrentMenuGeometry.recurrent_full hn hh hno k hFT floor
      (cyclic_rank hn hh hno k u floorT hr) Dlow huv huy hout hrank

end Menu
end NspFormalization.RankRecurrent
