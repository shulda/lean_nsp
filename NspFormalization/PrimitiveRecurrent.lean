import NspFormalization.PrimitiveDefectCones

namespace NspFormalization.PrimitiveRecurrent
open PrimitiveForks PrimitiveDefectConeBase SelfSquares DirectedWalks RootedSquares Cslib.Complexity
universe v
variable {D : Type v} {A : Palette.{0,v,0} Unit (fun _ => D)}

/-- Every realized diversity colour has a positive closed directed walk. -/
def WhollyRecurrent (A : Palette Unit (fun _ => D)) : Prop :=
  ∀ p : A.Colour () (), Occurs (A := A) (s := ()) p → p ≠ A.identity () → ∃ x : D, closure p x x

def Cycle (p : A.Colour () ()) : Prop := ∃ a b c : D, Edge p a b ∧ Edge p b c ∧ Edge p c a

theorem cycle_of_mono_defect {p : A.Colour () ()} (h : ¬ Deficient p) : Cycle p := by
  classical
  by_contra hc
  exact h (fun a b c he => hc ⟨a,b,c,he⟩)

section Native
variable [Countable D] [Infinite D] [∀ s t, Finite (A.Colour s t)]
variable (hn : ∀ I : Unit → Type v, TriangleNormal A I)
variable (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hp : Primitive A)
include hn hh hno hp

/-- DEFECT: no realized colour can omit a directed monochromatic triangle
    in a primitive wholly recurrent nonhard template. -/
theorem cyclic (hr : WhollyRecurrent A) {p : A.Colour () ()} (ho : Occurs p) : Cycle p := by
  apply cycle_of_mono_defect
  intro hd
  obtain ⟨q,hq⟩ := maximal_exists hn hh hno hp ⟨p,ho,hd⟩
  let a := Infinite.natEmbedding D 0
  have hret := hr q hq.1 (deficient_ne_id hq.2.1 a)
  have hc := PrimitiveDefectCones.connected hn hh hno hp hq hret
  exact PrimitiveDefectSigns.no_defect_of_cones hh hno hp (mono hn hh hno hp q hq.1) hc hq.2.1

/-- Both kinds of actual triangles give all eight sign patterns. -/
theorem signed_triangle (hr : WhollyRecurrent A) {p q r s : A.Colour () ()} (ho : Occurs p)
    (hq : q = p ∨ q = A.converse () () p) (hrr : r = p ∨ r = A.converse () () p)
    (hs : s = p ∨ s = A.converse () () p) : Triangle A () () () q r s := by
  obtain ⟨a,b,c,hab,hbc,hac⟩ := mono hn hh hno hp p ho
  obtain ⟨x,y,z,hxy,hyz,hzx⟩ := cyclic hn hh hno hp hr ho
  have rev {u v : D} (h : Edge p u v) : Edge (A.converse () () p) v u :=
    (A.colour_converse () () u v).trans (congrArg (A.converse () ()) h)
  rcases hq with rfl|rfl <;> rcases hrr with rfl|rfl <;> rcases hs with rfl|rfl
  · exact ⟨a,b,c,hab,hbc,hac⟩
  · exact ⟨x,y,z,hxy,hyz,rev hzx⟩
  · exact ⟨a,c,b,hac,rev hbc,hab⟩
  · exact ⟨b,c,a,hbc,rev hac,rev hab⟩
  · exact ⟨b,a,c,rev hab,hac,hbc⟩
  · exact ⟨c,a,b,rev hac,hab,rev hbc⟩
  · exact ⟨z,y,x,rev hyz,rev hxy,hzx⟩
  · exact ⟨c,b,a,rev hbc,rev hab,rev hac⟩

/-- Every finite complete colouring by one diversity colour and its
    converse is realized, with exact identity and converse. In particular
    every finite tournament in an asymmetric colour occurs. -/
theorem realize_tournament (hr : WhollyRecurrent A) {p : A.Colour () ()} (ho : Occurs p)
    (hne : p ≠ A.identity ()) {I : Type v} [Finite I] (d : I → I → A.Colour () ())
    (hdiag : ∀ i, d i i = A.identity ()) (hconv : ∀ i j, d j i = A.converse () () (d i j))
    (hs : ∀ i j, i ≠ j → d i j = p ∨ d i j = A.converse () () p) :
    ∃ f : I → D, Function.Injective f ∧ ∀ i j, col A (f i) (f j) = d i j := by
  classical
  have pairs (i j : I) : ∃ x y, col A x y = d i j := by
    by_cases h : i = j
    · subst j
      let a := Infinite.natEmbedding D 0
      exact ⟨a,a,((A.identity_iff _ _ _).mpr rfl).trans (hdiag i).symm⟩
    · rcases hs i j h with h | h
      · rw [h]; exact ho
      · rw [h]; exact converse_occurs ho
  have tr (i j k : I) : Triangle A () () () (d i j) (d j k) (d i k) := by
    by_cases hij : i = j
    · subst j
      obtain ⟨x,y,hxy⟩ := pairs i k
      exact ⟨x,x,y,((A.identity_iff _ _ _).mpr rfl).trans (hdiag _).symm,hxy,hxy⟩
    by_cases hjk : j = k
    · subst k
      obtain ⟨x,y,hxy⟩ := pairs i j
      exact ⟨x,y,y,hxy,((A.identity_iff _ _ _).mpr rfl).trans (hdiag _).symm,hxy⟩
    by_cases hik : i = k
    · subst k
      obtain ⟨x,y,hxy⟩ := pairs i j
      exact ⟨x,y,x,hxy,(A.colour_converse () () x y).trans ((congrArg (A.converse () ()) hxy).trans (hconv i j).symm),
        ((A.identity_iff _ _ _).mpr rfl).trans (hdiag _).symm⟩
    exact signed_triangle hn hh hno hp hr ho (hs i j hij) (hs j k hjk) (hs i k hik)
  let J : Unit → Type v := fun _ => I
  let lab : Labels A J := fun _ _ i j => d i j
  have hadm : Admissible A lab := ⟨by rintro ⟨⟩ i; exact hdiag i,
    by rintro ⟨⟩ ⟨⟩ i j; exact hconv i j,by rintro ⟨⟩ ⟨⟩ ⟨⟩ i j k; exact tr i j k⟩
  have hsep : Separates A lab := by
    rintro ⟨⟩ i j
    refine ⟨fun he => ?_,fun e => e ▸ hdiag i⟩
    by_contra hn'
    rcases hs i j hn' with h|h
    · exact hne (h.symm.trans he)
    · obtain ⟨x,y,hxy⟩ := converse_occurs ho
      have heq : x = y := (A.identity_iff _ _ _).mp (hxy.trans (h.symm.trans he))
      have hc : col A y x = p := (A.colour_converse () () x y).trans ((congrArg (A.converse () ()) hxy).trans (converse_involutive ho))
      exact hne (hc.symm.trans ((A.identity_iff _ _ _).mpr heq.symm))
  let : Fintype I := Fintype.ofFinite I
  have hJ : FiniteFamily J := ⟨Finset.univ.toList.map (fun i : I => ⟨(),i⟩),by rintro ⟨⟨⟩,i⟩; simp⟩
  obtain ⟨f,hf⟩ := hn J lab hJ hadm hsep
  refine ⟨f (),?_,fun i j => hf () () i j⟩
  intro i j he
  exact (hsep () i j).mp ((hf () () i j).symm.trans ((A.identity_iff _ _ _).mpr he))

/-- A directed monochromatic triangle copies over every finite actual
    frame to a rooted type in which the colour is realized. -/
theorem rooted_cycle (hr : WhollyRecurrent A)
    {J : Unit → Type v} (g : Assignment J (fun _ => D)) (hJ : FiniteFamily J) (o : D)
    {p : A.Colour () ()} (hocc : Occurs (A := RootedInduced.palette (A := A) (s := ()) g o) (s := ()) p) :
    Cycle (A := RootedInduced.palette (A := A) (s := ()) g o) p := by
  let R := Root (A := A) (s := ()) g o
  obtain ⟨u,v,huv⟩ := hocc
  obtain ⟨x,y,z,hxy,hyz,hzx⟩ := cyclic hn hh hno hp hr ⟨u.val,v.val,huv⟩
  let Av (x y : D) := ∃ a b : R, col A a.val b.val = col A x y
  have edge {a b : D} (h : col A a b = p) : Av a b := ⟨u,v,huv.trans h.symm⟩
  have reverse {a b : D} (h : Av a b) : Av b a := by
    obtain ⟨a',b',h⟩ := h
    exact ⟨b',a',(A.colour_converse () () a'.val b'.val).trans ((congrArg (A.converse () ()) h).trans (A.colour_converse () () a b).symm)⟩
  have diagonal (a : D) : Av a a := ⟨u,u,((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff () a a).mpr rfl).symm)⟩
  let f (i : ULift.{v} (Fin 3)) : D := if i.down = 0 then x else if i.down = 1 then y else z
  have hav (i j : ULift.{v} (Fin 3)) : Av (f i) (f j) := by
    have hi : i.down = 0 ∨ i.down = 1 ∨ i.down = 2 := by omega
    have hj : j.down = 0 ∨ j.down = 1 ∨ j.down = 2 := by omega
    rcases hi with hi|hi|hi <;> rcases hj with hj|hj|hj <;> simp [f,hi,hj] <;> first
      | exact diagonal _
      | exact edge hxy
      | exact edge hyz
      | exact edge hzx
      | exact reverse (edge hxy)
      | exact reverse (edge hyz)
      | exact reverse (edge hzx)
  obtain ⟨t,ht,ht'⟩ := RootedCopy.copy_single g hJ hn hh f o (by
    intro i j
    obtain ⟨a,b,h⟩ := hav i j
    exact ⟨a.val,b.val,a.property,b.property,h⟩)
  exact ⟨⟨t ⟨0⟩,ht' ⟨0⟩⟩,⟨t ⟨1⟩,ht' ⟨1⟩⟩,⟨t ⟨2⟩,ht' ⟨2⟩⟩,
    (ht ⟨0⟩ ⟨1⟩).trans hxy,(ht ⟨1⟩ ⟨2⟩).trans hyz,(ht ⟨2⟩ ⟨0⟩).trans hzx⟩

/-- Each realized diversity colour on any actual rooted type is strongly
    connected, with no cycle-completion or quotient-normality premise. -/
theorem rooted_strongly (hr : WhollyRecurrent A)
    {J : Unit → Type v} (g : Assignment J (fun _ => D)) (hJ : FiniteFamily J) (o : D)
    {p : A.Colour () ()} (hne : p ≠ A.identity ())
    (hocc : Occurs (A := RootedInduced.palette (A := A) (s := ()) g o) (s := ()) p) :
    StronglyConnected (fun x y : Root (A := A) (s := ()) g o => Edge p x.val y.val) := by
  let B := RootedInduced.palette (A := A) (s := ()) g o
  obtain ⟨a,b,c,hab,hbc,hca⟩ := rooted_cycle hn hh hno hp hr g hJ o hocc
  have ret : ∃ a : Root (A := A) (s := ()) g o, closure (A := B) p a a :=
    ⟨a,3,by omega,.cons hab (.cons hbc (.cons hca (.nil _)))⟩
  exact strongly_of_return (A := B) (RootedInduced.homogeneous (s := ()) g o hJ hh)
    (RootedInduced.primitive (s := ()) g o hJ hn hh hno hp) hne ret

end Native
end NspFormalization.PrimitiveRecurrent
