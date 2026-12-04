import NspFormalization.CutGeometry
import NspFormalization.UnpinnedCompactness

namespace NspFormalization.CoordinateCharts
open BinaryExtraction RelativeOperations CutGeometry ArityReduction
universe u v w y k
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {α : Type y} {B : Palette Unit (fun _ => α)} {s : S}

/-- An actual quotient coordinate of a real sort. The last condition says
    that its pair colours are actual orbitals of the induced real action,
    not merely a coarsening of those orbitals. -/
structure Coordinate (A : Palette S X) (s : S) (B : Palette Unit (fun _ => α)) where
  value : X s → α
  onto : Function.Surjective value
  read : A.Colour s s → B.Colour () ()
  reads : ∀ x y, B.colour () () (value x) (value y) = read (A.colour s s x y)
  lift_edges : ∀ a b c d : α, B.colour () () a b = B.colour () () c d →
    ∃ x y z w : X s, value x = a ∧ value y = b ∧ value z = c ∧ value w = d ∧
      A.colour s s x y = A.colour s s z w

namespace Coordinate
variable (Q : Coordinate A s B)

noncomputable def rep (a : α) : X s := Classical.choose (Q.onto a)
@[simp] theorem value_rep (a : α) : Q.value (Q.rep a) = a := Classical.choose_spec (Q.onto a)

noncomputable def induced {n : Nat} (f : Operation X n) : Operation (fun _ : Unit => α) n :=
  fun _ x => Q.value (f s (fun r => Q.rep (x r)))

/-- List preservation implies that the operation descends to the quotient. -/
theorem induced_eq {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (x : Power X n s) :
    Q.induced f () (fun r => Q.value (x r)) = Q.value (f s x) := by
  let z : Power X n s := fun r => Q.rep (Q.value (x r))
  obtain ⟨r,hr⟩ := hf (⟨s,z⟩,⟨s,x⟩)
  apply (B.identity_iff () _ _).mp
  change B.colour () () (Q.value (f s z)) (Q.value (f s x)) = B.identity ()
  rw [Q.reads,show A.colour s s (f s z) (f s x) = A.colour s s (z r) (x r) from hr,← Q.reads]
  exact (B.identity_iff () _ _).mpr (Q.value_rep _)

def fullChart : Chart X Unit (fun _ => α) where
  sort _ := s
  domain _ _ := True
  value _ x := Q.value x.val
  onto _ a := by obtain ⟨x,hx⟩ := Q.onto a; exact ⟨⟨x,trivial⟩,hx⟩

def fullRead (_ _ : Unit) : A.Colour s s → B.Colour () () := Q.read

theorem full_reads : Q.fullChart.Reads B (fun t u => by cases t; cases u; exact Q.read) := by
  intro t u x y
  cases t; cases u
  exact Q.reads x.val y.val

theorem full_agrees {n : Nat} {f : Operation X n} (hf : ListPreserving A f) :
    ∀ p, Q.fullChart.Agrees p f (Q.induced f) := by
  rintro ⟨t,x⟩; cases t
  exact ⟨trivial,(Q.induced_eq hf (fun r => (x r).val)).symm⟩

theorem induced_preserves {n : Nat} {f : Operation X n} (hf : ListPreserving A f) : ListPreserving B (Q.induced f) :=
  Q.fullChart.local_preserves (unrestrictedClone A) B _ Q.full_reads
    (Q.fullChart.local_of_global (unrestrictedClone A) hf (Q.full_agrees hf))

/-- An actual real automorphism induces an automorphism of the coordinate. -/
noncomputable def actionMap (a : Relabelling A) (x : α) : α := Q.value (a.forward s (Q.rep x))

theorem actionMap_eq (a : Relabelling A) (x : X s) :
    Q.actionMap a (Q.value x) = Q.value (a.forward s x) := by
  apply (B.identity_iff () _ _).mp
  change B.colour () () (Q.value (a.forward s (Q.rep (Q.value x)))) (Q.value (a.forward s x)) = B.identity ()
  rw [Q.reads,a.preserves,← Q.reads]
  exact (B.identity_iff () _ _).mpr (Q.value_rep _)

theorem actionMap_preserves (a : Relabelling A) (x y : α) :
    B.colour () () (Q.actionMap a x) (Q.actionMap a y) = B.colour () () x y := by
  unfold actionMap
  rw [Q.reads,a.preserves,← Q.reads,Q.value_rep,Q.value_rep]

noncomputable def actionEquiv (a : Relabelling A) : α ≃ α := Equiv.ofBijective (Q.actionMap a) (by
  constructor
  · intro x y he
    exact (B.identity_iff () _ _).mp ((Q.actionMap_preserves a x y).symm.trans ((B.identity_iff () _ _).mpr he))
  · intro y
    refine ⟨Q.value (a.backward s (Q.rep y)),?_⟩
    rw [Q.actionMap_eq,a.forward_backward,Q.value_rep])

noncomputable def singleRelabelling (e : α ≃ α)
    (he : ∀ x y, B.colour () () (e x) (e y) = B.colour () () x y) : Relabelling B where
  forward _ := e
  backward _ := e.symm
  backward_forward _ := e.symm_apply_apply
  forward_backward _ := e.apply_symm_apply
  preserves t u x y := by cases t; cases u; exact he x y

noncomputable def inducedAction (a : Relabelling A) : Relabelling B :=
  singleRelabelling (Q.actionEquiv a) (Q.actionMap_preserves a)

theorem full_lifts (a : Relabelling A) : Q.fullChart.Lifts a (Q.inducedAction a) := by
  refine ⟨fun _ _ => True.intro, ?_⟩
  intro t x; cases t
  exact (Q.actionMap_eq a x.val).symm

theorem action_align (hh : (full A).EdgeTransitive) (a b c d : α)
    (he : B.colour () () a b = B.colour () () c d) :
    ∃ g : Relabelling A, Q.actionMap g a = c ∧ Q.actionMap g b = d := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,hcol⟩ := Q.lift_edges a b c d he
  obtain ⟨g,_,hg⟩ := hh s s (x,y) (z,w) hcol
  have h₁ : g.forward s x = z := congrArg Prod.fst hg
  have h₂ : g.forward s y = w := congrArg Prod.snd hg
  exact ⟨g,by rw [← hx,Q.actionMap_eq,h₁,hz],by rw [← hy,Q.actionMap_eq,h₂,hw]⟩

theorem full_edge_transitive (hh : (full A).EdgeTransitive) :
    (Q.fullChart.binaryContext (unrestrictedClone A) B _ Q.full_reads).EdgeTransitive := by
  intro t u e d he
  cases t; cases u
  obtain ⟨g,hg₁,hg₂⟩ := Q.action_align hh e.1 e.2 d.1 d.2 he
  exact ⟨Q.inducedAction g,⟨g,trivial,Q.full_lifts g⟩,Prod.ext hg₁ hg₂⟩

include Q in
theorem pair_align (hh : (full A).EdgeTransitive) : PairAlign (B.colour () ()) := by
  intro a b c d he
  obtain ⟨g,h₁,h₂⟩ := Q.action_align hh a b c d he
  exact ⟨Q.actionEquiv g,h₁,h₂,Q.actionMap_preserves g⟩

include Q in
theorem point_align (hh : (full A).EdgeTransitive) : PointAlign (B.colour () ()) :=
  PointAlign.of_pair (Q.pair_align hh) (fun _a _b => ((B.identity_iff () _ _).mpr rfl).trans ((B.identity_iff () _ _).mpr rfl).symm)

end Coordinate

/-- Restrict the single-sort palette to a class, keeping the colour type
    (which is permitted to contain unused colours). -/
def classPalette (B : Palette Unit (fun _ => α)) (E : Setoid α) (o : α) : Palette Unit (fun _ => CutClass E o) where
  Colour t u := B.Colour t u
  colour t u x y := B.colour t u x.val y.val
  identity := B.identity
  identity_iff t _x _y := (B.identity_iff t _ _).trans Subtype.val_inj
  converse := B.converse
  colour_converse t u x y := B.colour_converse t u x.val y.val

namespace Coordinate
variable (Q : Coordinate A s B) (E : Setoid α) (o : α)

def classChart : Chart X Unit (fun _ => CutClass E o) where
  sort _ := s
  domain _ x := E.r o (Q.value x)
  value _ x := ⟨Q.value x.val,x.property⟩
  onto _ a := by
    obtain ⟨x,hx⟩ := Q.onto a.val
    exact ⟨⟨x,hx ▸ a.property⟩,Subtype.ext hx⟩

theorem class_reads : (Q.classChart E o).Reads (classPalette B E o) (fun t u => by cases t; cases u; exact Q.read) := by
  intro t u x y; cases t; cases u
  exact Q.reads x.val y.val

/-- The selected class is invariant over a real representative of its root. -/
theorem class_frameInvariant (hE : ColourInvariant (B.colour () ()) E) (p : X s) (hp : Q.value p = o) :
    (Q.classChart E o).FrameDomainInvariant (A := A) (pairAssignment (p,p)) := by
  intro a ha t x hx
  cases t
  have hpin : a.forward s p = p := ha s ⟨.inl ⟨rfl⟩⟩
  have he : Q.actionMap a o = o := by rw [← hp,Q.actionMap_eq,hpin]
  change E.r o (Q.value (a.forward s x))
  rw [← Q.actionMap_eq a x,← he]
  exact (hE _ _ _ _ (Q.actionMap_preserves a o (Q.value x))).mpr hx

/-- An automorphism mapping one pair of class points to another preserves
    the entire class, even if it moves the chosen real representative. -/
theorem stable_of_maps (hE : ColourInvariant (B.colour () ()) E) (e : α ≃ α)
    (he : ∀ x y, B.colour () () (e x) (e y) = B.colour () () x y)
    (x : CutClass E o) (hx : E.r o (e x.val)) : ∀ y, E.r o y ↔ E.r o (e y) := by
  intro y
  have h : E.r x.val y ↔ E.r (e x.val) (e y) := (hE _ _ _ _ (he _ _)).symm
  constructor
  · intro hy
    exact E.iseqv.trans hx (h.mp (E.iseqv.trans (E.iseqv.symm x.property) hy))
  · intro hy
    exact E.iseqv.trans x.property (h.mpr (E.iseqv.trans (E.iseqv.symm hx) hy))

noncomputable def classEquiv (e : α ≃ α) (hs : ∀ y, E.r o y ↔ E.r o (e y)) : CutClass E o ≃ CutClass E o where
  toFun x := ⟨e x.val,(hs _).mp x.property⟩
  invFun x := ⟨e.symm x.val,(hs _).mpr (by rw [e.apply_symm_apply]; exact x.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)

theorem class_edge_transitive (hE : ColourInvariant (B.colour () ()) E) (hh : (full A).EdgeTransitive) :
    ((Q.classChart E o).binaryContext (unrestrictedClone A) (classPalette B E o) _ (Q.class_reads E o)).EdgeTransitive := by
  intro t u e d he
  cases t; cases u
  obtain ⟨a,ha,hb⟩ := Q.action_align hh e.1.val e.2.val d.1.val d.2.val he
  let g := Q.actionEquiv a
  have hx : E.r o (g e.1.val) := by change E.r o (Q.actionMap a e.1.val); rw [ha]; exact d.1.property
  let hs := stable_of_maps E o hE g (Q.actionMap_preserves a) e.1 hx
  let k := classEquiv E o g hs
  let b : Relabelling (classPalette B E o) := singleRelabelling k (fun x y => Q.actionMap_preserves a x.val y.val)
  have lift : (Q.classChart E o).Lifts a b := by
    refine ⟨?_, ?_⟩
    · intro t x; cases t
      change E.r o (Q.value (a.forward s x.val))
      rw [← Q.actionMap_eq a x.val]
      exact (hs _).mp x.property
    · intro t x; cases t
      apply Subtype.ext
      exact (Q.actionMap_eq a x.val).symm
  refine ⟨b,⟨a,trivial,lift⟩,Prod.ext ?_ ?_⟩ <;> apply Subtype.ext
  · exact ha
  · exact hb

end Coordinate
end NspFormalization.CoordinateCharts
