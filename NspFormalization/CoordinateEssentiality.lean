import NspFormalization.CoordinateCharts
import NspFormalization.BooleanCode

namespace NspFormalization.CoordinateCharts
open BinaryExtraction RelativeOperations CutGeometry ArityReduction
universe u v w y
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {α : Type y} {B : Palette Unit (fun _ => α)} {s : S}

namespace Coordinate
variable (Q : Coordinate A s B) (E : Setoid α) (o : α)

/-- A colour-invariant cut is preserved by every list polymorphism. -/
theorem preserves_cut (hE : ColourInvariant (B.colour () ()) E) {n : Nat}
    {f : Operation (fun _ : Unit => α) n} (hf : ListPreserving B f)
    (x y : Fin n → α) (hxy : ∀ r, E.r (x r) (y r)) : E.r (f () x) (f () y) := by
  obtain ⟨r,hr⟩ := hf (⟨(),x⟩,⟨(),y⟩)
  exact (hE _ _ _ _ hr).mpr (hxy r)

theorem induced_fixes_root {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (p : X s) (hp : Q.value p = o) (hpin : Pins (pairAssignment.{u,v,v} (p,p)) f) :
    Q.induced f () (fun _ => o) = o := by
  have he : f s (fun _ => p) = p := hpin s ⟨.inl ⟨rfl⟩⟩
  rw [← hp]
  exact (Q.induced_eq hf (fun _ => p)).trans (congrArg Q.value he)

theorem class_closed {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (hE : ColourInvariant (B.colour () ()) E) (p : X s) (hp : Q.value p = o)
    (hpin : Pins (pairAssignment.{u,v,v} (p,p)) f) (xs : Fin n → CutClass E o) :
    E.r o (Q.induced f () (fun r => (xs r).val)) := by
  have h := preserves_cut E hE (Q.induced_preserves hf) (fun _ => o) (fun r => (xs r).val)
    (fun r => (xs r).property)
  rwa [Q.induced_fixes_root o hf p hp hpin] at h

noncomputable def classInduced {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (hE : ColourInvariant (B.colour () ()) E) (p : X s) (hp : Q.value p = o)
    (hpin : Pins (pairAssignment.{u,v,v} (p,p)) f) : Operation (fun _ : Unit => CutClass E o) n :=
  fun _ xs => ⟨Q.induced f () (fun r => (xs r).val),Q.class_closed E o hf hE p hp hpin xs⟩

theorem class_agrees {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (hE : ColourInvariant (B.colour () ()) E) (p : X s) (hp : Q.value p = o)
    (hpin : Pins (pairAssignment.{u,v,v} (p,p)) f) :
    ∀ q, (Q.classChart E o).Agrees q f (Q.classInduced E o hf hE p hp hpin) := by
  rintro ⟨t,x⟩; cases t
  have he := Q.induced_eq hf (fun r => (x r).val)
  have hd := Q.class_closed E o hf hE p hp hpin (fun r => ⟨Q.value (x r).val,(x r).property⟩)
  change E.r o (Q.induced f () (fun r => Q.value (x r).val)) at hd
  rw [he] at hd
  exact ⟨hd,Subtype.ext he.symm⟩

theorem class_local {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (hE : ColourInvariant (B.colour () ()) E) (p : X s) (hp : Q.value p = o)
    (hpin : Pins (pairAssignment.{u,v,v} (p,p)) f) :
    (Q.classChart E o).Local (unrestrictedClone A) (Q.classInduced E o hf hE p hp hpin) :=
  (Q.classChart E o).local_of_global (unrestrictedClone A) hf (Q.class_agrees E o hf hE p hp hpin)

end Coordinate

/-- An essentially unary list polymorphism reflects equality of its chosen
    argument, because its unary factor preserves disequality. -/
theorem essential_eq_iff {β : Type y} {D : Palette Unit (fun _ => β)} {n : Nat}
    {f : Operation (fun _ : Unit => β) n} (hf : ListPreserving D f) (r : Fin n)
    (hr : ∀ x y, x r = y r → f () x = f () y) (x y : Fin n → β) :
    f () x = f () y ↔ x r = y r := by
  constructor
  · intro h
    have ex : f () x = f () (fun _ => x r) := hr _ _ rfl
    have ey : f () y = f () (fun _ => y r) := hr _ _ rfl
    obtain ⟨i,hi⟩ := hf (⟨(),fun _ => x r⟩,⟨(),fun _ => y r⟩)
    change D.colour () () (f () (fun _ => x r)) (f () (fun _ => y r)) = D.colour () () (x r) (y r) at hi
    exact (D.identity_iff () _ _).mp (hi.symm.trans ((D.identity_iff () _ _).mpr (ex.symm.trans (h.trans ey))))
  · exact hr x y

abbrev RealPair (s : S) := PairSlots.{u,v} s s

def firstEntry (t : Assignment (RealPair.{u,v} s) X) : X s := t s ⟨.inl ⟨rfl⟩⟩
def secondEntry (t : Assignment (RealPair.{u,v} s) X) : X s := t s ⟨.inr ⟨rfl⟩⟩

namespace Coordinate
variable (Q : Coordinate A s B) (E : Setoid α) (o : α)

/-- A real code consists of two representatives in the selected class. -/
def codeDomain (t : Assignment (RealPair.{u,v} s) X) : Prop := E.r o (Q.value (firstEntry t)) ∧ E.r o (Q.value (secondEntry t))

noncomputable def codeBit (t : Assignment (RealPair.{u,v} s) X) : Bool := by
  classical
  exact decide (Q.value (firstEntry t) ≠ Q.value (secondEntry t))

theorem bit_false_iff (t : Assignment (RealPair.{u,v} s) X) : Q.codeBit t = false ↔ Q.value (firstEntry t) = Q.value (secondEntry t) := by
  classical
  simp [codeBit]

theorem bit_true_iff (t : Assignment (RealPair.{u,v} s) X) : Q.codeBit t = true ↔ Q.value (firstEntry t) ≠ Q.value (secondEntry t) := by
  classical
  simp [codeBit]

noncomputable def equalityCode (hdiv : ∃ a b : CutClass E o, a ≠ b) : BooleanCode X (RealPair.{u,v} s) where
  domain := Q.codeDomain E o
  bit := Q.codeBit
  onto b := by
    obtain ⟨a,c,hne⟩ := hdiv
    obtain ⟨x,hx⟩ := Q.onto a.val
    obtain ⟨y,hy⟩ := Q.onto c.val
    have ha : E.r o (Q.value x) := hx ▸ a.property
    have hc : E.r o (Q.value y) := hy ▸ c.property
    cases b
    · refine ⟨pairAssignment (x,x),⟨ha,ha⟩,(Q.bit_false_iff _).mpr rfl⟩
    · refine ⟨pairAssignment (x,y),⟨ha,hc⟩,(Q.bit_true_iff _).mpr ?_⟩
      change Q.value x ≠ Q.value y
      rw [hx,hy]
      exact fun he => hne (Subtype.ext he)

theorem equalityCode_invariant (hE : ColourInvariant (B.colour () ()) E)
    (p : X s) (hp : Q.value p = o) (hdiv : ∃ a b : CutClass E o, a ≠ b) :
    (Q.equalityCode E o hdiv).Invariant A (pairAssignment.{u,v,v} (p,p)) := by
  intro a ha t ht
  have h₁ := Q.class_frameInvariant E o hE p hp a ha () (firstEntry t) ht.1
  have h₂ := Q.class_frameInvariant E o hE p hp a ha () (secondEntry t) ht.2
  refine ⟨⟨h₁,h₂⟩,?_⟩
  have hEq : Q.value (a.forward s (firstEntry t)) = Q.value (a.forward s (secondEntry t)) ↔
      Q.value (firstEntry t) = Q.value (secondEntry t) := by
    rw [← Q.actionMap_eq a (firstEntry t),← Q.actionMap_eq a (secondEntry t)]
    exact ⟨fun h => (Q.actionEquiv a).injective h,congrArg (Q.actionMap a)⟩
  change Q.codeBit (fun k x => a.forward k (t k x)) = Q.codeBit t
  cases h : Q.codeBit t with
  | false => apply (Q.bit_false_iff _).mpr; exact hEq.mpr ((Q.bit_false_iff t).mp h)
  | true => apply (Q.bit_true_iff _).mpr; exact fun h' => (Q.bit_true_iff t).mp h (hEq.mp h')

theorem equalityCode_projection {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (hE : ColourInvariant (B.colour () ()) E) (p : X s) (hp : Q.value p = o)
    (hpin : Pins (pairAssignment.{u,v,v} (p,p)) f) (hdiv : ∃ a b : CutClass E o, a ≠ b)
    (hu : EssentiallyUnary (Q.classInduced E o hf hE p hp hpin ())) :
    (Q.equalityCode E o hdiv).ProjectionAction f := by
  obtain ⟨r,hr⟩ := hu
  refine ⟨r,?_⟩
  intro ts hts
  let x : Fin n → CutClass E o := fun i => ⟨Q.value (firstEntry (ts i)),(hts i).1⟩
  let y : Fin n → CutClass E o := fun i => ⟨Q.value (secondEntry (ts i)),(hts i).2⟩
  let h := Q.classInduced E o hf hE p hp hpin
  have hc := (Q.classChart E o).local_preserves (unrestrictedClone A) (classPalette B E o) _ (Q.class_reads E o)
    (Q.class_local E o hf hE p hp hpin)
  have hx : (h () x).val = Q.value (firstEntry (evaluate (columns ts) f)) :=
    Q.induced_eq hf (fun i => firstEntry (ts i))
  have hy : (h () y).val = Q.value (secondEntry (evaluate (columns ts) f)) :=
    Q.induced_eq hf (fun i => secondEntry (ts i))
  refine ⟨⟨hx ▸ (h () x).property,hy ▸ (h () y).property⟩,?_⟩
  have heq : Q.value (firstEntry (evaluate (columns ts) f)) = Q.value (secondEntry (evaluate (columns ts) f)) ↔
      Q.value (firstEntry (ts r)) = Q.value (secondEntry (ts r)) := by
    rw [← hx,← hy]
    exact Subtype.val_inj.trans ((essential_eq_iff hc r hr x y).trans Subtype.val_inj.symm)
  change Q.codeBit (evaluate (columns ts) f) = Q.codeBit (ts r)
  cases hbit : Q.codeBit (ts r) with
  | false => exact (Q.bit_false_iff _).mpr (heq.mpr ((Q.bit_false_iff _).mp hbit))
  | true => exact (Q.bit_true_iff _).mpr (fun he => (Q.bit_true_iff _).mp hbit (heq.mp he))

/-- Either there is an essential operation on the class, locally realized
    by the actual ambient clone, or the real equality code pp-defines NAE.
    No computational hardness theorem is used here. -/
theorem essential_or_nae [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (hE : ColourInvariant (B.colour () ()) E) (p : X s) (hp : Q.value p = o)
    (hdiv : ∃ a b : CutClass E o, a ≠ b) :
    (∃ n, 0 < n ∧ ∃ f : Operation (fun _ : Unit => CutClass E o) n,
      (Q.classChart E o).Local (unrestrictedClone A) f ∧ ¬ EssentiallyUnary (f ())) ∨
    Nonempty (PPDefinition A (pairAssignment.{u,v,v} (p,p)) (Q.equalityCode E o hdiv).NAERelation) := by
  classical
  by_cases hex : ∃ n, 0 < n ∧ ∃ f : Operation (fun _ : Unit => CutClass E o) n,
      (Q.classChart E o).Local (unrestrictedClone A) f ∧ ¬ EssentiallyUnary (f ())
  · exact Or.inl hex
  · apply Or.inr
    apply (Q.equalityCode E o hdiv).nae_pp (pairAssignment.{u,v,v} (p,p)) (pairSlots_finite.{u,v} s s) (pairSlots_finite.{u,v} s s) hh
      (relocates_of_homogeneous hh) (Q.equalityCode_invariant E o hE p hp hdiv)
    intro n hn f hpin hf
    apply Q.equalityCode_projection E o hf hE p hp hpin hdiv
    by_contra hu
    exact hex ⟨n,hn,Q.classInduced E o hf hE p hp hpin,Q.class_local E o hf hE p hp hpin,hu⟩

end Coordinate
end NspFormalization.CoordinateCharts
