import NspFormalization.CoordinateEssentiality

namespace NspFormalization.CoordinateCharts
open BinaryExtraction RelativeOperations CutGeometry ArityReduction RecurrentSeparation DirectedWalks
universe u v w y
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {α : Type y} {B : Palette Unit (fun _ => α)} {s : S}

namespace Coordinate
variable (Q : Coordinate A s B)

/-- A global real witness of a class operation induces that very operation
    on the class when read on the full quotient. -/
theorem induced_class_eq (E : Setoid α) (o : α) {n : Nat} {f : Operation X n}
    (hf : ListPreserving A f) {h : Operation (fun _ : Unit => CutClass E o) n}
    (ha : ∀ p, (Q.classChart E o).Agrees p f h) (xs : Fin n → CutClass E o) :
    Q.induced f () (fun r => (xs r).val) = (h () xs).val := by
  let p : (Q.classChart E o).Input n := ⟨(),fun r => ⟨Q.rep (xs r).val,by
    change E.r o (Q.value (Q.rep (xs r).val)); rw [Q.value_rep]; exact (xs r).property⟩⟩
  have hv : (Q.classChart E o).values p = xs := by
    funext r; apply Subtype.ext; exact Q.value_rep _
  have he := Q.induced_eq hf (fun r => (p.2 r).val)
  have he' : (fun r => Q.value (p.2 r).val) = fun r => (xs r).val := funext (fun r => Q.value_rep _)
  rw [he'] at he
  have hval := congrArg Subtype.val (ha p).value_eq
  change Q.value (f s (fun r => (p.2 r).val)) = (h () ((Q.classChart E o).values p)).val at hval
  rw [hv] at hval
  exact he.trans hval

theorem induced_full_eq {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    {h : Operation (fun _ : Unit => α) n} (ha : ∀ p, Q.fullChart.Agrees p f h) : Q.induced f = h := by
  funext t xs; cases t
  let p : Q.fullChart.Input n := ⟨(),fun r => ⟨Q.rep (xs r),trivial⟩⟩
  have hv : Q.fullChart.values p = xs := funext (fun r => Q.value_rep _)
  have he := Q.induced_eq hf (fun r => (p.2 r).val)
  change Q.induced f () (Q.fullChart.values p) = Q.value (f s (fun r => (p.2 r).val)) at he
  have hval := (ha p).value_eq
  change Q.value (f s (fun r => (p.2 r).val)) = h () (Q.fullChart.values p) at hval
  rw [hv] at he hval
  exact he.trans hval

include Q in
theorem class_diversity (hh : (full A).EdgeTransitive) {E : Setoid α}
    (hmin : MinimalCut (B.colour () ()) E) (o : α) : ∃ a b : CutClass E o, a ≠ b := by
  obtain ⟨y,hy,hne⟩ := classes_nontrivial (Q.point_align hh) hmin.1 hmin.2.1 o
  exact ⟨⟨o,E.iseqv.refl o⟩,⟨y,hy⟩,fun he => hne (congrArg Subtype.val he)⟩

/-- PINJ on one actual coordinate, in a form independent of any external
    complexity theorem. The alternative is a genuine finite pp definition
    on a real Boolean code. The least cut may be the universal relation. -/
theorem injection_or_nae [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    [Finite (B.Colour () ())]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (E : Setoid α) (hmin : MinimalCut (B.colour () ()) E) (o : α) [Infinite (CutClass E o)]
    (hrec : ∀ x y : α, ∃ n, Directed (fun a b => B.colour () () a b = B.colour () () x y) y n x)
    (p : X s) (hp : Q.value p = o) (hdiv : ∃ a b : CutClass E o, a ≠ b) :
    (∃ f : Operation X 2, ListPreserving A f ∧ Canonical B (Q.induced f) ∧ Function.Injective (Q.induced f ())) ∨
    Nonempty (PPDefinition A (pairAssignment.{u,v,v} (p,p)) (Q.equalityCode E o hdiv).NAERelation) := by
  rcases Q.essential_or_nae E o hh hmin.1 p hp hdiv with hex | hpp
  · apply Or.inl
    have hreal := BinaryExtraction.full_edge_transitive hh
    let D := classPalette B E o
    let : Finite (D.Colour () ()) := (show Finite (B.Colour () ()) from inferInstance)
    let CQ := Q.classChart E o
    let g := pairAssignment.{u,v,v} (p,p)
    have hJ : FiniteFamily (PairSlots.{u,v} s s) := pairSlots_finite s s
    have hno : ∀ F : Setoid (CutClass E o), (∀ a b c d, D.colour () () a b = D.colour () () c d → (F.r a b ↔ F.r c d)) →
        Finite (Quotient F) → ∀ a b, F.r a b :=
      class_no_finite (Q.point_align hreal) hmin o
    have hconn : ∀ x y : CutClass E o, x ≠ y → StronglyConnected (orbital D () (D.colour () () x y)) :=
      fun x y hne => class_strong (Q.pair_align hreal) hmin o x y hne hrec
    obtain ⟨f,hf,h,hag,_,hi⟩ := relative_primitive_injection_unpinned (B := D) CQ _ (Q.class_reads E o)
      g hJ hh (Q.class_frameInvariant E o hmin.1 p hp) (Q.class_edge_transitive E o hmin.1 hreal) () hdiv hno hconn hex
    have hinj : ClassInjection () E o (Q.induced f) := by
      intro a b a' b' ha hb ha' hb' he
      let x : Fin 2 → CutClass E o := two ⟨a,ha⟩ ⟨b,hb⟩
      let y : Fin 2 → CutClass E o := two ⟨a',ha'⟩ ⟨b',hb'⟩
      have hx : (fun r => (x r).val) = two a b := by
        funext r; rcases fin2_cases r with rfl | rfl <;> simp [x]
      have hy : (fun r => (y r).val) = two a' b' := by
        funext r; rcases fin2_cases r with rfl | rfl <;> simp [y]
      have hxy : h () x = h () y := Subtype.ext (by
        rw [← Q.induced_class_eq E o hf hag x,← Q.induced_class_eq E o hf hag y,hx,hy]; exact he)
      have ht := hi hxy
      exact ⟨congrArg (fun z : Fin 2 → CutClass E o => (z 0).val) ht,
        congrArg (fun z : Fin 2 → CutClass E o => (z 1).val) ht⟩
    let L : B.Colour () () → Prop := fun c => ∃ a b, E.r a b ∧ B.colour () () a b = c
    have hread : CutReads (A := B) () E L := by
      intro a b; constructor
      · intro h; exact ⟨a,b,h,rfl⟩
      · rintro ⟨x,y,hxy,he⟩; exact (hmin.1 _ _ _ _ he).mp hxy
    let C := Q.fullChart.binaryContext (unrestrictedClone A) B _ Q.full_reads
    have hInv : Q.fullChart.FrameDomainInvariant (A := A) g := fun _ _ _ _ _ => trivial
    have hcompact := Q.fullChart.unpinned_choiceCompact _ Q.full_reads g hJ hh hInv
    have hlocal : C.allowed (Q.induced f) := Q.fullChart.local_of_global (unrestrictedClone A) hf (Q.full_agrees hf)
    obtain ⟨k,hk,hcan,hki⟩ := canonical_injection_of_class C () (Q.full_edge_transitive hreal) hcompact hread
      (classes_nontrivial (Q.point_align hreal) hmin.1 hmin.2.1) hrec o hlocal hinj
    obtain ⟨f',hf',h',ha',hc',hi'⟩ := Q.fullChart.unpinned_common_injection _ Q.full_reads g hJ hh hInv [()] (by
      intro t _; cases t; exact ⟨k,hk,hcan,hki⟩)
    have he := Q.induced_full_eq hf' ha'
    exact ⟨f',hf',he ▸ hc',by rw [he]; exact hi' () (by simp)⟩
  · exact Or.inr hpp

/-- The restriction of a refinement to a class of a larger cut. -/
def restrictedSetoid (F E : Setoid α) (o : α) : Setoid (CutClass E o) where
  r x y := F.r x.val y.val
  iseqv := ⟨fun x => F.iseqv.refl x.val,fun h => F.iseqv.symm h,fun h g => F.iseqv.trans h g⟩

/-- No invariant refinement has a proper finite section inside a cut class. -/
def NoFiniteSections (B : Palette Unit (fun _ => α)) : Prop :=
  ∀ F E : Setoid α, ColourInvariant (B.colour () ()) F → ColourInvariant (B.colour () ()) E →
    Refines F E → ∀ o : α, Finite (Quotient (restrictedSetoid F E o)) →
      ∀ a b : CutClass E o, F.r a.val b.val

theorem infinite_class_of_noFiniteSections {E : Setoid α} (hE : ColourInvariant (B.colour () ()) E)
    (hn : NoFiniteSections B) (o : α) (hdiv : ∃ a b : CutClass E o, a ≠ b) : Infinite (CutClass E o) := by
  apply not_finite_iff_infinite.mp
  intro hf
  let : Finite (CutClass E o) := hf
  let F : Setoid α := ⟨Eq,⟨fun _ => rfl,Eq.symm,Eq.trans⟩⟩
  have hF : ColourInvariant (B.colour () ()) F := by
    intro a b c d he
    change a = b ↔ c = d
    rw [← B.identity_iff () a b,← B.identity_iff () c d,he]
  have href : Refines F E := by
    intro a b he
    change a = b at he
    subst b; exact E.iseqv.refl _
  have hfinite : Finite (Quotient (restrictedSetoid F E o)) := Finite.of_surjective (Quotient.mk _) (fun q => by
    induction q using Quotient.inductionOn with
    | _ x => exact ⟨x,rfl⟩)
  obtain ⟨a,b,hab⟩ := hdiv
  exact hab (Subtype.ext (hn F E hF hE href o hfinite a b))

/-- An obstruction stated solely in the original real template. -/
def HasNAEObstruction (A : Palette S X) : Prop :=
  ∃ (J V : S → Type v) (g : Assignment J X), FiniteFamily J ∧ FiniteFamily V ∧
    ∃ C : BooleanCode X V, Nonempty (PPDefinition A g C.NAERelation)

/-- The single-coordinate recurrent injection theorem. Minimality and
    infinitude of the bottom class are derived, not additional inputs. -/
theorem recurrent_injection_or_obstruction [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    [Finite (B.Colour () ())]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (hne : ∃ a b : α, a ≠ b)
    (hsections : NoFiniteSections B)
    (hrec : ∀ x y : α, ∃ n, Directed (fun a b => B.colour () () a b = B.colour () () x y) y n x) :
    (∃ f : Operation X 2, ListPreserving A f ∧ Canonical B (Q.induced f) ∧ Function.Injective (Q.induced f ())) ∨
    HasNAEObstruction A := by
  obtain ⟨E,hmin⟩ := exists_minimalCut (B.colour () ()) hne
  obtain ⟨o,_,_⟩ := hne
  obtain ⟨p,hp⟩ := Q.onto o
  have hdiv := Q.class_diversity (BinaryExtraction.full_edge_transitive hh) hmin o
  let : Infinite (CutClass E o) := infinite_class_of_noFiniteSections hmin.1 hsections o hdiv
  rcases Q.injection_or_nae hh E hmin o hrec p hp hdiv with hi | hpp
  · exact Or.inl hi
  · exact Or.inr ⟨PairSlots.{u,v} s s,RealPair.{u,v} s,pairAssignment (p,p),pairSlots_finite s s,pairSlots_finite s s,
      Q.equalityCode E o hdiv,hpp⟩

end Coordinate
end NspFormalization.CoordinateCharts
