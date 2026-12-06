import NspFormalization.PrimitiveForkSigns
import NspFormalization.OrderedRootActions

namespace NspFormalization.PrimitiveAcyclicOrder
open PrimitiveForks DirectedWalks BinaryExtraction OrderedRootActions Cslib.Complexity
universe v
variable {D : Type v} {A : Palette.{0,v,0} Unit (fun _ => D)}

/-- The selected orbital has no positive directed closed walk. -/
def Acyclic (p : A.Colour () ()) : Prop := ∀ x : D, ¬ closure p x x

theorem acyclic_strict {p : A.Colour () ()} (ha : Acyclic p) : Strict (closure p) := by
  refine ⟨ha,?_⟩
  rintro a b c ⟨n,hn,w⟩ ⟨m,hm,w'⟩
  exact ⟨n+m,by omega,w.append w'⟩

/-- A total strict relation induces a linear order with exactly that strict
    comparison. The order is chosen only on the actual carrier. -/
@[instance_reducible] noncomputable def strictOrder (P : D → D → Prop) (hs : Strict P)
    (ht : ∀ a b, a = b ∨ P a b ∨ P b a) : LinearOrder D := by
  classical
  refine {
    le := fun a b => a = b ∨ P a b
    lt := P
    le_refl := fun a => Or.inl rfl
    le_trans := ?_
    lt_iff_le_not_ge := ?_
    le_antisymm := ?_
    le_total := ?_
    toDecidableLE := Classical.decRel _
    toDecidableEq := Classical.decEq _
    toDecidableLT := Classical.decRel _ }
  · intro a b c h h'
    exact weak_trans P hs h h'
  · intro a b
    refine ⟨fun h => ⟨Or.inr h,?_⟩,fun h => ?_⟩
    · intro hb
      rcases hb with rfl | hb
      · exact hs.irrefl _ h
      · exact hs.irrefl a (hs.trans h hb)
    · rcases h.1 with rfl | h'
      · exact (h.2 (Or.inl rfl)).elim
      · exact h'
  · intro a b hab hba
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · exact (hs.irrefl a (hs.trans hab hba)).elim
  · intro a b
    rcases ht a b with rfl | h | h
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

theorem strictOrder_lt (P : D → D → Prop) (hs : Strict P)
    (ht : ∀ a b, a = b ∨ P a b ∨ P b a) (a b : D) :
    @LT.lt D (strictOrder P hs ht).toLT a b ↔ P a b := Iff.rfl

/-- The positive closure of a realized acyclic orbital is a total order
    by FORK, and its strict comparison depends only on actual pair colours. -/
theorem order_of_acyclic [Countable D] [Infinite D] [∀ s t, Finite (A.Colour s t)]
    (hn : ∀ I : Unit → Type v, TriangleNormal A I)
    (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hp : Primitive A) (p : A.Colour () ()) (ho : SelfSquares.Occurs p) (ha : Acyclic p) :
    ∃ O : LinearOrder D, (∀ a b, @LT.lt D O.toLT a b ↔ closure p a b) ∧
      @OrderReads Unit (fun _ => D) A () O := by
  obtain ⟨x,y,hxy⟩ := ho
  have hs := acyclic_strict ha
  have hi := closure_invariant (p := p) (full_edge_transitive hh)
  have ht := PrimitiveForkSigns.partial_order_total hn hh hno hp hs hi ⟨x,y,closure_edge hxy⟩
  let O := strictOrder (closure p) hs ht
  exact ⟨O,strictOrder_lt _ hs ht,hi⟩

section Ordered
variable [LinearOrder D]

/-- Only actually realized increasing fine colours are used. -/
def Forward (p : A.Colour () ()) : Prop := ∃ x y : D, x < y ∧ col A x y = p

/-- All increasing fine triangles occur. -/
def Free (A : Palette.{0,v,0} Unit (fun _ => D)) : Prop :=
  ∀ p q d : A.Colour () (), Forward p → Forward q → Forward d → Triangle A () () () p q d

theorem forward_realized {p : A.Colour () ()} (hp : Forward p) : SelfSquares.Occurs p := by
  obtain ⟨x,y,_,hxy⟩ := hp
  exact ⟨x,y,hxy⟩

theorem forward_ne_id {p : A.Colour () ()} (hp : Forward p) : p ≠ A.identity () := by
  obtain ⟨x,y,hxy,hp⟩ := hp
  intro he
  exact ne_of_lt hxy ((A.identity_iff _ _ _).mp (hp.trans he))

theorem forward_reads (ho : OrderReads A ()) {p : A.Colour () ()} (hp : Forward p)
    {x y : D} (h : col A x y = p) : x < y := by
  obtain ⟨a,b,hab,hp⟩ := hp
  exact (ho _ _ _ _ (h.trans hp.symm)).mpr hab

/-- In a colour-read order every realized diversity colour has exactly one
    orientation; its converse has the other. -/
theorem forward_or_converse (ho : OrderReads A ()) {p : A.Colour () ()}
    (hp : SelfSquares.Occurs p) (hne : p ≠ A.identity ()) :
    (Forward p ∨ Forward (A.converse () () p)) ∧
      ¬ (Forward p ∧ Forward (A.converse () () p)) := by
  obtain ⟨a,b,hab⟩ := hp
  have hne' : a ≠ b := fun he => hne (hab.symm.trans ((A.identity_iff _ _ _).mpr he))
  have hba := (A.colour_converse () () a b).trans (congrArg (A.converse () ()) hab)
  refine ⟨?_,?_⟩
  · rcases lt_or_gt_of_ne hne' with h | h
    · exact Or.inl ⟨a,b,h,hab⟩
    · exact Or.inr ⟨b,a,h,hba⟩
  · rintro ⟨hf,hg⟩
    exact lt_asymm (forward_reads ho hf hab) (forward_reads ho hg hba)

/-- A freely ordered palette realizes every finite linearly ordered fine
    colouring with the right signs, identity and converse. -/
theorem realize_finite (ho : OrderReads A ()) (hf : Free A)
    (hn : ∀ I : Unit → Type v, TriangleNormal A I)
    {B : Type v} [Finite B] [LinearOrder B] (d : B → B → A.Colour () ())
    (hdiag : ∀ i, d i i = A.identity ())
    (hconv : ∀ i j, d j i = A.converse () () (d i j))
    (hfor : ∀ i j, i < j → Forward (d i j))
    [Nonempty D] : ∃ f : B → D, StrictMono f ∧ ∀ i j, col A (f i) (f j) = d i j := by
  classical
  have pairs (i j : B) : ∃ x y, col A x y = d i j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact forward_realized (hfor _ _ hij)
    · let x : D := Classical.choice inferInstance
      exact ⟨x,x,((A.identity_iff _ _ _).mpr rfl).trans (hdiag _).symm⟩
    · obtain ⟨x,y,hxy⟩ := forward_realized (hfor _ _ hji)
      exact ⟨y,x,(A.colour_converse () () x y).trans ((congrArg (A.converse () ()) hxy).trans (hconv j i).symm)⟩
  have inc {i j k : B} (hij : i < j) (hjk : j < k) : Triangle A () () () (d i j) (d j k) (d i k) :=
    hf _ _ _ (hfor _ _ hij) (hfor _ _ hjk) (hfor _ _ (hij.trans hjk))
  have tr (i j k : B) : Triangle A () () () (d i j) (d j k) (d i k) := by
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
    rcases lt_or_gt_of_ne hij with hij | hji
    · rcases lt_or_gt_of_ne hjk with hjk | hkj
      · exact inc hij hjk
      · rcases lt_or_gt_of_ne hik with hik | hki
        · simpa only [← hconv] using (inc hik hkj).swap23
        · simpa only [← hconv] using ((inc hki hij).swap12).swap23
    · rcases lt_or_gt_of_ne hik with hik | hki
      · simpa only [← hconv] using (inc hji hik).swap12
      · rcases lt_or_gt_of_ne hjk with hjk | hkj
        · simpa only [← hconv] using ((inc hjk hki).swap23).swap12
        · simpa only [← hconv] using (((inc hkj hji).swap12).swap23).swap12
  let I : Unit → Type v := fun _ => B
  let lab : Labels A I := fun _ _ i j => d i j
  have hadm : Admissible A lab := ⟨by rintro ⟨⟩ i; exact hdiag i,
    by rintro ⟨⟩ ⟨⟩ i j; exact hconv i j,by rintro ⟨⟩ ⟨⟩ ⟨⟩ i j k; exact tr i j k⟩
  have hsep : Separates A lab := by
    rintro ⟨⟩ i j
    refine ⟨fun he => ?_,fun e => e ▸ hdiag i⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact forward_ne_id (hfor _ _ h) he
    · obtain ⟨x,y,hxy⟩ := pairs i j
      have heq : x = y := (A.identity_iff _ _ _).mp (hxy.trans he)
      have hc : col A y x = d j i := (A.colour_converse () () x y).trans ((congrArg (A.converse () ()) hxy).trans (hconv i j).symm)
      exact ne_of_lt (forward_reads ho (hfor _ _ h) hc) heq.symm
  let : Fintype B := Fintype.ofFinite B
  have hI : FiniteFamily I := ⟨Finset.univ.toList.map (fun b : B => ⟨(),b⟩),by rintro ⟨⟨⟩,b⟩; simp⟩
  obtain ⟨f,hf'⟩ := hn I lab hI hadm hsep
  refine ⟨f (),fun i j h => forward_reads ho (hfor _ _ h) (hf' () () i j),fun i j => hf' () () i j⟩

end Ordered
end NspFormalization.PrimitiveAcyclicOrder
