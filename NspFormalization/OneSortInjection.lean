import NspFormalization.StandardModuleFactors
import NspFormalization.ModuleFreeInjection

namespace NspFormalization.OneSortInjection
open Cslib.Complexity BinaryExtraction CutGeometry ModuleFactors ModuleFreeInjection
open CoordinateCharts.Coordinate ModuleFactors.Factor
universe v

/-- Strong induction on the number of actual invariant cuts. Both factors
    retain all hypotheses, including native nonhardness. -/
private theorem induction_aux (n : Nat) :
    ∀ (α : Type v) (A : Palette.{0,v,0} Unit (fun _ => α)),
    ∀ [Countable α] [Infinite α] [∀ s t, Finite (A.Colour s t)],
    (∀ L : Unit → Type v, ExtendsFiniteIsomorphisms A L) →
    (∀ L : Unit → Type v, TriangleNormal A L) → NoFiniteSections A →
    (¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) →
    cutCount (A.colour () ()) = n → GoodInjection A := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α A _ _ _ hh hn hs h hk
    classical
    have hfree := StandardNonhard.obstructionFree h hh
    rcases ModuleDecomposition.decompose (s := ()) hh with hd | hb
    · obtain ⟨E,hE,hm,hdiv,hproper⟩ := hd
      let M : Factor A := ⟨E,hE,hm⟩
      let o := Infinite.natEmbedding α 0
      have ha := point_align hh
      let : Nonempty α := ⟨o⟩
      have hi := M.factors_infinite o ha hs hdiv hproper
      let : Infinite M.Owner := hi.2
      let : Infinite (M.Cl o) := hi.1
      let : Countable M.Owner := Function.Surjective.countable M.onto
      let : Countable (M.Cl o) := Function.Injective.countable Subtype.val_injective
      let (s t : Unit) : Finite (M.palette.Colour s t) := by
        cases s; cases t; exact inferInstanceAs (Finite M.Colour)
      let (s t : Unit) : Finite ((M.classP o).Colour s t) := by
        change Finite (A.Colour s t); infer_instance
      have hq : cutCount (M.palette.colour () ()) < n := by
        rw [← hk]; exact M.quotient_cut_decreases hdiv
      have hc : cutCount ((M.classP o).colour () ()) < n := by
        rw [← hk]; exact M.class_cut_decreases o ha hproper
      obtain ⟨f,hf,hfc,hfi⟩ := ih _ hq M.Owner M.palette
        (M.quotient_homogeneous hh) (M.quotient_normal hn) (M.quotient_noFiniteSections hs)
        (StandardModuleFactors.quotient_nonhard M h) rfl
      obtain ⟨g,hg,hgc,hgi⟩ := ih _ hc (M.Cl o) (M.classP o)
        (M.class_homogeneous o hh) (M.class_normal o (full_edge_transitive hh) hn)
        (M.class_noFiniteSections o ha hs) (StandardModuleFactors.class_nonhard M h o ha) rfl
      let C := M.charts o ha
      exact ⟨C.combine f g,C.combine_preserves hf hfi hg,C.combine_canonical hfc hfi hgc,
        C.combine_injective hfi hgi⟩
    · exact base_injection hh hfree hs hb

/-- A countable infinite matching-free normal one-sort template with finite
    palette which is not NP-hard admits a canonical binary injection preserving
    all colour lists. No complexity-class separation is assumed. -/
theorem injection_of_nonhard {α : Type v} (A : Palette.{0,v,0} Unit (fun _ => α))
    [Countable α] [Infinite α] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : Unit → Type v, ExtendsFiniteIsomorphisms A L)
    (hn : ∀ L : Unit → Type v, TriangleNormal A L) (hs : NoFiniteSections A)
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) : GoodInjection A :=
  induction_aux (cutCount (A.colour () ())) α A hh hn hs h rfl

/-- The matching-free hypothesis suffices: the only possible strict finite
    section in a nonhard template is the bottom two-point matching. -/
theorem injection_of_nonhard_no_matching {α : Type v}
    (A : Palette.{0,v,0} Unit (fun _ => α))
    [Countable α] [Infinite α] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : Unit → Type v, ExtendsFiniteIsomorphisms A L)
    (hn : ∀ L : Unit → Type v, TriangleNormal A L)
    (hm : ∀ E : Setoid α, ColourInvariant (A.colour () ()) E →
      ¬ PacketSwaps.TwoPointClasses (S := Unit) (X := fun _ => α) (s := ()) E)
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) : GoodInjection A := by
  have hfree := StandardNonhard.obstructionFree h hh
  apply injection_of_nonhard A hh hn _ h
  intro F E hF hE href o hf a b
  by_contra hab
  have hstrict : ¬ Refines E F := by
    intro hrev
    exact hab (hrev a.val b.val (E.iseqv.trans (E.iseqv.symm a.property) b.property))
  exact hm E hE (CutChain.finite_section hfree F E hF hE (point_align hh) href hstrict o).2

end NspFormalization.OneSortInjection
