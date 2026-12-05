import NspFormalization.StandardSortFactors
import NspFormalization.RootedCuts
import NspFormalization.RootedPacketGrid

namespace NspFormalization.StandardRootedBridge
open Cslib.Complexity BinaryExtraction CutGeometry RootedSquares RootedComponents BipartiteComponents
open PacketSwaps ModuleFreeInjection
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)]
variable {J : S → Type v} (g : Assignment J X) {s : S}

/-- The nonhard infinite-sort alternatives supply an actual local injection
    either on the real sort or on its bottom packet owner sort. The
    choice uses an invariant two-point cut, not any classification of a
    simultaneous quotient. -/
theorem injection_cases [Countable (X s)] [Infinite (X s)]
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    GoodInjection (StandardSortFactors.selfPalette A s) ∨
    ∃ P : Packet A s, GoodInjection (P.ownerPalette (full_edge_transitive hh)
      (StandardNonhard.no_nae h (fun _ => relocates_of_homogeneous hh))) := by
  classical
  by_cases hm : ∃ E : Setoid (X s), ColourInvariant (A.colour s s) E ∧ TwoPointClasses E
  · obtain ⟨E,hE,hTwo⟩ := hm
    let P := Packet.ofCut hTwo hE (full_edge_transitive hh) (Infinite.natEmbedding (X s) 0)
    exact Or.inr ⟨P,StandardSortFactors.owner_injection P (full_edge_transitive hh)
      (StandardNonhard.no_nae h (fun _ => relocates_of_homogeneous hh)) hh hn h⟩
  · exact Or.inl (StandardSortFactors.self_injection hh hn (fun E hE he => hm ⟨E,hE,he⟩) h)

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] in
/-- On a carrier of size at most two every equivalence on any rooted type
    is either equality or the universal equivalence there. Both are
    restrictions of actual invariant real cuts. -/
theorem small_rooted_cut (hsmall : ∀ x y z : X s, x = y ∨ x = z ∨ y = z)
    {o : X s} (K : Setoid (Root (A := A) g o)) :
    ∃ E : Setoid (X s), ColourInvariant (A.colour s s) E ∧
      ∀ x y : Root (A := A) g o, K.r x y ↔ E.r x.val y.val := by
  classical
  by_cases h : ∃ a b : Root (A := A) g o, K.r a b ∧ a ≠ b
  · obtain ⟨a,b,hab,hne⟩ := h
    let E : Setoid (X s) := ⟨fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩⟩
    refine ⟨E,fun _ _ _ _ _ => Iff.rfl,fun x y => ⟨fun _ => trivial,fun _ => ?_⟩⟩
    have cover (x : Root (A := A) g o) : x = a ∨ x = b := by
      rcases hsmall x.val a.val b.val with ha | hb | he
      · exact Or.inl (Subtype.ext ha)
      · exact Or.inr (Subtype.ext hb)
      · exact (hne (Subtype.ext he)).elim
    rcases cover x with rfl | rfl <;> rcases cover y with rfl | rfl
    · exact K.iseqv.refl _
    · exact hab
    · exact K.iseqv.symm hab
    · exact K.iseqv.refl _
  · let E : Setoid (X s) := ⟨Eq,⟨fun _ => rfl,Eq.symm,Eq.trans⟩⟩
    refine ⟨E,?_,fun x y => ⟨?_,?_⟩⟩
    · intro a b c d hcol
      change a = b ↔ c = d
      rw [← A.identity_iff s a b,← A.identity_iff s c d,hcol]
    · intro he
      by_contra hn
      exact h ⟨x,y,he,fun eq => hn (congrArg Subtype.val eq)⟩
    · intro eq
      have he : x = y := Subtype.ext eq
      rw [he]

/-- Exact rooted component theorem for every realized orbital of a
    nonhard countable homogeneous triangle-normal palette. The argument
    works using only countability on the selected left sort. The right
    sort can be arbitrary. -/
theorem rooted_bridge [Countable (X s)]
    (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    {t : S} {p : A.Colour s t} {a : X s} {b : X t} (hab : orbital p a b) :
    (∀ x y : Root (A := A) g a,
      Connected (fun (x : Root (A := A) g a) (y : Root (A := A) g b) => orbital p x.val y.val) x y ↔
        Connected (orbital p) x.val y.val) ∧
    (∀ x y : Root (A := A) g b,
      Connected (fun (x : Root (A := A) g b) (y : Root (A := A) g a) => orbital p y.val x.val) x y ↔
        Connected (BipartiteComponents.flip (orbital p)) x.val y.val) := by
  classical
  by_cases hfin : Finite (X s)
  · let : Finite (X s) := hfin
    apply actual_bridge g hJ hn hh hab
    rintro o ⟨x,y,z,_,_,_,hxy,hxz,hyz⟩
    rcases StandardNonhard.finite_no_three h hh s x y z with he | he | he
    · exact (hxy he).elim
    · exact (hxz he).elim
    · exact (hyz he).elim
  · let : Infinite (X s) := not_finite_iff_infinite.mp hfin
    rcases injection_cases (s := s) hn hh h with ⟨f,hf,_,hi⟩ | ⟨P,f,hf,_,hi⟩
    · exact RootedCuts.rooted_bridge g hJ hn hh hf hi hab
    · exact RootedPacketGrid.rooted_bridge g P (full_edge_transitive hh)
        (StandardNonhard.no_nae h (fun _ => relocates_of_homogeneous hh)) hJ hn hh hf hi hab

end NspFormalization.StandardRootedBridge
