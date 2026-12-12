import NspFormalization.BulatovStrandCut
import NspFormalization.BulatovStrandMasks

namespace NspFormalization.BulatovComponents

open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3)

universe i u
variable {I : Type i} {D : I → Type u}

/-- Bulatov's strand rectangularity. A tuple specified on each strand
    by a witness in the selected terminal box belongs to the relation. -/
theorem strand_product_mem [Finite I] [∀ i, Finite (D i)]
    {w : ∀ i, D i → D i → D i → D i} (hc : ∀ i, Term.Conservative (w i))
    (hw : ∀ i, WNU3 (w i)) {R : Set (∀ i, D i)}
    (hR : Closed (fun a b c i => w i (a i) (b i) (c i)) R)
    (hproj : ∀ i (a : D i), ∃ x ∈ R, x i = a) {C : ∀ i, Set (D i)}
    (hC : ∀ i, IsTerminalComponent (w i) (C i))
    (hne : ∃ a ∈ R, ∀ i, a i ∈ C i) {t : ∀ i, D i}
    (hwitness : ∀ i, ∃ x ∈ R, (∀ j, x j ∈ C j) ∧ ∀ j, SameStrand R C i j → x j = t j) :
    t ∈ R := by
  apply tuple_mem_of_strand_witnesses hne _ hwitness
  intro e he a ha haC b hb hbC
  have heq : strandMix {i | e i ∉ C i} a b = mixEscape C e a b := by
    funext j
    by_cases hj : e j ∈ C j
    · exact (strandMix_of_notMem a b (show ¬ ¬ e j ∈ C j from fun hn => hn hj)).trans
        (mixEscape_of_mem hj).symm
    · exact (strandMix_of_mem a b hj).trans (mixEscape_of_notMem hj).symm
  rw [heq]
  exact mix_escape_mem hc hw hR hproj hC he ha hb haC hbC

end NspFormalization.BulatovComponents
