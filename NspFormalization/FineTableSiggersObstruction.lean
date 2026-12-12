import NspFormalization.FineTableTriangleObstruction
import NspFormalization.HierarchicalRankCoverage

namespace NspFormalization.FineTableSiggersObstruction

open Cslib.Complexity FineTableWNUBridge FiniteTermTheorem HierarchicalProjectionReadout
open RankOrdered SafeBandCharts TopSlice TransversalRecurrence

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}

/-- An ordered rank produces the monochromatic triangle on the original
    points, at an acyclic forward colour. -/
theorem selected_rank_triangle {Y : Type v} {C : Chart A Y} {q : Y}
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (normal : ∀ F : S → Type v, TriangleNormal A F)
    (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (R : SelectedRank C q) :
    ∃ r : A.Colour R.ref R.ref, Triangle A R.ref R.ref R.ref r r r ∧
      ¬ Returns (fun x y : X R.ref => A.colour R.ref R.ref x y = r) := by
  obtain ⟨D⟩ := ordered_rank normal hom nonhard R.adjacent R.anchor.val R.floor R.colour R.rank R.acyclic
  let : LinearOrder (D.M.Point ()) := D.order
  obtain ⟨x,y,hxy⟩ := (D.realized R.colour (rank_ne_id R.rank)).mp R.rank
  have hne : x ≠ y := by
    intro he
    exact rank_ne_id R.rank (hxy.symm.trans ((D.M.identity_iff () x y).mpr he))
  have hforward : ∃ r : A.Colour R.ref R.ref, D.Forward r := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨R.colour,x,y,hlt,hxy⟩
    · exact ⟨D.M.colour () () y x,y,x,hgt,rfl⟩
  obtain ⟨r,hr⟩ := hforward
  obtain ⟨a,b,c,hab,hbc,hac,_,_,_⟩ :=
    RankOrderReadout.free_triangle D.orderReads D.age D.free r r r hr hr hr
  exact ⟨r,⟨a.val,b.val,c.val,hab,hbc,hac⟩,D.acyclic r (D.forward_rank hr)⟩

/-- A selected rank at any level obstructs Siggers on the original
    fine table. In particular this applies to `allHierarchy`. -/
theorem no_siggers_of_nonempty_rank (H : Hierarchy hom normal nonhard) (hr : Nonempty H.Rank) :
    ¬ ∃ g : (p : S × S) → (Fin 4 → Colour A p) → Colour A p,
      (∀ p, Siggers (g p)) ∧ (∀ p (x : Fin 4 → Colour A p), ∃ k, g p x = x k) ∧
      ∀ rel (x : Fin 4 → ∀ j : (table A).Position rel, Colour A ((table A).sort rel j)),
        (∀ k, (table A).holds rel (x k)) →
        (table A).holds rel (fun j => g ((table A).sort rel j) (fun k => x k j)) := by
  obtain ⟨k⟩ := hr
  rcases k with k | ⟨p,k⟩
  · obtain ⟨r,ht,ha⟩ := selected_rank_triangle hom normal nonhard (H.rootRanks k)
    exact no_siggers_of_triangle ht ha
  · obtain ⟨r,ht,ha⟩ := selected_rank_triangle hom normal nonhard (H.properRanks p k)
    exact no_siggers_of_triangle ht ha

end NspFormalization.FineTableSiggersObstruction
