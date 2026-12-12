import NspFormalization.FineTableObstructionClassification

namespace NspFormalization.FineTableBoundaryEquivalences

open BinaryExtraction Cslib.Complexity CutGeometry DirectedWalks FineTableObstructionClassification
open FineTableWNUBridge FiniteTermTheorem HierarchicalRankCoverage NativeSiteRecurrence
open PacketSwaps PairTerms RankOrdered TopCuts TransversalRecurrence

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}

/-- Recurrence concerns the realized self orbitals. -/
def AllSelfColoursRecur (A : Palette.{0, v, 0} S X) : Prop :=
  ∀ s (x y : X s), Returns (fun a b : X s => A.colour s s a b = A.colour s s x y)

/-- Every realized asymmetric self colour occurs around a directed triangle. -/
def AsymmetricColoursCyclic (A : Palette.{0, v, 0} S X) : Prop :=
  ∀ s (r : A.Colour s s), (∃ x y, A.colour s s x y = r) → r ≠ A.converse s s r →
    Triangle A s s s r r (A.converse s s r)

/-- An invariant strict partial order is a nonempty union of self orbitals. -/
def HasInvariantStrictOrder (A : Palette.{0, v, 0} S X) : Prop :=
  ∃ (s : S) (R : X s → X s → Prop), (∃ x y, R x y) ∧
    (∀ x, ¬ R x x) ∧ (∀ ⦃a b c⦄, R a b → R b c → R a c) ∧
    ∀ x y a b, A.colour s s x y = A.colour s s a b → (R x y ↔ R a b)

abbrev HasCommonWNU (A : Palette.{0, v, 0} S X) := ∃ f : Poly (table A), WNU f.op

abbrev HasCommonSiggers (A : Palette.{0, v, 0} S X) :=
  ∃ g : (p : S × S) → (Fin 4 → Colour A p) → Colour A p,
    (∀ p, Siggers (g p)) ∧ (∀ p (x : Fin 4 → Colour A p), ∃ k, g p x = x k) ∧
    ∀ rel (x : Fin 4 → ∀ j : (table A).Position rel, Colour A ((table A).sort rel j)),
      (∀ k, (table A).holds rel (x k)) →
      (table A).holds rel (fun j => g ((table A).sort rel j) (fun k => x k j))

private theorem recurrent_of_cyclic (h : AsymmetricColoursCyclic A) : AllSelfColoursRecur A := by
  intro s x y
  let r := A.colour s s x y
  by_cases hr : r = A.converse s s r
  · exact ⟨x,2,by decide,Directed.cons rfl (Directed.edge ((A.colour_converse _ _ _ _).trans hr.symm))⟩
  · obtain ⟨a,b,c,hab,hbc,hac⟩ := h s r ⟨x,y,rfl⟩ hr
    have hcc : A.converse s s (A.converse s s r) = r := DiagramGlue.converse_twice ⟨a,b,hab⟩
    have hca := (A.colour_converse s s a c).trans ((congrArg (A.converse s s) hac).trans hcc)
    exact ⟨a,3,by decide,Directed.cons hab (Directed.cons hbc (Directed.edge hca))⟩

private theorem directed_into_transitive {Y : Type*} {R Q : Y → Y → Prop}
    (hQ : ∀ ⦃a b c⦄, Q a b → Q b c → Q a c) (hRQ : ∀ a b, R a b → Q a b) {a b k}
    (path : Directed R a k b) (positive : 0 < k) : Q a b := by
  induction path with
  | nil => omega
  | @cons a b c k hab hbc ih =>
    by_cases hz : k = 0
    · subst k
      rw [← hbc.nil_eq]
      exact hRQ _ _ hab
    · exact hQ (hRQ _ _ hab) (ih (Nat.pos_of_ne_zero hz))

private theorem no_order_of_recurrent (h : AllSelfColoursRecur A) : ¬ HasInvariantStrictOrder A := by
  rintro ⟨s,R,⟨x,y,hxy⟩,hi,ht,hcol⟩
  obtain ⟨a,k,hk,hwalk⟩ := h s x y
  exact hi a (directed_into_transitive ht (fun b c hc => (hcol b c x y hc).mpr hxy) hwalk hk)

variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)

include hom in
private theorem recurrent_of_no_order (h : ¬ HasInvariantStrictOrder A) : AllSelfColoursRecur A := by
  intro s x y
  by_contra hno
  let P (a b : X s) := ∃ k, 0 < k ∧ Directed (fun a b => A.colour s s a b = A.colour s s x y) a k b
  apply h
  refine ⟨s,P,⟨x,y,1,by decide,Directed.edge rfl⟩,fun a q => hno ⟨a,q⟩,?_,?_⟩
  · rintro a b c ⟨k,hk,hp⟩ ⟨l,hl,hq⟩
    exact ⟨k+l,by omega,hp.append hq⟩
  · have move (a b c d : X s) (hcol : A.colour s s a b = A.colour s s c d) (hp : P a b) : P c d := by
      obtain ⟨g,_,hg⟩ := full_edge_transitive hom s s (a,b) (c,d) hcol
      obtain ⟨k,hk,hpath⟩ := hp
      have he := hpath.map (R' := fun a b => A.colour s s a b = A.colour s s x y)
        (g.forward s) (fun a b hc => (g.preserves s s a b).trans hc)
      rw [show g.forward s a = c from congrArg Prod.fst hg,
        show g.forward s b = d from congrArg Prod.snd hg] at he
      exact ⟨k,hk,he⟩
    intro a b c d hc
    exact ⟨move a b c d hc,move c d a b hc.symm⟩

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hom normal nonhard in
private theorem cyclic_of_recurrent (h : AllSelfColoursRecur A) : AsymmetricColoursCyclic A := by
  rintro s r ⟨x,y,hxy⟩ hsym
  have hyx : A.colour s s y x = A.converse s s r :=
    (A.colour_converse s s x y).trans (congrArg (A.converse s s) hxy)
  have hne : x ≠ y := fun e => hsym (hxy.symm.trans (by simpa only [e] using hyx))
  have chain (E H : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
      (hH : ColourInvariant (A.colour s s) H) : Refines E H ∨ Refines H E :=
    StandardNonhard.comparable nonhard hom E H hE hH
  let D : Setoid (X s) := Setoid.ker id
  have hD : ColourInvariant (A.colour s s) D := by
    intro a b c d he
    change a = b ↔ c = d
    rw [← A.identity_iff s a b,← A.identity_iff s c d,he]
  obtain ⟨E,H,k,_,hH,hE⟩ := ExteriorRankMenu.adjacent_of_pair chain hD (x := x) (y := y) hne
  have floor : AboveFloor A s E := by
    intro G hG htwo
    have hnot : ¬ Refines H G := by
      intro hHG
      let P := Packet.ofCut htwo hG (full_edge_transitive hom) x
      have hy : y = P.mate x :=
        ((Packet.ofCut_domain_iff htwo hG (full_edge_transitive hom) x x y).mpr (hHG x y hH)).resolve_left hne.symm
      have hm := (P.reads x y).mpr hy
      have hm' := (P.reads y x).mpr (by rw [hy,P.involutive])
      exact hsym (hxy.symm.trans (hm.trans (hm'.symm.trans hyx)))
    exact k.maximal G hG ((chain G H hG k.upper).resolve_right hnot) hnot
  have hre : RecurrentRanks A := recurrentRanks_of_self (by rintro t p ⟨a,b,rfl⟩; exact h t a b)
  exact (RankRecurrent.mono_and_cyclic normal hom nonhard k x floor (hre s E H k floor)
    (show RankColour E H r from ⟨x,y,hxy,hH,hE⟩)).2

include hom normal nonhard in
/-- The seven formulations of the boundary in the nonhard case. -/
theorem equivalences :
    (¬ HasObstruction A ↔ AsymmetricColoursCyclic A) ∧
    (¬ HasObstruction A ↔ AllSelfColoursRecur A) ∧
    (¬ HasObstruction A ↔ ¬ HasInvariantStrictOrder A) ∧
    (¬ HasObstruction A ↔ ¬ Nonempty (allHierarchy hom normal nonhard).Rank) ∧
    (¬ HasObstruction A ↔ HasCommonWNU A) ∧
    (¬ HasObstruction A ↔ HasCommonSiggers A) := by
  have hRank := not_congr (obstruction_iff_has_rank hom normal nonhard)
  have hRecur : ¬ HasObstruction A ↔ AllSelfColoursRecur A := by
    constructor
    · intro no s x y
      by_contra hr
      obtain ⟨k,_⟩ := all_coverage hom normal nonhard s x y hr
      exact (hRank.mp no) ⟨k⟩
    · intro hr
      have hre : RecurrentRanks A := recurrentRanks_of_self (by rintro s r ⟨x,y,rfl⟩; exact hr s x y)
      rintro ⟨s,r,hm,hc⟩
      exact hc (cyclic_of_mono normal hom nonhard hre hm)
  have hW (hr : ¬ HasObstruction A) : HasCommonWNU A :=
    native_common_wnu normal hom nonhard (ZeroRankSiggers.recurrent_of_no_ranks hom normal nonhard (hRank.mp hr))
  exact ⟨hRecur.trans ⟨cyclic_of_recurrent hom normal nonhard,recurrent_of_cyclic⟩,
    hRecur,hRecur.trans ⟨no_order_of_recurrent,recurrent_of_no_order hom⟩,hRank,
    ⟨hW,fun hw ho => no_siggers ho (FineTableSiggers.common_siggers hw)⟩,
    ⟨fun ht => FineTableSiggers.common_siggers (hW ht),fun hs ho => no_siggers ho hs⟩⟩

end NspFormalization.FineTableBoundaryEquivalences
