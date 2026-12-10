import NspFormalization.ProjectedComparisonRootedSlices

set_option maxHeartbeats 2500000

namespace NspFormalization.ProjectedComparisonPhaseSafeDescent
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction Cslib.Complexity
open SiteCyclicDiagram NativeSiteRecurrence SiteCoarseningWitness PacketSwaps
open ProjectedComparisonRootedSlices RelativeResetDriver NativeBottomFamily
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {σ : Bool → S}

abbrev CutPair (A : Palette.{0,v,0} S X) (σ : Bool → S) :=
  (j : Bool) → {U : Setoid (X (σ j)) // ColourInvariant (A.colour (σ j) (σ j)) U}

/-- The nonpacket guard allows two nonpacket slots, or a single
    remaining slot with the other one omitted. -/
def Safe (U : CutPair A σ) : Prop :=
  (∀ j, ¬ TwoPointClasses (U j).val) ∨ ∃ j, ∀ x y, (U j).val.r x y

variable {w : Site X σ}

def Saturated (K : Setoid (FixedSite A w)) (U : CutPair A σ) : Prop :=
  ∀ x y : FixedSite A w, (∀ j, (U j).val.r (x.val j) (y.val j)) → K.r x y

/-- Stop at equality of residual owners, not equality of real phases. -/
def OwnerTerminal (D : ∀ j, Data A (σ j)) (K : Setoid (FixedSite A w))
    (U : CutPair A σ) : Prop :=
  ∀ j k, j ≠ k → ∀ x y : FixedSite A w, K.r x y → (U k).val.r (x.val k) (y.val k) →
    (U j).val.r (x.val j) (y.val j) ∨ (D j).cut.r (x.val j) (y.val j)

/-- Each step remembers the *literal* unchanged opposite slot. -/
def Step (K : Setoid (FixedSite A w)) (U V : CutPair A σ) : Prop :=
  ∃ j k : Bool, j ≠ k ∧ U k = V k ∧ Refines (U j).val (V j).val ∧
    ¬ Refines (V j).val (U j).val ∧ Safe V ∧ Saturated K V

inductive Reachable (K : Setoid (FixedSite A w)) (U : CutPair A σ) : CutPair A σ → Prop
  | base : Reachable K U U
  | next {V W} : Reachable K U V → Step K V W → Reachable K U W

private theorem either_role {j k : Bool} (h : j ≠ k) (l : Bool) : l = j ∨ l = k := by
  cases j <;> cases k <;> cases l <;> simp_all

private theorem all_not_packet {s : S} {E : Setoid (X s)} (hi : Infinite (X s))
    (h : ∀ x y, E.r x y) : ¬ TwoPointClasses E := by
  let : Infinite (X s) := hi
  let f := Infinite.natEmbedding (X s)
  intro ht
  obtain ⟨m,_,_,cover⟩ := ht (f 0)
  have h1 := (cover (f 1) (h _ _)).resolve_left (fun he => (by decide : (1 : Nat) ≠ 0) (f.injective he))
  have h2 := (cover (f 2) (h _ _)).resolve_left (fun he => (by decide : (2 : Nat) ≠ 0) (f.injective he))
  exact (by decide : (1 : Nat) ≠ 2) (f.injective (h1.trans h2.symm))

theorem step_refines {K : Setoid (FixedSite A w)} {U V : CutPair A σ}
    (h : Step K U V) (l : Bool) : Refines (U l).val (V l).val := by
  obtain ⟨j,k,hjk,hk,hj,_,_,_⟩ := h
  rcases either_role hjk l with rfl | rfl
  · exact hj
  · rw [← hk]
    exact fun _ _ h => h

theorem reachable_valid {K : Setoid (FixedSite A w)} {U V : CutPair A σ}
    (hU : Safe U) (hs : Saturated K U) (h : Reachable K U V) : Safe V ∧ Saturated K V := by
  cases h with
  | base => exact ⟨hU,hs⟩
  | next _ h => obtain ⟨_,_,_,_,_,_,hv,hsv⟩ := h; exact ⟨hv,hsv⟩

theorem reachable_refines {K : Setoid (FixedSite A w)} {U V : CutPair A σ}
    (h : Reachable K U V) (l : Bool) : Refines (U l).val (V l).val := by
  induction h with
  | base => exact fun _ _ h => h
  | next _ h ih => exact fun x y he => step_refines h l x y (ih x y he)

/-- A property transported along individual steps is transported along
    the actual finite descent, not merely along its endpoint refinement. -/
theorem reachable_induction {K : Setoid (FixedSite A w)} {U V : CutPair A σ}
    (h : Reachable K U V) (P : CutPair A σ → Prop) (h₀ : P U)
    (next : ∀ V W, P V → Step K V W → P W) : P V := by
  induction h with
  | base => exact h₀
  | next _ hs ih => exact next _ _ ih hs

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : RecurrentRanks A)

include hn hh hno hre in
/-- A genuinely different-owner witness licenses a strict coarsening.
    No classifier at a nonconstant hidden packet anchor is invoked. -/
theorem owner_step (D : ∀ j, Data A (σ j)) (K : Setoid (FixedSite A w))
    (hK : Invariant (siteAction w) K) (U : CutPair A σ) (hU : Safe U) (hs : Saturated K U)
    (j k : Bool) (hjk : j ≠ k) (x y : FixedSite A w) (hxy : K.r x y)
    (hk : (U k).val.r (x.val k) (y.val k)) (hj : ¬ (U j).val.r (x.val j) (y.val j))
    (ho : ¬ (D j).cut.r (x.val j) (y.val j)) : ∃ V, Step K U V := by
  classical
  have ker (a b : FixedSite A w) (hb : (U k).val.r (a.val k) (b.val k))
      (ha : (U j).val.r (a.val j) (b.val j)) : K.r a b := by
    apply hs
    intro l
    rcases either_role hjk l with rfl | rfl
    · exact ha
    · exact hb
  have ready (ht : TwoPointClasses (U k).val) (hi : Infinite (X (σ k))) : False := by
    rcases hU with he | ⟨l,hl⟩
    · exact he k ht
    · rcases either_role hjk l with rfl | rfl
      · exact hj (hl _ _)
      · exact all_not_packet hi hl ht
  obtain ⟨F,hF,hUF,hcut⟩ := normal_slice hn hh hno w hre j k (U j).val (U j).property
    (U k).val (U k).property K hK ker (fun ht hi _ _ _ _ => (ready ht hi).elim)
  have hfxy : F.r (x.val j) (y.val j) := (hcut x y hk).mp hxy
  have hnF : ¬ TwoPointClasses F := fun ht => ho ((D j).floor F hF ht _ _ hfxy)
  let V : CutPair A σ := Function.update U j ⟨F,hF⟩
  have hvj : V j = ⟨F,hF⟩ := Function.update_self j _ U
  have hvk : V k = U k := Function.update_of_ne hjk.symm _ _
  have hv (l : Bool) : Refines (U l).val (V l).val := by
    rcases either_role hjk l with rfl | rfl
    · rw [hvj]; exact hUF
    · rw [hvk]; exact fun _ _ h => h
  refine ⟨V,j,k,hjk,hvk.symm,hv j,?_,?_,?_⟩
  · intro hback
    apply hj (hback _ _ ?_)
    rwa [hvj]
  · rcases hU with he | ⟨l,hl⟩
    · left
      intro l
      rcases either_role hjk l with rfl | rfl
      · rw [hvj]; exact hnF
      · rw [hvk]; exact he _
    · exact Or.inr ⟨l,fun a b => hv l a b (hl a b)⟩
  · intro a b hab
    have ha := hab j
    have hb := hab k
    rw [hvj] at ha
    rw [hvk] at hb
    exact (hcut a b hb).mpr ha

include hn hh hno hre in
theorem progress (D : ∀ j, Data A (σ j)) (K : Setoid (FixedSite A w))
    (hK : Invariant (siteAction w) K) (U : CutPair A σ) (hU : Safe U) (hs : Saturated K U)
    (h : ¬ OwnerTerminal D K U) : ∃ V, Step K U V := by
  classical
  simp only [OwnerTerminal,not_forall,not_or] at h
  obtain ⟨j,k,hjk,x,y,hxy,hk,hj,ho⟩ := h
  exact owner_step hn hh hno hre D K hK U hU hs j k hjk x y hxy hk hj ho

omit [Finite S] [DecidableEq S] [∀ s, Countable (X s)] in
def score (U : CutPair A σ) : Nat :=
  (cutColours (A := A) (σ false) (U false).val).card +
  (cutColours (A := A) (σ true) (U true).val).card

omit [Finite S] [DecidableEq S] [∀ s, Countable (X s)] in
theorem step_score {K : Setoid (FixedSite A w)} {U V : CutPair A σ}
    (h : Step K U V) : score U < score V := by
  obtain ⟨j,k,hjk,hk,hj,hn,_,_⟩ := h
  have hlt := strict_rank (σ j) (U j).property hj hn
  cases j <;> cases k <;> simp_all [score]

omit [Finite S] [DecidableEq S] [∀ s, Countable (X s)] in
theorem score_bounded (U : CutPair A σ) : score U ≤
    (cutColours (A := A) (σ false) (allCut (X := X) (σ false))).card +
    (cutColours (A := A) (σ true) (allCut (X := X) (σ true))).card := by
  apply Nat.add_le_add <;> apply Finset.card_le_card <;> apply cutColours_subset <;> exact fun _ _ _ => trivial

include hn hh hno hre in
/-- The actual guarded descent has a terminal finite path. -/
theorem terminate (D : ∀ j, Data A (σ j)) (K : Setoid (FixedSite A w))
    (hK : Invariant (siteAction w) K) (U : CutPair A σ) (hU : Safe U) (hs : Saturated K U) :
    ∃ V, Reachable K U V ∧ Safe V ∧ Saturated K V ∧ OwnerTerminal D K V := by
  classical
  let bound := (cutColours (A := A) (σ false) (allCut (X := X) (σ false))).card +
    (cutColours (A := A) (σ true) (allCut (X := X) (σ true))).card
  let P (n : Nat) := ∃ V : CutPair A σ, Reachable K U V ∧ score V = n
  have p₀ : P (score U) := ⟨U,Reachable.base,rfl⟩
  obtain ⟨V,hV,hmax⟩ := Nat.findGreatest_spec (P := P) (score_bounded U) p₀
  obtain ⟨hv,hsv⟩ := reachable_valid hU hs hV
  refine ⟨V,hV,hv,hsv,?_⟩
  by_contra ht
  obtain ⟨W,hW⟩ := progress hn hh hno hre D K hK V hv hsv ht
  have hlt := step_score hW
  have pnew : P (score W) := ⟨W,Reachable.next hV hW,rfl⟩
  have hb := Nat.le_findGreatest (P := P) (score_bounded W) pnew
  omega

end
end NspFormalization.ProjectedComparisonPhaseSafeDescent
