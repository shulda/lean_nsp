import NspFormalization.BulatovComponents
import NspFormalization.FiniteCSPMarotiRows
import NspFormalization.FiniteGMM

namespace NspFormalization.FiniteCSPMarotiLevel

open BulatovComponents (Step select)
open BulatovPairTerms
open DirectedWalks (Directed StronglyConnected)
open FiniteCSPMarotiRows (Closed Expanded expandedDomains permutationalValues)
open FiniteGMM (OnPair SemilatticeFree)
open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3)

universe u v
variable {A : Type u} {V : Type v}

/-- The normalized binary term used in the Maróti reduction. -/
def binary (w : A → A → A → A) (a b : A) : A := binaryTerm.eval w ![a,b]

variable {w : A → A → A → A}

theorem binary_conservative (hc : Term.Conservative w) (a b : A) :
    binary w a b = a ∨ binary w a b = b := by
  obtain ⟨i,hi⟩ := binaryTerm.eval_mem w hc ![a,b]
  fin_cases i <;> simp_all [binary]

theorem binary_closed [DecidableEq A] (hc : Term.Conservative w) (D : V → Finset A) :
    Closed (binary w) D := by
  intro x a b ha hb
  rcases binary_conservative hc a b with h | h <;> rwa [h]

theorem binary_idem (hw : WNU3 w) (a : A) : binary w a a = a := by
  simp [binary,binaryTerm,Term.eval,(hw a a).1]

theorem binary_absorb_left (hc : Term.Conservative w) (hw : WNU3 w) (a b : A) :
    binary w a (binary w a b) = binary w a b := by
  obtain ⟨k,hb,_,_,_⟩ := normalized_on_pair hc hw a b
  have hab : binary w a b = pairValue a b (binaryBehaviour k ![false,true]) := by
    simpa [binary,binaryTerm,Term.eval,pairValue] using hb ![false,true]
  cases k <;> simp [binaryBehaviour,pairValue] at hab <;> simp [hab,binary_idem hw]

/-- On a distinct pair, choosing the right argument in the normalized binary
    term yields a semilattice edge out of the left argument. -/
private theorem eq_of_binary_right_of_step (hc : Term.Conservative w) (hw : WNU3 w)
    {a b : A} (hb : binary w a b = b) (he : Step w b a) : b = a := by
  obtain ⟨k,hn,_,_,hs⟩ := normalized_on_pair hc hw a b
  have hab : binary w a b = pairValue a b (binaryBehaviour k ![false,true]) := by
    simpa [binary,binaryTerm,Term.eval,pairValue] using hn ![false,true]
  have hsel : select w a b = pairValue a b (selectionBehaviour k ![false,true]) := by
    simpa [select,selectionTerm,Term.eval,pairValue] using hs ![false,true]
  change select w a b = a at he
  cases k <;> simp [binaryBehaviour,selectionBehaviour,pairValue] at hab hsel <;>
    first | exact (hab.symm.trans hb).symm | exact hsel.symm.trans he

private theorem binary_eval_onPair {a b : A} {k : PairKind} (h : OnPair w a b k)
    (x y : Bool) : binary w (pairValue a b x) (pairValue a b y) =
      pairValue a b (binaryBehaviour k ![x,y]) := by
  have he := (Term.eval_map (pairOp k) w (pairValue a b)
    (fun p q r => (h p q r).symm) binaryTerm ![x,y]).symm
  have hp : binaryTerm.eval (pairOp k) ![x,y] = binaryBehaviour k ![x,y] := by
    cases k <;> cases x <;> cases y <;>
      simp [binaryTerm,Term.eval,pairOp,binaryBehaviour]
  rw [hp] at he
  simpa [binary,binaryTerm,Term.eval] using he

section Finite

variable [DecidableEq A]

private theorem leftImage_subset (hc : Term.Conservative w)
    {D : Finset A} (a : D) : D.image (binary w a.val) ⊆ D := by
  intro b hb
  obtain ⟨c,hc',rfl⟩ := Finset.mem_image.mp hb
  rcases binary_conservative hc a.val c with h | h <;> rw [h]
  · exact a.property
  · exact hc'

/-- In a nonsingleton strongly connected domain, every left translation has
    a proper image. The walk is taken inside the current domain. -/
theorem leftImage_card_lt (hc : Term.Conservative w) (hw : WNU3 w)
    {D : Finset A} (hD : StronglyConnected (fun a b : D => Step w a.val b.val))
    (hn : 1 < D.card) (a : D) : (D.image (binary w a.val)).card < D.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨leftImage_subset hc a,?_⟩
  intro he
  have hfix (b : D) : binary w a.val b.val = b.val := by
    have hb : b.val ∈ D.image (binary w a.val) := he.symm ▸ b.property
    obtain ⟨c,_,hcb⟩ := Finset.mem_image.mp hb
    rw [← hcb]
    exact binary_absorb_left hc hw a.val c
  have walk_eq {b c : D} {n : Nat}
      (hpath : Directed (fun p q : D => Step w p.val q.val) b n c) : c = a → b = a := by
    induction hpath with
    | nil => exact id
    | @cons b c d n hstep _ ih =>
      intro hd
      have he := ih hd
      subst c
      exact Subtype.ext (eq_of_binary_right_of_step hc hw (hfix b) hstep)
  have hall (b : A) (hb : b ∈ D) : b = a.val := by
    obtain ⟨n,hpath⟩ := hD ⟨b,hb⟩ a
    exact congrArg Subtype.val (walk_eq hpath rfl)
  have hsingle : D ⊆ {a.val} := by
    intro b hb
    exact Finset.mem_singleton.mpr (hall b hb)
  have hcard := Finset.card_le_card hsingle
  simp at hcard
  omega

/-- A semilattice pair gives a collision in the right translation by its
    upper endpoint, so neither kind of pair can occur in the direct restriction. -/
theorem permutationalValues_semilatticeFree (hc : Term.Conservative w) (hw : WNU3 w)
    (D : V → Finset A) :
    SemilatticeFree (fun x => (permutationalValues (binary w) D x : Set A)) w := by
  intro a b hab
  rintro ⟨x,ha,hb⟩
  have hD := binary_closed hc D
  let p : D x := ⟨a,(Finset.mem_filter.mp (show a ∈ permutationalValues (binary w) D x from ha)).1⟩
  let q : D x := ⟨b,(Finset.mem_filter.mp (show b ∈ permutationalValues (binary w) D x from hb)).1⟩
  have hp := (FiniteCSPMarotiRows.mem_permutationalValues (binary w) D hD x p).mp ha
  have hq := (FiniteCSPMarotiRows.mem_permutationalValues (binary w) D hD x q).mp hb
  constructor
  · intro hm
    have he : binary w b a = a := by
      simpa [pairValue,binaryBehaviour] using binary_eval_onPair hm true false
    have hinj := Finite.injective_iff_surjective.mpr hp
    have hc' : FiniteCSPMarotiRows.rightTranslation (binary w) D hD x p p =
        FiniteCSPMarotiRows.rightTranslation (binary w) D hD x p q :=
      Subtype.ext ((binary_idem hw a).trans he.symm)
    exact hab (congrArg Subtype.val (hinj hc'))
  · intro hj
    have he : binary w a b = b := by
      simpa [pairValue,binaryBehaviour] using binary_eval_onPair hj false true
    have hinj := Finite.injective_iff_surjective.mpr hq
    have hc' : FiniteCSPMarotiRows.rightTranslation (binary w) D hD x q p =
        FiniteCSPMarotiRows.rightTranslation (binary w) D hD x q q :=
      Subtype.ext (he.trans (binary_idem hw b).symm)
    exact hab (congrArg Subtype.val (hinj hc'))

end Finite

private abbrev DomainFree (w : A → A → A → A) (D : Finset A) : Prop :=
  SemilatticeFree (fun _ : Unit => (D : Set A)) w

private theorem domainFree_mono {D E : Finset A} (h : D ⊆ E) (hf : DomainFree w E) :
    DomainFree w D := by
  intro a b hab
  rintro ⟨_,ha,hb⟩
  exact hf a b hab ⟨(),h ha,h hb⟩

private theorem card_gt_one_of_not_free {D : Finset A} (h : ¬ DomainFree w D) : 1 < D.card := by
  by_contra! hsmall
  apply h
  intro a b hab
  rintro ⟨_,ha,hb⟩
  exact (hab (Finset.card_le_one.mp hsmall a ha b hb)).elim

private noncomputable def nonfreeSize (w : A → A → A → A) (D : Finset A) : Nat := by
  classical
  exact if DomainFree w D then 0 else D.card

private theorem nonfreeSize_mono {D E : Finset A} (h : D ⊆ E) :
    nonfreeSize w D ≤ nonfreeSize w E := by
  classical
  by_cases hd : DomainFree w D
  · simp [nonfreeSize,hd]
  have he : ¬ DomainFree w E := fun he => hd (domainFree_mono h he)
  simpa [nonfreeSize,hd,he] using Finset.card_le_card h

/-- The branching depth measure is the largest current domain containing
    a semilattice pair, with value zero when there is no such domain. -/
noncomputable def semilatticeLevel [Fintype V] (w : A → A → A → A) (D : V → Finset A) : Nat :=
  Finset.univ.sup (fun x => nonfreeSize w (D x))

theorem semilatticeLevel_le_card [Fintype V] [Fintype A] (D : V → Finset A) :
    semilatticeLevel w D ≤ Fintype.card A := by
  classical
  apply Finset.sup_le
  intro x _
  by_cases hx : DomainFree w (D x)
  · simp [nonfreeSize,hx]
  · simpa [nonfreeSize,hx] using (Finset.card_le_univ (D x))

theorem semilatticeLevel_eq_zero_iff [Fintype V] (D : V → Finset A) :
    semilatticeLevel w D = 0 ↔ SemilatticeFree (fun x => (D x : Set A)) w := by
  classical
  rw [semilatticeLevel,Finset.sup_eq_zero]
  constructor
  · intro h a b hab
    rintro ⟨x,ha,hb⟩
    have hf : DomainFree w (D x) := by
      by_contra hn
      have hcard : (D x).card = 0 := by
        simpa [nonfreeSize,hn] using h x (Finset.mem_univ _)
      exact (Nat.not_lt_zero 1) (hcard ▸ card_gt_one_of_not_free hn)
    exact hf a b hab ⟨(),ha,hb⟩
  · intro h x _
    have hf : DomainFree w (D x) := by
      intro a b hab
      rintro ⟨_,ha,hb⟩
      exact h a b hab ⟨x,ha,hb⟩
    simp [nonfreeSize,hf]

theorem semilatticeLevel_mono {U : Type*} [Fintype V] [Fintype U]
    {D : U → Finset A} {E : V → Finset A}
    (j : U → V) (h : ∀ x, D x ⊆ E (j x)) :
    semilatticeLevel w D ≤ semilatticeLevel w E := by
  unfold semilatticeLevel
  apply Finset.sup_le
  intro x _
  exact (nonfreeSize_mono (h x)).trans
    (Finset.le_sup (f := fun y => nonfreeSize w (E y)) (Finset.mem_univ (j x)))

theorem semilatticeLevel_le_of_subsets_or_small {U : Type*} [Fintype V] [Fintype U]
    {D : U → Finset A} {E : V → Finset A} (j : U → V)
    (h : ∀ x, D x ⊆ E (j x) ∨ (D x).card ≤ 1) : semilatticeLevel w D ≤ semilatticeLevel w E := by
  classical
  unfold semilatticeLevel
  apply Finset.sup_le
  intro x _
  rcases h x with hsub | hsmall
  · exact (nonfreeSize_mono hsub).trans
      (Finset.le_sup (f := fun y => nonfreeSize w (E y)) (Finset.mem_univ (j x)))
  · have hf : DomainFree w (D x) := fun _ _ hab ⟨_,ha,hb⟩ =>
      (hab (Finset.card_le_one.mp hsmall _ ha _ hb)).elim
    simp [nonfreeSize,hf]

theorem semilatticeLevel_permutationalValues_eq_zero [DecidableEq A] [Fintype V]
    (hc : Term.Conservative w) (hw : WNU3 w) (D : V → Finset A) :
    semilatticeLevel w (permutationalValues (binary w) D) = 0 :=
  (semilatticeLevel_eq_zero_iff _).mpr (permutationalValues_semilatticeFree hc hw D)

/-- Connectivity is needed only for a domain of maximal nonfree size. -/
def MaximalNonfreeConnected [Fintype V] (w : A → A → A → A) (D : V → Finset A) : Prop :=
  ∀ x, ¬ DomainFree w (D x) → (D x).card = semilatticeLevel w D →
    StronglyConnected (fun a b : D x => Step w a.val b.val)

/-- Shrinking domains at the same level leaves each maximal nonfree domain
    equal to its original domain. A local shrink cannot spoil connectivity
    at that level. -/
theorem maximalNonfreeConnected_of_restriction [Fintype V] {D E : V → Finset A}
    (h : MaximalNonfreeConnected w D) (hsub : ∀ x, E x ⊆ D x)
    (hlevel : semilatticeLevel w E = semilatticeLevel w D) : MaximalNonfreeConnected w E := by
  classical
  intro x hx hxe
  have hn : ¬ DomainFree w (D x) := fun hfree => hx (domainFree_mono (hsub x) hfree)
  have hD : nonfreeSize w (D x) ≤ semilatticeLevel w D :=
    Finset.le_sup (f := fun z => nonfreeSize w (D z)) (Finset.mem_univ x)
  have hcard : (D x).card ≤ (E x).card := by
    simpa only [nonfreeSize,hn,ite_false,← hlevel,← hxe] using hD
  have hEQ : E x = D x := Finset.eq_of_subset_of_card_le (hsub x) hcard
  have hd : (D x).card = semilatticeLevel w D := hEQ ▸ hxe.trans hlevel
  rw [hEQ]
  exact h x hn hd

/-- A maximal nonfree domain shrinks under every left translation. The
    other domains are already below the level and remain below it. -/
theorem semilatticeLevel_expanded_lt_of_maximal [DecidableEq A] [Fintype V]
    (hc : Term.Conservative w) (hw : WNU3 w) (D : V → Finset A)
    (hconn : MaximalNonfreeConnected w D)
    (hn : 0 < semilatticeLevel w D) :
    semilatticeLevel w (expandedDomains (binary w) D) < semilatticeLevel w D := by
  classical
  change Finset.univ.sup
    (fun z : Expanded D => nonfreeSize w (expandedDomains (binary w) D z)) <
    semilatticeLevel w D
  apply (Finset.sup_lt_iff hn).mpr
  rintro ⟨x,a⟩ _
  change nonfreeSize w ((D x).image (binary w a.val)) < semilatticeLevel w D
  by_cases hf : DomainFree w ((D x).image (binary w a.val))
  · simpa [nonfreeSize,hf] using hn
  have hd : ¬ DomainFree w (D x) := fun h =>
    hf (domainFree_mono (leftImage_subset hc a) h)
  have hle : nonfreeSize w (D x) ≤ semilatticeLevel w D :=
    Finset.le_sup (f := fun y => nonfreeSize w (D y)) (Finset.mem_univ x)
  simp only [nonfreeSize,hd,ite_false] at hle
  have hlt : ((D x).image (binary w a.val)).card < semilatticeLevel w D := by
    by_cases he : (D x).card = semilatticeLevel w D
    · exact (leftImage_card_lt hc hw (hconn x hd he) (card_gt_one_of_not_free hd) a).trans_le hle
    · exact Finset.card_image_le.trans_lt (lt_of_le_of_ne hle he)
  simpa [nonfreeSize,hf] using hlt

theorem semilatticeLevel_expanded_lt [DecidableEq A] [Fintype V]
    (hc : Term.Conservative w) (hw : WNU3 w) (D : V → Finset A)
    (hconn : ∀ x, ¬ SemilatticeFree (fun _ : Unit => (D x : Set A)) w →
      StronglyConnected (fun a b : D x => Step w a.val b.val))
    (hn : 0 < semilatticeLevel w D) :
    semilatticeLevel w (expandedDomains (binary w) D) < semilatticeLevel w D :=
  semilatticeLevel_expanded_lt_of_maximal hc hw D (fun x hx _ => hconn x hx) hn

/-- A strand call can keep the level if it makes the maximal nonfree
    domains connected. A Maróti test always decreases the level. -/
noncomputable def branchRank [Fintype V] (w : A → A → A → A) (D : V → Finset A) : Nat := by
  classical
  exact 2 * semilatticeLevel w D + if MaximalNonfreeConnected w D then 0 else 1

theorem branchRank_le [Fintype V] [Fintype A] (D : V → Finset A) :
    branchRank w D ≤ 2 * Fintype.card A + 1 := by
  classical
  have hl := semilatticeLevel_le_card (w := w) D
  unfold branchRank
  split <;> omega

theorem branchRank_lt_of_level_lt {U : Type*} [Fintype V] [Fintype U]
    {D : V → Finset A} {E : U → Finset A} (h : semilatticeLevel w E < semilatticeLevel w D) :
    branchRank w E < branchRank w D := by
  classical
  unfold branchRank
  split <;> split <;> omega

theorem branchRank_strand_lt {U : Type*} [Fintype V] [Fintype U]
    {D : V → Finset A} {E : U → Finset A} (h : semilatticeLevel w E ≤ semilatticeLevel w D)
    (hD : ¬ MaximalNonfreeConnected w D) (hE : MaximalNonfreeConnected w E) :
    branchRank w E < branchRank w D := by
  classical
  simp only [branchRank,hE,ite_true,hD,ite_false]
  omega

theorem branchRank_restriction_le [Fintype V] {D E : V → Finset A} (hsub : ∀ x, E x ⊆ D x) :
    branchRank w E ≤ branchRank w D := by
  classical
  have h := semilatticeLevel_mono (w := w) id hsub
  by_cases he : semilatticeLevel w E = semilatticeLevel w D
  · by_cases hD : MaximalNonfreeConnected w D
    · have hE := maximalNonfreeConnected_of_restriction hD hsub he
      simp [branchRank,he,hD,hE]
    · simp [branchRank,he,hD]
      split <;> omega
  · exact (branchRank_lt_of_level_lt (lt_of_le_of_ne h he)).le

end NspFormalization.FiniteCSPMarotiLevel
