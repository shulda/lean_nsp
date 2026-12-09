import NspFormalization.ProjectedComparisonCuts
import NspFormalization.SafeBandRetainedTransfer

set_option maxHeartbeats 2000000

namespace NspFormalization.ProjectedSiteReturnComparison
open AgeExtensionSchedule SiteCyclicDiagram NativeSiteRecurrence SiteReturnRamsey
open SafeBandRetainedTransfer AlternatingWalks DirectedWalks Cslib.Complexity
open ReversalMoves
universe v

section Native
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : RecurrentRanks A)

omit [∀ s, Countable (X s)] in
include hh hno in
/-- The diagonal case covers all transitive monochromatic triangles of a finite
    nonhard sort, so no infinitude premise on the two roles is necessary. -/
theorem finite_mono_identity {s : S} [Finite (X s)] {r : A.Colour s s}
    (hm : Triangle A s s s r r r) : r = A.identity s := by
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := hm
  rcases StandardNonhard.finite_no_three hno hh s x y z with he | he | he
  · exact hxy.symm.trans ((A.identity_iff _ _ _).mpr he)
  · exact hxz.symm.trans ((A.identity_iff _ _ _).mpr he)
  · exact hyz.symm.trans ((A.identity_iff _ _ _).mpr he)

include hn hh hno hre

/-- Extend balanced menu reversal to the finite-sort case. -/
theorem swap_of_mono_any {s t : S} {r : A.Colour s s}
    (hm : Triangle A s s s r r r) {p q : A.Colour s t}
    (hpp : Menu p p r) (hqq : Menu q q r) (hpq : Menu p q r) : Menu q p r := by
  classical
  by_cases hf : Finite (X s)
  · let : Finite (X s) := hf
    have he := finite_mono_identity hh hno hm
    obtain ⟨x,y,z,hxy,hy,hx⟩ := hpq
    have h : x = y := (A.identity_iff _ _ _).mp (hxy.trans he)
    have hp : p = q := by rw [← hx, ← hy, h]
    simpa only [hp] using hpp
  · let : Infinite (X s) := not_finite_iff_infinite.mp hf
    exact NativeSiteRecurrence.swap_of_mono hn hh hno hre hm hpp hqq hpq

variable {σ : Bool → S}

/-- Actual cyclic diagram in a normal recurrent template, even if a comparison
    has collapsed one or both roles to finite sorts. -/
theorem close_forward_any {z : Fin 3 → Site X σ} (h : ForwardData A z) :
    ∃ w : Fin 3 → Site X σ,
      (∀ i a b, Read A (w i) (w i) a b = Read A (z 0) (z 0) a b) ∧
      (∀ a b, Read A (w 0) (w 1) a b = Read A (z 0) (z 1) a b) ∧
      (∀ a b, Read A (w 1) (w 2) a b = Read A (z 0) (z 1) a b) ∧
      (∀ a b, Read A (w 2) (w 0) a b = Read A (z 0) (z 1) a b) := by
  have mono (a : Bool) : Triangle A (σ a) (σ a) (σ a) (Read A (z 0) (z 1) a a)
      (Read A (z 0) (z 1) a a) (Read A (z 0) (z 1) a a) :=
    ⟨z 0 a,z 1 a,z 2 a,rfl,h.across 1 2 (by decide) a a,h.across 0 2 (by decide) a a⟩
  apply close_sites hn h
  · intro a
    change Triangle A (σ a) (σ a) (σ a) (Read A (z 0) (z 1) a a)
      (Read A (z 0) (z 1) a a) (A.colour (σ a) (σ a) (z 1 a) (z 0 a))
    rw [A.colour_converse (σ a) (σ a) (z 0 a) (z 1 a)]
    exact cyclic_of_mono hn hh hno hre (mono a)
  · intro a b _ hpp hqq hpq
    exact swap_of_mono_any hn hh hno hre (mono a) hpp hqq hpq

/-- A common forward record returns in three steps, with no infinite-role
    assumption. -/
theorem returns_of_forward_any (u : Site X σ) (c : PairRecord A σ)
    (ht : ForwardTriple (record (u := u)) c) : Returns (Orbital (record (u := u)) c) := by
  obtain ⟨x,y,z,_,_,_,hxy,hyz,hxz⟩ := ht
  let f : Fin 3 → Site X σ := fun i => if i = 0 then x.val else if i = 1 then y.val else z.val
  have h : ForwardData A f := by
    constructor
    · intro i a b
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
      · rfl
      · exact (y.property a b).trans (x.property a b).symm
      · exact (z.property a b).trans (x.property a b).symm
    · intro i j hij a b
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;> try omega
      · rfl
      · exact congrFun (congrFun (hxz.trans hxy.symm) a) b
      · exact congrFun (congrFun (hyz.trans hxy.symm) a) b
  obtain ⟨w,hw,h01,h12,h20⟩ := close_forward_any hn hh hno hre h
  let q (i : Fin 3) : FixedSite A u := ⟨w i,fun a b => (hw i a b).trans (x.property a b)⟩
  have e01 : Orbital record c (q 0) (q 1) := (funext fun a => funext fun b => h01 a b).trans hxy
  have e12 : Orbital record c (q 1) (q 2) := (funext fun a => funext fun b => h12 a b).trans hxy
  have e20 : Orbital record c (q 2) (q 0) := (funext fun a => funext fun b => h20 a b).trans hxy
  exact ⟨q 0,3,by decide,.cons e01 (.cons e12 (.cons e20 (.nil _)))⟩

/-- Every actual site orbital is recurrent, including on finite roles. -/
theorem point_recurrence_any (u : Site X σ) : PointRecurrence (NativeSiteRecurrence.act (A := A) (u := u)) := by
  let (s t : S) : Fintype (A.Colour s t) := Fintype.ofFinite _
  let code (r : PairRecord A σ) := (r false false,r false true,r true false,r true true)
  let : Finite (A.Colour (σ false) (σ false) × A.Colour (σ false) (σ true) ×
    A.Colour (σ true) (σ false) × A.Colour (σ true) (σ true)) := Finite.of_fintype _
  let : Finite (PairRecord A σ) := Finite.of_injective code (by
    intro x y he
    funext a b
    cases a <;> cases b
    · exact congrArg Prod.fst he
    · exact congrArg (fun p => p.2.1) he
    · exact congrArg (fun p => p.2.2.1) he
    · exact congrArg (fun p => p.2.2.2) he)
  exact SiteReturnRamsey.point_recurrence (pair_data hh u) (returns_of_forward_any hn hh hno hre u)

end Native

section Comparison
open TopSlice BinaryExtraction ActualCutForest SafeBandCorrespondence
open HierarchicalProjectionReadout HierarchicalCopiedAge ProjectedOwnerReadout
open ProjectedComparisonMasks ProjectedComparisonAmalgamation ProjectedComparisonLimit
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels copy_finite projected_finite)

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable {σ : Bool → Copy P} (p : ProjectedComparisonMasks.Site H P (σ false) (σ true))

local instance sortFinite : Finite (Copy P) := copy_finite P
local instance paletteFinite (Q : Model.{0,v,0} (copyLanguage P A)) (i j : Copy P) :
    Finite (Q.palette.Colour i j) := projected_finite i.1 j.1

/-- A common finite fine lift of every role occurrence of an actual projected display. -/
theorem fine_display (ha : ExactAge H P M) {m : Nat} (z : Fin m → SiteCyclicDiagram.Site M.Point σ) :
    ∃ w : Fin m → SiteCyclicDiagram.Site X (fun a => (σ a).1),
      ∀ i j a b, pairProject H (copyLabels P (σ a)) (copyLabels P (σ b)) (w i a) (w j b) =
        Read M.palette (z i) (z j) a b := by
  obtain ⟨g,_,_,hg⟩ := lift_assignment H P M ha (slots_finite σ m) (siteDisplay z)
  exact ⟨fun i a => g (σ a) (slot σ i a),fun i j a b => hg _ _ (slot σ i a) (slot σ j b)⟩

variable {z : Fin 3 → SiteCyclicDiagram.Site M.Point σ}
variable {w : Fin 3 → SiteCyclicDiagram.Site X (fun a => (σ a).1)}
variable (hf : ForwardData M.palette z)
variable (hw : ∀ i j a b, pairProject H (copyLabels P (σ a)) (copyLabels P (σ b)) (w i a) (w j b) =
    Read M.palette (z i) (z j) a b)
variable (hl : Read M.palette (z 0) (z 0) false true = p.label)

include hf hw hl

/-- Within every site, all pairs have the reference's masks, including diagonals
    and converse. This uses the actual projected records, not just fine colours
    selected separately for the pairs. -/
theorem within_allowed (i : Fin 3) (a b : Bool) :
    FineAllowed H P p (i := σ a) (j := σ b) (w i a) (w i b) := by
  have hforward : FineAllowed H P p (i := σ false) (j := σ true) (w i false) (w i true) := by
    apply (mask_iff H P p (hw i i false true)).mp
    rw [hf.within i false true,hl]
    exact mask_site H P p
  cases a <;> cases b
  · exact fineAllowed_diag H P p (w i false)
  · exact hforward
  · exact (fineAllowed_swap H P p).mp hforward
  · exact fineAllowed_diag H P p (w i true)

/-- The rectangle of equal opposite-role parents cannot exist at a separated
    relevant level. The same proof works simultaneously at all such levels,
    rather than requiring a separately chosen largest parent. -/
theorem separated_forward {k : H.Rank} (hk : Separated H P p k)
    (a b : Bool) (hab : σ a ≠ σ b) : ¬ H.Together k (w 0 a) (w 1 b) := by
  intro h01
  have h02 := (pairProject_status H ((hw 0 2 a b).trans ((hf.across 0 2 (by decide) a b).trans (hw 0 1 a b).symm)) k).1.mpr h01
  have h12 := (pairProject_status H ((hw 1 2 a b).trans ((hf.across 1 2 (by decide) a b).trans (hw 0 1 a b).symm)) k).1.mpr h01
  have hnot := (within_allowed H P M p hf hw hl 1 a b).2 hab k hk
  apply hnot
  cases k with
  | inl r => exact (separated_not_root H P p r hk).elim
  | inr r =>
    obtain ⟨d,r⟩ := r
    have ha : σ a = σ false ∨ σ a = σ true := by cases a <;> simp
    have hb : σ b = σ false ∨ σ b = σ true := by cases b <;> simp
    have he (i j : Fin 3) := relevant_parent H P hk.1 ha hb (w i a) (w j b)
    exact (he 1 1).mpr (cross_parent_rectangle ((he 0 1).mp h01) ((he 0 2).mp h02) ((he 1 2).mp h12))

/-- Every mixed pair of the entire forward triple satisfies every separated
    level, regardless of possible conflicts at tied levels. -/
theorem separated_all (i j : Fin 3) (a b : Bool) (hab : σ a ≠ σ b)
    {k : H.Rank} (hk : Separated H P p k) : ¬ H.Together k (w i a) (w j b) := by
  intro h
  rcases lt_trichotomy i j with hij | rfl | hji
  · apply separated_forward H P M p hf hw hl hk a b hab
    exact (pairProject_status H ((hw i j a b).trans ((hf.across i j hij a b).trans (hw 0 1 a b).symm)) k).1.mp h
  · exact (within_allowed H P M p hf hw hl i a b).2 hab k hk h
  · apply separated_forward H P M p hf hw hl hk b a hab.symm
    exact (pairProject_status H ((hw j i b a).trans ((hf.across j i hji b a).trans (hw 0 1 b a).symm)) k).1.mp
      ((together_swap H).mp h)

/-- The only remaining obstacle to admission of the forward display is a
    strict pair at a thinned (tied) level. -/
theorem forward_allowed
    (hthin : ∀ a b k, Tied H P p k → ¬ H.Strict k (w 0 a) (w 1 b)) :
    SiteAllowed M (comparisonMask H P p) z := by
  intro i j a b
  have ha : σ a = σ false ∨ σ a = σ true := by cases a <;> simp
  have hb : σ b = σ false ∨ σ b = σ true := by cases b <;> simp
  refine ⟨ha,hb,(mask_iff H P p (hw i j a b)).mpr ⟨?_,fun hab k hk => separated_all H P M p hf hw hl i j a b hab hk⟩⟩
  intro k hk hs
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hthin a b k hk ((pairProject_status H ((hw i j a b).trans ((hf.across i j hij a b).trans (hw 0 1 a b).symm)) k).2.mp hs)
  · exact (within_allowed H P M p hf hw hl i a b).1 k hk hs
  · exact hthin b a k hk ((pairProject_status H ((hw j i b a).trans ((hf.across j i hji b a).trans (hw 0 1 b a).symm)) k).2.mp ((strict_swap H).mp hs))

omit hf hw hl

/-- The comparison is genuinely recurrent on every realized two-role site;
    it may have finite carriers after thinning. -/
theorem comparison_recurrence (N : Model.{0,v,0} (copyLanguage P A))
    (haM : ExactAge H P M) (haN : ExactComparisonAge H P p N)
    (hcount : Countable (Sigma N.Point))
    (hh : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette I)
    (hr : ∀ d (q : M.palette.Colour d d), (∃ x y, M.colour d d x y = q) →
      TransversalRecurrence.Returns (fun x y : M.Point d => M.colour d d x y = q)) :
    ∀ v' : SiteCyclicDiagram.Site N.Point σ,
      PointRecurrence (NativeSiteRecurrence.act (A := N.palette) (u := v')) := by
  let : Countable (Sigma N.Point) := hcount
  let : ∀ d : Copy P, Countable (N.Point d) := fun d =>
    Function.Injective.countable (f := fun x => (⟨d,x⟩ : Sigma N.Point)) (by
      intro x y he
      exact eq_of_heq (Sigma.mk.inj he).2)
  exact point_recurrence_any (fun I => limit_normal H P p M N haM haN I) hh
    (comparison_nonhard H P p M N haM haN)
    (recurrentRanks_of_self (comparison_self_returns H P p M N haM haN hr))

include hf hw hl

/-- Every forward record without a thinning conflict has a genuine return
    in the original projected model via its exact comparison. -/
theorem forward_return (N : Model.{0,v,0} (copyLanguage P A))
    (haM : ExactAge H P M) (haN : ExactComparisonAge H P p N)
    (hcount : Countable (Sigma N.Point))
    (hh : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette I)
    (hr : ∀ d (q : M.palette.Colour d d), (∃ x y, M.colour d d x y = q) →
      TransversalRecurrence.Returns (fun x y : M.Point d => M.colour d d x y = q))
    {u : SiteCyclicDiagram.Site M.Point σ} {q : PairRecord M.palette σ}
    (hu : ∀ i a b, Read M.palette (z i) (z i) a b = Read M.palette u u a b)
    (hq : ∀ a b, Read M.palette (z 0) (z 1) a b = q a b)
    (hthin : ∀ a b k, Tied H P p k → ¬ H.Strict k (w 0 a) (w 1 b)) :
    Returns (Orbital (record (A := M.palette) (u := u)) q) := by
  have ha := forward_allowed H P M p hf hw hl hthin
  apply return_of_display M N (comparisonMask H P p) (exact_restriction H P p M N haM haN)
    (comparison_recurrence H P M p N haM haN hcount hh hr) hu hq
  intro i j a b
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi,hj,ite_true,ite_false] <;>
    first | exact ha 0 0 a b | exact ha 0 1 a b | exact ha 1 0 a b | exact ha 1 1 a b

end Comparison
end NspFormalization.ProjectedSiteReturnComparison
