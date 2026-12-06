import NspFormalization.SiteCyclicDiagram
import NspFormalization.SiteReturnRamsey
import NspFormalization.ExteriorRankMenu
import NspFormalization.RankBalancedReversal

namespace NspFormalization.NativeSiteRecurrence
open SiteCyclicDiagram SiteReturnRamsey ReversalMoves CutGeometry TopCuts
open RankTransversal RankOrdered PacketSwaps Cslib.Complexity DirectedWalks
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {σ : Bool → S}

/-- The actual orbit of one two-role site, in the original sorts. -/
abbrev FixedSite (A : Palette S X) (u : Site X σ) :=
  {x : Site X σ // ∀ a b, Read A x x a b = Read A u u a b}

abbrev PairRecord (A : Palette S X) (σ : Bool → S) := (a b : Bool) → A.Colour (σ a) (σ b)

def record {u : Site X σ} (x y : FixedSite A u) : PairRecord A σ :=
  fun a b => Read A x.val y.val a b

def act {u : Site X σ} (g : Relabelling A) (x : FixedSite A u) : FixedSite A u :=
  ⟨fun a => g.forward (σ a) (x.val a),fun a b => (g.preserves _ _ _ _).trans (x.property a b)⟩

private def pairTuple (x y : Site X σ) : Assignment (Slots.{v} σ 2) X := by
  intro s j
  rcases j with ⟨⟨⟨i,a⟩,ha⟩⟩
  subst s
  exact if i = 0 then x a else y a

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

/-- A single actual relabelling aligns both sites, even when roles or
    positions coincide. No extra automorphisms of a copied sort are used. -/
theorem pair_align (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {u : Site X σ} (x y z w : FixedSite A u) (he : record x y = record z w) :
    ∃ g : Relabelling A, act g x = z ∧ act g y = w := by
  have hforward (a b : Bool) : Read A x.val y.val a b = Read A z.val w.val a b :=
    congrFun (congrFun he a) b
  have hback (a b : Bool) : Read A y.val x.val a b = Read A w.val z.val a b :=
    (A.colour_converse _ _ _ _).trans
      ((congrArg (A.converse _ _) (hforward b a)).trans (A.colour_converse _ _ _ _).symm)
  have hc : ∀ s t i j, A.colour s t (pairTuple x.val y.val s i) (pairTuple x.val y.val t j) =
      A.colour s t (pairTuple z.val w.val s i) (pairTuple z.val w.val t j) := by
    rintro s t ⟨⟨⟨i,a⟩,ha⟩⟩ ⟨⟨⟨j,b⟩,hb⟩⟩
    subst s; subst t
    rcases fin2_cases i with rfl|rfl <;> rcases fin2_cases j with rfl|rfl
    · exact (x.property a b).trans (z.property a b).symm
    · exact hforward a b
    · exact hback a b
    · exact (y.property a b).trans (w.property a b).symm
  obtain ⟨g,hg⟩ := relocates_of_homogeneous hh (slots_finite σ 2)
    (pairTuple x.val y.val) (pairTuple z.val w.val) hc
  refine ⟨g,Subtype.ext (funext fun a => ?_),Subtype.ext (funext fun a => ?_)⟩
  · exact hg (σ a) (slot σ 0 a)
  · exact hg (σ a) (slot σ 1 a)

theorem pair_data (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (u : Site X σ) : PairData (act (A := A) (u := u)) record := by
  constructor
  · intro x y
    have he : record x x = record y y := funext fun a => funext fun b =>
      (x.property a b).trans (y.property a b).symm
    obtain ⟨g,hg,_⟩ := pair_align hh x x y y he
    exact ⟨g,hg⟩
  · intro g x y
    exact funext fun a => funext fun b => g.preserves _ _ _ _
  · exact pair_align hh

section Native
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hh hno

/-- A nonidentity transitive monochromatic triangle cannot occur at the
    two-point matching floor. Select its actual adjacent rank. -/
theorem rank_of_triangle {s : S} {r : A.Colour s s} (hr : r ≠ A.identity s)
    (hm : Triangle A s s s r r r) :
    ∃ E H : Setoid (X s), Adjacent (A := A) E H ∧ AboveFloor A s E ∧ RankColour E H r := by
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := hm
  have hne (a b : X s) (h : A.colour s s a b = r) : a ≠ b :=
    fun e => hr (h.symm.trans ((A.identity_iff _ _ _).mpr e))
  have chain (E H : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
      (hH : ColourInvariant (A.colour s s) H) : Refines E H ∨ Refines H E :=
    StandardNonhard.comparable hno hh E H hE hH
  let D : Setoid (X s) := Setoid.ker id
  have hD : ColourInvariant (A.colour s s) D := by
    intro a b c d he
    change a = b ↔ c = d
    rw [← A.identity_iff s a b,← A.identity_iff s c d,he]
  obtain ⟨E,H,k,_,hH,hE⟩ := ExteriorRankMenu.adjacent_of_pair chain hD (x := x) (y := y) (hne x y hxy)
  refine ⟨E,H,k,?_,x,y,hxy,hH,hE⟩
  intro G hG htwo
  have hGxy : ¬ G.r x y := by
    intro he
    have hxzG := (hG x y x z (hxy.trans hxz.symm)).mp he
    obtain ⟨m,_,_,hm⟩ := htwo x
    have hy := (hm y he).resolve_left (hne x y hxy).symm
    have hz := (hm z hxzG).resolve_left (hne x z hxz).symm
    exact hne y z hyz (hy.trans hz.symm)
  have hnot : ¬ Refines H G := fun h => hGxy (h x y hH)
  exact k.maximal G hG ((chain G H hG k.upper).resolve_right hnot) hnot

omit hh hno

/-- Recurrence of the ranks used by the two-role argument. -/
def RecurrentRanks (A : Palette.{0,v,0} S X) : Prop :=
  ∀ s (E H : Setoid (X s)), Adjacent (A := A) E H → AboveFloor A s E → RankRecurrent.Recurrent (A := A) E H

theorem recurrentRanks_of_self (hr : ∀ s (r : A.Colour s s), (∃ x y, A.colour s s x y = r) →
    TransversalRecurrence.Returns (fun x y : X s => A.colour s s x y = r)) : RecurrentRanks A := by
  intro s E H _ _ r ⟨x,y,hxy,_,_⟩
  exact hr s r ⟨x,y,hxy⟩

variable (hre : RecurrentRanks A)
include hn hh hno hre

/-- Cyclic monochromatic triangles, including the identity case. -/
theorem cyclic_of_mono {s : S} {r : A.Colour s s} (hm : Triangle A s s s r r r) :
    Triangle A s s s r r (A.converse s s r) := by
  by_cases he : r = A.identity s
  · obtain ⟨x,y,z,hxy,hyz,hxz⟩ := hm
    have h : x = y := (A.identity_iff _ _ _).mp (hxy.trans he)
    have hc : A.converse s s r = r := by
      calc
        _ = A.converse s s (A.colour s s x y) := congrArg (A.converse s s) hxy.symm
        _ = A.colour s s y x := (A.colour_converse _ _ _ _).symm
        _ = r := by simpa only [h] using hxy
    rw [hc]
    exact ⟨x,y,z,hxy,hyz,hxz⟩
  · obtain ⟨E,H,k,hf,hr⟩ := rank_of_triangle hh hno he hm
    obtain ⟨o,_,_,_,_⟩ := hm
    exact (RankRecurrent.mono_and_cyclic hn hh hno k o hf (hre s E H k hf) hr).2

/-- Balanced menu swapping for every realized transitive monochromatic
    self colour, with identity handled directly. -/
theorem swap_of_mono {s t : S} [Infinite (X s)] {r : A.Colour s s}
    (hm : Triangle A s s s r r r) {p q : A.Colour s t}
    (hpp : Menu p p r) (hqq : Menu q q r) (hpq : Menu p q r) : Menu q p r := by
  by_cases he : r = A.identity s
  · obtain ⟨x,y,z,hxy,hy,hx⟩ := hpq
    have h : x = y := (A.identity_iff _ _ _).mp (hxy.trans he)
    have hp : p = q := by
      rw [← hx, ← hy, h]
    simpa only [hp] using hpp
  · obtain ⟨E,H,k,hf,hr⟩ := rank_of_triangle hh hno he hm
    obtain ⟨o,_,_,_,_⟩ := hm
    exact (RankBalancedReversal.menu_swap_iff hn hh hno k o hf (hre s E H k hf) hr hpp hqq).mp hpq

variable (hinf : ∀ a : Bool, Infinite (X (σ a)))
include hinf

/-- Discharge the two cyclic-diagram inputs directly from a forward triple. -/
theorem close_forward {z : Fin 3 → Site X σ} (h : ForwardData A z) :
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
    let : Infinite (X (σ a)) := hinf a
    exact swap_of_mono hn hh hno hre (mono a) hpp hqq hpq

/-- Positive return in each pair record possessing a forward triple. -/
theorem returns_of_forward (u : Site X σ) (c : PairRecord A σ)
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
  obtain ⟨w,hw,h01,h12,h20⟩ := close_forward hn hh hno hre hinf h
  let q (i : Fin 3) : FixedSite A u := ⟨w i,fun a b => (hw i a b).trans (x.property a b)⟩
  have e01 : Orbital record c (q 0) (q 1) := (funext fun a => funext fun b => h01 a b).trans hxy
  have e12 : Orbital record c (q 1) (q 2) := (funext fun a => funext fun b => h12 a b).trans hxy
  have e20 : Orbital record c (q 2) (q 0) := (funext fun a => funext fun b => h20 a b).trans hxy
  exact ⟨q 0,3,by decide,.cons e01 (.cons e12 (.cons e20 (.nil _)))⟩

/-- All actual orbitals of the relabelling action on a fixed two-role
    site admit backward walks in that same orbital. -/
theorem point_recurrence (u : Site X σ) : AlternatingWalks.PointRecurrence (act (A := A) (u := u)) := by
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
  exact SiteReturnRamsey.point_recurrence (pair_data hh u) (returns_of_forward hn hh hno hre hinf u)

end Native
end NspFormalization.NativeSiteRecurrence
