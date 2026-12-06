import NspFormalization.SiteCyclicDiagram
import NspFormalization.SiteReturnRamsey

namespace NspFormalization.NativeSiteRecurrence
open SiteCyclicDiagram SiteReturnRamsey ReversalMoves DirectedWalks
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


variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (close_forward : ∀ {z : Fin 3 → Site X σ}, ForwardData A z →
    ∃ w : Fin 3 → Site X σ,
      (∀ i a b, Read A (w i) (w i) a b = Read A (z 0) (z 0) a b) ∧
      (∀ a b, Read A (w 0) (w 1) a b = Read A (z 0) (z 1) a b) ∧
      (∀ a b, Read A (w 1) (w 2) a b = Read A (z 0) (z 1) a b) ∧
      (∀ a b, Read A (w 2) (w 0) a b = Read A (z 0) (z 1) a b))

include close_forward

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
  obtain ⟨w,hw,h01,h12,h20⟩ := close_forward h
  let q (i : Fin 3) : FixedSite A u := ⟨w i,fun a b => (hw i a b).trans (x.property a b)⟩
  have e01 : Orbital record c (q 0) (q 1) := (funext fun a => funext fun b => h01 a b).trans hxy
  have e12 : Orbital record c (q 1) (q 2) := (funext fun a => funext fun b => h12 a b).trans hxy
  have e20 : Orbital record c (q 2) (q 0) := (funext fun a => funext fun b => h20 a b).trans hxy
  exact ⟨q 0,3,by decide,.cons e01 (.cons e12 (.cons e20 (.nil _)))⟩

include hh
variable [∀ s t, Finite (A.Colour s t)]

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
  exact SiteReturnRamsey.point_recurrence (pair_data hh u) (returns_of_forward close_forward u)

end NspFormalization.NativeSiteRecurrence
