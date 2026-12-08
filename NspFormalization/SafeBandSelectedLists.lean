import NspFormalization.SafeBandComparisonLists
import NspFormalization.SafeBandSelfDiagram
import NspFormalization.SafeBandComparisonReturns
import NspFormalization.NativeSiteRecurrence

namespace NspFormalization.SafeBandSelectedLists
open AgeExtensionSchedule SafeBandCorrespondence SafeBandProjectedAP
open SafeBandProjectedAge SafeBandComparisonLists SafeBandSelfDiagram Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {T : Type v} {n : T → Nat}
variable (P : Scheme S n) (M : Model.{0,v,0} (copyLanguage P A)) (keep : Copy P → Prop)

/-- The selected sorts contain all their points, and the other sorts are empty.
    Testing both tags on every pair also tests the tags of isolated variables. -/
def selectedMask : Mask (L := copyLanguage P A) := fun c d _ => keep c ∧ keep d

theorem selected_exact :
    ExactRestriction M (selectedModel P M keep) (selectedMask P keep) := by
  intro V _
  constructor
  · intro g
    exact ⟨fun c i => (g c i).val,fun c d i j => ⟨(g c i).property,(g d j).property⟩,
      fun _ _ _ _ => rfl⟩
  · intro f hf
    exact ⟨fun c i => ⟨f c i,(hf c c i i).1⟩,fun _ _ _ _ => rfl⟩

variable [Finite S] [DecidableEq S] [∀ c d, Finite (A.Colour c d)]
local instance copySortFinite : Finite (Copy P) := copy_finite P
local instance copyColourFinite (c d : Copy P) : Finite ((copyLanguage P A).Colour c d) := projected_finite c.1 d.1
local instance originalColourFinite (c d : Copy P) : Finite (M.palette.Colour c d) := projected_finite c.1 d.1
local instance selectedColourFinite (c d : Copy P) : Finite ((selectedModel P M keep).palette.Colour c d) := projected_finite c.1 d.1

theorem selected_reducible :
    PolyTimeReducible (StandardNetwork.encoding (selectedModel P M keep).palette)
      (StandardNetwork.encoding M.palette) (StandardNetwork.problem (selectedModel P M keep).palette)
      (StandardNetwork.problem M.palette) :=
  polyTimeReducible M (selectedModel P M keep) (selectedMask P keep) (selected_exact P M keep)

theorem selected_nonhard
    (hM : ¬ NPHard (StandardNetwork.encoding M.palette) (StandardNetwork.problem M.palette)) :
    ¬ NPHard (StandardNetwork.encoding (selectedModel P M keep).palette)
      (StandardNetwork.problem (selectedModel P M keep).palette) :=
  fun hN => hM (hN.trans (selected_reducible P M keep))

end NspFormalization.SafeBandSelectedLists

namespace NspFormalization.SafeBandSelectedLists
open Cslib.Complexity SiteCyclicDiagram SiteReturnRamsey NativeSiteRecurrence
open AlternatingWalks DirectedWalks ReversalMoves
universe v

section Native
variable {K : Type} {Z : K → Type v} {B : Palette.{0,v,0} K Z}
variable {σ : Bool → K}
variable [Finite K] [DecidableEq K] [∀ s t, Finite (B.Colour s t)] [∀ s, Countable (Z s)]
variable (hn : ∀ F : K → Type v, TriangleNormal B F)
variable (hh : ∀ F : K → Type v, ExtendsFiniteIsomorphisms B F)
variable (hno : ¬ NPHard (StandardNetwork.encoding B) (StandardNetwork.problem B))
variable (hre : RecurrentRanks B)

omit [∀ s, Countable (Z s)] in
include hh hno in
/-- A finite role in a constant forward triple cannot have a nonidentity
    forward self colour, since nonhard finite sorts have at most two points. -/
theorem finite_role_identity {z : Fin 3 → Site Z σ} (h : ForwardData B z)
    (a : Bool) [Finite (Z (σ a))] : Read B (z 0) (z 1) a a = B.identity (σ a) := by
  rcases StandardNonhard.finite_no_three hno hh (σ a) (z 0 a) (z 1 a) (z 2 a) with he|he|he
  · exact (B.identity_iff _ _ _).mpr he
  · exact (h.across 0 2 (by decide) a a).symm.trans ((B.identity_iff _ _ _).mpr he)
  · exact (h.across 1 2 (by decide) a a).symm.trans ((B.identity_iff _ _ _).mpr he)

include hn hh hno hre in
/-- The same cyclic-diagram construction works for finite roles; only
    the infinite-role case needs the balanced reversal theorem. -/
theorem close_forward_all {z : Fin 3 → Site Z σ} (h : ForwardData B z) :
    ∃ w : Fin 3 → Site Z σ,
      (∀ i a b, Read B (w i) (w i) a b = Read B (z 0) (z 0) a b) ∧
      (∀ a b, Read B (w 0) (w 1) a b = Read B (z 0) (z 1) a b) ∧
      (∀ a b, Read B (w 1) (w 2) a b = Read B (z 0) (z 1) a b) ∧
      (∀ a b, Read B (w 2) (w 0) a b = Read B (z 0) (z 1) a b) := by
  have mono (a : Bool) : Triangle B (σ a) (σ a) (σ a) (Read B (z 0) (z 1) a a)
      (Read B (z 0) (z 1) a a) (Read B (z 0) (z 1) a a) :=
    ⟨z 0 a,z 1 a,z 2 a,rfl,h.across 1 2 (by decide) a a,h.across 0 2 (by decide) a a⟩
  apply close_sites hn h
  · intro a
    change Triangle B (σ a) (σ a) (σ a) (Read B (z 0) (z 1) a a)
      (Read B (z 0) (z 1) a a) (B.colour (σ a) (σ a) (z 1 a) (z 0 a))
    rw [B.colour_converse (σ a) (σ a) (z 0 a) (z 1 a)]
    exact cyclic_of_mono hn hh hno hre (mono a)
  · intro a b _ hpp hqq hpq
    by_cases hfin : Finite (Z (σ a))
    · let : Finite (Z (σ a)) := hfin
      have he := finite_role_identity hh hno h a
      have hp : Read B (z 0) (z 1) a b = Read B (z 1) (z 0) a b := by
        obtain ⟨x,y,t,hxy',hy,hx⟩ := hpq
        have hxye := (B.identity_iff _ _ _).mp (hxy'.trans he)
        exact hx.symm.trans (by rw [hxye]; exact hy)
      rw [← hp]
      exact hpp
    · let : Infinite (Z (σ a)) := not_finite_iff_infinite.mp hfin
      exact swap_of_mono hn hh hno hre (mono a) hpp hqq hpq

include hn hh hno hre in
/-- A positive cyclic return for every forward triple, including finite
    or repeated roles. -/
theorem returns_of_forward_all (u : Site Z σ) (c : PairRecord B σ)
    (ht : ForwardTriple (record (u := u)) c) : SiteReturnRamsey.Returns (Orbital (record (u := u)) c) := by
  obtain ⟨x,y,z,_,_,_,hxy,hyz,hxz⟩ := ht
  let f : Fin 3 → Site Z σ := fun i => if i = 0 then x.val else if i = 1 then y.val else z.val
  have h : ForwardData B f := by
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
  obtain ⟨w,hw,h01,h12,h20⟩ := close_forward_all hn hh hno hre h
  let q (i : Fin 3) : FixedSite B u := ⟨w i,fun a b => (hw i a b).trans (x.property a b)⟩
  have e01 : Orbital record c (q 0) (q 1) := (funext fun a => funext fun b => h01 a b).trans hxy
  have e12 : Orbital record c (q 1) (q 2) := (funext fun a => funext fun b => h12 a b).trans hxy
  have e20 : Orbital record c (q 2) (q 0) := (funext fun a => funext fun b => h20 a b).trans hxy
  exact ⟨q 0,3,by decide,.cons e01 (.cons e12 (.cons e20 (.nil _)))⟩

include hn hh hno hre in
/-- Actual orbital recurrence without imposing infinite endpoint sorts. -/
theorem all_point_recurrence (u : Site Z σ) : PointRecurrence (NativeSiteRecurrence.act (A := B) (u := u)) := by
  let (s t : K) : Fintype (B.Colour s t) := Fintype.ofFinite _
  let code (r : PairRecord B σ) := (r false false,r false true,r true false,r true true)
  let : Finite (B.Colour (σ false) (σ false) × B.Colour (σ false) (σ true) ×
    B.Colour (σ true) (σ false) × B.Colour (σ true) (σ true)) := Finite.of_fintype _
  let : Finite (PairRecord B σ) := Finite.of_injective code (by
    intro x y he
    funext a b
    cases a <;> cases b
    · exact congrArg Prod.fst he
    · exact congrArg (fun p => p.2.1) he
    · exact congrArg (fun p => p.2.2.1) he
    · exact congrArg (fun p => p.2.2.2) he)
  exact SiteReturnRamsey.point_recurrence (pair_data hh u) (returns_of_forward_all hn hh hno hre u)

end Native
end NspFormalization.SafeBandSelectedLists

namespace NspFormalization.SafeBandSelectedLists
open AgeExtensionSchedule SafeBandCorrespondence SafeBandProjectedAP SafeBandProjectedAge
open SafeBandComparisonAges SafeBandDisjointAge SafeBandComparisonLists SafeBandComparisonReturns
open SafeBandSelfDiagram SafeBandRecurrence SafeBandListReduction TopSlice
open Cslib.Complexity SiteCyclicDiagram NativeSiteRecurrence AlternatingWalks
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y T : Type v} {C : Chart A Y} {n : T → Nat}
variable (P : Scheme S n)
variable [Finite S] [DecidableEq S] [∀ c d, Finite (A.Colour c d)]
local instance sortFinite : Finite (Copy P) := copy_finite P
local instance paletteFinite (Q : Model.{0,v,0} (copyLanguage P A)) (c d : Copy P) : Finite (Q.palette.Colour c d) := projected_finite c.1 d.1

/-- The actual native hypotheses of the edge-orbital theorem, now usable on
    any of the comparison models (including models with empty/finite sorts). -/
theorem model_point_recurrence (Q : Model.{0,v,0} (copyLanguage P A))
    (hc : Countable (Sigma Q.Point))
    (hn : ∀ F : Copy P → Type v, TriangleNormal Q.palette F)
    (hh : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms Q.palette F)
    (hno : ¬ NPHard (StandardNetwork.encoding Q.palette) (StandardNetwork.problem Q.palette))
    (hr : ∀ c (p : Q.palette.Colour c c), (∃ x y : Q.Point c, Q.colour c c x y = p) →
      TransversalRecurrence.Returns (fun x y : Q.Point c => Q.colour c c x y = p))
    {σ : Bool → Copy P} (u : Site Q.Point σ) : PointRecurrence (NativeSiteRecurrence.act (A := Q.palette) (u := u)) := by
  classical
  let : Countable (Sigma Q.Point) := hc
  let : ∀ c, Countable (Q.Point c) := fun c =>
    Function.Injective.countable (f := fun x => (⟨c,x⟩ : Sigma Q.Point)) (by
      intro x y he
      exact eq_of_heq (Sigma.mk.inj he).2)
  exact all_point_recurrence hn hh hno (recurrentRanks_of_self hr) u

variable [Finite T] [∀ s, Countable (X s)]
variable (H : Atlas C T) (M N : Model.{0,v,0} (copyLanguage P A))
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (haM : ExactAge P H M)
variable (hM : ¬ NPHard (StandardNetwork.encoding M.palette) (StandardNetwork.problem M.palette))
variable (hret : RetainedRecurrent P H)

omit [Finite T] in
include normal hom nonhard haM hM hret in
/-- The one-child model is normal, homogeneous, nonhard and wholly recurrent
    on its realized self colours, hence all its edge orbitals recur. -/
theorem visible_point_recurrence (D : OneBand P H)
    (haN : ExactVisibleAge P H D N) (hc : OrderCoherent H)
    (count : Countable (Sigma N.Point)) (hh : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette F)
    {σ : Bool → Copy P} (u : Site N.Point σ) : PointRecurrence (NativeSiteRecurrence.act (A := N.palette) (u := u)) :=
  model_point_recurrence P N count
    (fun _ => oneChildNormal P H M D N haN haM hc normal hom) hh
    (visible_nonhard P H D M N hom haM haN hM)
    (oneChild_self_returns P H D N hom normal nonhard haN hret) u

include normal hom nonhard haM hM hret in
/-- The disjoint-parent comparison satisfies the same native hypotheses. -/
theorem disjoint_point_recurrence (D : OneBand P H)
    (G : AtlasGeometry H) (haN : ExactDisjointAge P H D N) (hc : OrderCoherent H)
    (hD : ∃ d : ∀ s, A.Colour s s, UniformInputs H d)
    (count : Countable (Sigma N.Point)) (hh : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette F)
    {σ : Bool → Copy P} (u : Site N.Point σ) : PointRecurrence (NativeSiteRecurrence.act (A := N.palette) (u := u)) :=
  model_point_recurrence P N count
    (fun _ => disjoint_normal P H D N haN hc normal hom hD) hh
    (disjoint_nonhard P H D M N hom haM haN hM)
    (disjoint_self_returns P H M N G normal hom nonhard D haM haN hret) u

include normal hom nonhard haM hM hret in
/-- A selected comparison is an actual induced model, not a new age limit. -/
theorem selected_point_recurrence (keep : Copy P → Prop)
    (G : AtlasGeometry H) (hc : OrderCoherent H)
    (hD : ∃ d : ∀ s, A.Colour s s, UniformInputs H d)
    (hs : OnePerBand P H keep) (count : Countable (Sigma M.Point))
    (hh : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette F)
    {σ : Bool → Copy P} (u : Site (selectedModel P M keep).Point σ) :
    PointRecurrence (NativeSiteRecurrence.act (A := (selectedModel P M keep).palette) (u := u)) := by
  let : Countable (Sigma M.Point) := count
  exact model_point_recurrence P (selectedModel P M keep) (selected_countable P M keep)
    (fun _ => selected_normal P H M keep haM hc normal hom hD hs) (selected_homogeneous P M keep hh)
    (selected_nonhard P M keep hM) (selected_self_returns P H M G normal hom nonhard haM hret keep) u

end NspFormalization.SafeBandSelectedLists
