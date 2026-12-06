import NspFormalization.TransversalAge
import NspFormalization.PacketSquares

namespace NspFormalization.TransversalCuts
open AgeExtensionSchedule CutGeometry TransversalAge BinaryExtraction PacketSwaps
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}
variable {M : Model.{0,v,0} (language A s)} {E : Setoid (X s)}

/-- Read a relation on the transversal as a union of realized fine colours. -/
def Read (K : Setoid (M.Point ())) (x y : X s) : Prop :=
  ∃ a b : M.Point (), A.colour s s x y = M.colour () () a b ∧ K.r a b

theorem read_congr (K : Setoid (M.Point ())) {x y z w : X s}
    (h : A.colour s s x y = A.colour s s z w) : Read K x y ↔ Read K z w := by
  constructor
  · rintro ⟨a,b,he,hK⟩; exact ⟨a,b,h.symm.trans he,hK⟩
  · rintro ⟨a,b,he,hK⟩; exact ⟨a,b,h.trans he,hK⟩

theorem read_symm (K : Setoid (M.Point ())) {x y : X s} (h : Read K x y) : Read K y x := by
  obtain ⟨a,b,hc,hK⟩ := h
  refine ⟨b,a,?_,K.iseqv.symm hK⟩
  rw [A.colour_converse,M.converse,hc]
  rfl

theorem read_iff (K : Setoid (M.Point ())) (hK : ColourInvariant (M.colour () ()) K)
    {x y : X s} {a b : M.Point ()} (h : A.colour s s x y = M.colour () () a b) :
    Read K x y ↔ K.r a b := by
  constructor
  · rintro ⟨c,d,hc,he⟩
    exact (hK _ _ _ _ (hc.symm.trans h)).mp he
  · intro he; exact ⟨a,b,h,he⟩

/-- A real triangle on three different owners belongs to the exact age. -/
theorem real_triangle (hAge : ExactAge E M) {x y z : X s}
    (hxy : ¬ E.r x y) (hyz : ¬ E.r y z) (hxz : ¬ E.r x z) :
    ∃ a b c : M.Point (), A.colour s s x y = M.colour () () a b ∧
      A.colour s s y z = M.colour () () b c ∧ A.colour s s x z = M.colour () () a c := by
  classical
  let F : Finset (X s) := {x,y,z}
  have hs : ∀ a ∈ F, ∀ b ∈ F, E.r a b → a = b := by
    intro a ha b hb he
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
    · rfl
    · exact (hxy he).elim
    · exact (hxz he).elim
    · exact (hxy (E.iseqv.symm he)).elim
    · rfl
    · exact (hyz he).elim
    · exact (hxz (E.iseqv.symm he)).elim
    · exact (hyz (E.iseqv.symm he)).elim
    · rfl
  let U : Index E := ⟨F,hs⟩
  obtain ⟨k⟩ := (hAge (model A s U) (model_finite U)).mpr
    ⟨toAmbient U,fun a b he => Subtype.ext (hs a.val a.property b.val b.property he)⟩
  let a : (model A s U).Point () := ⟨x,by simp [F,U]⟩
  let b : (model A s U).Point () := ⟨y,by simp [F,U]⟩
  let c : (model A s U).Point () := ⟨z,by simp [F,U]⟩
  exact ⟨k.map () a,k.map () b,k.map () c,(k.preserves () () a b).symm,
    (k.preserves () () b c).symm,(k.preserves () () a c).symm⟩

theorem read_trans (hAge : ExactAge E M) (K : Setoid (M.Point ()))
    (hK : ColourInvariant (M.colour () ()) K) {x y z : X s}
    (hxy : ¬ E.r x y) (hyz : ¬ E.r y z) (hxz : ¬ E.r x z)
    (p : Read K x y) (q : Read K y z) : Read K x z := by
  obtain ⟨a,b,c,hab,hbc,hac⟩ := real_triangle hAge hxy hyz hxz
  exact (read_iff K hK hac).mpr (K.iseqv.trans ((read_iff K hK hab).mp p) ((read_iff K hK hbc).mp q))

section Native
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] [Infinite (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hE : ColourInvariant (A.colour s s) E) (floor : TopCuts.AboveFloor A s E)
include hn hh hno hE floor

/-- Every realized external repeated square contains the separating cut. -/
theorem square_contains {x y : X s} (hxy : ¬ E.r x y) :
    ∀ a b, E.r a b → SelfSquares.OutSquare (A := A) (A.colour s s x y) a b := by
  classical
  have hid : A.colour s s x y ≠ A.identity s := fun he => hxy (((A.identity_iff s x y).mp he) ▸ E.iseqv.refl x)
  by_cases hm : ∃ F : Setoid (X s), ColourInvariant (A.colour s s) F ∧ TwoPointClasses F
  · obtain ⟨F,hF,hTwo⟩ := hm
    let he := full_edge_transitive hh
    let hna := StandardNonhard.no_nae hno (fun _ => relocates_of_homogeneous hh)
    let P := Packet.ofCut hTwo hF he x
    have href : Refines P.setoid E := fun a b h => floor F hF hTwo a b
      ((Packet.ofCut_domain_iff hTwo hF he x a b).mp h)
    have hmate : A.colour s s x y ≠ P.m := fun hm => hxy (href x y (Or.inr ((P.reads x y).mp hm)))
    let p : P.External := ⟨A.colour s s x y,hid,hmate⟩
    obtain ⟨f,hf,hc,hi⟩ := StandardSortFactors.owner_injection P he hna hh hn hno
    have ha := ModuleFreeInjection.pair_align (OwnerQuotient.homogeneous P he hna hh)
    exact (PacketSquares.external_square_dominance P he hna hf hc hi ha hE
      (BinarySections.pointAlign_of_homogeneous hh s) (p := p) (x := x) (y := y) rfl hxy).1
  · obtain ⟨f,hf,hc,hi⟩ := StandardSortFactors.self_injection hh hn (fun F hF hTwo => hm ⟨F,hF,hTwo⟩) hno
    have ha := ModuleFreeInjection.pair_align (StandardSortFactors.self_homogeneous hh (s := s))
    exact (SelfSquares.external_square (A := StandardSortFactors.selfPalette A s) hf hc hi ha hE (x := x) (y := y) hxy).1

/-- Replace a common successor by one whose owner avoids the third point. -/
theorem fresh_successor (proper : TopCuts.Proper E) {x x' y : X s}
    (hxx' : E.r x x') (hxy : ¬ E.r x y) :
    ∃ z, A.colour s s x z = A.colour s s x y ∧ A.colour s s x' z = A.colour s s x y ∧
      ¬ E.r x z ∧ ¬ E.r x' z ∧ ¬ E.r z y := by
  obtain ⟨w,hx,hy⟩ := square_contains hn hh hno hE floor hxy x x' hxx'
  have h1 : ¬ E.r x w := fun he => hxy ((hE _ _ _ _ hx).mp he)
  have h2 : ¬ E.r x' w := fun he => hxy ((hE _ _ _ _ hy).mp he)
  let b : Bool → X s := fun i => if i then x else x'
  let bad : List (X s × Quotient E) := [(w,Quotient.mk E y)]
  have outside : ∀ p ∈ bad, ∀ j, ¬ E.r (b j) p.1 := by
    intro p hp j
    have he := List.mem_singleton.mp hp
    rw [he]
    cases j <;> simp [b,h1,h2]
  obtain ⟨g,hg,havoid⟩ := SelfOwnerFreshness.avoid_owners hn hh hno E hE floor proper b bad outside
  let z := g.forward s w
  have fixx : g.forward s x = x := hg true
  have fixx' : g.forward s x' = x' := hg false
  have hxz : A.colour s s x z = A.colour s s x y := by
    have he := g.preserves s s x w
    rw [fixx] at he
    exact he.trans hx
  have hx'z : A.colour s s x' z = A.colour s s x y := by
    have he := g.preserves s s x' w
    rw [fixx'] at he
    exact he.trans hy
  exact ⟨z,hxz,hx'z,fun he => hxy ((hE _ _ _ _ hxz).mp he),
    fun he => hxy ((hE _ _ _ _ hx'z).mp he),fun he => havoid (w,Quotient.mk E y) (by simp [bad]) (Quotient.sound he)⟩

/-- Adding the separating cut makes the read relation saturated over owners. -/
theorem saturated_left (proper : TopCuts.Proper E) (hAge : ExactAge E M)
    (K : Setoid (M.Point ())) (hK : ColourInvariant (M.colour () ()) K)
    {x x' y : X s} (hxx' : E.r x x') (h : E.r x y ∨ Read K x y) : E.r x' y ∨ Read K x' y := by
  classical
  by_cases hxy : E.r x y
  · exact Or.inl (E.iseqv.trans (E.iseqv.symm hxx') hxy)
  · have hr := h.resolve_left hxy
    have hx'y : ¬ E.r x' y := fun he => hxy (E.iseqv.trans hxx' he)
    obtain ⟨z,hxz,hx'z,hxz',hx'z',hzy⟩ := fresh_successor hn hh hno hE floor proper hxx' hxy
    have r1 := (read_congr K hxz).mpr hr
    have r2 := (read_congr K hx'z).mpr hr
    have r3 : Read K z y := read_trans hAge K hK (fun he => hxz' (E.iseqv.symm he)) hxy hzy (read_symm K r1) hr
    exact Or.inr (read_trans hAge K hK hx'z' hzy hx'y r2 r3)

/-- Extend an actual invariant transversal equivalence to a real invariant
    cut containing E, with exact readback on every transversal pair. -/
theorem extend (proper : TopCuts.Proper E) (hAge : ExactAge E M)
    (K : Setoid (M.Point ())) (hK : ColourInvariant (M.colour () ()) K) :
    ∃ H : Setoid (X s), ColourInvariant (A.colour s s) H ∧ Refines E H ∧
      (∀ x y : X s, H.r x y ↔ E.r x y ∨ Read K x y) ∧
      ∀ (x y : X s) (a b : M.Point ()), A.colour s s x y = M.colour () () a b → (H.r x y ↔ K.r a b) := by
  classical
  let R (x y : X s) := E.r x y ∨ Read K x y
  have symm : ∀ {x y}, R x y → R y x := by
    rintro x y (h|h)
    · exact Or.inl (E.iseqv.symm h)
    · exact Or.inr (read_symm K h)
  have trans : ∀ {x y z}, R x y → R y z → R x z := by
    intro x y z p q
    by_cases hxy : E.r x y
    · exact saturated_left hn hh hno hE floor proper hAge K hK (E.iseqv.symm hxy) q
    by_cases hyz : E.r y z
    · exact symm (saturated_left hn hh hno hE floor proper hAge K hK hyz (symm p))
    by_cases hxz : E.r x z
    · exact Or.inl hxz
    · exact Or.inr (read_trans hAge K hK hxy hyz hxz (p.resolve_left hxy) (q.resolve_left hyz))
  let H : Setoid (X s) := ⟨R,⟨fun x => Or.inl (E.iseqv.refl x),symm,trans⟩⟩
  refine ⟨H,fun x y z w h => or_congr (hE _ _ _ _ h) (read_congr K h),fun _ _ h => Or.inl h,fun _ _ => Iff.rfl,?_⟩
  intro x y a b h
  constructor
  · rintro (he|he)
    · obtain ⟨x',y',z',hxy,_,_,hs⟩ := lift_triple hAge a b b
      have he' : E.r x' y' := (hE _ _ _ _ (h.trans hxy.symm)).mp he
      exact (hs he') ▸ K.iseqv.refl a
    · exact (read_iff K hK h).mp he
  · intro he
    exact Or.inr ((read_iff K hK h).mpr he)

omit hE floor in
/-- At a largest proper cut the actual transversal has no nontrivial
    proper invariant equivalence. -/
theorem primitive_top (htop : TopCuts.IsTop A s E) (hAge : ExactAge E M)
    (K : Setoid (M.Point ())) (hK : ColourInvariant (M.colour () ()) K)
    (hnontrivial : ∃ a b, K.r a b ∧ a ≠ b) : ∀ a b, K.r a b := by
  classical
  obtain ⟨H,hH,_,_,hread⟩ := extend hn hh hno htop.invariant (TopCuts.top_above_floor htop) htop.proper hAge K hK
  have hproper : ¬ TopCuts.Proper H := by
    intro hp
    obtain ⟨a,b,hab,hne⟩ := hnontrivial
    obtain ⟨x,y,z,hxy,_,_,hs⟩ := lift_triple hAge a b b
    exact hne (hs (htop.largest H hH hp x y ((hread x y a b hxy).mpr hab)))
  intro a b
  obtain ⟨x,y,z,hxy,_,_,_⟩ := lift_triple hAge a b b
  exact (hread x y a b hxy).mp (by by_contra he; exact hproper ⟨x,y,he⟩)
end Native

/-- In the reverse direction, any real invariant cut reads an equivalence
    on the actual transversal (in particular every cut containing E). -/
def Restrict (H : Setoid (X s)) (a b : M.Point ()) : Prop :=
  ∃ x y : X s, A.colour s s x y = M.colour () () a b ∧ H.r x y

theorem restrict_iff (H : Setoid (X s)) (hH : ColourInvariant (A.colour s s) H)
    {x y : X s} {a b : M.Point ()} (h : A.colour s s x y = M.colour () () a b) :
    Restrict H a b ↔ H.r x y := by
  constructor
  · rintro ⟨z,w,hc,he⟩; exact (hH _ _ _ _ (hc.trans h.symm)).mp he
  · intro he; exact ⟨x,y,h,he⟩

def restrictCut (hAge : ExactAge E M) (H : Setoid (X s)) (hH : ColourInvariant (A.colour s s) H) : Setoid (M.Point ()) where
  r := Restrict H
  iseqv := by
    constructor
    · intro a
      obtain ⟨x,y,z,hxy,_,_,_⟩ := lift_triple hAge a a a
      have he : x = y := (A.identity_iff s x y).mp (hxy.trans ((M.identity_iff () a a).mpr rfl))
      exact ⟨x,y,hxy,he ▸ H.iseqv.refl x⟩
    · rintro a b ⟨x,y,h,he⟩
      refine ⟨y,x,?_,H.iseqv.symm he⟩
      rw [A.colour_converse,M.converse,h]
      rfl
    · intro a b c p q
      obtain ⟨x,y,z,hxy,hyz,hxz,_⟩ := lift_triple hAge a b c
      exact ⟨x,z,hxz,H.iseqv.trans ((restrict_iff H hH hxy).mp p) ((restrict_iff H hH hyz).mp q)⟩

theorem restrict_invariant (hAge : ExactAge E M) (H : Setoid (X s)) (hH : ColourInvariant (A.colour s s) H) :
    ColourInvariant (M.colour () ()) (restrictCut hAge H hH) := by
  intro a b c d h
  constructor
  · rintro ⟨x,y,hc,he⟩; exact ⟨x,y,hc.trans h,he⟩
  · rintro ⟨x,y,hc,he⟩; exact ⟨x,y,hc.trans h.symm,he⟩
end NspFormalization.TransversalCuts
