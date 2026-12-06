import NspFormalization.StandardTopSlice
import NspFormalization.StandardTransversal
import NspFormalization.TransversalRecurrence

namespace NspFormalization.RankTransversal
open CutGeometry TopSlice TopCuts BinaryExtraction OrbitAvoidance CoordinateForest
open AgeExtensionSchedule TransversalAge TransversalRecurrence DirectedWalks
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}

structure Adjacent (E H : Setoid (X s)) : Prop where
  lower : ColourInvariant (A.colour s s) E
  upper : ColourInvariant (A.colour s s) H
  refines : Refines E H
  strict : ¬ Refines H E
  maximal : ∀ F : Setoid (X s), ColourInvariant (A.colour s s) F →
    Refines F H → ¬ Refines H F → Refines F E

abbrev self (A : Palette.{0,v,0} S X) (s : S) := StandardSortFactors.selfPalette A s

/-- The selected upper class is an actual fibre of the self palette. -/
def chart {H : Setoid (X s)} (hH : ColourInvariant (A.colour s s) H) :
    Chart (self A s) (Quotient H) where
  action := RootedMaps.cutAction (A := self A s) (s := ()) H hH
  value := fun _ x => some (Quotient.mk H x)
  equivariant := by intro a t x; cases t; rfl

abbrev Point {H : Setoid (X s)} (hH : ColourInvariant (A.colour s s) H) (o : X s) :=
  (chart hH).Point (Quotient.mk H o) ()

abbrev palette {H : Setoid (X s)} (hH : ColourInvariant (A.colour s s) H) (o : X s) :=
  (chart hH).palette (Quotient.mk H o)

def basePoint {H : Setoid (X s)} (hH : ColourInvariant (A.colour s s) H) (o : X s) : Point hH o :=
  ⟨o,rfl⟩

theorem in_class {H : Setoid (X s)} {hH : ColourInvariant (A.colour s s) H} {o : X s}
    (x : Point hH o) : H.r o x.val :=
  H.iseqv.symm (Quotient.exact (Option.some.inj x.property))

def ofClass {H : Setoid (X s)} (hH : ColourInvariant (A.colour s s) H) (o : X s)
    (x : CutClass H o) : Point hH o := ⟨x.val,congrArg some (Quotient.sound (H.iseqv.symm x.property))⟩

theorem kernel_eq {H : Setoid (X s)} (hH : ColourInvariant (A.colour s s) H) : (chart hH).kernel () = H := by
  apply Setoid.ext
  intro x y
  change some (Quotient.mk H x) = some (Quotient.mk H y) ↔ H.r x y
  exact ⟨fun h => Quotient.exact (Option.some.inj h),fun h => congrArg some (Quotient.sound h)⟩

def lowerCut {H : Setoid (X s)} (hH : ColourInvariant (A.colour s s) H) (o : X s)
    (E : Setoid (X s)) : Setoid (Point hH o) where
  r x y := E.r x.val y.val
  iseqv := ⟨fun x => E.iseqv.refl x.val, E.iseqv.symm, E.iseqv.trans⟩

theorem lower_invariant {E H : Setoid (X s)} (hH : ColourInvariant (A.colour s s) H) (o : X s)
    (hE : ColourInvariant (A.colour s s) E) :
    ColourInvariant ((palette hH o).colour () ()) (lowerCut hH o E) :=
  fun a b c d h => hE a.val b.val c.val d.val h

section Native
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)]
variable [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {E H : Setoid (X s)} (h : Adjacent (A := A) E H) (o : X s)

omit [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] in
include hn hh in
theorem class_normal (hH : ColourInvariant (A.colour s s) H) (I : Unit → Type v) :
    TriangleNormal (palette hH o) I := by
  have he := full_edge_transitive (StandardSortFactors.self_homogeneous (s := s) hh)
  have ht : Hom.Transitive (chart hH).action := quotient_transitive (A := self A s) (s := ()) he H hH
  exact (chart hH).triangleNormal ht (StandardSortFactors.self_normal (s := s) hn) he _ I

omit [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] in
include hh in
theorem class_homogeneous (hH : ColourInvariant (A.colour s s) H) (I : Unit → Type v) :
    ExtendsFiniteIsomorphisms (palette hH o) I :=
  (chart hH).homogeneous (StandardSortFactors.self_homogeneous (s := s) hh) _ I

omit [∀ t, Countable (X t)] in
include hh hno in
theorem class_nonhard (hH : ColourInvariant (A.colour s s) H) :
    ¬ NPHard (StandardNetwork.encoding (palette hH o)) (StandardNetwork.problem (palette hH o)) :=
  StandardTopSlice.nonhard (chart hH) _ (basePoint hH o)
    (full_edge_transitive (StandardSortFactors.self_homogeneous (s := s) hh))
    (StandardSortFactors.self_nonhard o hno)

omit [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] in
include hh h in
/-- Every proper invariant cut of the real class extends to a strict
    ambient refinement of the upper cut. Adjacency gives maximality. -/
theorem lower_top : IsTop (palette h.upper o) () (lowerCut h.upper o E) := by
  let C := chart h.upper
  let q := Quotient.mk H o
  have he := full_edge_transitive (StandardSortFactors.self_homogeneous (s := s) hh)
  obtain ⟨a,ha,ha'⟩ := CutChain.strict_witness E H h.lower h.upper
    (BinarySections.pointAlign_of_homogeneous hh s) h.strict o
  refine ⟨lower_invariant h.upper o h.lower,⟨basePoint h.upper o,ofClass h.upper o ⟨a,ha⟩,ha'⟩,?_⟩
  intro F hF hp
  let G := C.liftCut he (basePoint h.upper o) ⟨F,hF⟩
  have hGH : Refines G.val H := by
    have hr := C.liftCut_refines he (basePoint h.upper o) ⟨F,hF⟩
    rw [show C.kernel () = H from kernel_eq h.upper] at hr
    exact hr
  have hstrict : ¬ Refines H G.val := by
    intro hall
    obtain ⟨x,y,hxy⟩ := hp
    apply hxy
    exact (C.liftCut_restrict he (basePoint h.upper o) ⟨F,hF⟩ x y).mp
      (hall x.val y.val (H.iseqv.trans (H.iseqv.symm (in_class x)) (in_class y)))
  have hr := h.maximal G.val G.property hGH hstrict
  intro x y hxy
  exact hr x.val y.val ((C.liftCut_restrict he (basePoint h.upper o) ⟨F,hF⟩ x y).mpr hxy)

omit [∀ t, Countable (X t)] in
include hh hno h in
/-- The only possible finite strict section is the bottom matching. -/
theorem quotient_infinite (floor : AboveFloor A s E) : Infinite (Quotient (lowerCut h.upper o E)) := by
  apply not_finite_iff_infinite.mp
  intro hf
  let D := CoordinateCharts.Coordinate.restrictedSetoid E H o
  let f : Quotient D → Quotient (lowerCut h.upper o E) := Quotient.map (ofClass h.upper o) (fun _ _ he => he)
  have hi : Function.Injective f := by
    intro a b hab
    revert hab
    refine Quotient.inductionOn₂ a b ?_
    intro x y he
    exact Quotient.sound (Quotient.exact (s := lowerCut h.upper o E) he)
  let : Finite (Quotient D) := Finite.of_injective f hi
  have hm := (CutChain.finite_section (StandardNonhard.obstructionFree hno hh) E H h.lower h.upper
    (BinarySections.pointAlign_of_homogeneous hh s) h.refines h.strict o).2
  exact h.strict (floor H h.upper hm)

omit [∀ t, Countable (X t)] in
include hh hno h in
theorem class_infinite (floor : AboveFloor A s E) : Infinite (Point h.upper o) := by
  let : Infinite (Quotient (lowerCut h.upper o E)) := quotient_infinite hh hno h o floor
  apply not_finite_iff_infinite.mp
  intro hf
  exact Infinite.not_finite (Finite.of_surjective (Quotient.mk (lowerCut h.upper o E)) Quotient.mk_surjective)

omit [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] in
include hh in
theorem realized_class {p : A.Colour s s} {x y : X s} (hxy : A.colour s s x y = p)
    (hHxy : H.r x y) (hExy : ¬ E.r x y) :
    ∃ a b : Point h.upper o, (palette h.upper o).colour () () a b = p ∧ ¬ (lowerCut h.upper o E).r a b := by
  obtain ⟨a,b,hc⟩ := align_to_class (BinarySections.pointAlign_of_homogeneous hh s) h.upper o x y hHxy
  refine ⟨ofClass h.upper o a,ofClass h.upper o b,hc.symm.trans hxy,?_⟩
  exact fun he => hExy ((h.lower _ _ _ _ hc).mpr he)

omit [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] in
include hh in
/-- A returning monochromatic walk at an internal rank can be transported
    into any chosen class of its upper cut, with all vertices still inside. -/
theorem returns_class {p : A.Colour s s} {x y : X s} (hxy : A.colour s s x y = p) (hHxy : H.r x y) :
    Returns (fun a b : X s => A.colour s s a b = p) ↔
      Returns (fun a b : Point h.upper o => (palette h.upper o).colour () () a b = p) := by
  classical
  constructor
  · rintro ⟨z,n,hn',hw⟩
    obtain ⟨a,ha,hend,he⟩ := path_of_walk hw
    obtain ⟨f,hf,hcol⟩ := BinarySections.pointAlign_of_homogeneous hh s z o
    have inside (i : Nat) (hi : i ≤ n) : H.r o (f (a i)) := by
      induction i with
      | zero => rw [ha,hf]
      | succ i ih =>
        apply H.iseqv.trans (ih (by omega))
        exact (h.upper _ _ _ _ ((hcol (a i) (a (i+1))).trans ((he i (by omega)).trans hxy.symm))).mpr hHxy
    let b (i : Nat) : Point h.upper o := if hi : i ≤ n then ofClass h.upper o ⟨f (a i),inside i hi⟩ else basePoint h.upper o
    have hb (i : Nat) (hi : i ≤ n) : (b i).val = f (a i) := by simp [b,hi,ofClass]
    have hbend : b n = b 0 := by apply Subtype.ext; rw [hb n (by omega),hb 0 (by omega),ha,hend]
    have hbe (i : Nat) (hi : i < n) : (palette h.upper o).colour () () (b i) (b (i+1)) = p := by
      change A.colour s s (b i).val (b (i+1)).val = p
      rw [hb i (by omega),hb (i+1) (by omega),hcol]
      exact he i hi
    have hw' := walk_of_path (R := fun a b => (palette h.upper o).colour () () a b = p) b n hbe
    rw [hbend] at hw'
    exact ⟨b 0,n,hn',hw'⟩
  · rintro ⟨z,n,hn',hw⟩
    exact ⟨z.val,n,hn',hw.map Subtype.val (fun _ _ he => he)⟩

end Native

section Readout
variable {E H : Setoid (X s)} (h : Adjacent (A := A) E H) (o : X s)
variable {M : Model.{0,v,0} (language (palette h.upper o) ())}

/-- Every pair with distinct predecessor values is represented in the limit. -/
theorem pair_realized (hAge : ExactAge (lowerCut h.upper o E) M)
    (a b : Point h.upper o) (hab : ¬ E.r a.val b.val) :
    ∃ x y : M.Point (), M.colour () () x y = A.colour s s a.val b.val := by
  classical
  let F : Finset (Point h.upper o) := {a,b}
  have hs : ∀ x ∈ F, ∀ y ∈ F, (lowerCut h.upper o E).r x y → x = y := by
    intro x hx y hy he
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · rfl
    · exact (hab he).elim
    · exact (hab (E.iseqv.symm he)).elim
    · rfl
  let U : Index (lowerCut h.upper o E) := ⟨F,hs⟩
  obtain ⟨k⟩ := (hAge (model (palette h.upper o) () U) (model_finite U)).mpr
    ⟨toAmbient U,fun x y he => Subtype.ext (hs x.val x.property y.val y.property he)⟩
  let x : (model (palette h.upper o) () U).Point () := ⟨a,by simp [F,U]⟩
  let y : (model (palette h.upper o) () U).Point () := ⟨b,by simp [F,U]⟩
  exact ⟨k.map () x,k.map () y,k.preserves () () x y⟩

variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
include hh in
/-- The nonidentity realized colours of the transversal are exactly the
    fine colours of this rank, independent of the selected upper class. -/
theorem realized_iff (hAge : ExactAge (lowerCut h.upper o E) M) (p : A.Colour s s)
    (hp : p ≠ A.identity s) :
    (∃ x y : X s, A.colour s s x y = p ∧ H.r x y ∧ ¬ E.r x y) ↔
      ∃ a b : M.Point (), M.colour () () a b = p := by
  constructor
  · rintro ⟨x,y,hxy,hhxy,hexy⟩
    obtain ⟨a,b,hc,he⟩ := realized_class hh h o hxy hhxy hexy
    obtain ⟨u,v,hv⟩ := pair_realized h o hAge a b he
    exact ⟨u,v,hv.trans hc⟩
  · rintro ⟨a,b,hab⟩
    obtain ⟨x,y,z,hxy,_,_,hsep⟩ := lift_triple hAge a b b
    refine ⟨x.val,y.val,hxy.trans hab,H.iseqv.trans (H.iseqv.symm (in_class x)) (in_class y),?_⟩
    intro he
    exact hp (hab.symm.trans ((M.identity_iff () a b).mpr (hsep he)))

end Readout

section Assembly
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {E H : Setoid (X s)} (h : Adjacent (A := A) E H) (o : X s)
omit [Finite S] [DecidableEq S] [∀ t, Countable (X t)] in
/-- Read native complexity in the exact finite fine language of the limit. -/
def NativeNonhard (A : Palette.{0,v,0} S X) (s : S)
    [Finite (A.Colour s s)] (M : Model.{0,v,0} (language A s)) : Prop :=
  let _ : ∀ t u : Unit, Finite (M.palette.Colour t u) := fun _ _ => inferInstanceAs (Finite (A.Colour s s))
  ¬ NPHard (StandardNetwork.encoding M.palette) (StandardNetwork.problem M.palette)

include hn hh hno h in
/-- At every consecutive rank above the matching floor, the exact fine
    transversal has the native primitive hypotheses, exactly the rank
    colours, and the same returns of those colours as the full real sort. -/
theorem exists_rank_transversal (floor : AboveFloor A s E) :
    ∃ M : Model.{0,v,0} (language (palette h.upper o) ()),
      ExactAge (lowerCut h.upper o E) M ∧ Countable (M.Point ()) ∧ Infinite (M.Point ()) ∧
      (∀ I : Unit → Type v, ExtendsFiniteIsomorphisms M.palette I) ∧
      (∀ I : Unit → Type v, TriangleNormal M.palette I) ∧
      NativeNonhard (palette h.upper o) () M ∧
      (∀ K : Setoid (M.Point ()), ColourInvariant (M.colour () ()) K →
        (∃ a b, K.r a b ∧ a ≠ b) → ∀ a b, K.r a b) ∧
      (∀ p : A.Colour s s, p ≠ A.identity s →
        ((∃ x y : X s, A.colour s s x y = p ∧ H.r x y ∧ ¬ E.r x y) ↔
          ∃ a b : M.Point (), M.colour () () a b = p)) ∧
      (∀ p : A.Colour s s, (∃ x y : X s, A.colour s s x y = p ∧ H.r x y ∧ ¬ E.r x y) →
        (Returns (fun a b : X s => A.colour s s a b = p) ↔
          Returns (fun a b : M.Point () => M.colour () () a b = p))) := by
  let B := palette h.upper o
  let F := lowerCut h.upper o E
  let anchor := basePoint h.upper o
  let : ∀ t : Unit, Countable ((chart h.upper).Point (Quotient.mk H o) t) := fun _ =>
    Function.Injective.countable Subtype.val_injective
  let : Infinite (Point h.upper o) := class_infinite hh hno h o floor
  let : Infinite (Quotient F) := quotient_infinite hh hno h o floor
  have hnB := class_normal hn hh o h.upper
  have hhB := class_homogeneous hh o h.upper
  have hnoB := class_nonhard hh hno o h.upper
  have htop : IsTop B () F := lower_top hh h o
  have floorB := top_above_floor htop
  obtain ⟨M,hc,_,hhM,hnM,hAge⟩ := exists_normal_transversal hnB hhB hnoB htop.invariant floorB htop.proper
  let : Countable (Sigma M.Point) := hc
  have hinf : Infinite (M.Point ()) := infinite_of_exactAge hAge
  let : Infinite (M.Point ()) := hinf
  let u := Infinite.natEmbedding (M.Point ()) 0
  refine ⟨M,hAge,Function.Injective.countable (f := fun x : M.Point () => (⟨(),x⟩ : Sigma M.Point))
    (by intro x y he; cases he; rfl),hinf,hhM,hnM,
    StandardTransversal.nonhard hAge htop.invariant anchor u hnoB,
    TransversalCuts.primitive_top hnB hhB hnoB htop hAge,realized_iff h o hh hAge,?_⟩
  intro p hp
  obtain ⟨x,y,hxy,hHxy,hExy⟩ := hp
  obtain ⟨a,b,hp',hcross⟩ := realized_class hh h o hxy hHxy hExy
  exact (returns_class hh h o hxy hHxy).trans
    (returns_iff hnB hhB hnoB htop.invariant floorB htop.proper hAge hp' hcross)

end Assembly
end NspFormalization.RankTransversal
