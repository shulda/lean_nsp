import NspFormalization.SafeBandSelfDiagram
import NspFormalization.RankRecurrent

set_option maxHeartbeats 1500000

namespace NspFormalization.SafeBandComparisonReturns
open AgeExtensionSchedule SafeBandCorrespondence SafeBandProjectedAP SafeBandProjectedAge
open SafeBandComparisonAges SafeBandDisjointAge SafeBandRecurrence SafeBandSelfDiagram SafeBandListReduction
open SafeBandUniform SafeBandProfiles TopSlice BinaryExtraction CutGeometry TopCuts
open RankTransversal RankOrdered PacketSwaps Cslib.Complexity DirectedWalks TransversalRecurrence
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y T : Type v} {C : Chart A Y} {n : T → Nat}

section ShortReturn
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
include hom in
/-- On an actual two-point invariant cut the two orientations of a pair
    have the same colour. -/
theorem matching_symmetric {s : S} {E : Setoid (X s)}
    (hE : ColourInvariant (A.colour s s) E) (hTwo : TwoPointClasses E)
    {x y : X s} (hxy : E.r x y) : A.colour s s x y = A.colour s s y x := by
  by_cases he : x = y
  · subst y; rfl
  let P := Packet.ofCut hTwo hE (full_edge_transitive hom) x
  have hy : y = cutMate hTwo x := ((cutMate_spec hTwo x).2.2 y hxy).resolve_left (Ne.symm he)
  have hx : x = cutMate hTwo y := by rw [hy,cutMate_involutive hTwo x]
  exact ((P.reads x y).mpr hy).trans ((P.reads y x).mpr hx).symm

include normal hom nonhard in
/-- A recurrent fine colour has an actual two-cycle or an actual
    directed monochromatic triangle, without requiring the other ranks
    of the sort to be recurrent. -/
theorem short_return {s : S} {p : A.Colour s s} {x y : X s}
    (hxy : A.colour s s x y = p) (hr : Returns (fun a b : X s => A.colour s s a b = p)) :
    (∃ a b : X s, A.colour s s a b = p ∧ A.colour s s b a = p) ∨
    (∃ a b c : X s, A.colour s s a b = p ∧ A.colour s s b c = p ∧ A.colour s s c a = p) := by
  by_cases hc : A.converse s s p = p
  · exact Or.inl ⟨x,y,hxy,by rw [A.colour_converse,hxy,hc]⟩
  have hrev : A.colour s s y x = A.converse s s p := by rw [A.colour_converse,hxy]
  have hne : x ≠ y := by
    intro h; subst y
    exact hc (hrev.symm.trans hxy)
  let D : Setoid (X s) := Setoid.ker id
  have hD : ColourInvariant (A.colour s s) D := by
    intro a b c d he
    change a = b ↔ c = d
    rw [← A.identity_iff s a b,← A.identity_iff s c d,he]
  have chain (E H : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
      (hH : ColourInvariant (A.colour s s) H) : Refines E H ∨ Refines H E :=
    StandardNonhard.comparable nonhard hom E H hE hH
  obtain ⟨E,H,k,_,hH,hE⟩ := ExteriorRankMenu.adjacent_of_pair chain hD (x := x) (y := y) hne
  have floor : AboveFloor A s E := by
    intro F hF ht
    have hFxy : ¬ F.r x y := by
      intro he
      exact hc (hrev.symm.trans ((matching_symmetric hom hF ht he).symm.trans hxy))
    have hnot : ¬ Refines H F := fun h => hFxy (h x y hH)
    exact k.maximal F hF ((chain F H hF k.upper).resolve_right hnot) hnot
  have hp : RankColour E H p := ⟨x,y,hxy,hH,hE⟩
  rcases RankRecurrent.rank_cases normal hom nonhard k x floor with h | h
  · obtain ⟨a,b,c,hab,hbc,hac⟩ := (RankRecurrent.mono_and_cyclic normal hom nonhard k x floor h hp).2
    exact Or.inr ⟨a,b,c,hab,hbc,by rw [A.colour_converse,hac,DiagramGlue.converse_twice ⟨x,y,hxy⟩]⟩
  · obtain ⟨O⟩ := h
    exact (O.acyclic p hp hr).elim

end ShortReturn

section Transfer
variable (P : Scheme S n) (H : Atlas C T)
variable (M N : Model.{0,v,0} (copyLanguage P A))
variable (B : OneBand P H)

/-- Transfer a return using its finite cyclic display; repeated vertices
    are permitted. -/
theorem transfer_return {U W : Type v} {R : U → U → Prop} {Q : W → W → Prop}
    (h : ∀ (I : Type v) [Finite I] (f : I → U), ∃ g : I → W,
      ∀ i j, R (f i) (f j) → Q (g i) (g j)) (hr : Returns R) : Returns Q := by
  obtain ⟨x,m,hm,hw⟩ := hr
  obtain ⟨a,ha0,ham,he⟩ := path_of_walk hw
  let I := ULift.{v} (Fin m)
  obtain ⟨g,hg⟩ := h I (fun i => a i.down.val)
  let k (i : Nat) : I := ⟨⟨i % m,Nat.mod_lt _ hm⟩⟩
  let b (i : Nat) : W := g (k i)
  have hp := periodic_edges a hm (ham.trans ha0.symm) he
  have hb (i : Nat) : Q (b i) (b (i+1)) := hg (k i) (k (i+1)) (hp i)
  have hc : b m = b 0 := by simp [b,k]
  have hwalk := walk_of_path b m (fun i _ => hb i)
  rw [hc] at hwalk
  exact ⟨b 0,m,hm,hwalk⟩

/-- The selected induced substructure preserves every self-colour return
    of its chosen copied sorts. -/
theorem selected_returns (keep : Copy P → Prop) (c : Copy P) (hc : keep c)
    (p : (copyLanguage P A).Colour c c)
    (hr : Returns (fun x y : M.Point c => M.colour c c x y = p)) :
    Returns (fun x y : (selectedModel P M keep).Point c => (selectedModel P M keep).colour c c x y = p) := by
  obtain ⟨x,m,hm,hw⟩ := hr
  exact ⟨⟨x,hc⟩,m,hm,hw.map (fun x => (⟨x,hc⟩ : (selectedModel P M keep).Point c)) (fun _ _ h => h)⟩

/-- A single copied type has exactly its original finite diagrams in the
    disjoint-parent comparison: cross-type parent restrictions are vacuous. -/
theorem disjoint_display (haM : ExactAge P H M) (haN : ExactDisjointAge P H B N)
    (c : Copy P) (hc : B.active c) (I : Type v) [Finite I] (f : I → M.Point c) :
    ∃ g : I → N.Point c, ∀ i j, N.colour c c (g i) (g j) = M.colour c c (f i) (f j) := by
  let F : Assignment (Single c I) M.Point := display f
  obtain ⟨z,hv,hm,hz⟩ := lift_assignment P H M haM (single_finite c I) F
  have hs : Supported P H B (V := Single c I) := by
    rintro d ⟨i,⟨⟨hi⟩⟩⟩
    subst d; exact hc
  have hd : DisjointParents (C := C) P z := by
    rintro d e ⟨i,⟨⟨hi⟩⟩⟩ ⟨j,⟨⟨hj⟩⟩⟩ _
    exact hi.trans hj.symm
  obtain ⟨g,hg⟩ := disjoint_realize P H B N haN (single_finite c I) z hs hv hm hd
  exact ⟨fun i => g c (slot c i),fun i j => (hg c c (slot c i) (slot c j)).trans (hz c c (slot c i) (slot c j))⟩

theorem disjoint_returns (haM : ExactAge P H M) (haN : ExactDisjointAge P H B N)
    (c : Copy P) (hc : B.active c) (p : (copyLanguage P A).Colour c c)
    (hr : Returns (fun x y : M.Point c => M.colour c c x y = p)) :
    Returns (fun x y : N.Point c => N.colour c c x y = p) := by
  apply transfer_return (R := fun x y : M.Point c => M.colour c c x y = p) _ hr
  intro I _ f
  obtain ⟨g,hg⟩ := disjoint_display P H M N B haM haN c hc I f
  exact ⟨g,fun i j h => (hg i j).trans h⟩

end Transfer


section Visible
variable (P : Scheme S n) (H : Atlas C T) (B : OneBand P H)
variable (N : Model.{0,v,0} (copyLanguage P A))
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)

include hom in
/-- Visibility of a realized fine colour is invariant under its actual
    edge orbit in the original structure. -/
theorem visible_transport (c : Copy P) {p : A.Colour c.1 c.1}
    {a b : X c.1} (hab : H.project (copyLabels P c) (copyLabels P c) a b = Sum.inl p)
    {x y : X c.1} (hxy : A.colour c.1 c.1 x y = p) :
    H.project (copyLabels P c) (copyLabels P c) x y = Sum.inl p := by
  obtain ⟨g,_,hg⟩ := full_edge_transitive hom c.1 c.1 (a,b) (x,y) ((visible_read H hab).2.trans hxy.symm)
  have h₁ : g.forward c.1 a = x := congrArg Prod.fst hg
  have h₂ : g.forward c.1 b = y := congrArg Prod.snd hg
  rw [← h₁,← h₂,project_move H g hom,hab]

include hom in
/-- A finite fine diagram whose every pair is visible in a single active
    copied sort belongs to the one-child comparison age. -/
theorem visible_display (ha : ExactVisibleAge P H B N) (c : Copy P) (hc : B.active c)
    (I : Type v) [Finite I] (f : I → X c.1)
    (hv : ∀ i j, ¬ ∃ k, H.HiddenAt k (copyLabels P c) (copyLabels P c) (f i) (f j)) :
    ∃ g : I → N.Point c, ∀ i j, N.colour c c (g i) (g j) = H.project (copyLabels P c) (copyLabels P c) (f i) (f j) := by
  let z : Lift (X := X) P (Single c I) := fun d i => i.2.down.down.symm ▸ f i.1
  have hs : Supported P H B (V := Single c I) := by
    rintro d ⟨i,⟨⟨hi⟩⟩⟩
    subst d; exact hc
  have hvis : Visible P H z := by
    rintro d e ⟨i,⟨⟨hi⟩⟩⟩ ⟨j,⟨⟨hj⟩⟩⟩
    subst d; subst e
    exact hv i j
  obtain ⟨g,hg⟩ := comparison_realize P H B N hom ha (single_finite c I) z hs hvis
  exact ⟨fun i => g c (slot c i),fun i j => hg c c (slot c i) (slot c j)⟩

include hom in
/-- Every pair in a two- or three-cycle is a cyclic edge, its reversal,
    or a diagonal. Thus the whole diagram, not just the cyclic edges,
    belongs to the comparison. -/
theorem visible_cycle_display (ha : ExactVisibleAge P H B N) (c : Copy P) (hc : B.active c)
    {p : A.Colour c.1 c.1} {a b : X c.1}
    (hab : H.project (copyLabels P c) (copyLabels P c) a b = Sum.inl p)
    (I : Type v) [Finite I] (f : I → X c.1)
    (hpair : ∀ i j, i = j ∨ A.colour c.1 c.1 (f i) (f j) = p ∨ A.colour c.1 c.1 (f j) (f i) = p) :
    ∃ g : I → N.Point c, ∀ i j, A.colour c.1 c.1 (f i) (f j) = p → N.colour c c (g i) (g j) = Sum.inl p := by
  have hvisible (x y : X c.1) (he : A.colour c.1 c.1 x y = p) := visible_transport P H hom c hab he
  have hv (i j : I) : ¬ ∃ k, H.HiddenAt k (copyLabels P c) (copyLabels P c) (f i) (f j) := by
    rcases hpair i j with rfl|he|he
    · rintro ⟨k,hk⟩
      exact hk.2.2.1 rfl
    · exact (visible_read H (hvisible _ _ he)).1
    · rintro ⟨k,hk⟩
      exact (visible_read H (hvisible _ _ he)).1 ⟨k,(hidden_swap H).mp hk⟩
  obtain ⟨g,hg⟩ := visible_display P H B N hom ha c hc I f hv
  exact ⟨g,fun i j he => (hg i j).trans (hvisible _ _ he)⟩

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hom normal nonhard in
/-- Retained fine self colours have short returns in the one-child
    comparison, where hidden chords of longer returns are not allowed. -/
theorem visible_returns (ha : ExactVisibleAge P H B N) (c : Copy P) (hc : B.active c)
    {p : A.Colour c.1 c.1} {a b : X c.1}
    (hab : H.project (copyLabels P c) (copyLabels P c) a b = Sum.inl p)
    (hr : Returns (fun x y : X c.1 => A.colour c.1 c.1 x y = p)) :
    Returns (fun x y : N.Point c => N.colour c c x y = Sum.inl p) := by
  rcases short_return normal hom nonhard (visible_read H hab).2 hr with ⟨x,y,hxy,hyx⟩|⟨x,y,z,hxy,hyz,hzx⟩
  · let I := ULift.{v} (Fin 2)
    let f (i : I) : X c.1 := if i.down = 0 then x else y
    have hpair (i j : I) : i = j ∨ A.colour c.1 c.1 (f i) (f j) = p ∨ A.colour c.1 c.1 (f j) (f i) = p := by
      rcases i with ⟨i⟩; rcases j with ⟨j⟩
      fin_cases i <;> fin_cases j <;> simp [f,hxy,hyx]
    obtain ⟨g,hg⟩ := visible_cycle_display P H B N hom ha c hc hab I f hpair
    let i : I := ⟨0⟩
    let j : I := ⟨1⟩
    have he := hg i j (by simpa [f,i,j] using hxy)
    have he' := hg j i (by simpa [f,i,j] using hyx)
    exact ⟨g i,2,by decide,Directed.cons he (Directed.cons he' (.nil _))⟩
  · let I := ULift.{v} (Fin 3)
    let f (i : I) : X c.1 := if i.down = 0 then x else if i.down = 1 then y else z
    have hpair (i j : I) : i = j ∨ A.colour c.1 c.1 (f i) (f j) = p ∨ A.colour c.1 c.1 (f j) (f i) = p := by
      rcases i with ⟨i⟩; rcases j with ⟨j⟩
      fin_cases i <;> fin_cases j <;> simp [f,hxy,hyz,hzx]
    obtain ⟨g,hg⟩ := visible_cycle_display P H B N hom ha c hc hab I f hpair
    let i : I := ⟨0⟩
    let j : I := ⟨1⟩
    let k : I := ⟨2⟩
    have he := hg i j (by simpa [f,i,j] using hxy)
    have he' := hg j k (by simpa [f,j,k] using hyz)
    have he'' := hg k i (by simpa [f,k,i] using hzx)
    exact ⟨g i,3,by decide,Directed.cons he (Directed.cons he' (Directed.cons he'' (.nil _)))⟩

/-- The manuscript's retained-fine-recurrence premise is restricted to
    actual projected visible self colours. -/
def RetainedRecurrent : Prop := ∀ (c : Copy P) (p : A.Colour c.1 c.1),
  (∃ x y : X c.1, H.project (copyLabels P c) (copyLabels P c) x y = Sum.inl p) →
  Returns (fun x y : X c.1 => A.colour c.1 c.1 x y = p)

include hom normal nonhard in
/-- All realized self colours of the one-child comparison recur. -/
theorem oneChild_self_returns (ha : ExactVisibleAge P H B N) (hret : RetainedRecurrent P H) :
    ∀ (c : Copy P) (p : (copyLanguage P A).Colour c c),
      (∃ x y : N.Point c, N.colour c c x y = p) → Returns (fun x y : N.Point c => N.colour c c x y = p) := by
  intro c p ⟨x,y,hxy⟩
  let I := ULift.{v} Bool
  let f : Assignment (Single c I) N.Point := display (fun i => if i.down then x else y)
  obtain ⟨z,hs,hv,hz⟩ := comparison_lift P H B N ha (single_finite c I) f
  let i := slot c (⟨true⟩ : I)
  let j := slot c (⟨false⟩ : I)
  let q := A.colour c.1 c.1 (z c i) (z c j)
  have hp := H.project_visible (hv c c i j)
  have hread : H.project (copyLabels P c) (copyLabels P c) (z c i) (z c j) = p := by
    rw [hz]; exact hxy
  rw [hp] at hread
  rw [← hread]
  exact visible_returns P H B N hom normal nonhard ha c (hs c ⟨i⟩) hp (hret c q ⟨z c i,z c j,hp⟩)

end Visible


section AllReturns
variable (P : Scheme S n) (H : Atlas C T)
variable (M N : Model.{0,v,0} (copyLanguage P A))
variable [Finite T] [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (G : AtlasGeometry H)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include G normal hom nonhard in
/-- The selected substructure has no new self colours and contains
    the entire self sort for each selected copied type. -/
theorem selected_self_returns (ha : ExactAge P H M) (hret : RetainedRecurrent P H)
    (keep : Copy P → Prop) :
    ∀ (c : Copy P) (p : (copyLanguage P A).Colour c c),
      (∃ x y : (selectedModel P M keep).Point c, (selectedModel P M keep).colour c c x y = p) →
      Returns (fun x y : (selectedModel P M keep).Point c => (selectedModel P M keep).colour c c x y = p) := by
  intro c p ⟨x,y,hxy⟩
  exact selected_returns P M keep c x.property p
    (all_self_returns P H M G normal hom nonhard ha hret c p ⟨x.val,y.val,hxy⟩)

include G normal hom nonhard in
/-- Every realized disjoint-parent self label occurs in the full model;
    arbitrary finite diagrams of this one type then transfer back. -/
theorem disjoint_self_returns (B : OneBand P H) (haM : ExactAge P H M)
    (haN : ExactDisjointAge P H B N) (hret : RetainedRecurrent P H) :
    ∀ (c : Copy P) (p : (copyLanguage P A).Colour c c),
      (∃ x y : N.Point c, N.colour c c x y = p) → Returns (fun x y : N.Point c => N.colour c c x y = p) := by
  intro c p ⟨x,y,hxy⟩
  let I := ULift.{v} Bool
  let f : Assignment (Single c I) N.Point := display (fun i => if i.down then x else y)
  obtain ⟨z,hs,hv,hm,_,hz⟩ := disjoint_lift P H B N haN (single_finite c I) f
  obtain ⟨g,hg⟩ := realize_assignment P H M haM (single_finite c I) z hv hm
  let i := slot c (⟨true⟩ : I)
  let j := slot c (⟨false⟩ : I)
  have he : M.colour c c (g c i) (g c j) = p := by
    rw [hg,hz]; exact hxy
  exact disjoint_returns P H M N B haM haN c (hs c ⟨i⟩) p
    (all_self_returns P H M G normal hom nonhard haM hret c p ⟨g c i,g c j,he⟩)

end AllReturns

end NspFormalization.SafeBandComparisonReturns
