import NspFormalization.HierarchicalCopiedAge
import NspFormalization.SafeBandRecurrence

set_option maxHeartbeats 2000000

namespace NspFormalization.HierarchicalSelfRecurrence
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalNormalization HierarchicalProjectionMatch HierarchicalCopiedAge
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Grouped Lift groupAssign grouped_finite)
open SafeBandRecurrence (Single slot display single_finite display_slot)
open SafeBandGeometry SafeBandCorrespondence SafeBandProjectedAP SafeBandAPAssembly SafeBandProfiles ExteriorProfiles
open SafeBandUniform OrderPlacement OrderPlacement.LocalOrder SafeComponentIndependence TwoBlockRepair
open DirectedWalks TransversalRecurrence

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
attribute [local instance] Atlas.order

section Local
variable {Y T : Type v} {C : Chart A Y} (B : Atlas C T)

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
/-- Any realized strict colour at the reference chart occurs only on
    pairs strict at that atlas type, by original fine homogeneity. -/
theorem strict_of_local_colour (r : T) (q : Y) {s t : S} {x : X s} {y : X t}
    (hp : StrictPalette (B.chart r q) s t (A.colour s t x y))
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) : StrictAt B r x y := by
  obtain ⟨a,b,ha,hb,hne,hc⟩ := hp
  exact (strictAt_fine B (full_edge_transitive hh) hc).mp ⟨q,ha,hb,hne,rfl⟩

/-- Maximal profiles admit a directed cycle on three actual real values.
    We keep both signs as explicit fine colours until projection. -/
theorem local_cycle (G : AtlasGeometry B) (r : T) (q : Y) {s : S} {p : A.Colour s s}
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hp : StrictPalette (B.chart r q) s s p)
    (hm : BlockPair.Maximal (C := B.chart r q) (R := exteriorRule (B.chart r q) (B.reader r q)) (level := ()) p) :
    ∃ x y z : X s, ∀ e : Fin 3,
      let a := if e = 0 then x else if e = 1 then y else z
      let b := if e = 0 then y else if e = 1 then z else x
      StrictAt B r a b ∧ B.profile (r,q) (A.colour s s a b) = B.profile (r,q) p ∧
        BlockPair.Maximal (C := B.chart r q) (R := exteriorRule (B.chart r q) (B.reader r q)) (level := ()) (A.colour s s a b) := by
  let L := B.chart r q
  let D := B.reader r q
  obtain ⟨a,ha,hae,ham⟩ := SafeBandRecurrence.maximal_sign B G hn hh (r,q) hp hm true
  obtain ⟨b,hb,hbe,hbm⟩ := SafeBandRecurrence.maximal_sign B G hn hh (r,q) hp hm false
  have hsa : StrictPalette L s s a := (strict_iff_sign L).mpr ⟨true,ha⟩
  have hsb : StrictPalette L s s b := (strict_iff_sign L).mpr ⟨false,hb⟩
  have haf : L.MixedForward s s a := ha
  have hbf : L.MixedForward s s (A.converse s s b) := by
    obtain ⟨u,v,hu,hv,hs,hcol⟩ := hb
    refine ⟨v,u,hv,hu,hs,?_⟩
    rw [A.colour_converse,hcol]
  let : DenselyOrdered (B.Value r q) := G.dense r q
  let : NoMinOrder (B.Value r q) := G.noMin r q
  let : NoMaxOrder (B.Value r q) := G.noMax r q
  let : Nonempty (B.Value r q) := G.nonempty r q
  have hf := freedom_of_nonhard L D (G.geo r q) hn hh hno (G.frameFinite r q)
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := hf s s s a a (A.converse s s b) haf haf hbf
  have hzx : A.colour s s z x = b := by
    rw [A.colour_converse,hxz]
    obtain ⟨u,v,_,_,_,hc⟩ := hsb
    exact DiagramGlue.converse_twice ⟨u,v,hc⟩
  have step (u v : X s) (d : A.Colour s s) (he : A.colour s s u v = d)
      (hd : StrictPalette L s s d) (hpr : B.profile (r,q) d = B.profile (r,q) p)
      (hm' : BlockPair.Maximal (C := L) (R := exteriorRule L D) (level := ()) d) :
      StrictAt B r u v ∧ B.profile (r,q) (A.colour s s u v) = B.profile (r,q) p ∧
        BlockPair.Maximal (C := L) (R := exteriorRule L D) (level := ()) (A.colour s s u v) := by
    exact ⟨strict_of_local_colour B r q (he.symm ▸ hd) hh,he.symm ▸ hpr,he.symm ▸ hm'⟩
  refine ⟨x,y,z,?_⟩
  intro i
  fin_cases i <;> simp only [Fin.zero_eta,Fin.isValue,↓reduceIte]
  · exact step x y a hxy hsa hae ham
  · exact step y z a hyz hsa hae ham
  · exact step z x b hzx hsb hbe hbm

end Local

variable (H : Hierarchy hom normal nonhard)

/-- The selected rank palette is exactly the realized fine strictness test. -/
theorem rank_allowed_iff (k : H.Rank) {s t : S} (x : X s) (y : X t) :
    RankAllowed H k (A.colour s t x y) ↔ H.Strict k x y := by
  cases k with
  | inl r =>
    have he := coherent_strictAt H.rootAtlas H.rootBase (root_trans A) r x y
    constructor
    · intro h
      exact he.mp (strict_of_local_colour (root H) r H.rootBase ((strict_iff_sign _).mpr h) hom)
    · intro h
      obtain ⟨q,hq⟩ := he.mpr h
      exact (strict_iff_sign _).mp ((HierarchicalLocalNormalization.strict_parent (root H) (root_trans A)
        r q H.rootBase s t (A.colour s t x y)).mp ⟨x,y,hq.1,hq.2.1,hq.2.2.1,rfl⟩)
  | inr r =>
    obtain ⟨p,r⟩ := r
    have he := coherent_strictAt (H.properAtlas p) (H.properBase p) (parentTrans (H.rep p) hom) r x y
    constructor
    · intro h
      exact he.mp (strict_of_local_colour (proper H p) r (H.properBase p) ((strict_iff_sign _).mpr h) hom)
    · intro h
      obtain ⟨q,hq⟩ := he.mpr h
      exact (strict_iff_sign _).mp ((HierarchicalLocalNormalization.strict_parent (proper H p) (parentTrans (H.rep p) hom)
        r q (H.properBase p) s t (A.colour s t x y)).mp ⟨x,y,hq.1,hq.2.1,hq.2.2.1,rfl⟩)

/-- Both root and proper ranks supply actual cycles with the same maximal
    exterior profile, not just cycles in an abstract quotient palette. -/
theorem rank_cycle (k : H.Rank) {s : S} {p : A.Colour s s}
    (hp : RankAllowed H k p) (hm : RankMaximal H k p) :
    ∃ x y z : X s, ∀ e : Fin 3,
      let a := if e = 0 then x else if e = 1 then y else z
      let b := if e = 0 then y else if e = 1 then z else x
      H.Strict k a b ∧ {u | (rankRule H).Profile k (A.colour s s a b) u} = {u | (rankRule H).Profile k p u} ∧
        RankMaximal H k (A.colour s s a b) := by
  cases k with
  | inl r =>
    let G := coherentInputs H.rootAtlas H.rootBase (root_trans A) (rootInputs hom normal nonhard H.rootRanks H.rootDistinct)
    obtain ⟨x,y,z,h⟩ := local_cycle (root H) G r H.rootBase hom normal nonhard ((strict_iff_sign _).mpr hp) hm
    refine ⟨x,y,z,fun e => ?_⟩
    obtain ⟨hs,hpr,hm'⟩ := h e
    exact ⟨(coherent_strictAt H.rootAtlas H.rootBase (root_trans A) r _ _).mp hs,hpr,hm'⟩
  | inr r =>
    obtain ⟨p',r⟩ := r
    let G := coherentInputs (H.properAtlas p') (H.properBase p') (parentTrans (H.rep p') hom)
      (canonicalInputs hom normal nonhard (H.rep p') (H.properRanks p') (H.properDistinct p'))
    obtain ⟨x,y,z,h⟩ := local_cycle (proper H p') G r (H.properBase p') hom normal nonhard ((strict_iff_sign _).mpr hp) hm
    refine ⟨x,y,z,fun e => ?_⟩
    obtain ⟨hs,hpr,hm'⟩ := h e
    exact ⟨(coherent_strictAt (H.properAtlas p') (H.properBase p') (parentTrans (H.rep p') hom) r _ _).mp hs,hpr,hm'⟩

/-- A visible label is an exact original fine colour. -/
theorem visible_read {s t : S} {l m : H.Rank → Nat} {x : X s} {y : X t} {p : A.Colour s t}
    (h : pairProject H l m x y = Sum.inl p) :
    (¬ ∃ k, H.Hidden k l m x y) ∧ A.colour s t x y = p := by
  have hv : ¬ ∃ k, H.Hidden k l m x y := by
    rintro ⟨k,hk⟩
    rw [pairProject_hidden H hk] at h
    cases h
  exact ⟨hv,Sum.inl.inj ((pairProject_visible H hv).symm.trans h)⟩

variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))

/-- Every finite one-copy fine display is eligible; normalization realizes
    it while retaining each already maximal projected pair. -/
theorem normalize_single (ha : ExactAge H P M) (c : Copy P) {I : Type v} [Finite I]
    (f : I → X c.1) : ∃ g : I → M.Point c, ∀ i j,
      (∀ k, H.Hidden k (copyLabels P c) (copyLabels P c) (f i) (f j) → RankMaximal H k (A.colour c.1 c.1 (f i) (f j))) →
      M.colour c c (g i) (g j) = pairProject H (copyLabels P c) (copyLabels P c) (f i) (f j) := by
  let w : Lift (X := X) P (Single c I) := fun d i => i.2.down.down.symm ▸ f i.1
  have hv : Valid H P w := by
    rintro ⟨s,⟨b,i,⟨⟨hi⟩⟩⟩⟩ ⟨t,⟨d,j,⟨⟨hj⟩⟩⟩⟩ k _ hlt
    cases hi
    cases hj
    exact (lt_irrefl _ hlt).elim
  obtain ⟨z,hz,_,hm,hkeep⟩ := normalize_retains H (groupLabel H P) (grouped_finite P (single_finite c I)) (groupAssign P w) hv
  let w' : Lift (X := X) P (Single c I) := fun d i => z d.1 ⟨d.2,i⟩
  obtain ⟨g,hg⟩ := realize_assignment H P M ha (single_finite c I) w' hz hm
  refine ⟨fun i => g c (slot c i),fun i j h => ?_⟩
  rw [hg]
  let e (i : I) : Sigma (Grouped P (Single c I)) := ⟨c.1,⟨c.2,slot c i⟩⟩
  have he := hkeep (e i,e j) h
  rw [project_pair H,project_pair H] at he
  exact he.symm

/-- Positive returns of visible projected self colours lift to positive
    returns of the original fine colour, including repeated endpoints. -/
theorem visible_return_lift (ha : ExactAge H P M) (c : Copy P) (p : A.Colour c.1 c.1)
    (hr : Returns (fun x y : M.Point c => M.colour c c x y = Sum.inl p)) :
    Returns (fun x y : X c.1 => A.colour c.1 c.1 x y = p) := by
  obtain ⟨x,m,hm,hw⟩ := hr
  obtain ⟨a,ha0,ham,he⟩ := path_of_walk hw
  let I := ULift.{v} (Fin m)
  let g : Assignment (Single c I) M.Point := display (fun i : I => a i.down.val)
  obtain ⟨f,_,_,hf⟩ := lift_assignment H P M ha (single_finite c I) g
  let z (i : Nat) : X c.1 := f c (slot c (⟨⟨i % m,Nat.mod_lt _ hm⟩⟩ : I))
  have hper := periodic_edges (R := fun x y : M.Point c => M.colour c c x y = Sum.inl p) a hm (ham.trans ha0.symm) he
  have hz (i : Nat) : A.colour c.1 c.1 (z i) (z (i+1)) = p := by
    have hproj : pairProject H (copyLabels P c) (copyLabels P c) (z i) (z (i+1)) = Sum.inl p := by
      unfold z
      rw [hf]
      exact hper i
    exact (visible_read H hproj).2
  have hclosed : z m = z 0 := by simp [z]
  have hwalk := walk_of_path (R := fun x y : X c.1 => A.colour c.1 c.1 x y = p) z m (fun i _ => hz i)
  rw [hclosed] at hwalk
  exact ⟨z 0,m,hm,hwalk⟩

/-- Every visible colour retains precisely its original recurrence status. -/
theorem visible_return_iff (ha : ExactAge H P M) (c : Copy P) (p : A.Colour c.1 c.1)
    (hret : ∃ x y : X c.1, pairProject H (copyLabels P c) (copyLabels P c) x y = Sum.inl p) :
    Returns (fun x y : M.Point c => M.colour c c x y = Sum.inl p) ↔
    Returns (fun x y : X c.1 => A.colour c.1 c.1 x y = p) := by
  constructor
  · exact visible_return_lift H P M ha c p
  · rintro ⟨x,m,hm,hw⟩
    obtain ⟨a,ha0,ham,he⟩ := path_of_walk hw
    obtain ⟨r,s,hrs⟩ := hret
    have hret' (u v : X c.1) (h : A.colour c.1 c.1 u v = p) :
        pairProject H (copyLabels P c) (copyLabels P c) u v = Sum.inl p :=
      (pairProject_fine H _ _ (h.trans (visible_read H hrs).2.symm)).trans hrs
    let I := ULift.{v} (Fin m)
    let f (i : I) := a i.down.val
    obtain ⟨g,hg⟩ := normalize_single H P M ha c f
    let k (i : Nat) : I := ⟨⟨i % m,Nat.mod_lt _ hm⟩⟩
    let b (i : Nat) := g (k i)
    have hp := periodic_edges (R := fun u v : X c.1 => A.colour c.1 c.1 u v = p) a hm (ham.trans ha0.symm) he
    have hb (i : Nat) : M.colour c c (b i) (b (i+1)) = Sum.inl p := by
      have hfine : pairProject H (copyLabels P c) (copyLabels P c) (f (k i)) (f (k (i+1))) = Sum.inl p := hret' _ _ (hp i)
      exact (hg (k i) (k (i+1)) (fun l hl => ((visible_read H hfine).1 ⟨l,hl⟩).elim)).trans hfine
    have hclose : b m = b 0 := by simp [b,k]
    have hwalk := walk_of_path (R := fun u v : M.Point c => M.colour c c u v = Sum.inl p) b m (fun i _ => hb i)
    rw [hclose] at hwalk
    exact ⟨b 0,m,hm,hwalk⟩

/-- Every realized maximal hidden profile has a positive return of length
    three, using the actual fine triangle and hierarchy normalization. -/
theorem hidden_triangle (ha : ExactAge H P M) (c : Copy P) (e : Set (Entry A c.1 c.1))
    (hreal : ∃ x y : M.Point c, M.colour c c x y = Sum.inr e) :
    ∃ x y z : M.Point c, M.colour c c x y = Sum.inr e ∧
      M.colour c c y z = Sum.inr e ∧ M.colour c c z x = Sum.inr e := by
  obtain ⟨x,y,hxy⟩ := hreal
  let I := ULift.{v} Bool
  let f : Assignment (Single c I) M.Point := display (fun i : I => if i.down then x else y)
  obtain ⟨w,hv,hm,hw⟩ := lift_assignment H P M ha (single_finite c I) f
  let a := slot c (⟨true⟩ : I)
  let b := slot c (⟨false⟩ : I)
  let l := copyLabels P c
  have hg := (good_iff H P w).mp ⟨hv,hm⟩ c c a b
  have hcol : pairProject H l l (w c a) (w c b) = Sum.inr e := by
    rw [hw]
    exact hxy
  have hhidden : ∃ k, H.Hidden k l l (w c a) (w c b) := by
    by_contra hn
    rw [pairProject_visible H hn] at hcol
    cases hcol
  obtain ⟨k,hk⟩ := hhidden
  let p := A.colour c.1 c.1 (w c a) (w c b)
  have hp : RankAllowed H k p := (rank_allowed_iff H k _ _).mpr hk.1
  have hmax : RankMaximal H k p := hg.2 k hk
  have he : {u | (rankRule H).Profile k p u} = e := Sum.inr.inj ((pairProject_hidden H hk).symm.trans hcol)
  obtain ⟨u,v,z,hcycle⟩ := rank_cycle H k hp hmax
  let J := ULift.{v} (Fin 3)
  let pts (i : J) : X c.1 := if i.down = 0 then u else if i.down = 1 then v else z
  obtain ⟨g,hr⟩ := normalize_single H P M ha c pts
  have step (i j : J) (hs : H.Strict k (pts i) (pts j))
      (hpr : {a | (rankRule H).Profile k (A.colour c.1 c.1 (pts i) (pts j)) a} = {a | (rankRule H).Profile k p a})
      (hm' : RankMaximal H k (A.colour c.1 c.1 (pts i) (pts j))) : M.colour c c (g i) (g j) = Sum.inr e := by
    have hkeep := hr i j (fun r h => by rw [H.strict_unique h.1 hs]; exact hm')
    rw [hkeep,pairProject_hidden H (show H.Hidden k l l (pts i) (pts j) from ⟨hs,rfl⟩),hpr,he]
  have h0 := hcycle 0
  have h1 := hcycle 1
  have h2 := hcycle 2
  simp only [Fin.isValue,↓reduceIte] at h0 h1 h2
  refine ⟨g ⟨0⟩,g ⟨1⟩,g ⟨2⟩,?_,?_,?_⟩
  · exact step ⟨0⟩ ⟨1⟩ h0.1 h0.2.1 h0.2.2
  · exact step ⟨1⟩ ⟨2⟩ h1.1 h1.2.1 h1.2.2
  · exact step ⟨2⟩ ⟨0⟩ h2.1 h2.2.1 h2.2.2

theorem hidden_return (ha : ExactAge H P M) (c : Copy P) (e : Set (Entry A c.1 c.1))
    (hreal : ∃ x y : M.Point c, M.colour c c x y = Sum.inr e) :
    Returns (fun x y : M.Point c => M.colour c c x y = Sum.inr e) := by
  obtain ⟨u,v,w,hu,hv,hw⟩ := hidden_triangle H P M ha c e hreal
  exact ⟨u,3,by decide,Directed.cons hu (Directed.cons hv (Directed.cons hw (.nil u)))⟩

theorem realized_visible_return_iff (ha : ExactAge H P M) (c : Copy P) (p : A.Colour c.1 c.1)
    (hreal : ∃ x y : M.Point c, M.colour c c x y = Sum.inl p) :
    Returns (fun x y : M.Point c => M.colour c c x y = Sum.inl p) ↔
    Returns (fun x y : X c.1 => A.colour c.1 c.1 x y = p) := by
  obtain ⟨x,y,hxy⟩ := hreal
  let I := ULift.{v} Bool
  let f : Assignment (Single c I) M.Point := display (fun i : I => if i.down then x else y)
  obtain ⟨z,_,_,hz⟩ := lift_assignment H P M ha (single_finite c I) f
  let a := slot c (⟨true⟩ : I)
  let b := slot c (⟨false⟩ : I)
  have hcol : pairProject H (copyLabels P c) (copyLabels P c) (z c a) (z c b) = Sum.inl p := by
    rw [hz]
    exact hxy
  exact visible_return_iff H P M ha c p ⟨z c a,z c b,hcol⟩

/-- If all acyclic original self colours are selected ranks, every actual
    projected self label is recurrent. Coverage is an explicit hypothesis. -/
theorem all_self_returns (ha : ExactAge H P M)
    (coverage : ∀ s (x y : X s), ¬ Returns (fun a b : X s => A.colour s s a b = A.colour s s x y) →
      ∃ k, H.Strict k x y) :
    ∀ c (p : M.palette.Colour c c), (∃ x y : M.Point c, M.colour c c x y = p) →
      Returns (fun x y : M.Point c => M.colour c c x y = p) := by
  intro c p hreal
  cases p with
  | inl p =>
    obtain ⟨x,y,hxy⟩ := hreal
    let I := ULift.{v} Bool
    let f : Assignment (Single c I) M.Point := display (fun i : I => if i.down then x else y)
    obtain ⟨z,_,_,hz⟩ := lift_assignment H P M ha (single_finite c I) f
    let a := slot c (⟨true⟩ : I)
    let b := slot c (⟨false⟩ : I)
    have hcol : pairProject H (copyLabels P c) (copyLabels P c) (z c a) (z c b) = Sum.inl p := by
      rw [hz]
      exact hxy
    apply (visible_return_iff H P M ha c p ⟨z c a,z c b,hcol⟩).mpr
    by_contra h
    have h' : ¬ Returns (fun u v : X c.1 => A.colour c.1 c.1 u v = A.colour c.1 c.1 (z c a) (z c b)) := by
      rw [(visible_read H hcol).2]
      exact h
    obtain ⟨k,hk⟩ := coverage c.1 (z c a) (z c b) h'
    exact (visible_read H hcol).1 ⟨k,hk,rfl⟩
  | inr e => exact hidden_return H P M ha c e hreal

end NspFormalization.HierarchicalSelfRecurrence
