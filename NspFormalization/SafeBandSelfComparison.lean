import NspFormalization.SafeBandSelfRefinement

set_option maxHeartbeats 300000

namespace NspFormalization.SafeBandSelfComparison
open SafeBandSelfRefinement SafeBandGeometry SafeBandCharts SafeComponentOrder
open TopSlice CutGeometry CoordinateForest OrbitAvoidance RankTransversal RankOrdered
open TopCuts ReferenceRankPlacement BinaryExtraction CutMapFactorization
open TransversalRecurrence DirectedWalks OrderPlacement OrderPlacement.LocalOrder
open SafeComponentIndependence CutSynchronization SafeBandUniform Cslib.Complexity

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y : Type v} {C : Chart A Y} {q : Y} {s : S}

section LiftRank
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (o : C.Point q s) {K : Setoid (C.Point q s)} (hK : IsTop (C.palette q) s K)

noncomputable abbrev liftedCut : Setoid (X s) :=
  (C.liftCut (full_edge_transitive hom) o ⟨K,hK.invariant⟩).val

theorem lifted_invariant : ColourInvariant (A.colour s s) (liftedCut hom o hK) :=
  (C.liftCut (full_edge_transitive hom) o ⟨K,hK.invariant⟩).property

theorem lifted_read (x y : C.Point q s) :
    (liftedCut hom o hK).r x.val y.val ↔ K.r x y :=
  C.liftCut_restrict (full_edge_transitive hom) o ⟨K,hK.invariant⟩ x y

theorem lifted_adjacent : Adjacent (A := A) (liftedCut hom o hK) (C.kernel s) := by
  let E := liftedCut hom o hK
  let F := C.kernel s
  refine ⟨lifted_invariant hom o hK,C.kernel_invariant (full_edge_transitive hom) s,
    C.liftCut_refines (full_edge_transitive hom) o ⟨K,hK.invariant⟩,?_,?_⟩
  · intro h
    obtain ⟨a,b,hab⟩ := hK.proper
    exact hab ((lifted_read hom o hK a b).mp (h a.val b.val (a.property.trans b.property.symm)))
  · intro G hG hGF hstrict
    let J : Setoid (C.Point q s) := ⟨fun a b => G.r a.val b.val,
      ⟨fun _ => G.iseqv.refl _,G.iseqv.symm,G.iseqv.trans⟩⟩
    have hJ : ColourInvariant ((C.palette q).colour s s) J :=
      fun a b c d he => hG a.val b.val c.val d.val he
    obtain ⟨b,hb,hnb⟩ := CutChain.strict_witness G F hG
      (C.kernel_invariant (full_edge_transitive hom) s)
      (BinarySections.pointAlign_of_homogeneous hom s) hstrict o.val
    have hb' : C.value s b = some q := hb.symm.trans o.property
    have hproper : Proper J := ⟨o,⟨b,hb'⟩,hnb⟩
    have href := hK.largest J hJ hproper
    intro x y hxy
    obtain ⟨g,hg⟩ := sort_transitive (full_edge_transitive hom) s x o.val
    change g.forward s x = o.val at hg
    have hy : C.value s (g.forward s y) = some q := by
      have hh := (C.kernel_invariant (full_edge_transitive hom) s) _ _ _ _ (g.preserves s s x y)
      have he := hh.mpr (hGF x y hxy)
      change C.value s (g.forward s x) = C.value s (g.forward s y) at he
      rw [hg,o.property] at he
      exact he.symm
    let z : C.Point q s := ⟨g.forward s y,hy⟩
    have hgz : J.r o z := by
      change G.r o.val (g.forward s y)
      rw [← hg]
      exact (hG _ _ _ _ (g.preserves s s x y)).mpr hxy
    have hE := (lifted_read hom o hK o z).mpr (href o z hgz)
    rw [← hg] at hE
    exact (lifted_invariant hom o hK _ _ _ _ (g.preserves s s x y)).mp hE

theorem lifted_floor [Infinite (C.Point q s)] (hno : CutChain.ObstructionFree A) :
    AboveFloor A s (liftedCut hom o hK) := by
  let F := C.kernel s
  let E := liftedCut hom o hK
  intro G hG hm
  obtain ⟨z,hz⟩ := exists_ne o
  have hGF : Refines G F := CutChain.matching_least hno G F hG
    (C.kernel_invariant (full_edge_transitive hom) s)
    (BinarySections.pointAlign_of_homogeneous hom s) hm
    ⟨o.val,z.val,o.property.trans z.property.symm,fun he => hz (Subtype.ext he.symm)⟩
  let J : Setoid (C.Point q s) := ⟨fun a b => G.r a.val b.val,
    ⟨fun _ => G.iseqv.refl _,G.iseqv.symm,G.iseqv.trans⟩⟩
  have hJ : ColourInvariant ((C.palette q).colour s s) J :=
    fun a b c d he => hG a.val b.val c.val d.val he
  have ht : PacketSwaps.TwoPointClasses J := by
    intro x
    obtain ⟨y,hy,hne,hcov⟩ := hm x.val
    have hval : C.value s y = some q := (hGF _ _ hy).symm.trans x.property
    exact ⟨⟨y,hval⟩,hy,fun h => hne (congrArg Subtype.val h),
      fun z hz => (hcov z.val hz).elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h))⟩
  have hjk := top_above_floor hK J hJ ht
  intro x y hxy
  obtain ⟨g,hg⟩ := sort_transitive (full_edge_transitive hom) s x o.val
  change g.forward s x = o.val at hg
  have hy : C.value s (g.forward s y) = some q := by
    have hh := (C.kernel_invariant (full_edge_transitive hom) s) _ _ _ _ (g.preserves s s x y)
    have he := hh.mpr (hGF x y hxy)
    change C.value s (g.forward s x) = C.value s (g.forward s y) at he
    rw [hg,o.property] at he
    exact he.symm
  let z : C.Point q s := ⟨g.forward s y,hy⟩
  have hgz : J.r o z := by
    change G.r o.val (g.forward s y)
    rw [← hg]
    exact (hG _ _ _ _ (g.preserves s s x y)).mpr hxy
  have hE := (lifted_read hom o hK o z).mpr (hjk o z hgz)
  rw [← hg] at hE
  exact (lifted_invariant hom o hK _ _ _ _ (g.preserves s s x y)).mp hE


include hom o in
/-- A return in an ambient colour occurring inside this parent stays
    inside one parent. Move its starting point to the named fibre. -/
theorem parent_return (p : A.Colour s s) {a b : C.Point q s}
    (hp : A.colour s s a.val b.val = p)
    (hr : Returns (fun x y : X s => A.colour s s x y = p)) :
    Returns (fun x y : C.Point q s => (C.palette q).colour s s x y = p) := by
  classical
  obtain ⟨z,n,hn,hw⟩ := hr
  obtain ⟨w,hw0,hwn,he⟩ := path_of_walk hw
  obtain ⟨g,hg⟩ := sort_transitive (full_edge_transitive hom) s z o.val
  change g.forward s z = o.val at hg
  have inside (i : Nat) (hi : i ≤ n) : C.value s (g.forward s (w i)) = some q := by
    induction i with
    | zero => rw [hw0,hg,o.property]
    | succ i ih =>
      have h := (C.kernel_invariant (full_edge_transitive hom) s) _ _ a.val b.val
        ((g.preserves s s (w i) (w (i+1))).trans ((he i (by omega)).trans hp.symm))
      have heq : C.value s (g.forward s (w i)) = C.value s (g.forward s (w (i+1))) :=
        h.mpr (a.property.trans b.property.symm)
      exact heq.symm.trans (ih (by omega))
  let v (i : Nat) : C.Point q s :=
    if hi : i ≤ n then ⟨g.forward s (w i),inside i hi⟩ else o
  have hv (i : Nat) (hi : i ≤ n) : (v i).val = g.forward s (w i) := by
    simp [v,hi]
  have hclose : v n = v 0 := by
    apply Subtype.ext
    rw [hv n (by omega),hv 0 (by omega),hw0,hwn]
  have hv' (i : Nat) (hi : i < n) : (C.palette q).colour s s (v i) (v (i+1)) = p := by
    change A.colour s s (v i).val (v (i+1)).val = p
    rw [hv i (by omega),hv (i+1) (by omega),g.preserves]
    exact he i hi
  have h := walk_of_path (R := fun x y => (C.palette q).colour s s x y = p) v n hv'
  rw [hclose] at h
  exact ⟨v 0,n,hn,h⟩

/-- An actual ordered top of a nonempty slice is an ambient selected
    adjacent acyclic rank, with the original parent coordinate. -/
noncomputable def selectedOfTop [Infinite (C.Point q s)]
    (hno : CutChain.ObstructionFree A) (D : Data (topAdjacent hK) o) :
    SelectedRank C q := by
  let E := liftedCut hom o hK
  let F := C.kernel s
  let a := Classical.choose hK.proper
  let b := Classical.choose (Classical.choose_spec hK.proper)
  have hab : ¬ K.r a b := Classical.choose_spec (Classical.choose_spec hK.proper)
  let p := A.colour s s a.val b.val
  have hr : RankColour E F p :=
    ⟨a.val,b.val,rfl,a.property.trans b.property.symm,
      fun h => hab ((lifted_read hom o hK a b).mp h)⟩
  have hs : RankColour (A := C.palette q) K (FullCut (X := C.Point q) s) p :=
    ⟨a,b,rfl,trivial,hab⟩
  refine ⟨s,E,F,lifted_adjacent hom o hK,o,?_,lifted_floor hom o hK hno,p,hr,?_⟩
  · intro x
    change C.value s x = some q ↔ C.value s o.val = C.value s x
    rw [o.property,eq_comm]
  · intro h
    exact D.acyclic p hs (parent_return hom o p (a := a) (b := b) rfl h)

end LiftRank


section Agreement
variable {J J' : S → Type v} {f : Assignment J X} {g : Assignment J' X}
variable {Q R : Type v} [LinearOrder Q] [LinearOrder R]
variable (L : LocalOrder A f Q) (M : LocalOrder A g R)

/-- Two presentations of the same real component, with a single
    possible reversal of its common order. -/
structure Agreement : Prop where
  domain : ∀ t x, L.Domain t x ↔ M.Domain t x
  signed :
    (∀ t u x y, L.Domain t x → L.Domain u y →
      (L.value t x < L.value u y ↔ M.value t x < M.value u y)) ∨
    (∀ t u x y, L.Domain t x → L.Domain u y →
      (L.value t x < L.value u y ↔ M.value u y < M.value t x))

theorem Agreement.tie (h : Agreement L M) {t u : S} {x : X t} {y : X u}
    (hx : L.Domain t x) (hy : L.Domain u y) :
    L.value t x = L.value u y ↔ M.value t x = M.value u y := by
  constructor
  · intro he
    rcases lt_trichotomy (M.value t x) (M.value u y) with hlt | he' | hgt
    · rcases h.signed with h | h
      · exact (ne_of_lt ((h t u x y hx hy).mpr hlt) he).elim
      · exact (ne_of_lt ((h u t y x hy hx).mpr hlt) he.symm).elim
    · exact he'
    · rcases h.signed with h | h
      · exact (ne_of_lt ((h u t y x hy hx).mpr hgt) he.symm).elim
      · exact (ne_of_lt ((h t u x y hx hy).mpr hgt) he).elim
  · intro he
    rcases lt_trichotomy (L.value t x) (L.value u y) with hlt | he' | hgt
    · rcases h.signed with h | h
      · exact (ne_of_lt ((h t u x y hx hy).mp hlt) he).elim
      · exact (ne_of_lt ((h t u x y hx hy).mp hlt) he.symm).elim
    · exact he'
    · rcases h.signed with h | h
      · exact (ne_of_lt ((h u t y x hy hx).mp hgt) he.symm).elim
      · exact (ne_of_lt ((h u t y x hy hx).mp hgt) he).elim

theorem Agreement.sameSide (h : Agreement L M) {t r : S} {z : X t} {x y : X r}
    (hx : L.Domain r x) (hy : L.Domain r y) :
    L.SameSide t z x y ↔ M.SameSide t z x y := by
  by_cases hz : L.Domain t z
  · have hm := (h.domain t z).mp hz
    unfold LocalOrder.SameSide
    simp only [hz,hm,not_true_eq_false,false_or]
    rcases h.signed with hlt | hlt
    · rw [hlt t r z x hz hx,hlt t r z y hz hy,hlt r t x z hx hz,hlt r t y z hy hz]
    · rw [hlt t r z x hz hx,hlt t r z y hz hy,hlt r t x z hx hz,hlt r t y z hy hz,or_comm]
  · have hm : ¬ M.Domain t z := fun h' => hz ((h.domain t z).mpr h')
    exact ⟨fun _ => Or.inl hm,fun _ => Or.inl hz⟩

theorem Agreement.menu (h : Agreement L M) {r : S} {d : A.Colour r r}
    (hs : M.SafeMenu d) : L.SafeMenu d := by
  intro t z x y hx hy hz
  exact hs t z x y ((h.domain r x).mp hx) ((h.domain r y).mp hy)
    ((h.sameSide L M hx hy).mp hz)

theorem Agreement.squares (h : Agreement L M) {r : S} {d : A.Colour r r}
    (hs : TiedSquares M d) : TiedSquares L d := by
  intro x y hx hy ht
  exact hs x y ((h.domain r x).mp hx) ((h.domain r y).mp hy)
    ((h.tie L M hx hy).mp ht)

theorem Agreement.triangles (h : Agreement L M) {r : S}
    (ht : M.TriangleFreedom r) : L.TriangleFreedom r := by
  intro p q d hp hq hd
  rcases h.signed with hlt | hlt
  · have fw (c : A.Colour r r) (hc : L.Forward c) : M.Forward c := by
      obtain ⟨x,y,hx,hy,hxy,he⟩ := hc
      exact ⟨x,y,(h.domain r x).mp hx,(h.domain r y).mp hy,(hlt r r x y hx hy).mp hxy,he⟩
    exact ht p q d (fw p hp) (fw q hq) (fw d hd)
  · have fw (c : A.Colour r r) (hc : L.Forward c) : M.Forward (A.converse r r c) := by
      obtain ⟨x,y,hx,hy,hxy,he⟩ := hc
      exact ⟨y,x,(h.domain r y).mp hy,(h.domain r x).mp hx,(hlt r r x y hx hy).mp hxy,
        (A.colour_converse r r x y).trans (congrArg (A.converse r r) he)⟩
    have H := (ht _ _ _ (fw q hq) (fw p hp) (fw d hd)).swap12.swap23.swap12
    rw [DiagramGlue.converse_twice (hq.realized L),
      DiagramGlue.converse_twice (hp.realized L),DiagramGlue.converse_twice (hd.realized L)] at H
    exact H

theorem Agreement.safe (h : Agreement L M) {r : S} {d : A.Colour r r}
    (hd : M.Forward d) (hm : M.SafeMenu d) (hs : TiedSquares M d) :
    ∃ c : A.Colour r r, L.Forward c ∧ L.SafeMenu c ∧ TiedSquares L c := by
  obtain ⟨x,y,hx,hy,hxy,he⟩ := hd
  have hx' := (h.domain r x).mpr hx
  have hy' := (h.domain r y).mpr hy
  rcases h.signed with hlt | hlt
  · exact ⟨d,⟨x,y,hx',hy',(hlt r r x y hx' hy').mpr hxy,he⟩,
      h.menu L M hm,h.squares L M hs⟩
  · have twice := DiagramGlue.converse_twice (show ∃ x y, A.colour r r x y = d from ⟨x,y,he⟩)
    refine ⟨A.converse r r d,⟨y,x,hy',hx',(hlt r r y x hy' hx').mpr hxy,
      (A.colour_converse r r x y).trans (congrArg (A.converse r r) he)⟩,?_,?_⟩
    · intro t z a b ha hb hz
      have ht := h.menu L M hm t z a b ha hb hz
      rw [twice]
      exact ⟨ht.2,ht.1⟩
    · intro a b ha hb ht
      have hh := h.squares L M hs a b ha hb ht
      rw [twice]
      exact ⟨hh.2,hh.1⟩

end Agreement


section NativeAgreement
open CutRigidity
variable {r t : S} {K : Setoid (C.Point q r)} {H : Setoid (C.Point q t)}
variable (hK : IsTop (C.palette q) r K) (hH : IsTop (C.palette q) t H)
variable (p : C.Point q r) (z : C.Point q t)
variable (D : Data (topAdjacent hK) p) (U : Data (topAdjacent hH) z)
variable [Finite S] [DecidableEq S] [∀ i j, Finite (A.Colour i j)] [∀ i, Countable (X i)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (trans : Hom.Transitive C.action)

include normal nonhard trans in
/-- Synchronized native completions have identical real domains and one
    common signed order on all their participating sorts. -/
theorem native_agreement :
    let _ := D.ownerOrder
    let _ := U.ownerOrder
    Transport (nativeAct C q hK p D) (nativeAct C q hH z U) →
      Agreement (nativeOrder C q hK p D hom) (nativeOrder C q hH z U hom) := by
  let _ := D.ownerOrder
  let _ := U.ownerOrder
  let a := nativeAct C q hK p D
  let b := nativeAct C q hH z U
  let base := nativeBase C q hK p D
  let base' := nativeBase C q hH z U
  let L := nativeOrder C q hK p D hom
  let M := nativeOrder C q hH z U hom
  change Transport a b → Agreement L M
  intro T
  have dom (i : S) (x : X i) : L.Domain i x ↔ M.Domain i x :=
    (local_domain C q a base hom p i x).trans
      ((domain_iff C q T i x).trans (local_domain C q b base' hom z i x).symm)
  let : ∀ i, Countable (C.Point q i) := fun _ => Function.Injective.countable Subtype.val_injective
  let : ∀ i j, Finite ((C.palette q).Colour i j) := fun _ _ => inferInstanceAs (Finite (A.Colour _ _))
  have hnC : ∀ I : S → Type v, TriangleNormal (C.palette q) I :=
    fun I => C.triangleNormal trans normal (full_edge_transitive hom) q I
  have hhC := C.homogeneous hom q
  have hnoC := StandardTopSlice.nonhard C q z (full_edge_transitive hom) nonhard
  have mv (i : S) (x : X i) (hx : L.Domain i x) : M.value i x = T.equiv (L.value i x) := by
    obtain ⟨parent,hr⟩ := (local_domain C q a base hom p i x).mp hx
    let x' : C.Point q i := ⟨x,parent⟩
    have hr' : HasReading C q b i := (reading_iff C q T i).mp hr
    let f := sliceValue C q b base' i
    let k := T.equiv ∘ sliceValue C q a base i
    have ef : ∀ g y, f (g.forward i y) = cutAction b g (f y) :=
      sliceValue_equivariant C q b base' hr'
    have ek : ∀ g y, k (g.forward i y) = cutAction b g (k y) :=
      SafeReferenceCompletion.map_reading T (fun g y => g.forward i y)
        (sliceValue C q a base i) (sliceValue_equivariant C q a base hr)
    have he := SafeTopAnchor.reading_unique U (fun _ _ => trivial) hnC hhC hnoC x' f k ef ek
    change SafeComponentOrder.value C q b base' i x'.val = T.equiv (SafeComponentOrder.value C q a base i x'.val)
    rw [value_of_slice C q b base' x',value_of_slice C q a base x']
    exact congrFun he x'
  refine ⟨dom,?_⟩
  rcases T.signed with h | h
  · left
    intro i j x y hx hy
    rw [mv i x hx,mv j y hy,h.lt_iff_lt]
  · right
    intro i j x y hx hy
    rw [mv j y hy,mv i x hx,h.lt_iff_gt]

end NativeAgreement

section ReReference
open CutRigidity
variable {q₀ : Y} (R : SelectedRank C q₀)
variable [Finite S] [DecidableEq S] [∀ i j, Finite (A.Colour i j)] [∀ i, Countable (X i)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (trans : Hom.Transitive C.action)

/-- Every participating real sort can itself be chosen as the reference
    of an actual selected ambient rank of the same parent component. -/
theorem exists_reref (q : Y) (t : S) (x : X t)
    (hx : (R.localChart hom trans normal nonhard q).Domain t x) :
    let _ := R.chartOrder hom trans normal nonhard q
    ∃ B : SelectedRank C q, B.ref = t ∧
      let _ := B.chartOrder hom trans normal nonhard q
      Agreement (R.localChart hom trans normal nonhard q) (B.localChart hom trans normal nonhard q) := by
  let _ := R.childOrder hom trans normal nonhard q
  let D := R.sliceData hom trans normal nonhard q
  let K := R.sliceTop hom trans q
  let p := R.sliceBase hom trans q
  let act := nativeAct C q K p D
  let base := nativeBase C q K p D
  let L := nativeOrder C q K p D hom
  change L.Domain t x at hx
  obtain ⟨parent,hr⟩ := (local_domain C q act base hom p t x).mp hx
  let x' : C.Point q t := ⟨x,parent⟩
  let : ∀ i, Countable (C.Point q i) := fun _ => Function.Injective.countable Subtype.val_injective
  let : ∀ i j, Finite ((C.palette q).Colour i j) := fun _ _ => inferInstanceAs (Finite (A.Colour _ _))
  have hnC : ∀ I : S → Type v, TriangleNormal (C.palette q) I :=
    fun I => C.triangleNormal trans normal (full_edge_transitive hom) q I
  have hhC := C.homogeneous hom q
  have hnoC := StandardTopSlice.nonhard C q p (full_edge_transitive hom) nonhard
  obtain ⟨f,ef⟩ := hr
  let : Infinite (C.Point q t) := SafeTopAnchor.map_infinite D (fun _ _ => trivial)
    (OrderedRankActions.global_inputs D hhC (fun _ _ => trivial)).1 x' f ef
  obtain ⟨H,hH,⟨U⟩⟩ := SafeTopAnchor.anchor_top D (fun _ _ => trivial) hnC hhC hnoC x' f ef
  let B := selectedOfTop hom x' hH (StandardNonhard.obstructionFree nonhard hom) U
  have he : B.ref = t := rfl
  refine ⟨B,he,?_⟩
  let _ := B.childOrder hom trans normal nonhard q
  let H' := B.sliceTop hom trans q
  let z := B.sliceBase hom trans q
  let W := B.sliceData hom trans normal nonhard q
  have hW : HasReading C q (nativeAct C q H' z W) B.ref := native_ref_exists C q H' z W
  have hWt : HasReading C q (nativeAct C q H' z W) t := he ▸ hW
  obtain ⟨T⟩ := overlap_transport C q K H' p z D W hom normal nonhard trans x' ⟨f,ef⟩ hWt
  exact native_agreement K H' p z D W hom normal nonhard trans T

end ReReference

section NativeInputs
open ActualCutForest

variable [Finite S] [DecidableEq S] [∀ i j, Finite (A.Colour i j)] [∀ i, Countable (X i)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

/-- The safe-self refinement hypotheses hold for every participating
    sort of an actual canonical-parent component, not merely its reference. -/
theorem canonical_selfInputs (c : CutIndex A) {q₀ : c.Point}
    (R : SelectedRank (SafeParentChart.chart c.invariant) q₀)
    (q : c.Point) (t : S) (x : X t)
    (hx : (R.localChart hom (parentTrans c hom) normal nonhard q).Domain t x) :
    let _ := R.chartOrder hom (parentTrans c hom) normal nonhard q
    (R.localChart hom (parentTrans c hom) normal nonhard q).TriangleFreedom t ∧
      ∃ d : A.Colour t t,
        (R.localChart hom (parentTrans c hom) normal nonhard q).Forward d ∧
        (R.localChart hom (parentTrans c hom) normal nonhard q).SafeMenu d ∧
        TiedSquares (R.localChart hom (parentTrans c hom) normal nonhard q) d := by
  let _ := R.chartOrder hom (parentTrans c hom) normal nonhard q
  obtain ⟨B,he,hB⟩ := exists_reref R hom normal nonhard (parentTrans c hom) q t x hx
  let _ := B.chartOrder hom (parentTrans c hom) normal nonhard q
  let L := R.localChart hom (parentTrans c hom) normal nonhard q
  let M := B.localChart hom (parentTrans c hom) normal nonhard q
  have ha : Agreement L M := hB
  let G := canonicalGeometry c B hom normal nonhard q
  have hs : TiedSquares M G.colour :=
    native_reference_squares B hom (parentTrans c hom) normal nonhard q G.forward
  have hr := Agreement.triangles L M ha G.triangles
  have hsafe := Agreement.safe L M ha G.forward G.menu hs
  change L.TriangleFreedom t ∧ ∃ d : A.Colour t t, L.Forward d ∧ L.SafeMenu d ∧ TiedSquares L d
  rw [← he]
  exact ⟨hr,hsafe⟩

/-- The same result at the actual root, with no outside-parent condition. -/
theorem root_selfInputs {q₀ : ULift.{v} Unit}
    (R : SelectedRank (rootChart A) q₀)
    (q : ULift.{v} Unit) (t : S) (x : X t)
    (hx : (R.localChart hom (root_trans A) normal nonhard q).Domain t x) :
    let _ := R.chartOrder hom (root_trans A) normal nonhard q
    (R.localChart hom (root_trans A) normal nonhard q).TriangleFreedom t ∧
      ∃ d : A.Colour t t,
        (R.localChart hom (root_trans A) normal nonhard q).Forward d ∧
        (R.localChart hom (root_trans A) normal nonhard q).SafeMenu d ∧
        TiedSquares (R.localChart hom (root_trans A) normal nonhard q) d := by
  let _ := R.chartOrder hom (root_trans A) normal nonhard q
  obtain ⟨B,he,hB⟩ := exists_reref R hom normal nonhard (root_trans A) q t x hx
  let _ := B.chartOrder hom (root_trans A) normal nonhard q
  let L := R.localChart hom (root_trans A) normal nonhard q
  let M := B.localChart hom (root_trans A) normal nonhard q
  have ha : Agreement L M := hB
  let G := rootGeometry B hom normal nonhard q
  have hs : TiedSquares M G.colour :=
    native_reference_squares B hom (root_trans A) normal nonhard q G.forward
  have hr := Agreement.triangles L M ha G.triangles
  have hsafe := Agreement.safe L M ha G.forward G.menu hs
  change L.TriangleFreedom t ∧ ∃ d : A.Colour t t, L.Forward d ∧ L.SafeMenu d ∧ TiedSquares L d
  rw [← he]
  exact ⟨hr,hsafe⟩

end NativeInputs

end NspFormalization.SafeBandSelfComparison
