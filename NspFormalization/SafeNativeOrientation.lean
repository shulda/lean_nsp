import NspFormalization.SafeComponentDisplay

namespace NspFormalization.SafeNativeOrientation
open CutGeometry RankTransversal RankOrdered ReferenceRankPlacement ExteriorSpokeCuts
open TopSlice TopCuts CutMapFactorization BinaryExtraction OrbitAvoidance CoordinateForest
open SafeComponentOrder SafeComponentIndependence SafeComponentDisplay
open OrderPlacement OrderPlacement.LocalOrder Cslib.Complexity
universe v a y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {E F : Setoid (X s)} (h : Adjacent (A := A) E F)

section ExactReference
variable {J : S → Type v} {g : Assignment J X} {Q : Type a} [LinearOrder Q]
variable (R : Reference A g s Q) (o : X s) (d : A.Colour s s)

/-- The order on this reference has the specified actual parent and
    the forward sign of a fixed realized rank colour. -/
structure ExactReference : Prop where
  domain : ∀ x, R.Domain x ↔ F.r o x
  read : ∀ x y, R.Domain x → R.Domain y →
    (R.value x < R.value y ↔ ¬ E.r x y ∧ RankSigns.SameSign d (A.colour s s x y))

variable {R o d}

theorem exact_extend {H : S → Type v} (z : Assignment H X)
    (hr : ExactReference (E := E) (F := F) R o d) :
    ExactReference (E := E) (F := F) (extendReference R z) o d where
  domain x := (extend_domain_iff R z x).trans (hr.domain x)
  read x y hx hy := hr.read x y ((extend_domain_iff R z x).mp hx) ((extend_domain_iff R z y).mp hy)

variable {H : S → Type v} {f : Assignment H X} {T : Type a} [LinearOrder T]
variable {U : Reference A f s T} {o' : X s}

include h in
/-- Actual fine homogeneity transports two references of the same rank
    once their signs are read from the same realized colour. The naming
    frames need not be carried to each other. -/
theorem exact_transport (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hr : ExactReference (E := E) (F := F) R o d)
    (ht : ExactReference (E := E) (F := F) U o' d) :
    Nonempty (Transport R U) := by
  obtain ⟨b,hb⟩ := sort_transitive (full_edge_transitive hh) s o o'
  change b.forward s o = o' at hb
  have hm : F.r o' (b.forward s o) := hb.symm ▸ F.iseqv.refl o'
  have hd (x : X s) : R.Domain x ↔ U.Domain (b.forward s x) :=
    (hr.domain x).trans ((class_move_between (h := h) b hm x).symm.trans (ht.domain _).symm)
  refine ⟨⟨b,hd,?_⟩⟩
  intro x y hx hy
  rw [hr.read x y hx hy,ht.read _ _ ((hd x).mp hx) ((hd y).mp hy),b.preserves]
  exact and_congr_left' (not_congr (h.lower _ _ _ _ (b.preserves s s x y)).symm)

end ExactReference

section Uniform
universe k
variable {K : Type k} {J : K → S → Type v} {g : ∀ k, Assignment (J k) X}
variable {Q : K → Type a} [∀ k, LinearOrder (Q k)] [∀ k, DenselyOrdered (Q k)]
variable [∀ k, NoMinOrder (Q k)] [∀ k, NoMaxOrder (Q k)]
variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)] [∀ t r, Finite (A.Colour t r)]
variable (R : ∀ k, Reference A (g k) s (Q k)) (o : K → X s) (d : A.Colour s s)

include h in
/-- One orientation for all actual parents of the fixed rank, over
    arbitrary additional finite frames. -/
theorem uniform_exact (hJ : ∀ k, FiniteFamily (J k))
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hr : ∀ k, ExactReference (E := E) (F := F) (R k) (o k) d) :
    (∀ k, (R k).PrependRule) ∨ ∀ k, (R k).reverse.PrependRule := by
  apply uniform_transport_family R hJ hh hno
  · intro k
    exact ⟨⟨o k,((hr k).domain _).mpr (F.iseqv.refl _)⟩⟩
  · intro k l
    exact exact_transport h hh (hr k) (hr l)

end Uniform

section Slice
variable {Y : Type y} (C : Chart A Y) (q : Y) (o : X s)
variable (hf : ∀ x : X s, C.value s x = some q ↔ F.r o x)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (U : SafeSliceAnchorApplication.SliceData C q h o hf hh)

include h o hf hh in
/-- Rank triangles in the ambient fine palette are exactly the rank
    triangles in every actual parent slice. -/
theorem slice_triangle_iff {p r t : A.Colour s s}
    (hp : RankColour E F p) (ht : RankColour E F t) :
    Triangle A s s s p r t ↔ Triangle (C.palette q) s s s p r t := by
  constructor
  · rintro ⟨a,b,c,hab,hbc,hac⟩
    obtain ⟨m,hm⟩ := sort_transitive (full_edge_transitive hh) s a o
    change m.forward s a = o at hm
    have hb : F.r o (m.forward s b) := by
      rw [← hm]
      exact (h.upper _ _ _ _ (m.preserves s s a b)).mpr (RankSigns.rank_edge h hp hab).1
    have hc : F.r o (m.forward s c) := by
      rw [← hm]
      exact (h.upper _ _ _ _ (m.preserves s s a c)).mpr (RankSigns.rank_edge h ht hac).1
    let a' : C.Point q s := ⟨m.forward s a,(hf _).mpr (hm.symm ▸ F.iseqv.refl o)⟩
    let b' : C.Point q s := ⟨m.forward s b,(hf _).mpr hb⟩
    let c' : C.Point q s := ⟨m.forward s c,(hf _).mpr hc⟩
    exact ⟨a',b',c',(m.preserves s s a b).trans hab,(m.preserves s s b c).trans hbc,
      (m.preserves s s a c).trans hac⟩
  · rintro ⟨a,b,c,hab,hbc,hac⟩
    exact ⟨a.val,b.val,c.val,hab,hbc,hac⟩

/-- The slice certificate's forward half is read by one ambient rank
    triangle, not by an independently chosen quotient sign. -/
theorem slice_forward_iff {d p : A.Colour s s} (hd : RankColour E F d) (hp : RankColour E F p)
    (hdir : U.Forward d) : U.Forward p ↔ RankSigns.SameSign d p := by
  have hd' := (SafeSliceRank.rank_iff C q h o hf hh d).mp hd
  have hp' := (SafeSliceRank.rank_iff C q h o hf hh p).mp hp
  have hs := RankSigns.same_sign_iff U (C.homogeneous hh q) hd' hp'
  have htri := slice_triangle_iff h C q o hf hh (r := d) hd hp
  exact ⟨fun hfp => htri.mpr (hs.mpr ⟨fun _ => hfp,fun _ => hdir⟩),
    fun ht => (hs.mp (htri.mp ht)).mp hdir⟩

include U in
/-- Any native slice certificate can be oriented by a prescribed actual
    rank colour, retaining the native slice construction. -/
theorem exists_oriented_slice {d : A.Colour s s} (hd : RankColour E F d) :
    ∃ V : SafeSliceAnchorApplication.SliceData C q h o hf hh, V.Forward d := by
  classical
  by_cases hu : U.Forward d
  · exact ⟨U,hu⟩
  · exact ⟨reverseData U,(reverse_forward U ((SafeSliceRank.rank_iff C q h o hf hh d).mp hd)).mpr hu⟩

variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)] [∀ t r, Finite (A.Colour t r)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (ht : Hom.Transitive C.action)

include hn hno ht in
/-- Exact strict readout on the real reference fibre of the native
    completion, with the same sign at all actual parents. -/
theorem native_lt_iff {d : A.Colour s s} (hd : RankColour E F d) (hdir : U.Forward d)
    (x z : X s) (hx : F.r o x) (hz : F.r o z) :
    let _ := U.ownerOrder;
    let L := SafeNativeMenu.component C q h o hf hh U;
    L.value s x < L.value s z ↔ ¬ E.r x z ∧ RankSigns.SameSign d (A.colour s s x z) := by
  let _ := U.ownerOrder
  let _ := U.dense
  let _ := U.noMin
  let K := SafeSliceRank.top C q h o hf hh
  let p := SafeSliceRank.base C q o hf
  let a : C.Point q s := ⟨x,(hf _).mpr hx⟩
  let b : C.Point q s := ⟨z,(hf _).mpr hz⟩
  change (nativeOrder C q K p U hh).value s a.val < (nativeOrder C q K p U hh).value s b.val ↔ _
  rw [native_reference_value C q K p U hh hn hno ht a,native_reference_value C q K p U hh hn hno ht b]
  rw [OpenCut.principal_strictMono.lt_iff_lt]
  change (Quotient.mk _ (ofClass (topAdjacent K).upper p ⟨a,trivial⟩) <
      Quotient.mk _ (ofClass (topAdjacent K).upper p ⟨b,trivial⟩)) ↔ _
  rw [U.owner_lt]
  change (¬ E.r x z ∧ U.Forward (A.colour s s x z)) ↔ _
  apply and_congr_right
  intro he
  exact slice_forward_iff h C q o hf hh U hd ⟨x,z,rfl,F.iseqv.trans (F.iseqv.symm hx) hz,he⟩ hdir

include hn hno ht in
/-- Actual native order and dense-reference certificate instantiate the
    exact reference condition, with no supplied transport assumption. -/
theorem native_exact {d : A.Colour s s} (hd : RankColour E F d) (hdir : U.Forward d) :
    let _ := U.ownerOrder;
    let L := SafeNativeMenu.component C q h o hf hh U;
    ∀ P : Geometry L s, ExactReference (E := E) (F := F) (L.reference s P.dense) o d := by
  dsimp only
  let _ := U.ownerOrder
  intro P
  refine ⟨SafeNativeMenu.reference_domain C q h o hf hh U,?_⟩
  intro x z hx hz
  exact native_lt_iff h C q o hf hh U hn hno ht hd hdir x z
    ((SafeNativeMenu.reference_domain C q h o hf hh U x).mp hx)
    ((SafeNativeMenu.reference_domain C q h o hf hh U z).mp hz)

end Slice

section AllFrames
variable (d : A.Colour s s)

/-- The family of all finite named references with the same actual rank
    and prescribed sign. In particular its index type need not be finite. -/
structure Framed where
  parent : X s
  Frame : S → Type v
  named : Assignment Frame X
  finite : FiniteFamily Frame
  Q : Type a
  order : LinearOrder Q
  dense : @DenselyOrdered Q order.toLT
  noMin : @NoMinOrder Q order.toLT
  noMax : @NoMaxOrder Q order.toLT
  ref : let _ := order; Reference A named s Q
  exact : let _ := order; ExactReference (E := E) (F := F) ref parent d

namespace Framed
variable {d}
def ForwardRule (B : Framed (E := E) (F := F) d) : Prop :=
  let _ := B.order; B.ref.PrependRule

def BackwardRule (B : Framed (E := E) (F := F) d) : Prop :=
  let _ := B.order; B.ref.reverse.PrependRule

variable {J : S → Type v} {g : Assignment J X} {Q : Type a}
variable [LinearOrder Q] [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q]

/-- Package a reference with its exact real readout and finite frame. -/
def pack (R : Reference A g s Q) (o : X s) (hJ : FiniteFamily J)
    (hr : ExactReference (E := E) (F := F) R o d) : Framed (E := E) (F := F) d where
  parent := o
  Frame := J
  named := g
  finite := hJ
  Q := Q
  order := inferInstance
  dense := inferInstance
  noMin := inferInstance
  noMax := inferInstance
  ref := R
  exact := hr

end Framed

variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)] [∀ t r, Finite (A.Colour t r)]
include h in
/-- One orientation works for all finite frames at once, not just for
    a particular finite family of network instances. -/
theorem uniform_all_frames
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    (∀ B : Framed.{v,a} (E := E) (F := F) d, B.ForwardRule) ∨
    ∀ B : Framed.{v,a} (E := E) (F := F) d, B.BackwardRule := by
  let K := Framed.{v,a} (E := E) (F := F) d
  let : ∀ b : K, LinearOrder b.Q := fun b => b.order
  let : ∀ b : K, DenselyOrdered b.Q := fun b => b.dense
  let : ∀ b : K, NoMinOrder b.Q := fun b => b.noMin
  let : ∀ b : K, NoMaxOrder b.Q := fun b => b.noMax
  exact uniform_exact h (fun b : K => b.ref) (fun b => b.parent) d
    (fun b => b.finite) hh hno (fun b => b.exact)

end AllFrames

section JointFrame
variable {K : Type v} {J : K → S → Type v} {g : ∀ k, Assignment (J k) X}
variable {Q : K → Type a} [∀ k, LinearOrder (Q k)]
variable (L : ∀ k, LocalOrder A (g k) (Q k)) (ref : K → S) (P : ∀ k, Geometry (L k) (ref k))

/-- Enlarging the frame to the full family of components does not change
    the selected reference's exact membership or strict readout. -/
theorem family_exact (k : K) {E' F' : Setoid (X (ref k))} (o : X (ref k)) (d : A.Colour (ref k) (ref k))
    (he : ExactReference (E := E') (F := F') ((L k).reference (ref k) (P k).dense) o d) :
    ExactReference (E := E') (F := F') (familyReference L ref P k) o d where
  domain x := (familyReference_domain L ref P k x).trans (he.domain x)
  read x y hx hy := he.read x y ((familyReference_domain L ref P k x).mp hx)
    ((familyReference_domain L ref P k y).mp hy)

end JointFrame

section NativeExistence
variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)] [∀ t r, Finite (A.Colour t r)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (floorE : AboveFloor A s E) (floorF : AboveFloor A s F)
variable {o₀ : X s} (D₀ : Data h o₀)

include hn hno floorE floorF D₀ in
/-- The common oriented native reference and its placement geometry exist
    in every actual above-floor parent. -/
theorem parent_oriented {d : A.Colour s s} (hd : RankColour E F d) (o : X s) :
    let C := SafeParentChart.chart h.upper;
    let q := Quotient.mk F o;
    let hf := SafeSliceAnchorApplication.parentFibre h o hh hno floorF;
    ∃ U : SafeSliceAnchorApplication.SliceData C q h o hf hh,
      U.Forward d ∧ (let _ := U.ownerOrder;
        Nonempty (Geometry (SafeNativeMenu.component C q h o hf hh U) s)) := by
  dsimp only
  let C := SafeParentChart.chart h.upper
  let q := Quotient.mk F o
  let hf := SafeSliceAnchorApplication.parentFibre h o hh hno floorF
  have ht := SafeParentChart.chart_transitive h.upper (full_edge_transitive hh)
  obtain ⟨D⟩ := ordered_rank hn hh hno h o floorE d hd (D₀.acyclic d hd)
  obtain ⟨U⟩ := SafeSliceRank.ordered C q h o hf hh hn hno floorE ht D
  obtain ⟨V,hV⟩ := exists_oriented_slice h C q o hf hh U hd
  exact ⟨V,hV,parent_geometry h o hn hh hno D floorE floorF V⟩

end NativeExistence

section Assembly
open SafeComponentProduct RowSearch
variable {K : Type v} {B : K → Type v} {V : S → Type v}
variable {J : K → S → Type v} {g : ∀ k, Assignment (J k) X}
variable {Q : K → Type a} [∀ k, LinearOrder (Q k)]
variable [Finite K] [∀ k, Finite (B k)]
variable [∀ k, DenselyOrdered (Q k)] [∀ k, NoMinOrder (Q k)] [∀ k, NoMaxOrder (Q k)]
variable [∀ k, Nonempty (Q k)]
variable (L : ∀ k, LocalOrder A (g k) (Q k)) (node : ∀ k, B k → Sigma V)
variable (cs : List (BinaryConstraint A V)) (ref : K → S) (P : ∀ k, Geometry (L k) (ref k))
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hJ : ∀ k, FiniteFamily (J k)) (hV : FiniteFamily V)
variable (hsep : ∀ k l, k ≠ l → ∀ t x, (L l).Domain t x → ¬ (L k).Domain t x)

include hn hh hJ hV hsep in
/-- The order on any list of distinct blocks is attainable when every
    block can be first in the actual intermediate network. -/
theorem factor_order_of_first (k : K) (hr : (familyReference L ref P k).PrependRule)
    (hb : ∃ w, Valid L node cs w)
    (hf : ∀ x : B k, ∃ w, Valid L node cs w ∧ ∀ y, y ≠ x →
      networkPos (L k) (node k) w x < networkPos (L k) (node k) w y)
    (xs : List (B k)) (hx : xs.Nodup) :
    ∃ w, Valid L node cs w ∧ ∀ i j, Before xs i j →
      networkPos (L k) (node k) w i < networkPos (L k) (node k) w j := by
  induction xs with
  | nil => obtain ⟨w,hw⟩ := hb; exact ⟨w,hw,fun i j h => (Before.not_nil h).elim⟩
  | cons x xs ih =>
    obtain ⟨hnot,hn'⟩ := List.nodup_cons.mp hx
    obtain ⟨w,hw,hord⟩ := ih hn'
    obtain ⟨z,hz,hfirst,hrest⟩ := prepend_factor L node cs ref P hn hh hJ hV hsep k hr x w hw (hf x)
    refine ⟨z,hz,?_⟩
    intro i j hij
    rcases Before.cons_iff.mp hij with ⟨rfl,hj⟩ | ht
    · exact hfirst j (fun he => hnot (he ▸ hj))
    · exact (hrest i j (fun he => hnot (he ▸ ht.members.1)) (fun he => hnot (he ▸ ht.members.2))).mpr (hord i j ht)

include hn hh hJ hV hsep in
/-- The dual rule permits any order when every block can be last. -/
theorem factor_order_of_last (k : K) (hr : (familyReference L ref P k).reverse.PrependRule)
    (hb : ∃ w, Valid L node cs w)
    (hf : ∀ x : B k, ∃ w, Valid L node cs w ∧ ∀ y, y ≠ x →
      networkPos (L k) (node k) w y < networkPos (L k) (node k) w x)
    (xs : List (B k)) (hx : xs.Nodup) :
    ∃ w, Valid L node cs w ∧ ∀ i j, Before xs i j →
      networkPos (L k) (node k) w i < networkPos (L k) (node k) w j := by
  suffices H : ∀ ys : List (B k), ys.Nodup → ∃ w, Valid L node cs w ∧ ∀ i j, Before ys i j →
      networkPos (L k) (node k) w j < networkPos (L k) (node k) w i by
    obtain ⟨w,hw,ho⟩ := H xs.reverse (List.nodup_reverse.mpr hx)
    exact ⟨w,hw,fun i j hij => ho j i (Before.reverse_iff.mpr hij)⟩
  intro ys hy
  induction ys with
  | nil => obtain ⟨w,hw⟩ := hb; exact ⟨w,hw,fun i j h => (Before.not_nil h).elim⟩
  | cons x ys ih =>
    obtain ⟨hnot,hn'⟩ := List.nodup_cons.mp hy
    obtain ⟨w,hw,hord⟩ := ih hn'
    obtain ⟨z,hz,hlast,hrest⟩ := append_factor L node cs ref P hn hh hJ hV hsep k hr x w hw (hf x)
    refine ⟨z,hz,?_⟩
    intro i j hij
    rcases Before.cons_iff.mp hij with ⟨rfl,hj⟩ | ht
    · exact hlast j (fun he => hnot (he ▸ hj))
    · exact (hrest j i (fun he => hnot (he ▸ ht.members.2)) (fun he => hnot (he ▸ ht.members.1))).mpr (hord i j ht)

variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)] [∀ t r, Finite (A.Colour t r)]

include hn hh hJ hV hsep in
/-- Exact simultaneous strict-order assembly in the real intermediate
    network. The first/last witnesses may vary with the block and the
    factor; the uniform reference rule and product theorem suffice to
    combine all of them. The preceding row-placement step is an input. -/
theorem assemble_orders (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hb : ∃ w, Valid L node cs w)
    (hf : ∀ k, ((familyReference L ref P k).PrependRule ∧
      ∀ x : B k, ∃ w, Valid L node cs w ∧ ∀ y, y ≠ x →
        networkPos (L k) (node k) w x < networkPos (L k) (node k) w y) ∨
      ((familyReference L ref P k).reverse.PrependRule ∧
      ∀ x : B k, ∃ w, Valid L node cs w ∧ ∀ y, y ≠ x →
        networkPos (L k) (node k) w y < networkPos (L k) (node k) w x))
    (xs : ∀ k, List (B k)) (hx : ∀ k, (xs k).Nodup) :
    ∃ w, Valid L node cs w ∧ ∀ k i j, Before (xs k) i j →
      networkPos (L k) (node k) w i < networkPos (L k) (node k) w j := by
  classical
  let : Fintype (Comparison B) := Fintype.ofFinite (Comparison B)
  let ds := (Finset.univ : Finset (Comparison B)).toList.filter
    (fun p => decide (Before (xs p.1) p.2.1 p.2.2))
  have mem (p : Comparison B) : p ∈ ds ↔ Before (xs p.1) p.2.1 p.2.2 := by simp [ds]
  have hfactor (k : K) : ∃ w, Valid L node cs w ∧ ∀ p ∈ ds, p.1 = k → holds L node w p := by
    have H : ∃ w, Valid L node cs w ∧ ∀ i j, Before (xs k) i j →
        networkPos (L k) (node k) w i < networkPos (L k) (node k) w j := by
      rcases hf k with ⟨hpre,hhf⟩ | ⟨hpre,hhf⟩
      · exact factor_order_of_first L node cs ref P hn hh hJ hV hsep k hpre hb hhf (xs k) (hx k)
      · exact factor_order_of_last L node cs ref P hn hh hJ hV hsep k hpre hb hhf (xs k) (hx k)
    obtain ⟨w,hw,ho⟩ := H
    refine ⟨w,hw,?_⟩
    rintro ⟨l,i,j⟩ hp he
    change l = k at he
    subst l
    exact ho i j ((mem _).mp hp)
  obtain ⟨w,hw,ho⟩ := product_feasible L node ref P hn hh hno hJ hsep cs ds hb hfactor
  exact ⟨w,hw,fun k i j hij => ho ⟨k,i,j⟩ ((mem _).mpr hij)⟩

end Assembly
end NspFormalization.SafeNativeOrientation
