import NspFormalization.HierarchicalCoordinateStatus
import NspFormalization.SafeBandIntervals
import NspFormalization.UnaryOwnerAlgebraicity

namespace NspFormalization.HierarchicalBracketAvoidance
open SafeBandCharts SafeBandGeometry HierarchicalCoordinateStatus
open TopSlice CutGeometry CoordinateForest OrbitAvoidance RankTransversal BinaryExtraction
open OrderPlacement OrderPlacement.LocalOrder SafeBandUniform Cslib.Complexity
open ActualCutForest TopCuts SafeComponentOrder RankOrdered CutMapFactorization
open OwnerFrameAlgebraicity RootedMaps

universe v i
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Native
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

/-- Agreement on a finer or incomparable coordinate with a reference point
    forces participation in its actual chart and equality of child values. -/
theorem canonical_owner_tie (p : CutIndex A) {q₀ : p.Point}
    (B : SelectedRank (SafeParentChart.chart p.invariant) q₀)
    (q : p.Point) (t : S) (x : X B.ref) (y : X t)
    (hx : (B.localChart hom (parentTrans p hom) normal nonhard q).Domain B.ref x)
    (d : CutIndex A) (f : SafeParentChart.ParentMap d.invariant B.ref)
    (g : SafeParentChart.ParentMap d.invariant t)
    (hn : ¬ CutIndex.Ancestor p d) (he : f x = g y) :
    (B.localChart hom (parentTrans p hom) normal nonhard q).Domain t y ∧
      (B.localChart hom (parentTrans p hom) normal nonhard q).value B.ref x =
        (B.localChart hom (parentTrans p hom) normal nonhard q).value t y := by
  let hh := full_edge_transitive hom
  let hno := StandardNonhard.obstructionFree nonhard hom
  let F := (HierarchicalRankReadout.parent_map_exists p B.ref x q
    (B.parent_of_domain hom (parentTrans p hom) normal nonhard q B.ref x hx)).some
  have hp : Proper B.lower := by
    by_contra hn'
    apply B.adjacent.strict
    intro a b _
    by_contra h
    exact hn' ⟨a,b,h⟩
  let c : CutIndex A := ⟨⟨B.ref,⟨B.lower,B.adjacent.lower⟩⟩,B.floor,hp⟩
  let e : SafeParentChart.ParentMap c.invariant B.ref := toCut B.lower B.adjacent.lower
  have hk : Hom.kernel e = B.lower := Setoid.ext (fun a b =>
    ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩)
  have hK : Hom.kernel F = B.upper := by
    rw [← B.kernel hom]
    apply Setoid.ext
    intro a b
    change F a = F b ↔ (SafeParentChart.chart p.invariant).value B.ref a =
      (SafeParentChart.chart p.invariant).value B.ref b
    rw [SafeParentChart.chart_value p.invariant hh hno p.floor F a,
      SafeParentChart.chart_value p.invariant hh hno p.floor F b,Option.some.injEq]
  have adj : Adjacent (A := A) (Hom.kernel e) (Hom.kernel F) := by
    rw [hk,hK]
    exact B.adjacent
  let m := ((HierarchicalCoordinateStatus.factor_alternatives hh hno B.ref x c p d e F f adj).resolve_left hn).some
  let k : CutIndex.Map c p := Hom.factor e F (e.surjective (c.transitive hh) x) adj.refines
  have ke (a : X B.ref) : k (e a) = F a := Hom.factor_apply e F (e.surjective (c.transitive hh) x) adj.refines a
  have mf : m.comp f = e := SafeParentChart.real_map_unique c.invariant hh hno c.floor _ _
  let j : SafeParentChart.ParentMap c.invariant t := m.comp g
  let G : SafeParentChart.ParentMap p.invariant t := k.comp j
  have parent (a : X B.ref) (b : X t) (h : Quotient.mk B.lower a = j b) :
      (SafeParentChart.chart p.invariant).value B.ref a = (SafeParentChart.chart p.invariant).value t b := by
    rw [SafeParentChart.chart_value p.invariant hh hno p.floor F a,
      SafeParentChart.chart_value p.invariant hh hno p.floor G b]
    exact congrArg some ((ke a).symm.trans (congrArg k h))
  have he' : Quotient.mk B.lower x = j y :=
    (congrArg (fun z : SafeParentChart.ParentMap c.invariant B.ref => z x) mf).symm.trans (congrArg m he)
  exact reference_map_tie B hom normal nonhard (parentTrans p hom) j parent q x y hx he'

/-- At the singleton root, every proper shared coordinate agreement forces
    membership and equality of local child values. -/
theorem root_owner_tie {q₀ : ULift.{v} Unit}
    (B : SelectedRank (rootChart A) q₀)
    (q : ULift.{v} Unit) (t : S) (x : X B.ref) (y : X t)
    (hx : (B.localChart hom (root_trans A) normal nonhard q).Domain B.ref x)
    (d : CutIndex A) (f : SafeParentChart.ParentMap d.invariant B.ref)
    (g : SafeParentChart.ParentMap d.invariant t) (he : f x = g y) :
    (B.localChart hom (root_trans A) normal nonhard q).Domain t y ∧
      (B.localChart hom (root_trans A) normal nonhard q).value B.ref x =
        (B.localChart hom (root_trans A) normal nonhard q).value t y := by
  let hh := full_edge_transitive hom
  have hall (a b : X B.ref) : B.upper.r a b := by
    rw [← B.kernel hom]
    rfl
  have hp : ¬ Refines B.upper (Hom.kernel f) := by
    intro h
    obtain ⟨a,b,hab⟩ := d.proper
    obtain ⟨u,hu⟩ := f.surjective (d.transitive hh) x (Quotient.mk d.cut a)
    obtain ⟨w,hw⟩ := f.surjective (d.transitive hh) x (Quotient.mk d.cut b)
    exact hab (Quotient.exact (hu.symm.trans ((h u w (hall u w)).trans hw)))
  have href : Refines (Hom.kernel f) B.lower := B.adjacent.maximal _
    (real_kernel_invariant _ f hh) (fun a b _ => hall a b) hp
  let e := toCut B.lower B.adjacent.lower
  have hk (a b : X B.ref) (h : f a = f b) : e a = e b := Quotient.sound (href a b h)
  let m := Hom.factor f e (f.surjective (d.transitive hh) x) hk
  let j : SafeParentChart.ParentMap B.adjacent.lower t := m.comp g
  have he' : Quotient.mk B.lower x = j y :=
    (Hom.factor_apply f e (f.surjective (d.transitive hh) x) hk x).symm.trans (congrArg m he)
  exact reference_map_tie B hom normal nonhard (root_trans A) j
    (fun _ _ _ => rfl) q x y hx he'

end Native


section Brackets
variable {J : S → Type v} {base : Assignment J X} {Q : Type v} [LinearOrder Q]
variable (L : LocalOrder A base Q) (ref : S)
variable {I : Type v} (typ : I → S) (w : ∀ i, X (typ i))

abbrev Internal := {i : I // L.Domain (typ i) (w i)}

/-- Actual reference brackets for each participating point, inside its
    prescribed interval, with no bound equal to any displayed child. -/
structure Brackets (lo hi : I → Q) where
  lower : Internal L typ w → X ref
  upper : Internal L typ w → X ref
  lower_domain : ∀ i, L.Domain ref (lower i)
  upper_domain : ∀ i, L.Domain ref (upper i)
  left : ∀ i, lo i.val < L.value ref (lower i) ∧
    L.value ref (lower i) < L.value (typ i.val) (w i.val)
  right : ∀ i, L.value (typ i.val) (w i.val) < L.value ref (upper i) ∧
    L.value ref (upper i) < hi i.val
  lower_fresh : ∀ i j : Internal L typ w, L.value ref (lower i) ≠ L.value (typ j.val) (w j.val)
  upper_fresh : ∀ i j : Internal L typ w, L.value ref (upper i) ≠ L.value (typ j.val) (w j.val)

/-- Density of a real reference image gives a point inside any interval
    avoiding finitely many prescribed values. -/
theorem dense_avoid [Finite I]
    (dense : ∀ a b : Q, a < b → ∃ x : X ref, L.Domain ref x ∧ a < L.value ref x ∧ L.value ref x < b)
    (f : I → Q) (a b : Q) (hab : a < b) :
    ∃ x : X ref, L.Domain ref x ∧ a < L.value ref x ∧ L.value ref x < b ∧
      ∀ j, L.value ref x ≠ f j := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let c := SafeBandIntervals.upperBound (fun j => a < f j) f b
  have hac : a < c := SafeBandIntervals.lt_upper _ f b a hab (fun _ h => h)
  obtain ⟨x,hx,hal,hlc⟩ := dense a c hac
  refine ⟨x,hx,hal,lt_of_lt_of_le hlc (SafeBandIntervals.upper_le _ f b b (Or.inl rfl)),?_⟩
  intro j he
  have haj : a < f j := he ▸ hal
  exact (not_lt_of_ge (SafeBandIntervals.upper_le _ f b (f j) (Or.inr ⟨j,haj,rfl⟩))) (he ▸ hlc)

/-- Construct simultaneous finite brackets without pinning a displayed
    child itself. Empty displayed components need no brackets. -/
theorem exists_brackets [Finite I]
    (dense : ∀ a b : Q, a < b → ∃ x : X ref, L.Domain ref x ∧ a < L.value ref x ∧ L.value ref x < b)
    (lo hi : I → Q)
    (inside : ∀ i : Internal L typ w,
      lo i.val < L.value (typ i.val) (w i.val) ∧ L.value (typ i.val) (w i.val) < hi i.val) :
    Nonempty (Brackets L ref typ w lo hi) := by
  classical
  have left (i : Internal L typ w) := dense_avoid L ref dense
    (fun j : I => L.value (typ j) (w j)) _ _ (inside i).1
  have right (i : Internal L typ w) := dense_avoid L ref dense
    (fun j : I => L.value (typ j) (w j)) _ _ (inside i).2
  refine ⟨⟨fun i => (left i).choose,fun i => (right i).choose,
    fun i => (left i).choose_spec.1,fun i => (right i).choose_spec.1,
    fun i => ⟨(left i).choose_spec.2.1,(left i).choose_spec.2.2.1⟩,
    fun i => ⟨(right i).choose_spec.2.1,(right i).choose_spec.2.2.1⟩,
    fun i j => (left i).choose_spec.2.2.2 j.val,
    fun i j => (right i).choose_spec.2.2.2 j.val⟩⟩

variable {L ref typ w} {lo hi : I → Q} (B : Brackets L ref typ w lo hi)

/-- Fixing the actual real bounds preserves membership in the open band
    intervals as soon as the ambient motion preserves the chart domain. -/
theorem Brackets.preserve (a : Relabelling A)
    (hl : ∀ i, a.forward ref (B.lower i) = B.lower i)
    (hr : ∀ i, a.forward ref (B.upper i) = B.upper i)
    (hd : ∀ i : Internal L typ w, L.Domain (typ i.val) (a.forward (typ i.val) (w i.val))) :
    ∀ i : Internal L typ w,
      lo i.val < L.value (typ i.val) (a.forward (typ i.val) (w i.val)) ∧
        L.value (typ i.val) (a.forward (typ i.val) (w i.val)) < hi i.val := by
  intro i
  have hleft := (L.reads _ _ _ _ (B.lower_domain i) i.property).mp (B.left i).2
  have hright := (L.reads _ _ _ _ i.property (B.upper_domain i)).mp (B.right i).1
  have hleft' : L.value ref (B.lower i) < L.value (typ i.val) (a.forward (typ i.val) (w i.val)) := by
    apply (L.reads _ _ _ _ (B.lower_domain i) (hd i)).mpr
    rw [← hl i,a.preserves]
    exact hleft
  have hright' : L.value (typ i.val) (a.forward (typ i.val) (w i.val)) < L.value ref (B.upper i) := by
    apply (L.reads _ _ _ _ (hd i) (B.upper_domain i)).mpr
    rw [← hr i,a.preserves]
    exact hright
  exact ⟨lt_trans (B.left i).1 hleft',lt_trans hright' (B.right i).2⟩

/-- A convenient single finite tuple of real bracket points. -/
def Brackets.point (i : Internal L typ w × Bool) : X ref :=
  if i.2 then B.upper i.1 else B.lower i.1

theorem Brackets.point_domain (i : Internal L typ w × Bool) : L.Domain ref (B.point i) := by
  rcases i with ⟨i,b⟩
  cases b
  · exact B.lower_domain i
  · exact B.upper_domain i

theorem Brackets.point_fresh (i : Internal L typ w × Bool) (j : Internal L typ w) :
    L.value ref (B.point i) ≠ L.value (typ j.val) (w j.val) := by
  rcases i with ⟨i,b⟩
  cases b
  · exact B.lower_fresh i j
  · exact B.upper_fresh i j

end Brackets


section NativeBrackets
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {Y : Type v} {C : Chart A Y} {q₀ : Y} (R : SelectedRank C q₀)
variable (trans : Hom.Transitive C.action)
variable {I : Type v} (typ : I → S) (w : ∀ i, X (typ i))

/-- The selected native reference image supplies the finite brackets,
    without any extra density or projected homogeneity assumption. -/
theorem native_brackets [Finite I] (q : Y) :
    let _ := R.chartOrder hom trans normal nonhard q;
    let L := R.localChart hom trans normal nonhard q;
    ∀ lo hi : I → R.Value hom trans normal nonhard q,
      (∀ j : Internal L typ w, lo j.val < L.value (typ j.val) (w j.val) ∧
        L.value (typ j.val) (w j.val) < hi j.val) →
      Nonempty (Brackets L R.ref typ w lo hi) := by
  let _ := R.chartOrder hom trans normal nonhard q
  dsimp only
  intro lo hi h
  exact exists_brackets (R.localChart hom trans normal nonhard q) R.ref typ w
    (native_dense C q (R.sliceTop hom trans q) (R.sliceBase hom trans q)
      (R.sliceData hom trans normal nonhard q) hom normal nonhard trans) lo hi h

/-- An automorphism fixing the actual bracketing points preserves each
    displayed interval. The fixed parent is inferred from a bracket of
    the very point being moved. -/
theorem native_preserve (q : Y) (a : Relabelling A) :
    let _ := R.chartOrder hom trans normal nonhard q;
    let L := R.localChart hom trans normal nonhard q;
    ∀ (lo hi : I → R.Value hom trans normal nonhard q) (B : Brackets L R.ref typ w lo hi),
      (∀ j, a.forward R.ref (B.point j) = B.point j) →
      ∀ j : Internal L typ w,
        L.Domain (typ j.val) (a.forward (typ j.val) (w j.val)) ∧
          lo j.val < L.value (typ j.val) (a.forward (typ j.val) (w j.val)) ∧
          L.value (typ j.val) (a.forward (typ j.val) (w j.val)) < hi j.val := by
  let _ := R.chartOrder hom trans normal nonhard q
  let L := R.localChart hom trans normal nonhard q
  dsimp only
  intro lo hi B hfix
  have hl (j : Internal L typ w) : a.forward R.ref (B.lower j) = B.lower j := hfix (j,false)
  have hr (j : Internal L typ w) : a.forward R.ref (B.upper j) = B.upper j := hfix (j,true)
  have hd (j : Internal L typ w) : L.Domain (typ j.val) (a.forward (typ j.val) (w j.val)) := by
    have hp := R.parent_of_domain hom trans normal nonhard q R.ref (B.lower j) (B.lower_domain j)
    have he := C.forward_value a hp
    rw [hl j,hp] at he
    have hq : C.action.act a q = q := (Option.some.inj he).symm
    exact ((R.motion hom trans normal nonhard q q a hq).domain _ _).mpr j.property
  exact fun j => ⟨hd j,B.preserve a hl hr hd j⟩

end NativeBrackets

section SafeBrackets
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {I : Type v} (typ : I → S) (w : ∀ i, X (typ i))

/-- No bracket in an already placed proper-parent chart can determine a
    displayed value of a target type not above that parent. In particular
    the displayed point need not have been in this component. -/
theorem canonical_brackets_safe (p : CutIndex A) {q₀ : p.Point}
    (R : SelectedRank (SafeParentChart.chart p.invariant) q₀) (q : p.Point)
    (d : CutIndex A) (hn : ¬ CutIndex.Ancestor p d) :
    let _ := R.chartOrder hom (parentTrans p hom) normal nonhard q;
    let L := R.localChart hom (parentTrans p hom) normal nonhard q;
    ∀ (lo hi : I → R.Value hom (parentTrans p hom) normal nonhard q)
      (B : Brackets L R.ref typ w lo hi) (b : Internal L typ w × Bool) (j : I)
      (f : SafeParentChart.ParentMap d.invariant R.ref)
      (g : SafeParentChart.ParentMap d.invariant (typ j)), f (B.point b) ≠ g (w j) := by
  let _ := R.chartOrder hom (parentTrans p hom) normal nonhard q
  dsimp only
  intro lo hi B b j f g he
  obtain ⟨hj,ht⟩ := canonical_owner_tie hom normal nonhard p R q (typ j) (B.point b) (w j)
    (B.point_domain b) d f g hn he
  exact B.point_fresh b ⟨j,hj⟩ ht

/-- The same non-determination at the singleton root. -/
theorem root_brackets_safe {q₀ : ULift.{v} Unit}
    (R : SelectedRank (rootChart A) q₀) (q : ULift.{v} Unit) (d : CutIndex A) :
    let _ := R.chartOrder hom (root_trans A) normal nonhard q;
    let L := R.localChart hom (root_trans A) normal nonhard q;
    ∀ (lo hi : I → R.Value hom (root_trans A) normal nonhard q)
      (B : Brackets L R.ref typ w lo hi) (b : Internal L typ w × Bool) (j : I)
      (f : SafeParentChart.ParentMap d.invariant R.ref)
      (g : SafeParentChart.ParentMap d.invariant (typ j)), f (B.point b) ≠ g (w j) := by
  let _ := R.chartOrder hom (root_trans A) normal nonhard q
  dsimp only
  intro lo hi B b j f g he
  obtain ⟨hj,ht⟩ := root_owner_tie hom normal nonhard R q (typ j) (B.point b) (w j)
    (B.point_domain b) d f g he
  exact B.point_fresh b ⟨j,hj⟩ ht

end SafeBrackets

/-- A frame entry is an actual value of an invariant cut, including the
    equality cut for real points. The ambient automorphism group is shared. -/
structure FramePoint (A : Palette.{0,v,0} S X) where
  sort : S
  cut : Setoid (X sort)
  invariant : ColourInvariant (A.colour sort sort) cut
  val : Quotient cut

namespace FramePoint
variable (z : FramePoint A)

def action : Action (Relabelling A) (Quotient z.cut) := cutAction z.cut z.invariant

def owner (d : CutIndex A) (y : d.Point) : FramePoint A := ⟨d.sort,d.cut,d.invariant,y⟩

def equalityCut (s : S) : Setoid (X s) := Setoid.ker id

theorem equality_inv (s : S) : ColourInvariant (A.colour s s) (equalityCut (X := X) s) := by
  intro a b c d h
  change a = b ↔ c = d
  rw [← A.identity_iff s a b,← A.identity_iff s c d,h]

def real (s : S) (x : X s) : FramePoint A :=
  ⟨s,equalityCut s,equality_inv s,Quotient.mk _ x⟩

def Fixes (a : Relabelling A) : Prop := z.action.act a z.val = z.val

theorem fixes_real (s : S) (x : X s) (a : Relabelling A) :
    (real (A := A) s x).Fixes a ↔ a.forward s x = x := by
  change Quotient.mk (equalityCut s) (a.forward s x) = Quotient.mk (equalityCut s) x ↔ _
  exact ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

def NoMap (d : CutIndex A) (y : d.Point) : Prop := ¬ ∃ f : Hom z.action d.action, f z.val = y

theorem real_no_map (d : CutIndex A) (s : S) (x : X s) (y : d.Point)
    (h : ∀ f : SafeParentChart.ParentMap d.invariant s, f x ≠ y) :
    (real (A := A) s x).NoMap d y := by
  rintro ⟨f,hf⟩
  exact h (f.comp (toCut (equalityCut s) (equality_inv s))) hf

theorem owner_no_map (c d : CutIndex A) (x : c.Point) (y : d.Point)
    (hn : ¬ CutIndex.Ancestor c d) : (owner c x).NoMap d y := by
  rintro ⟨f,_⟩
  exact hn ⟨f⟩

variable {I : Type i}
def stabilizer (F : I → FramePoint A) : SubgroupData (Relabelling A) :=
  fixingTuple (fun i => (F i).action) (fun i => (F i).val)

theorem mem_stabilizer (F : I → FramePoint A) (a : Relabelling A) :
    (stabilizer F).mem a ↔ ∀ i, (F i).Fixes a := Iff.rfl

end FramePoint

section Avoidance
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {I J : Type v} [Finite I] [Finite J]

include hom normal nonhard in
/-- Adding finitely many actual frame values, none of which determines a
    source value by an equivariant map, preserves its infinite orbit over
    the old frame. This applies to both real brackets and old owners. -/
theorem infinite_over_extension (base : I → FramePoint A) (extra : J → FramePoint A)
    (d : CutIndex A) (y : d.Point)
    (hinf : Infinite (d.action.Orbit (FramePoint.stabilizer base) y))
    (hfree : ∀ j, (extra j).NoMap d y) :
    Infinite (d.action.Orbit (FramePoint.stabilizer (Sum.elim base extra)) y) := by
  let F : I ⊕ J → FramePoint A := Sum.elim base extra
  let H := FramePoint.stabilizer base
  let : Infinite (d.action.Orbit H y) := hinf
  let : Infinite d.Point := Infinite.of_injective (fun x : d.action.Orbit H y => x.val) Subtype.val_injective
  let : Infinite (X d.sort) := Infinite.of_surjective (Quotient.mk d.cut) Quotient.mk_surjective
  have nofin : ¬ Finite (d.action.Orbit H y) := not_finite_iff_infinite.mpr hinf
  apply not_finite_iff_infinite.mp
  intro alg
  rcases UnaryOwnerAlgebraicity.unary_algebraicity normal hom nonhard
    (fun k => (F k).sort) (fun k => (F k).cut) (fun k => (F k).invariant)
    d.cut d.invariant (fun k => (F k).val) y alg with h | ⟨k,hk⟩
  · exact nofin (orbit_finite_mono d.action (fun _ _ => trivial) y h)
  cases k with
  | inl k =>
    exact nofin (orbit_finite_mono d.action (H := H) (fun a ha => ha k) y hk)
  | inr k =>
    exact hfree k ((unary_owner_iff_map normal hom nonhard (extra k).cut (extra k).invariant
      d.cut d.invariant d.floor (extra k).val y).mp hk)

include hom normal nonhard in
/-- One genuine ambient relabelling avoids every prohibited equality
    simultaneously, fixing the old frame and all additional safe values. -/
theorem avoid_over_extension (base : I → FramePoint A) (extra : J → FramePoint A)
    (d : CutIndex A) (bad : List (d.Point × d.Point))
    (hinf : ∀ p ∈ bad, Infinite (d.action.Orbit (FramePoint.stabilizer base) p.1))
    (hfree : ∀ j p, p ∈ bad → (extra j).NoMap d p.1) :
    ∃ a : Relabelling A, (∀ i, (base i).Fixes a) ∧ (∀ j, (extra j).Fixes a) ∧
      ∀ p ∈ bad, d.action.act a p.1 ≠ p.2 := by
  obtain ⟨a,ha,havoid⟩ := d.action.avoid (FramePoint.stabilizer (Sum.elim base extra)) bad
    (fun p hp => infinite_over_extension hom normal nonhard base extra d p.1 (hinf p hp) (fun j => hfree j p hp))
  exact ⟨a,fun i => ha (Sum.inl i),fun j => ha (Sum.inr j),havoid⟩

end Avoidance

/-- Finite actual protection data for a condition on an ambient motion.
    Both native constructors below prove the safety and the preservation
    fields from the original selected rank, rather than assuming them. -/
structure Protection (d : CutIndex A) (bad : List (d.Point × d.Point))
    (P : Relabelling A → Prop) where
  Index : Type v
  finite : Finite Index
  point : Index → FramePoint A
  safe : ∀ i p, p ∈ bad → (point i).NoMap d p.1
  preserve : ∀ a, (∀ i, (point i).Fixes a) → P a

section Protection
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {I : Type v} [Finite I] (typ : I → S) (w : ∀ i, X (typ i))
variable (d : CutIndex A) (bad : List (d.Point × d.Point))

/-- Each source in the avoidance list is an actual coordinate of a
    displayed point. Points of other sorts need not have this coordinate. -/
def DisplayedSources : Prop := ∀ p ∈ bad, ∃ j : I,
  ∃ g : SafeParentChart.ParentMap d.invariant (typ j), g (w j) = p.1

/-- The actual preservation condition of a placed native chart. -/
def KeepsIntervals {Y : Type v} {C : Chart A Y} {q₀ : Y}
    (R : SelectedRank C q₀) (trans : Hom.Transitive C.action) (q : Y)
    (lo hi : I → R.Value hom trans normal nonhard q) (a : Relabelling A) : Prop :=
  let _ := R.chartOrder hom trans normal nonhard q
  let L := R.localChart hom trans normal nonhard q
  ∀ j : Internal L typ w,
    L.Domain (typ j.val) (a.forward (typ j.val) (w j.val)) ∧
      lo j.val < L.value (typ j.val) (a.forward (typ j.val) (w j.val)) ∧
      L.value (typ j.val) (a.forward (typ j.val) (w j.val)) < hi j.val

/-- Protect a placed proper-parent chart while avoiding values at a type
    which is not an ancestor of its parent. All protected bounds are real. -/
theorem protect_canonical (p : CutIndex A) {q₀ : p.Point}
    (R : SelectedRank (SafeParentChart.chart p.invariant) q₀) (q : p.Point)
    (hn : ¬ CutIndex.Ancestor p d) (hsrc : DisplayedSources typ w d bad) :
    let _ := R.chartOrder hom (parentTrans p hom) normal nonhard q;
    let L := R.localChart hom (parentTrans p hom) normal nonhard q;
    ∀ lo hi : I → R.Value hom (parentTrans p hom) normal nonhard q,
      (∀ j : Internal L typ w, lo j.val < L.value (typ j.val) (w j.val) ∧
        L.value (typ j.val) (w j.val) < hi j.val) →
      Nonempty (Protection d bad (KeepsIntervals hom normal nonhard typ w R (parentTrans p hom) q lo hi)) := by
  let _ := R.chartOrder hom (parentTrans p hom) normal nonhard q
  let L := R.localChart hom (parentTrans p hom) normal nonhard q
  dsimp only
  intro lo hi inside
  obtain ⟨B⟩ := native_brackets hom normal nonhard R (parentTrans p hom) typ w q lo hi inside
  refine ⟨⟨Internal L typ w × Bool,inferInstance,fun b => FramePoint.real R.ref (B.point b),?_,?_⟩⟩
  · intro b pair hp
    obtain ⟨j,g,he⟩ := hsrc pair hp
    apply FramePoint.real_no_map d R.ref (B.point b) pair.1
    intro f h
    exact canonical_brackets_safe hom normal nonhard typ w p R q d hn lo hi B b j f g (h.trans he.symm)
  · intro a ha
    exact native_preserve hom normal nonhard R (parentTrans p hom) typ w q a lo hi B
      (fun b => (FramePoint.fixes_real R.ref (B.point b) a).mp (ha b))

/-- Protect the placed root chart with the same construction. -/
theorem protect_root {q₀ : ULift.{v} Unit}
    (R : SelectedRank (rootChart A) q₀) (q : ULift.{v} Unit)
    (hsrc : DisplayedSources typ w d bad) :
    let _ := R.chartOrder hom (root_trans A) normal nonhard q;
    let L := R.localChart hom (root_trans A) normal nonhard q;
    ∀ lo hi : I → R.Value hom (root_trans A) normal nonhard q,
      (∀ j : Internal L typ w, lo j.val < L.value (typ j.val) (w j.val) ∧
        L.value (typ j.val) (w j.val) < hi j.val) →
      Nonempty (Protection d bad (KeepsIntervals hom normal nonhard typ w R (root_trans A) q lo hi)) := by
  let _ := R.chartOrder hom (root_trans A) normal nonhard q
  let L := R.localChart hom (root_trans A) normal nonhard q
  dsimp only
  intro lo hi inside
  obtain ⟨B⟩ := native_brackets hom normal nonhard R (root_trans A) typ w q lo hi inside
  refine ⟨⟨Internal L typ w × Bool,inferInstance,fun b => FramePoint.real R.ref (B.point b),?_,?_⟩⟩
  · intro b pair hp
    obtain ⟨j,g,he⟩ := hsrc pair hp
    apply FramePoint.real_no_map d R.ref (B.point b) pair.1
    intro f h
    exact root_brackets_safe hom normal nonhard typ w R q d lo hi B b j f g (h.trans he.symm)
  · intro a ha
    exact native_preserve hom normal nonhard R (root_trans A) typ w q a lo hi B
      (fun b => (FramePoint.fixes_real R.ref (B.point b) a).mp (ha b))

variable {J K V : Type v} [Finite J] [Finite K] [Finite V]

include hom normal nonhard in
/-- The avoidance step for a finite collection of earlier charts and
    earlier actual coordinate values. Each chart's protection is realized
    by the native constructors; no common quotient colour table is used. -/
theorem avoid_protected_family (base : J → FramePoint A)
    (old : V → CutIndex A) (value : ∀ j, (old j).Point)
    (hOld : ∀ j, ¬ CutIndex.Ancestor (old j) d)
    (P : K → Relabelling A → Prop) (hP : ∀ k, Nonempty (Protection d bad (P k)))
    (hinf : ∀ p ∈ bad, Infinite (d.action.Orbit (FramePoint.stabilizer base) p.1)) :
    ∃ a : Relabelling A, (∀ j, (base j).Fixes a) ∧
      (∀ j, (old j).action.act a (value j) = value j) ∧
      (∀ k, P k a) ∧ ∀ p ∈ bad, d.action.act a p.1 ≠ p.2 := by
  classical
  let H (k : K) := (hP k).some
  let : ∀ k, Finite (H k).Index := fun k => (H k).finite
  let : Fintype K := Fintype.ofFinite K
  let (k : K) : Fintype (H k).Index := Fintype.ofFinite _
  let : Finite (Σ k : K, (H k).Index) := Finite.of_fintype _
  let extra : V ⊕ (Σ k : K, (H k).Index) → FramePoint A := Sum.elim
    (fun j => FramePoint.owner (old j) (value j)) (fun k => (H k.1).point k.2)
  have hfree (j : V ⊕ (Σ k : K, (H k).Index)) (pair : d.Point × d.Point) (hp : pair ∈ bad) :
      (extra j).NoMap d pair.1 := by
    cases j with
    | inl j => exact FramePoint.owner_no_map (old j) d (value j) pair.1 (hOld j)
    | inr j => exact (H j.1).safe j.2 pair hp
  obtain ⟨a,ha,he,havoid⟩ := avoid_over_extension hom normal nonhard base extra d bad hinf hfree
  exact ⟨a,ha,fun j => he (Sum.inl j),fun k => (H k).preserve a (fun i => he (Sum.inr ⟨k,i⟩)),havoid⟩

end Protection
end NspFormalization.HierarchicalBracketAvoidance
