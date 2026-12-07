import NspFormalization.SafeNativeMenu

namespace NspFormalization.SafeComponentIndependence
open CutRigidity CutSynchronization TopSlice SafeComponentOrder
open CutGeometry RankTransversal RankOrdered ReferenceRankPlacement
open TopCuts CutMapFactorization BinaryExtraction OrbitAvoidance CoordinateForest
open SafeSpokeGeometry OrderedRankActions RankSigns Cslib.Complexity
open OrderPlacement OrderPlacement.LocalOrder
universe v y a
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Separation
variable {Y : Type y} (C : Chart A Y) (q : Y)
variable {Q R : Type v} [LinearOrder Q] [LinearOrder R]
variable {act : CutRigidity.Action (Relabelling (C.palette q)) Q}
variable {tar : CutRigidity.Action (Relabelling (C.palette q)) R}

/-- Actual synchronized completions have exactly the same participating sorts. -/
theorem reading_iff (T : Transport act tar) (t : S) :
    HasReading C q act t ↔ HasReading C q tar t :=
  SafeReferenceCompletion.reading_exists_iff T (fun g z => g.forward t z)

/-- In a named parent, synchronization identifies the entire real component. -/
theorem domain_iff (T : Transport act tar) (t : S) (x : X t) :
    Domain C q act t x ↔ Domain C q tar t x := by
  exact and_congr_right (fun _ => reading_iff C q T t)

/-- Different actual parent values give disjoint real components. -/
theorem different_parent {q' : Y}
    {tar' : CutRigidity.Action (Relabelling (C.palette q')) R} (hne : q ≠ q')
    (t : S) (x : X t) : Domain C q act t x → ¬ Domain C q' tar' t x := by
  intro hx hy
  exact hne (Option.some.inj (hx.1.symm.trans hy.1))

end Separation

section NativeSeparation
variable {Y : Type y} (C : Chart A Y) (q : Y)
variable {s r : S} {K : Setoid (C.Point q s)} {H : Setoid (C.Point q r)}
variable (hK : IsTop (C.palette q) s K) (hH : IsTop (C.palette q) r H)
variable (p : C.Point q s) (z : C.Point q r)
variable (D : Data (topAdjacent hK) p) (U : Data (topAdjacent hH) z)
variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (ht : Hom.Transitive C.action)
include hh hn hno ht

/-- A common real point supplies an actual third ordered top and hence a
    synchronization of the two given reference completions. -/
theorem overlap_transport {t : S} (x : C.Point q t) :
    let _ := D.ownerOrder;
    let _ := U.ownerOrder;
    HasReading C q (nativeAct C q hK p D) t →
    HasReading C q (nativeAct C q hH z U) t →
    Nonempty (Transport (nativeAct C q hK p D) (nativeAct C q hH z U)) := by
  let _ := D.ownerOrder
  let _ := U.ownerOrder
  let : ∀ i, Countable (C.Point q i) := fun _ => Function.Injective.countable Subtype.val_injective
  have hnC : ∀ I : S → Type v, TriangleNormal (C.palette q) I := fun I => C.triangleNormal ht hn (full_edge_transitive hh) q I
  have hhC := C.homogeneous hh q
  have hnoC := StandardTopSlice.nonhard C q p (full_edge_transitive hh) hno
  change HasReading C q (nativeAct C q hK p D) t → HasReading C q (nativeAct C q hH z U) t → _
  rintro ⟨f,ef⟩ ⟨g,eg⟩
  obtain ⟨L,hL,⟨W⟩⟩ := SafeTopAnchor.anchor_top D (fun _ _ => trivial) hnC hhC hnoC x f ef
  let _ := W.ownerOrder
  obtain ⟨T,_⟩ := SafeReferenceCompletion.transport_of_reading hL hK x p W D hhC f ef
  obtain ⟨V,_⟩ := SafeReferenceCompletion.transport_of_reading hL hH x z W U hhC g eg
  exact ⟨T.symm.trans V⟩

/-- Actual local components in one chart either coincide as sets of real
    points, or are disjoint. No quotient homogeneity is used. -/
theorem native_equal_or_disjoint :
    let _ := D.ownerOrder;
    let _ := U.ownerOrder;
    let L := nativeOrder C q hK p D hh;
    let M := nativeOrder C q hH z U hh;
    (∀ t (x : X t), L.Domain t x ↔ M.Domain t x) ∨
    (∀ t (x : X t), L.Domain t x → ¬ M.Domain t x) := by
  let _ := D.ownerOrder
  let _ := U.ownerOrder
  let L := nativeOrder C q hK p D hh
  let M := nativeOrder C q hH z U hh
  let act := nativeAct C q hK p D
  let tar := nativeAct C q hH z U
  change (∀ t (x : X t), L.Domain t x ↔ M.Domain t x) ∨ _
  by_cases h : ∃ (t : S) (x : X t), L.Domain t x ∧ M.Domain t x
  · obtain ⟨t,x,hx,hy⟩ := h
    have hx' := (local_domain C q act (nativeBase C q hK p D) hh p t x).mp hx
    have hy' := (local_domain C q tar (nativeBase C q hH z U) hh z t x).mp hy
    obtain ⟨T⟩ := overlap_transport C q hK hH p z D U hh hn hno ht ⟨x,hx'.1⟩ hx'.2 hy'.2
    left
    intro i a
    exact (local_domain C q act (nativeBase C q hK p D) hh p i a).trans
      ((domain_iff C q T i a).trans (local_domain C q tar (nativeBase C q hH z U) hh z i a).symm)
  · exact Or.inr (fun t x hx hy => h ⟨t,x,hx,hy⟩)

end NativeSeparation

section ExteriorPlacement
variable {J : S → Type v} {g : Assignment J X} {α : Type a} [LinearOrder α]
variable [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] [Nonempty α]
variable (L : LocalOrder A g α) {ref : S}

omit [DenselyOrdered α] in
private theorem envelop_list (xs : List α) : ∃ l r : α, l < r ∧ ∀ x ∈ xs, l < x ∧ x < r := by
  induction xs with
  | nil =>
    let x := Classical.choice (inferInstance : Nonempty α)
    obtain ⟨r,hr⟩ := exists_gt x
    exact ⟨x,r,hr,by simp⟩
  | cons x xs ih =>
    obtain ⟨l,r,hlr,h⟩ := ih
    obtain ⟨l',hl⟩ := exists_lt (min l x)
    obtain ⟨r',hr⟩ := exists_gt (max r x)
    have hll : l' < l := lt_of_lt_of_le hl (min_le_left _ _)
    have hrr : r < r' := lt_of_le_of_lt (le_max_left _ _) hr
    refine ⟨l',r',lt_trans hll (lt_trans hlr hrr),?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨lt_of_lt_of_le hl (min_le_right _ _),lt_of_le_of_lt (le_max_right _ _) hr⟩
    · exact ⟨lt_trans hll (h y hy).1,lt_trans (h y hy).2 hrr⟩

/-- In the absence of an internal frame point, one finite open interval
    can enclose all original values and all target intervals. -/
theorem place_over_exterior {B I : Type v} [Finite B] {E : S → Type v}
    (e : Assignment E X) (hE : FiniteFamily E)
    (hlink : L.FibreLink ref)
    (hn : ∀ F : S → Type v, TriangleNormal A F)
    (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (htri : L.TriangleFreedom ref) (d : A.Colour ref ref) (hd : L.Forward d) (hm : L.SafeMenu d)
    (hdense : ∀ l r : α, l < r → ∃ x, L.Domain ref x ∧ l < L.value ref x ∧ L.value ref x < r)
    (typ : I → S) (w : ∀ i, X (typ i)) (group : I → B) (pos lo hi : B → α)
    (hw : ∀ i, L.Domain (typ i) (w i))
    (hval : ∀ i, L.value (typ i) (w i) = pos (group i)) (hinj : Function.Injective pos)
    (hints : ∀ i, lo i < hi i) (hord : ∀ i j, pos i < pos j → hi i ≤ lo j)
    (he : ∀ t (x : E t), ¬ L.Domain t (e t x)) :
    ∃ b : Relabelling A, (∀ t x, b.forward t (e t x) = e t x) ∧
      ∀ i, L.Domain (typ i) (b.forward (typ i) (w i)) ∧
        lo (group i) < L.value (typ i) (b.forward (typ i) (w i)) ∧
        L.value (typ i) (b.forward (typ i) (w i)) < hi (group i) := by
  classical
  let : Fintype B := Fintype.ofFinite B
  let bs := (Finset.univ : Finset B).toList
  obtain ⟨l,r,_,hb⟩ := envelop_list (bs.map pos ++ bs.map lo ++ bs.map hi)
  have all (f : B → α) (h : f = pos ∨ f = lo ∨ f = hi) (i : B) : l < f i ∧ f i < r := by
    apply hb
    rcases h with rfl | rfl | rfl
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,by simp [bs],rfl⟩))))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i,by simp [bs],rfl⟩))))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i,by simp [bs],rfl⟩))
  exact L.place_in_gap e hE hlink hn hh htri d hd (hm.over L e) hdense typ w group pos hw hval hinj
    l r lo hi (all pos (Or.inl rfl))
    (fun i => ⟨le_of_lt (all lo (Or.inr (Or.inl rfl)) i).1,hints i,le_of_lt (all hi (Or.inr (Or.inr rfl)) i).2⟩)
    hord (fun t x hx => (he t x hx).elim)

end ExteriorPlacement

section Geometry
variable {J : S → Type v} {g : Assignment J X} {α : Type a} [LinearOrder α]

/-- The actual inputs of relative placement, retaining the chosen reference sort. -/
structure Geometry (L : LocalOrder A g α) (ref : S) where
  link : L.FibreLink ref
  triangles : L.TriangleFreedom ref
  colour : A.Colour ref ref
  forward : L.Forward colour
  menu : L.SafeMenu colour
  dense : ∀ l r : α, l < r → ∃ x, L.Domain ref x ∧ l < L.value ref x ∧ L.value ref x < r

variable [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] [Nonempty α]
variable {L : LocalOrder A g α} {ref : S} (P : Geometry L ref)
variable (hn : ∀ F : S → Type v, TriangleNormal A F)
variable (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)

include P hn hh in
/-- Actual strict displays can be placed in arbitrary intervals, even when
    the point naming their parent has its value in those intervals. -/
theorem places {B : Type v} [Finite B] (typ : B → S) : L.Places B typ := by
  intro w hw hinj lo hi hints hord
  let E : S → Type v := fun _ => PEmpty
  let e : Assignment E X := fun _ x => PEmpty.elim x
  have hE : FiniteFamily E := ⟨[],fun ⟨_,x⟩ => PEmpty.elim x⟩
  obtain ⟨b,_,hb⟩ := place_over_exterior L e hE P.link hn hh P.triangles P.colour P.forward P.menu P.dense
    typ (unpack typ w) id (L.pos typ w) lo hi hw (fun _ => rfl) hinj hints hord
    (fun _ x => PEmpty.elim x)
  let z : Assignment (Slot typ) X := fun t x => b.forward t (w t x)
  refine ⟨z,fun i => (hb i).1,?_,fun i => (hb i).2⟩
  funext t r i j
  exact b.preserves t r (w t i) (w r j)

end Geometry

section NativeGeometry
variable {s : S} {E F : Setoid (X s)} (h : Adjacent (A := A) E F) (o : X s)
variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (D : Data h o) (floorE : AboveFloor A s E) (floorF : AboveFloor A s F)
include hn hh hno D floorE floorF

/-- The geometry package is inhabited for the actual above-floor parent. -/
theorem parent_geometry
    (U : SafeSliceAnchorApplication.SliceData (SafeParentChart.chart h.upper) (Quotient.mk F o) h o
      (SafeSliceAnchorApplication.parentFibre h o hh hno floorF) hh) :
    let _ := U.ownerOrder;
    Nonempty (Geometry (SafeNativeMenu.component (SafeParentChart.chart h.upper) (Quotient.mk F o) h o
      (SafeSliceAnchorApplication.parentFibre h o hh hno floorF) hh U) s) := by
  let _ := U.ownerOrder
  obtain ⟨⟨link⟩,ht,⟨d,hd,hm⟩,dense⟩ := SafeNativeMenu.parent_inputs h o hn hh hno D floorE floorF U
  exact ⟨⟨link,ht,d,hd,hm,dense⟩⟩

omit floorF in
/-- The same package is inhabited for the actual root component. -/
theorem root_geometry (hall : ∀ a b, F.r a b)
    (U : SafeSliceAnchorApplication.SliceData (SafeParentChart.rootChart A) () h o
      (SafeSliceAnchorApplication.rootFibre o hall) hh) :
    let _ := U.ownerOrder;
    Nonempty (Geometry (SafeNativeMenu.component (SafeParentChart.rootChart A) () h o
      (SafeSliceAnchorApplication.rootFibre o hall) hh U) s) := by
  let _ := U.ownerOrder
  obtain ⟨⟨link⟩,ht,⟨d,hd,hm⟩,dense⟩ := SafeNativeMenu.root_inputs h o hn hh hno D floorE hall U
  exact ⟨⟨link,ht,d,hd,hm,dense⟩⟩

end NativeGeometry

section Simultaneous
variable {K I : Type v} [Finite K] [Finite I]
variable (typ : I → S) (w : ∀ i, X (typ i)) (kind : I → K)
variable (dom : K → ∀ t, X t → Prop) (target : ∀ i, X (typ i) → Prop)
variable {E : S → Type v} (e : Assignment E X) (hE : FiniteFamily E)

include hE in
/-- Compose actual component motions while fixing every other real displayed
    point (whether already placed or still in its original position). -/
theorem combine_moves
    (hdom : ∀ i, dom (kind i) (typ i) (w i))
    (hsep : ∀ k j, k ≠ j → ∀ t x, dom j t x → ¬ dom k t x)
    (he : ∀ k t (x : E t), ¬ dom k t (e t x))
    (move : ∀ k (F : S → Type v) (f : Assignment F X), FiniteFamily F →
      (∀ t (x : F t), ¬ dom k t (f t x)) →
      ∃ b : Relabelling A, (∀ t x, b.forward t (f t x) = f t x) ∧
        ∀ i, kind i = k → dom k (typ i) (b.forward (typ i) (w i)) ∧ target i (b.forward (typ i) (w i))) :
    ∃ b : Relabelling A, (∀ t x, b.forward t (e t x) = e t x) ∧
      ∀ i, dom (kind i) (typ i) (b.forward (typ i) (w i)) ∧ target i (b.forward (typ i) (w i)) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let Partial (ks : List K) (a : Relabelling A) :=
    (∀ t x, a.forward t (e t x) = e t x) ∧ ∀ i,
      dom (kind i) (typ i) (a.forward (typ i) (w i)) ∧
      (kind i ∈ ks → target i (a.forward (typ i) (w i))) ∧
      (kind i ∉ ks → a.forward (typ i) (w i) = w i)
  have go (ks : List K) (hnd : ks.Nodup) : ∃ a, Partial ks a := by
    induction ks with
    | nil => exact ⟨Relabelling.id A,fun _ _ => rfl,fun i => ⟨hdom i,by simp,fun _ => rfl⟩⟩
    | cons k ks ih =>
      obtain ⟨hk,hks⟩ := List.nodup_cons.mp hnd
      obtain ⟨a,ha⟩ := ih hks
      let Fixed := {i : I // kind i ≠ k}
      let ftyp (i : Fixed) := typ i.val
      let f := pack ftyp (fun i => a.forward (typ i.val) (w i.val))
      let F := FrameAnd E (Slot ftyp)
      let frame : Assignment F X := withFrame e f
      have hf : FiniteFamily F := hE.sum (slot_finite ftyp)
      have hframe (t : S) (x : F t) : ¬ dom k t (frame t x) := by
        rcases x with x | ⟨i,hi⟩
        · exact he k t x
        · subst t
          exact hsep k (kind i.val) (Ne.symm i.property) _ _ (ha.2 i.val).1
      obtain ⟨b,hb,hmove⟩ := move k F frame hf hframe
      refine ⟨a.thenMove b,?_,?_⟩
      · intro t x
        change b.forward t (a.forward t (e t x)) = e t x
        rw [ha.1]
        exact hb t (.inl x)
      · intro i
        change dom (kind i) (typ i) (b.forward (typ i) (a.forward (typ i) (w i))) ∧
          (kind i ∈ k :: ks → target i (b.forward (typ i) (a.forward (typ i) (w i)))) ∧
          (kind i ∉ k :: ks → b.forward (typ i) (a.forward (typ i) (w i)) = w i)
        by_cases hi : kind i = k
        · rw [(ha.2 i).2.2 (by rw [hi]; exact hk),hi]
          exact ⟨(hmove i hi).1,fun _ => (hmove i hi).2,fun hn => (hn (by simp)).elim⟩
        · have hb' : b.forward (typ i) (a.forward (typ i) (w i)) = a.forward (typ i) (w i) :=
            hb (typ i) (.inr (slot ftyp ⟨i,hi⟩))
          rw [hb']
          exact ⟨(ha.2 i).1,fun hm => (ha.2 i).2.1 ((List.mem_cons.mp hm).resolve_left hi),
            fun hm => (ha.2 i).2.2 (fun hc => hm (List.mem_cons_of_mem _ hc))⟩
  obtain ⟨a,ha⟩ := go (Finset.univ : Finset K).toList (Finset.nodup_toList _)
  exact ⟨a,ha.1,fun i => ⟨(ha.2 i).1,(ha.2 i).2.1 (by simp)⟩⟩

end Simultaneous

section ComponentFamily
variable {K I : Type v} [Finite K] [Finite I]
variable {J : K → S → Type v} {g : ∀ k, Assignment (J k) X}
variable {Q : K → Type a} [∀ k, LinearOrder (Q k)] [∀ k, DenselyOrdered (Q k)]
variable [∀ k, NoMinOrder (Q k)] [∀ k, NoMaxOrder (Q k)] [∀ k, Nonempty (Q k)]
variable (L : ∀ k, LocalOrder A (g k) (Q k)) (ref : K → S)
variable (P : ∀ k, Geometry (L k) (ref k))
variable (hn : ∀ F : S → Type v, TriangleNormal A F)
variable (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (typ : I → S) (w : ∀ i, X (typ i)) (kind : I → K)
variable {B : K → Type v} [∀ k, Finite (B k)]
variable (block : ∀ k, {i : I // kind i = k} → B k)
variable (pos lo hi : ∀ k, B k → Q k)
variable {E : S → Type v} (e : Assignment E X) (hE : FiniteFamily E)
include P hn hh hE in
/-- The selected disjoint actual components can be moved simultaneously in
    their own orders, with arbitrary ties within each component. The
    hypotheses on Geometry are discharged by parent_geometry/root_geometry. -/
theorem place_components
    (hdom : ∀ i, (L (kind i)).Domain (typ i) (w i))
    (hsep : ∀ k j, k ≠ j → ∀ t x, (L j).Domain t x → ¬ (L k).Domain t x)
    (he : ∀ k t (x : E t), ¬ (L k).Domain t (e t x))
    (hval : ∀ k (i : {i : I // kind i = k}), (L k).value (typ i.val) (w i.val) = pos k (block k i))
    (hinj : ∀ k, Function.Injective (pos k))
    (hint : ∀ k i, lo k i < hi k i)
    (hord : ∀ k i j, pos k i < pos k j → hi k i ≤ lo k j) :
    ∃ b : Relabelling A, (∀ t x, b.forward t (e t x) = e t x) ∧
      ∀ i, (L (kind i)).Domain (typ i) (b.forward (typ i) (w i)) ∧
        lo (kind i) (block (kind i) ⟨i,rfl⟩) < (L (kind i)).value (typ i) (b.forward (typ i) (w i)) ∧
        (L (kind i)).value (typ i) (b.forward (typ i) (w i)) < hi (kind i) (block (kind i) ⟨i,rfl⟩) := by
  let dom (k : K) := (L k).Domain
  let target (i : I) (x : X (typ i)) :=
    lo (kind i) (block (kind i) ⟨i,rfl⟩) < (L (kind i)).value (typ i) x ∧
      (L (kind i)).value (typ i) x < hi (kind i) (block (kind i) ⟨i,rfl⟩)
  apply combine_moves typ w kind dom target e hE hdom hsep he
  intro k F f hf hframe
  let M := {i : I // kind i = k}
  have hd (i : M) : (L k).Domain (typ i.val) (w i.val) := by
    obtain ⟨i,hi⟩ := i
    exact Eq.mp (congrArg (fun k => (L k).Domain (typ i) (w i)) hi) (hdom i)
  obtain ⟨b,hb,hplaced⟩ := place_over_exterior (L k) f hf (P k).link hn hh
    (P k).triangles (P k).colour (P k).forward (P k).menu (P k).dense
    (fun i : M => typ i.val) (fun i => w i.val) (block k) (pos k) (lo k) (hi k)
    hd (hval k) (hinj k) (hint k) (hord k) hframe
  refine ⟨b,hb,?_⟩
  intro i hi'
  subst k
  exact hplaced ⟨i,rfl⟩

end ComponentFamily

section NativePrepend
variable {s : S} {E F : Setoid (X s)} (h : Adjacent (A := A) E F) (o : X s)
variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (D : Data h o) (floorE : AboveFloor A s E) (floorF : AboveFloor A s F)
include hn hh hno D floorE floorF

/-- A single orientation works for all actual real display tests on the
    native reference fibre. The orientation theorem uses a finite pp-NAE
    obstruction, not an external temporal CSP dichotomy. -/
theorem parent_prepend
    (U : SafeSliceAnchorApplication.SliceData (SafeParentChart.chart h.upper) (Quotient.mk F o) h o
      (SafeSliceAnchorApplication.parentFibre h o hh hno floorF) hh) :
    let _ := U.ownerOrder;
    let L := SafeNativeMenu.component (SafeParentChart.chart h.upper) (Quotient.mk F o) h o
      (SafeSliceAnchorApplication.parentFibre h o hh hno floorF) hh U;
    ∃ P : Geometry L s,
      (L.reference s P.dense).PrependRule ∨ (L.reference s P.dense).reverse.PrependRule := by
  let _ := U.ownerOrder
  let _ := U.dense
  let _ := U.noMin
  let _ := U.noMax
  let L := SafeNativeMenu.component (SafeParentChart.chart h.upper) (Quotient.mk F o) h o
      (SafeSliceAnchorApplication.parentFibre h o hh hno floorF) hh U
  obtain ⟨P⟩ := parent_geometry h o hn hh hno D floorE floorF U
  let R := L.reference s P.dense
  have ho : L.Domain s o := (SafeNativeMenu.reference_domain (SafeParentChart.chart h.upper)
    (Quotient.mk F o) h o (SafeSliceAnchorApplication.parentFibre h o hh hno floorF) hh U o).mpr (F.iseqv.refl o)
  let p : R.Point := ⟨o,ho⟩
  rcases R.uniform_orientation (refSlot_finite s) hh p with hp | hp | hbad
  · exact ⟨P,Or.inl hp⟩
  · exact ⟨P,Or.inr hp⟩
  · exact (StandardNonhard.no_nae hno (fun _ => relocates_of_homogeneous hh) hbad).elim

end NativePrepend

section NetworkDisplay
variable {J V : S → Type v} {g : Assignment J X} {α : Type a} [LinearOrder α]
variable (L : LocalOrder A g α) {ref : S} {B : Type v} [Finite B]
variable (node : B → Sigma V)
variable (cs : List (BinaryConstraint A V))

/-- The selected display in a full finite network. Other variables are
    arbitrary real variables, and need not belong to the component. -/
def networkPos (w : Assignment V X) (i : B) : α := L.value (node i).1 (w (node i).1 (node i).2)

def NetworkValid (w : Assignment V X) : Prop :=
  (∀ i, L.Domain (node i).1 (w (node i).1 (node i).2)) ∧
  Function.Injective (networkPos L node w) ∧ ∀ c ∈ cs, c.Holds w

/-- A full network with an arbitrary selected strict display has an exact
    finite pp definition using the real naming frame. -/
noncomputable def ppNetwork (hJ : FiniteFamily J) (hV : FiniteFamily V) :
    PPDefinition A g (NetworkValid L node cs) := by
  classical
  let : Fintype B := Fintype.ofFinite B
  let bs := (Finset.univ : Finset B).toList
  let js := Classical.choose hJ
  have covers (i : B) : i ∈ bs := by simp [bs]
  have frames (j : Sigma J) : j ∈ js := Classical.choose_spec hJ j
  let W := FrameAnd J V
  let dom (j : Sigma J) (i : B) : BinaryConstraint A W :=
    ⟨j.1,(node i).1,.inl j.2,.inr (node i).2,L.domainList j.1 (node i).1 j.2⟩
  let neq (i j : B) : BinaryConstraint A W :=
    ⟨(node i).1,(node j).1,.inr (node i).2,.inr (node j).2,L.differentList (node i).1 (node j).1⟩
  let ds := js.flatMap (fun j => bs.map (dom j))
  let es := bs.flatMap (fun i => (bs.filter (· != i)).map (neq i))
  let ls : List (BinaryConstraint A W) := cs.map (fun c => c.reindex (fun _ x => Sum.inr x))
  refine { Var := W
           finite := hJ.sum hV
           frameVar := fun _ => Sum.inl
           terminalVar := fun _ => Sum.inr
           constraints := ds ++ es ++ ls
           correct := ?_ }
  intro w
  constructor
  · rintro ⟨hf,hi,hcs⟩
    refine ⟨withFrame g w,fun _ _ => rfl,fun _ _ => rfl,?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hc
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
        exact hf i j.1 j.2
      · obtain ⟨i,_,hj⟩ := List.mem_flatMap.mp hc
        obtain ⟨j,hmem,he⟩ := List.mem_map.mp hj
        rw [← he]
        have hne : j ≠ i := by simpa using (List.mem_filter.mp hmem).2
        exact (L.different_iff (hf i) (hf j)).mpr (fun he => hne (hi he).symm)
    · obtain ⟨d,hd,he⟩ := List.mem_map.mp hc
      rw [← he]
      exact hcs d hd
  · rintro ⟨f,hp,ht,hcs⟩
    have he : f = withFrame g w := by
      funext t x
      cases x with
      | inl x => exact hp t x
      | inr x => exact ht t x
    subst f
    have hf : ∀ i, L.Domain (node i).1 (w (node i).1 (node i).2) := by
      intro i t j
      exact hcs (dom ⟨t,j⟩ i) (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
        (List.mem_flatMap.mpr ⟨⟨t,j⟩,frames _,List.mem_map.mpr ⟨i,covers i,rfl⟩⟩)))))
    refine ⟨hf,?_,?_⟩
    · intro i j h
      by_contra hn
      have hm : neq i j ∈ es := List.mem_flatMap.mpr ⟨i,covers i,List.mem_map.mpr
        ⟨j,List.mem_filter.mpr ⟨covers j,by simpa using Ne.symm hn⟩,rfl⟩⟩
      exact ((L.different_iff (hf i) (hf j)).mp (hcs _ (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hm)))))) h
    · intro c hc
      exact hcs _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨c,hc,rfl⟩)))

variable [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] [Nonempty α]
variable (P : Geometry L ref)
variable (hn : ∀ F : S → Type v, TriangleNormal A F)
variable (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
include P hn hh in
/-- Move a selected display by an actual ambient automorphism, and apply
    it to every hidden variable of the original network as well. -/
theorem network_place (w : Assignment V X) (hw : NetworkValid L node cs w)
    (lo hi : B → α) (hint : ∀ i, lo i < hi i)
    (hord : ∀ i j, networkPos L node w i < networkPos L node w j → hi i ≤ lo j) :
    ∃ b : Relabelling A,
      NetworkValid L node cs (fun t x => b.forward t (w t x)) ∧
      ∀ i, lo i < networkPos L node (fun t x => b.forward t (w t x)) i ∧
        networkPos L node (fun t x => b.forward t (w t x)) i < hi i := by
  let E : S → Type v := fun _ => PEmpty
  let e : Assignment E X := fun _ x => PEmpty.elim x
  have hE : FiniteFamily E := ⟨[],fun ⟨_,x⟩ => PEmpty.elim x⟩
  obtain ⟨b,_,hb⟩ := place_over_exterior L e hE P.link hn hh P.triangles P.colour P.forward P.menu P.dense
    (fun i => (node i).1) (fun i => w (node i).1 (node i).2) id (networkPos L node w) lo hi
    hw.1 (fun _ => rfl) hw.2.1 hint hord (fun _ x => PEmpty.elim x)
  let z : Assignment V X := fun t x => b.forward t (w t x)
  have cmp (i j : B) : networkPos L node z i < networkPos L node z j ↔
      networkPos L node w i < networkPos L node w j := by
    change L.value (node i).1 (z (node i).1 (node i).2) < L.value (node j).1 (z (node j).1 (node j).2) ↔ _
    rw [L.reads _ _ _ _ (hb i).1 (hb j).1]
    rw [b.preserves,← L.reads _ _ _ _ (hw.1 i) (hw.1 j)]
    rfl
  refine ⟨b,⟨fun i => (hb i).1,?_,?_⟩,fun i => (hb i).2⟩
  · intro i j he
    apply hw.2.1
    exact le_antisymm (le_of_not_gt (fun h => (lt_irrefl _) (he ▸ (cmp j i).mpr h)))
      (le_of_not_gt (fun h => (lt_irrefl _) (he ▸ (cmp i j).mpr h)))
  · intro c hc
    change c.allowed (A.colour _ _ (b.forward _ _) (b.forward _ _))
    rw [b.preserves]
    exact hw.2.2 c hc

/-- The reference obstruction applies to actual list networks with
    existential variables, not just constraints between the displayed points. -/
noncomputable def networkDisplay (hJ : FiniteFamily J) (hV : FiniteFamily V) :
    RealDisplay (L.reference ref P.dense) B V where
  test := {
    valid := NetworkValid L node cs
    pos := networkPos L node
    distinct := fun _ h => h.2.1
    place := by
      intro w hw lo hi hint hord
      obtain ⟨b,hb,hp⟩ := network_place L node cs P hn hh w hw lo hi hint hord
      exact ⟨fun t x => b.forward t (w t x),hb,hp⟩ }
  node := node
  value := fun i => L.value (node i).1
  pos_eq := fun _ _ => rfl
  pp := ppNetwork L node cs hJ hV
  betweenList i j := L.lessList (node i).1 (node j).1
  leftList i := L.lessList ref (node i).1
  rightList i := L.lessList (node i).1 ref
  reads_between w z hw hz i j := L.reads _ _ _ _ (hw.1 i) (hz.1 j)
  reads_left x w hw i := L.reads _ _ _ _ x.property (hw.1 i)
  reads_right w x hw i := L.reads _ _ _ _ (hw.1 i) x.property

end NetworkDisplay

section ActualNetworkTests
variable {s : S} {E F : Setoid (X s)} (h : Adjacent (A := A) E F) (o : X s)
variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (D : Data h o) (floorE : AboveFloor A s E) (floorF : AboveFloor A s F)
include hn hh hno D floorE floorF

/-- The selected native parent reference has one orientation for all
    full finite networks with a selected strict display in its component.
    The validity and position maps of every test are the actual ones. -/
theorem parent_network_tests
    (U : SafeSliceAnchorApplication.SliceData (SafeParentChart.chart h.upper) (Quotient.mk F o) h o
      (SafeSliceAnchorApplication.parentFibre h o hh hno floorF) hh) :
    let _ := U.ownerOrder;
    let L := SafeNativeMenu.component (SafeParentChart.chart h.upper) (Quotient.mk F o) h o
      (SafeSliceAnchorApplication.parentFibre h o hh hno floorF) hh U;
    ∃ P : Geometry L s,
      ((L.reference s P.dense).PrependRule ∨ (L.reference s P.dense).reverse.PrependRule) ∧
      ∀ (B : Type v) [Finite B] (V : S → Type v) (_hV : FiniteFamily V)
        (node : B → Sigma V) (cs : List (BinaryConstraint A V)),
        ∃ T : RealDisplay (L.reference s P.dense) B V,
          T.test.valid = NetworkValid L node cs ∧ T.test.pos = networkPos L node := by
  let _ := U.ownerOrder
  let _ := U.dense
  let _ := U.noMin
  let _ := U.noMax
  let L := SafeNativeMenu.component (SafeParentChart.chart h.upper) (Quotient.mk F o) h o
      (SafeSliceAnchorApplication.parentFibre h o hh hno floorF) hh U
  let : Nonempty (OpenCut (Owner (topAdjacent (SafeSliceRank.top (SafeParentChart.chart h.upper) (Quotient.mk F o) h o
      (SafeSliceAnchorApplication.parentFibre h o hh hno floorF) hh))
      (SafeSliceRank.base (SafeParentChart.chart h.upper) (Quotient.mk F o) o
      (SafeSliceAnchorApplication.parentFibre h o hh hno floorF)))) := ⟨L.value s o⟩
  obtain ⟨P,hP⟩ := parent_prepend h o hn hh hno D floorE floorF U
  refine ⟨P,hP,?_⟩
  intro B hB V hV node cs
  exact ⟨networkDisplay L node cs P hn hh (refSlot_finite s) hV,rfl,rfl⟩

end ActualNetworkTests

section ParentPins
variable {Y : Type y} (C : Chart A Y)
variable {I : Type v} (typ : I → S) (w : ∀ i, X (typ i)) (q : I → Y)

/-- A single simultaneous motion which retains every displayed point in
    its original parent fixes all displayed actual parent values. -/
theorem fixes_displayed_parents (b : Relabelling A)
    (hw : ∀ i, C.value (typ i) (w i) = some (q i))
    (hb : ∀ i, C.value (typ i) (b.forward (typ i) (w i)) = some (q i)) :
    ∀ i, C.action.act b (q i) = q i := by
  intro i
  have he := C.forward_value b (hw i)
  rw [hb i] at he
  exact (Option.some.inj he).symm

end ParentPins
end NspFormalization.SafeComponentIndependence
