import NspFormalization.StandardNativeRowFamily
import NspFormalization.StandardNativeDisplayWindows
import NspFormalization.StandardNativeRowMultiWitness

namespace NspFormalization.StandardNativeRowDisplayAlign

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowReadout StandardNativeRowFamily StandardNativeRowSemantics
open StandardParentQueries (Values Holds All)
open StandardNativeStarRowCompleteness (SpokeLists)
open HierarchicalProjectionReadout SafeBandCorrespondence SafeBandProjectedAP
open CoordinateForest BinaryExtraction SafeBandGeometry Cslib.Complexity
open OrderPlacement OrderPlacement.LocalOrder SafeNativeRowCompiler SafeComponentIndependence
open RankTransversal StandardNativeRowSectionDichotomy StandardNativeRowMultiWitness
open StandardNativeRowLexGrid
open Cslib.Logic.PL hiding occurrences

attribute [local instance] Atlas.order

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

def moved (a : Relabelling A) (g : Values X) : Values X := fun s i => a.forward s (g s i)

@[simp] theorem moved_colour (a : Relabelling A) (g : Values X) (s t : S) (i j : Name) :
    A.colour s t (moved a g s i) (moved a g t j) = A.colour s t (g s i) (g t j) :=
  a.preserves s t _ _

theorem holds_moved (a : Relabelling A) (g : Values X) (c : InConstraint A) :
    Holds (moved a g) c ↔ Holds g c := by
  rcases c with ⟨rel,names⟩
  cases rel with
  | inl s =>
    rcases names with _ | ⟨b,_ | ⟨c,cs⟩⟩ <;> simp [Holds]
  | inr rel =>
    obtain ⟨s,t,L⟩ := rel
    rcases names with _ | ⟨b,_ | ⟨c,_ | ⟨x,xs⟩⟩⟩ <;> simp [Holds]

theorem spokes_moved (I : Packet A) (a : Relabelling A) (g : Values X) (d c x : Nat) :
    SpokeLists I d c x (moved a g) ↔ SpokeLists I d c x g :=
  ⟨fun h b hb hs => (holds_moved a g b).mp (h b hb hs),
   fun h b hb hs => (holds_moved a g b).mpr (h b hb hs)⟩

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)

theorem base_moved (a : Relabelling A) (g : Values X) (h : Base H p ls I g) :
    Base H p ls I (moved a g) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro k b hb c hc he hchild hn
    exact h.1 k b hb c hc he hchild ((H.strict_fine (moved_colour a g _ _ _ _)).mp hn)
  · intro b hb c hc
    rw [moved_colour]
    exact h.2.1 b hb c hc
  · intro c hc
    exact (h.2.2.1 c hc).imp_right ((holds_moved a g c).mpr)
  · intro c hc
    exact (holds_moved a g c).mpr (h.2.2.2 c hc)

variable {I}
variable {d : Nat} {g h : Values X}

/-- Align the selected display of the second witness to the actual chart of
    the first by one real global automorphism. All fine colours survive. -/
theorem align (R : DisplayRead H p I g d) (T : DisplayRead H p I h d)
    (b : Tag S) (hb : b ∈ occurrences I) (hd : display b.2 = d) :
    ∃ a : Relabelling A, T.k = R.k ∧
      (∀ c ∈ occurrences I, display c.2 = d →
        ((orderedAtlas H p).chart R.k R.q).Domain c.1 (moved a h c.1 c.2)) := by
  let B := orderedAtlas H p
  have hg := R.domain b hb hd
  have hh := T.domain b hb hd
  obtain ⟨a,ha⟩ := sort_transitive (full_edge_transitive hom) b.1 (h b.1 b.2) (g b.1 b.2)
  change a.forward b.1 (h b.1 b.2) = g b.1 b.2 at ha
  have ht := ((B.motion T.k T.q ((levelChart H p).action.act a T.q) a rfl).domain b.1 (h b.1 b.2)).mpr hh
  rw [ha] at ht
  obtain ⟨hk,hq⟩ := B.same_chart ht hg
  refine ⟨a,hk,?_⟩
  intro c hc hcd
  have hc' := ((B.motion T.k T.q ((levelChart H p).action.act a T.q) a rfl).domain c.1 (h c.1 c.2)).mpr (T.domain c hc hcd)
  rw [hk,hq] at hc'
  exact hc'

/-- The order on two literal represented labels depends only on the fine
    diagram, not on the chosen parent or representatives. -/
theorem read_lt_of_colour (R : DisplayRead H p I g d) (T : DisplayRead H p I h d)
    (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (had : display a.2 = d) (hbd : display b.2 = d)
    (he : A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2) =
      A.colour a.1 b.1 (h a.1 a.2) (h b.1 b.2)) :
    R.read (child a.2) < R.read (child b.2) ↔ T.read (child a.2) < T.read (child b.2) := by
  rw [R.read_lt_iff H p a b ha hb had hbd,T.read_lt_iff H p a b ha hb had hbd]
  exact ⟨fun ⟨k,hk⟩ => ⟨k,(H.oriented_fine he).mp hk⟩,
    fun ⟨k,hk⟩ => ⟨k,(H.oriented_fine he).mpr hk⟩⟩

theorem read_eq_of_colour (R : DisplayRead H p I g d) (T : DisplayRead H p I h d)
    (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (had : display a.2 = d) (hbd : display b.2 = d)
    (he : A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2) =
      A.colour a.1 b.1 (h a.1 a.2) (h b.1 b.2)) :
    R.read (child a.2) = R.read (child b.2) ↔ T.read (child a.2) = T.read (child b.2) := by
  rw [R.read_eq_iff H p a b ha hb had hbd,T.read_eq_iff H p a b ha hb had hbd]
  exact ⟨fun hg k hk => hg k ((H.strict_fine he).mpr hk),
    fun hh k hk => hh k ((H.strict_fine he).mp hk)⟩


/-- The selected coherent chart has its native safe geometry and finite real
    frame. The geometric reference need not be the centre's real sort. -/
structure ChartData (k : Component H p) (q : Parent H p) where
  geomRef : S
  geo : Geometry ((orderedAtlas H p).chart k q) geomRef
  dense : DenselyOrdered ((orderedAtlas H p).Value k q)
  noMin : NoMinOrder ((orderedAtlas H p).Value k q)
  noMax : NoMaxOrder ((orderedAtlas H p).Value k q)
  nonempty : Nonempty ((orderedAtlas H p).Value k q)
  frameFinite : FiniteFamily ((orderedAtlas H p).Frame k q)

noncomputable def chartData (k : Component H p) (q : Parent H p) : ChartData H p k q := by
  cases p with
  | none =>
    refine ⟨(H.rootRanks k).ref,
      coherentGeometry H.rootAtlas H.rootBase (root_trans A) k q (H.rootRanks k).ref
        (rootGeometry (H.rootRanks k) hom normal nonhard H.rootBase),
      completion_dense (H.rootRanks k) hom (root_trans A) normal nonhard H.rootBase,
      completion_noMin (H.rootRanks k) hom (root_trans A) normal nonhard H.rootBase,
      completion_noMax (H.rootRanks k) hom (root_trans A) normal nonhard H.rootBase,
      completion_nonempty (H.rootRanks k) hom (root_trans A) normal nonhard H.rootBase,?_⟩
    exact refSlot_finite (H.rootRanks k).ref
  | some p =>
    refine ⟨(H.properRanks p k).ref,
      coherentGeometry (H.properAtlas p) (H.properBase p) (parentTrans (H.rep p) hom) k q
        (H.properRanks p k).ref
        (canonicalGeometry (H.rep p) (H.properRanks p k) hom normal nonhard (H.properBase p)),
      completion_dense (H.properRanks p k) hom (parentTrans (H.rep p) hom) normal nonhard (H.properBase p),
      completion_noMin (H.properRanks p k) hom (parentTrans (H.rep p) hom) normal nonhard (H.properBase p),
      completion_noMax (H.properRanks p k) hom (parentTrans (H.rep p) hom) normal nonhard (H.properBase p),
      completion_nonempty (H.properRanks p k) hom (parentTrans (H.rep p) hom) normal nonhard (H.properBase p),?_⟩
    exact refSlot_finite (H.properRanks p k).ref

/-- Use the actual centre sort, even if its dense image differs from the
    native geometric reference. -/
theorem combine_aligned (R : DisplayRead H p I g d) (T : DisplayRead H p I h d)
    (b : Tag S) (hb : b ∈ occurrences I) (hd : display b.2 = d)
    (hmulti : Multicolour ((orderedAtlas H p).chart R.k R.q) b.1) :
    ∃ (a : Relabelling A) (z : Assignment (RowVar I) X),
      (∀ c ∈ occurrences I, display c.2 = d →
        ((orderedAtlas H p).chart R.k R.q).Domain c.1 (moved a h c.1 c.2)) ∧
      Combined ((orderedAtlas H p).chart R.k R.q) b.1
        (values I g) (values I (moved a h)) z := by
  obtain ⟨a,_,ha⟩ := align H p R T b hb hd
  let G := chartData H p R.k R.q
  let B := orderedAtlas H p
  let : DenselyOrdered (B.Value R.k R.q) := G.dense
  let : NoMinOrder (B.Value R.k R.q) := G.noMin
  let : NoMaxOrder (B.Value R.k R.q) := G.noMax
  let : Nonempty (B.Value R.k R.q) := G.nonempty
  have hW : FiniteFamily (RowVar I) := StandardIndexedCertificate.var_finite (I.1 ++ I.2)
  obtain ⟨z,hz⟩ := combine_of_nonhard (B.chart R.k R.q) b.1
    (values I g) (values I (moved a h)) (B.reader R.k R.q) G.geo normal hom nonhard
    G.frameFinite hW ⟨g b.1 b.2,R.domain b hb hd⟩ hmulti
  exact ⟨a,z,ha,hz⟩


/-- A represented label comparison is read on any chart of a second
    diagram with the same fine colour. -/
theorem read_lt_chart (R : DisplayRead H p I g d) (k : Component H p) (q : Parent H p)
    (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (had : display a.2 = d) (hbd : display b.2 = d)
    (hx : ((orderedAtlas H p).chart k q).Domain a.1 (h a.1 a.2))
    (hy : ((orderedAtlas H p).chart k q).Domain b.1 (h b.1 b.2))
    (he : A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2) =
      A.colour a.1 b.1 (h a.1 a.2) (h b.1 b.2)) :
    R.read (child a.2) < R.read (child b.2) ↔
      ((orderedAtlas H p).chart k q).value a.1 (h a.1 a.2) <
      ((orderedAtlas H p).chart k q).value b.1 (h b.1 b.2) := by
  rw [R.read_lt_iff H p a b ha hb had hbd]
  constructor
  · rintro ⟨j,hj⟩
    exact ((chart_oriented_iff H p hx hy).mp ((H.oriented_fine he).mp hj)).2
  · intro hl
    exact ⟨k,(H.oriented_fine he).mpr ((chart_oriented_iff H p hx hy).mpr ⟨rfl,hl⟩)⟩

noncomputable def chartSign (k : Component H p) (q : Parent H p)
    (h : Values X) (a b : Tag S) : Ordering := by
  classical
  let L := (orderedAtlas H p).chart k q
  exact if L.value a.1 (h a.1 a.2) < L.value b.1 (h b.1 b.2) then .lt
    else if L.value b.1 (h b.1 b.2) < L.value a.1 (h a.1 a.2) then .gt else .eq

theorem chartSign_lt (k : Component H p) (q : Parent H p) (h : Values X) (a b : Tag S) :
    chartSign H p k q h a b = .lt ↔
      ((orderedAtlas H p).chart k q).value a.1 (h a.1 a.2) <
      ((orderedAtlas H p).chart k q).value b.1 (h b.1 b.2) := by
  classical
  unfold chartSign
  dsimp only
  split
  · simp_all
  · split <;> simp_all

theorem chartSign_gt (k : Component H p) (q : Parent H p) (h : Values X) (a b : Tag S) :
    chartSign H p k q h a b = .gt ↔
      ((orderedAtlas H p).chart k q).value b.1 (h b.1 b.2) <
      ((orderedAtlas H p).chart k q).value a.1 (h a.1 a.2) := by
  classical
  unfold chartSign
  dsimp only
  split
  · rename_i hl
    simp [not_lt_of_ge hl.le]
  · split <;> simp_all

theorem chartSign_eq (k : Component H p) (q : Parent H p) (h : Values X) (a b : Tag S) :
    chartSign H p k q h a b = .eq ↔
      ((orderedAtlas H p).chart k q).value a.1 (h a.1 a.2) =
      ((orderedAtlas H p).chart k q).value b.1 (h b.1 b.2) := by
  classical
  unfold chartSign
  dsimp only
  split
  · rename_i hl
    simp [ne_of_lt hl]
  · rename_i hn
    split
    · rename_i hl
      simp [ne_of_gt hl]
    · rename_i hn'
      simp [le_antisymm (le_of_not_gt hn') (le_of_not_gt hn)]

theorem signAt_chart (R : DisplayRead H p I g d) (hR : chosenRead H p I g d = some R)
    (k : Component H p) (q : Parent H p)
    (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (had : display a.2 = d) (hbd : display b.2 = d)
    (hx : ((orderedAtlas H p).chart k q).Domain a.1 (h a.1 a.2))
    (hy : ((orderedAtlas H p).chart k q).Domain b.1 (h b.1 b.2))
    (he : A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2) =
      A.colour a.1 b.1 (h a.1 a.2) (h b.1 b.2)) :
    signAt H p I g d (child a.2) (child b.2) = chartSign H p k q h a b := by
  classical
  have he' : A.colour b.1 a.1 (g b.1 b.2) (g a.1 a.2) =
      A.colour b.1 a.1 (h b.1 b.2) (h a.1 a.2) :=
    (A.colour_converse _ _ _ _).trans ((congrArg (A.converse a.1 b.1) he).trans (A.colour_converse _ _ _ _).symm)
  have hl := read_lt_chart H p R k q a b ha hb had hbd hx hy he
  have hr := read_lt_chart H p R k q b a hb ha hbd had hy hx he'
  simp only [signAt,hR,DisplayRead.sign,chartSign,hl,hr]


section Literal
open StandardNativeRowCompleteness (reassemble reassemble_on)
open StandardIndexedCertificate (varOf left_mem right_mem)
variable (k : Component H p) (q : Parent H p) (ref : S)
variable (a₀ : Relabelling A)
variable (z : Assignment (RowVar I) X)
variable (C : Combined ((orderedAtlas H p).chart k q) ref (values I g) (values I (moved a₀ h)) z)
variable (hg : ∀ a ∈ occurrences I, display a.2 = d →
  ((orderedAtlas H p).chart k q).Domain a.1 (g a.1 a.2))
variable (hh : ∀ a ∈ occurrences I, display a.2 = d →
  ((orderedAtlas H p).chart k q).Domain a.1 (moved a₀ h a.1 a.2))

private def joint (a : Tag S) (ha : a ∈ occurrences I) (hd : display a.2 = d) :
    Joint ((orderedAtlas H p).chart k q) (values I g) (values I (moved a₀ h)) :=
  ⟨⟨a.1,varOf (I.1 ++ I.2) a.1 a.2 ha⟩,hg a ha hd,hh a ha hd⟩

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
private theorem reassemble_tag (a : Tag S) (ha : a ∈ occurrences I) :
    reassemble I g z a.1 a.2 = z a.1 (varOf (I.1 ++ I.2) a.1 a.2 ha) :=
  reassemble_on I g z a.1 (varOf (I.1 ++ I.2) a.1 a.2 ha)

include C hg hh in
theorem literal_domain (a : Tag S) (ha : a ∈ occurrences I) (hd : display a.2 = d) :
    ((orderedAtlas H p).chart k q).Domain a.1 (reassemble I g z a.1 a.2) := by
  rw [reassemble_tag z a ha]
  exact C.domain (joint H p k q a₀ hg hh a ha hd)

include C hg hh in
/-- The selected literal centre has its own actual reference representative,
    so either direction of a first tie can be broken. -/
theorem literal_sign (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (had : display a.2 = d) (hbd : display b.2 = d) (href : a.1 = ref) :
    chartSign H p k q (reassemble I g z) a b =
      (if chartSign H p k q g a b = .eq then chartSign H p k q (moved a₀ h) a b else chartSign H p k q g a b) := by
  classical
  let L := (orderedAtlas H p).chart k q
  let i := joint H p k q a₀ hg hh a ha had
  let j := joint H p k q a₀ hg hh b hb hbd
  have he (c : Tag S) (hc : c ∈ occurrences I) (hcd : display c.2 = d) :
      read L z (joint H p k q a₀ hg hh c hc hcd).val =
        L.value c.1 (reassemble I g z c.1 c.2) := by
    rw [reassemble_tag z c hc]
    rfl
  have fwd : read L (values I g) i.val < read L (values I g) j.val →
      chartSign H p k q (reassemble I g z) a b = .lt := by
    intro ht
    apply (chartSign_lt H p k q _ _ _).mpr
    exact (he a ha had) ▸ (he b hb hbd) ▸ C.first i j ht
  have rev : read L (values I g) j.val < read L (values I g) i.val →
      chartSign H p k q (reassemble I g z) a b = .gt := by
    intro ht
    apply (chartSign_gt H p k q _ _ _).mpr
    exact (he a ha had) ▸ (he b hb hbd) ▸ C.first j i ht
  rcases lt_trichotomy (L.value a.1 (g a.1 a.2)) (L.value b.1 (g b.1 b.2)) with hlt | htie | hgt
  · rw [(chartSign_lt H p k q g a b).mpr hlt,ite_eq_right (by decide : Ordering.lt ≠ Ordering.eq)]
    exact fwd hlt
  · rw [(chartSign_eq H p k q g a b).mpr htie,ite_eq_left rfl]
    have hi : OnImage L ref (values I g) i.val := by
      subst ref
      exact ⟨g a.1 a.2,hg a ha had,rfl⟩
    have hj : OnImage L ref (values I g) j.val := by
      subst ref
      exact ⟨g a.1 a.2,hg a ha had,htie⟩
    rcases lt_trichotomy (L.value a.1 (moved a₀ h a.1 a.2)) (L.value b.1 (moved a₀ h b.1 b.2)) with hdlt | hdtie | hdgt
    · rw [(chartSign_lt H p k q (moved a₀ h) a b).mpr hdlt]
      apply (chartSign_lt H p k q _ _ _).mpr
      exact (he a ha had) ▸ (he b hb hbd) ▸ C.second i j hi htie hdlt
    · rw [(chartSign_eq H p k q (moved a₀ h) a b).mpr hdtie]
      apply (chartSign_eq H p k q _ _ _).mpr
      exact (he a ha had) ▸ (he b hb hbd) ▸ C.tied i j htie hdtie
    · rw [(chartSign_gt H p k q (moved a₀ h) a b).mpr hdgt]
      apply (chartSign_gt H p k q _ _ _).mpr
      exact (he a ha had) ▸ (he b hb hbd) ▸ C.second j i hj htie.symm hdgt
  · rw [(chartSign_gt H p k q g a b).mpr hgt,ite_eq_right (by decide : Ordering.gt ≠ Ordering.eq)]
    exact rev hgt

include C hg hh in
/-- Exact first colours on every opposed spoke, in both literal orientations. -/
theorem literal_opposed (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (had : display a.2 = d) (hbd : display b.2 = d)
    (hop : (chartSign H p k q g a b = .lt ∧ chartSign H p k q (moved a₀ h) a b = .gt) ∨
      (chartSign H p k q g a b = .gt ∧ chartSign H p k q (moved a₀ h) a b = .lt)) :
    A.colour a.1 b.1 (reassemble I g z a.1 a.2) (reassemble I g z b.1 b.2) =
      A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2) := by
  rw [reassemble_tag z a ha,reassemble_tag z b hb]
  let i := joint H p k q a₀ hg hh a ha had
  let j := joint H p k q a₀ hg hh b hb hbd
  rcases hop with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact C.opposed i j ((chartSign_lt H p k q g a b).mp h₁)
      ((chartSign_gt H p k q (moved a₀ h) a b).mp h₂)
  · exact C.opposed_reverse i j ((chartSign_gt H p k q g a b).mp h₁)
      ((chartSign_lt H p k q (moved a₀ h) a b).mp h₂)

end Literal



/-- The selected native orientation is invariant under every parent motion. -/
theorem native_move_lt (k : Component H p) (q r : Parent H p) (a : Relabelling A)
    (ha : (levelChart H p).action.act a q = r) {s t : S} {x : X s} {y : X t}
    (hx : ((orderedAtlas H p).chart k q).Domain s x)
    (hy : ((orderedAtlas H p).chart k q).Domain t y) :
    ((orderedAtlas H p).chart k r).value s (a.forward s x) <
      ((orderedAtlas H p).chart k r).value t (a.forward t y) ↔
    ((orderedAtlas H p).chart k q).value s x <
      ((orderedAtlas H p).chart k q).value t y := by
  cases p with
  | none => exact coherent_lt H.rootAtlas H.rootBase (root_trans A) k q r a ha hx hy
  | some p => exact coherent_lt (H.properAtlas p) (H.properBase p) (parentTrans (H.rep p) hom) k q r a ha hx hy

/-- The reference image's repeated-sign condition survives actual parent
    motion. In particular it is independent of the chosen base witness. -/
theorem multicolour_move (k : Component H p) (q r : Parent H p) (ref : S)
    (a : Relabelling A) (ha : (levelChart H p).action.act a q = r)
    (hm : Multicolour ((orderedAtlas H p).chart k q) ref) :
    Multicolour ((orderedAtlas H p).chart k r) ref := by
  let B := orderedAtlas H p
  let L := B.chart k q
  let M := B.chart k r
  let J := B.motion k q r a ha
  have covers (s : S) (hs : CoversReference L ref s) : CoversReference M ref s := by
    intro y
    let x := a.backward ref (refPoint M y)
    have hx : L.Domain ref x := (J.domain ref x).mp (by
      change M.Domain ref (a.forward ref (a.backward ref (refPoint M y)))
      rw [a.forward_backward]
      exact refPoint_domain M y)
    let v : RefValue L ref := ⟨L.value ref x,x,hx,rfl⟩
    obtain ⟨z,hz,he⟩ := hs v
    refine ⟨a.forward s z,(J.domain s z).mpr hz,?_⟩
    have he' : M.value s (a.forward s z) = M.value ref (a.forward ref x) := by
      by_contra hn
      exact ((J.distinct s ref z x hz hx).mp hn) he
    change M.value s (a.forward s z) = M.value ref (a.forward ref (a.backward ref (refPoint M y))) at he'
    rwa [a.forward_backward,refPoint_value] at he'
  have forward (s t : S) (c : A.Colour s t) (h : L.MixedForward s t c) : M.MixedForward s t c := by
    obtain ⟨x,y,hx,hy,hlt,hc⟩ := h
    exact ⟨a.forward s x,a.forward t y,(J.domain s x).mpr hx,(J.domain t y).mpr hy,
      (native_move_lt H p k q r a ha hx hy).mpr hlt,(a.preserves s t x y).trans hc⟩
  obtain ⟨s,t,hs,ht,c,e,hne,hc,he⟩ := hm
  exact ⟨s,t,covers s hs,covers t ht,c,e,hne,forward s t c hc,forward s t e he⟩

theorem level_transitive : Hom.Transitive (levelChart H p).action := by
  cases p with
  | none => exact root_trans A
  | some p => exact parentTrans (H.rep p) hom

/-- Any two base readouts of a display have the same component, and the
    multicolour test can be made in either actual parent. -/
theorem multicolour_display (R : DisplayRead H p I g d) (T : DisplayRead H p I h d)
    (b : Tag S) (hb : b ∈ occurrences I) (hd : display b.2 = d)
    (hm : Multicolour ((orderedAtlas H p).chart R.k R.q) b.1) :
    Multicolour ((orderedAtlas H p).chart T.k T.q) b.1 := by
  have hk := (orderedAtlas H p).type_of_sort (full_edge_transitive hom) (R.domain b hb hd) (T.domain b hb hd)
  obtain ⟨a,ha⟩ := level_transitive H p R.q T.q
  have h := multicolour_move H p R.k R.q T.q b.1 a ha hm
  rw [← hk]
  exact h

section NativeRow
open StandardNativeRowCompleteness (reassemble)
open StandardIndexedCertificate (left_mem right_mem)
open StandardRowStateSize (ChildState)
variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (P : Packet A) (hv : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)

include hv hc he hs in
/-- Actual multicolour row combination for two base witnesses. Both opposed
    strict signs retain every original first spoke list. -/
theorem combine_row_pair (R : DisplayRead H p I g d) (T : DisplayRead H p I h d)
    (hR : chosenRead H p I g d = some R) (hT : chosenRead H p I h d = some T)
    (b : Tag S) (hb : b ∈ occurrences I) (hd : display b.2 = d)
    (c : Nat) (hbc : child b.2 = c) (hactive : c ∈ active I d)
    (hg : Base H p ls I g) (hh : Base H p ls I h)
    (hmulti : Multicolour ((orderedAtlas H p).chart R.k R.q) b.1) :
    ∃ z, Base H p ls I z ∧ ∀ y ∈ active I d,
      signAt H p I z d c y =
        (if signAt H p I g d c y = .eq then signAt H p I h d c y else signAt H p I g d c y) ∧
      ((SpokeLists I d c y g ∧ SpokeLists I d c y h) ∨
        (((signAt H p I g d c y = .lt ∧ signAt H p I h d c y = .gt) ∨
          (signAt H p I g d c y = .gt ∧ signAt H p I h d c y = .lt)) ∧ SpokeLists I d c y g) →
        SpokeLists I d c y z) := by
  classical
  obtain ⟨a,u,ha,C⟩ := combine_aligned H p R T b hb hd hmulti
  let z := reassemble I g u
  have hchoice : ChoiceOn I g h z := by
    have h' := literal_choice I g (moved a h) ((orderedAtlas H p).chart R.k R.q) b.1 u C
    simpa only [ChoiceOn,moved_colour] using h'
  have hz : Base H p ls I z := base_of_choice I g h z H p ls hchoice hg hh
  obtain ⟨U,hU⟩ := base_read H p ls I P hv extra hc he hs z hz d c hactive
  have zd (i : Tag S) (hi : i ∈ occurrences I) (hid : display i.2 = d) :
      ((orderedAtlas H p).chart R.k R.q).Domain i.1 (z i.1 i.2) :=
    literal_domain H p R.k R.q b.1 a u C R.domain ha i hi hid
  have sg (i j : Tag S) (hi : i ∈ occurrences I) (hj : j ∈ occurrences I)
      (hid : display i.2 = d) (hjd : display j.2 = d) :
      signAt H p I g d (child i.2) (child j.2) = chartSign H p R.k R.q g i j :=
    signAt_chart H p R hR R.k R.q i j hi hj hid hjd (R.domain i hi hid) (R.domain j hj hjd) rfl
  have sh (i j : Tag S) (hi : i ∈ occurrences I) (hj : j ∈ occurrences I)
      (hid : display i.2 = d) (hjd : display j.2 = d) :
      signAt H p I h d (child i.2) (child j.2) = chartSign H p R.k R.q (moved a h) i j :=
    signAt_chart H p T hT R.k R.q i j hi hj hid hjd (ha i hi hid) (ha j hj hjd) (moved_colour a h _ _ _ _).symm
  have sz (i j : Tag S) (hi : i ∈ occurrences I) (hj : j ∈ occurrences I)
      (hid : display i.2 = d) (hjd : display j.2 = d) :
      signAt H p I z d (child i.2) (child j.2) = chartSign H p R.k R.q z i j :=
    signAt_chart H p U hU R.k R.q i j hi hj hid hjd (zd i hi hid) (zd j hj hjd) rfl
  refine ⟨z,hz,?_⟩
  intro y hy
  obtain ⟨_,t,ht,htd,htc⟩ := (active_iff I d y).mp hy
  have hsign := literal_sign H p R.k R.q b.1 a u C R.domain ha b t hb ht hd htd rfl
  refine ⟨?_,?_⟩
  · rw [← hbc,← htc,sg b t hb ht hd htd,sh b t hb ht hd htd,sz b t hb ht hd htd]
    exact hsign
  · rintro (⟨hg',hh'⟩ | ⟨hop,hg'⟩)
    · exact spokes_choice I g h z hchoice d c y hg' hh'
    · intro e hm hsel
      have hhld := hg' e hm hsel
      rcases e with ⟨rel,names⟩
      cases rel with
      | inl s =>
        rcases names with _ | ⟨i,_ | ⟨j,js⟩⟩ <;> simp [Holds] at hhld ⊢
      | inr rel =>
        obtain ⟨s,t,L⟩ := rel
        rcases names with _ | ⟨i,_ | ⟨j,_ | ⟨x,xs⟩⟩⟩
        · simp [Holds] at hhld
        · simp [Holds] at hhld
        · have hi : (s,i) ∈ occurrences I := left_mem (List.mem_append_left I.2 hm)
          have hj : (t,j) ∈ occurrences I := right_mem (List.mem_append_left I.2 hm)
          change selected (d,c,true,[y]) i j = true at hsel
          obtain ⟨_,hid,hjd,hij⟩ := (selected_iff _ _ _).mp hsel
          simp only [List.mem_singleton] at hij
          have opposite : (chartSign H p R.k R.q g (s,i) (t,j) = .lt ∧
              chartSign H p R.k R.q (moved a h) (s,i) (t,j) = .gt) ∨
            (chartSign H p R.k R.q g (s,i) (t,j) = .gt ∧
              chartSign H p R.k R.q (moved a h) (s,i) (t,j) = .lt) := by
            rcases hij with ⟨hic,hjy⟩ | ⟨hjc,hiy⟩
            · rw [← sg (s,i) (t,j) hi hj hid hjd,← sh (s,i) (t,j) hi hj hid hjd,hic,hjy]
              exact hop
            · have hp := sg (t,j) (s,i) hj hi hjd hid
              have hp' := sh (t,j) (s,i) hj hi hjd hid
              rw [hjc,hiy] at hp hp'
              rcases hop with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
              · exact Or.inr ⟨(chartSign_gt H p R.k R.q g _ _).mpr
                    ((chartSign_lt H p R.k R.q g _ _).mp (hp.symm.trans h₁)),
                  (chartSign_lt H p R.k R.q (moved a h) _ _).mpr
                    ((chartSign_gt H p R.k R.q (moved a h) _ _).mp (hp'.symm.trans h₂))⟩
              · exact Or.inl ⟨(chartSign_lt H p R.k R.q g _ _).mpr
                    ((chartSign_gt H p R.k R.q g _ _).mp (hp.symm.trans h₁)),
                  (chartSign_gt H p R.k R.q (moved a h) _ _).mpr
                    ((chartSign_lt H p R.k R.q (moved a h) _ _).mp (hp'.symm.trans h₂))⟩
          have heq := literal_opposed H p R.k R.q b.1 a u C R.domain ha (s,i) (t,j) hi hj hid hjd opposite
          change L (A.colour s t (z s i) (z t j)) = true
          change L (A.colour s t (g s i) (g t j)) = true at hhld
          rw [heq]
          exact hhld
        · simp [Holds] at hhld


include hv hc he hs in
/-- The actual native row's `Combination` premise is now discharged in
    the multicolour case, tested in a single represented display chart. -/
theorem row_combination_of_multicolour (R₀ : DisplayRead H p I g d)
    (b : Tag S) (hb : b ∈ occurrences I) (hd : display b.2 = d)
    (c : Nat) (hbc : child b.2 = c) (hactive : c ∈ active I d)
    (hmulti : Multicolour ((orderedAtlas H p).chart R₀.k R₀.q) b.1) :
    ((family H p ls I d).row c).Combination := by
  intro w e hw he'
  change Base H p ls I w at hw
  change Base H p ls I e at he'
  obtain ⟨R,hR⟩ := base_read H p ls I P hv extra hc he hs w hw d c hactive
  obtain ⟨T,hT⟩ := base_read H p ls I P hv extra hc he hs e he' d c hactive
  have hm := multicolour_display H p R₀ R b hb hd hmulti
  obtain ⟨z,hz,hcomb⟩ := combine_row_pair H p ls P hv extra hc he hs R T hR hT b hb hd c hbc hactive hw he' hm
  refine ⟨z,hz,?_⟩
  intro y hy
  have hya : y ∈ active I d := ((RowSearch.mem_drop c y _).mp hy).1
  have h := hcomb y hya
  refine ⟨h.1,?_⟩
  intro hl
  apply h.2
  rcases hl with h' | ⟨h₁,h₂,h₃⟩
  · exact Or.inl h'
  · exact Or.inr ⟨Or.inl ⟨h₁,h₂⟩,h₃⟩

end NativeRow

end NspFormalization.StandardNativeRowDisplayAlign
