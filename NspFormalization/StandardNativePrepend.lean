import NspFormalization.StandardNativeOrientedAssembly
import NspFormalization.StandardNativeAssemblyJ
import NspFormalization.StandardNativeRowOrderPlacement

namespace NspFormalization.StandardNativePrepend

open BinaryExtraction Cslib.Complexity HierarchicalProjectionReadout
open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowReadout StandardNativeRowDisplayAlign StandardNativeRowSemantics
open StandardNativeRowFamily hiding assembly
open StandardNativeOrientedAssembly
open StandardNativeDisplayUniformOrientation (Framed displayDirection display_prepend)
open StandardIndexedCertificate (varOf var_finite)
open StandardNativeRowCompleteness (reassemble)
open StandardNativeRowOrderPlacement (reassemble_values)
open StandardRowStateSize (ChildState)
open StandardParentQueries (Values)
open SafeBandCorrespondence SafeComponentIndependence OrderPlacement RowSearch

attribute [local instance] Atlas.order

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)
variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]

private abbrev Block (I : Packet A) (d : Nat) := ULift.{v} {x : Nat // x ∈ active I d}

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
private noncomputable def occurrence {d : Nat} (i : Block I d) : Tag S :=
  Classical.choose ((active_iff I d i.down.val).mp i.down.property).2

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
private theorem occurrence_spec {d : Nat} (i : Block I d) :
    occurrence I i ∈ occurrences I ∧
      display (occurrence I i).2 = d ∧ child (occurrence I i).2 = i.down.val :=
  Classical.choose_spec ((active_iff I d i.down.val).mp i.down.property).2

private noncomputable def node {d : Nat} (i : Block I d) : Sigma (RowVar I) :=
  ⟨(occurrence I i).1,varOf (I.1 ++ I.2) _ _ (occurrence_spec I i).1⟩

variable (P : Packet A) (hv : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)
variable (hI : valid (n+2) (I.1 ++ I.2) = true)

include hv hc he hs in
private theorem sign_lt_at {d : Nat} (centre : Block I d) (g z : Values X) (hg : Base H p ls I g)
    (k : Component H p) (q : Parent H p)
    (domains : ∀ i : Block I d,
      ((orderedAtlas H p).chart k q).Domain (occurrence I i).1 (z (occurrence I i).1 (occurrence I i).2))
    (colours : ∀ i j : Block I d, A.colour (occurrence I i).1 (occurrence I j).1
      (g (occurrence I i).1 (occurrence I i).2) (g (occurrence I j).1 (occurrence I j).2) =
      A.colour (occurrence I i).1 (occurrence I j).1
        (z (occurrence I i).1 (occurrence I i).2) (z (occurrence I j).1 (occurrence I j).2))
    (i j : Block I d) :
    signAt H p I g d i.down.val j.down.val = .lt ↔
      networkPos ((orderedAtlas H p).chart k q) (node I) (values I z) i <
        networkPos ((orderedAtlas H p).chart k q) (node I) (values I z) j := by
  obtain ⟨R,hR⟩ := base_read H p ls I P hv extra hc he hs g hg d centre.down.val centre.down.property
  have hi := occurrence_spec I i
  have hj := occurrence_spec I j
  have h := read_lt_chart H p R k q _ _ hi.1 hj.1 hi.2.1 hj.2.1 (domains i) (domains j) (colours i j)
  rw [hi.2.2,hj.2.2] at h
  simp only [signAt,hR]
  exact (R.sign_lt H p _ _).trans h

include hv hc he hs hI in
/-- The selected orientation gives the first-element rule for the actual
    intermediate native network, with all its existential variables. -/
theorem prepend_rule (o : Nat → List Nat) : (assembly H p ls I).PrependRule o := by
  intro d hd x hx xs hxs hnot
  rintro ⟨f,hf,hfirst⟩ ⟨g,hg,horder⟩
  let c : Block I d := ⟨⟨x,hx⟩⟩
  let r := rawOrders H p I o
  let J := (StandardNativeRowFamily.assembly H p ls I).J r
  have jexact (w : Values X) :
      (∀ b ∈ StandardNativeAssemblyJ.constraints H p ls I r, b.Holds (values I w)) ↔ J w :=
    StandardNativeAssemblyJ.exact H p ls I P hv extra hc he hs r hI w
  have hjg : J g := (intermediate_iff H p ls I o g).mp hg
  have hjf : J f := (intermediate_iff H p ls I o f).mp hf
  obtain ⟨R,_⟩ := base_read H p ls I P hv extra hc he hs g hjg.1 d x hx
  obtain ⟨T,_⟩ := base_read H p ls I P hv extra hc he hs f hjf.1 d x hx
  have hc' := occurrence_spec I c
  obtain ⟨a,_,hm⟩ := align H p R T _ hc'.1 hc'.2.1
  let u := moved a f
  have hju : J u := by
    apply (jexact u).mp
    intro b hb
    change b.allowed (A.colour _ _ (a.forward _ _) (a.forward _ _))
    exact (a.preserves _ _ _ _).symm ▸ (jexact f).mpr hjf b hb
  let B := orderedAtlas H p
  let L := B.chart R.k R.q
  let G := chartData H p R.k R.q
  let : DenselyOrdered (B.Value R.k R.q) := G.dense
  let : NoMinOrder (B.Value R.k R.q) := G.noMin
  let : NoMaxOrder (B.Value R.k R.q) := G.noMax
  let : Nonempty (B.Value R.k R.q) := G.nonempty
  let : Finite (Block I d) := by
    let : Finite {x : Nat // x ∈ active I d} := (List.finite_toSet (active I d)).to_subtype
    exact Finite.of_injective ULift.down ULift.down_injective
  let cs := StandardNativeAssemblyJ.constraints H p ls I r
  let D := networkDisplay L (node (d := d) I) cs (StandardNativeDisplayUniformOrientation.geometry H p R.k R.q)
    normal hom G.frameFinite (var_finite (I.1 ++ I.2))
  let ref : Framed H p R.k :=
    ⟨R.q,B.Frame R.k R.q,B.anchor R.k R.q,G.frameFinite,
      StandardNativeDisplayUniformOrientation.reference H p R.k R.q,fun _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
  let dom (w : Values X) : Prop := ∀ i : Block I d,
    L.Domain (occurrence I i).1 (w (occurrence I i).1 (occurrence I i).2)
  have hgdom : dom g := fun i =>
    R.domain _ (occurrence_spec I i).1 (occurrence_spec I i).2.1
  have hudom : dom u := fun i => hm _ (occurrence_spec I i).1 (occurrence_spec I i).2.1
  have test (w : Values X) (hw : J w) (hdom : dom w) : D.test.valid (values I w) := by
    refine ⟨hdom,?_,(jexact w).mpr hw⟩
    intro i j hij
    by_contra hn
    have hne : i.down.val ≠ j.down.val := fun h =>
      hn (ULift.ext (Subtype.ext h))
    obtain ⟨Q,hQ⟩ := base_read H p ls I P hv extra hc he hs w hw.1 d x hx
    apply hw.2.1 d hd i.down.val i.down.property j.down.val j.down.property hne
    change signAt H p I w d i.down.val j.down.val = .eq
    have hi := occurrence_spec I i
    have hj := occurrence_spec I j
    rw [← hi.2.2,← hj.2.2,signAt_eq H p I w d Q hQ _ _ hi.1 hj.1 hi.2.1 hj.2.1]
    intro k hk
    exact ((chart_strict_iff H p (hdom i) (hdom j)).mp hk).2 hij
  let less (w : Assignment (RowVar I) X) (i j : Block I d) : Prop :=
    if displayDirection H p I d then D.test.pos w i < D.test.pos w j
    else D.test.pos w j < D.test.pos w i
  have cmp (w z : Values X) (hw : J w) (hdom : dom z)
      (hcol : ∀ i j : Block I d, A.colour (occurrence I i).1 (occurrence I j).1
        (w (occurrence I i).1 (occurrence I i).2) (w (occurrence I j).1 (occurrence I j).2) =
        A.colour (occurrence I i).1 (occurrence I j).1
          (z (occurrence I i).1 (occurrence I i).2) (z (occurrence I j).1 (occurrence I j).2))
      (i j : Block I d) :
      sign H p I w d i.down.val j.down.val = .lt ↔ less (values I z) i j := by
    unfold sign less
    split
    · exact sign_lt_at H p ls I P hv extra hc he hs c w z hw.1 R.k R.q hdom hcol i j
    · exact sign_lt_at H p ls I P hv extra hc he hs c w z hw.1 R.k R.q hdom hcol j i
  have hfu (i : Block I d) (hi : i ≠ c) : less (values I u) c i := by
    have hn : i.down.val ≠ x := fun h => hi (ULift.ext (Subtype.ext h))
    exact (cmp f u hjf hudom (fun _ _ => (a.preserves _ _ _ _).symm) c i).mp (hfirst _ i.down.property hn)
  have htestg := test g hjg hgdom
  have htestu := test u hju hudom
  have rules := display_prepend H p R _ hc'.1 hc'.2.1 ref
  have placed : ∃ w, D.test.valid w ∧ (∀ i, i ≠ c → less w c i) ∧
      ∀ i j, i ≠ c → j ≠ c → (less w i j ↔ less (values I g) i j) := by
    cases hdir : displayDirection H p I d
    · have hrev (w : Assignment (RowVar I) X) (i j : Block I d) :
          D.reverse.test.pos w i < D.reverse.test.pos w j ↔ less w i j := by
        change D.test.pos w j < D.test.pos w i ↔ _
        simp [less,hdir]
      obtain ⟨w,hw,hf',hr⟩ := ref.ref.reverse.prepend_order (rules.2 hdir) D.reverse c
        (values I g) htestg ⟨values I u,htestu,fun i hi => (hrev _ c i).mpr (hfu i hi)⟩
      exact ⟨w,hw,fun i hi => (hrev _ c i).mp (hf' i hi),
        fun i j hi hj => (hrev _ i j).symm.trans ((hr i j hi hj).trans (hrev _ i j))⟩
    · obtain ⟨w,hw,hf',hr⟩ := ref.ref.prepend_order (rules.1 hdir) D c
        (values I g) htestg ⟨values I u,htestu,fun i hi => by simpa [less,hdir] using hfu i hi⟩
      exact ⟨w,hw,fun i hi => by simpa [less,hdir] using hf' i hi,
        fun i j hi hj => by simpa [less,hdir] using hr i j hi hj⟩
  obtain ⟨w,hw,hwfirst,hwrest⟩ := placed
  let z := reassemble I g w
  have hvalues : values I z = w := reassemble_values I g w
  have hjz : J z := (jexact z).mp (by rw [hvalues]; exact hw.2.2)
  have hzdom : dom z := by
    intro i
    exact (show L.Domain (node I i).1 (values I z (node I i).1 (node I i).2) from
      hvalues.symm ▸ hw.1 i)
  have hcmp (i j : Block I d) (h : less w i j) : sign H p I z d i.down.val j.down.val = .lt :=
    (cmp z z hjz hzdom (fun _ _ => rfl) i j).mpr (hvalues.symm ▸ h)
  refine ⟨z,(intermediate_iff H p ls I o z).mpr hjz,?_⟩
  intro y t hbefore
  rcases Before.cons_iff.mp hbefore with ⟨rfl,ht⟩ | hbefore
  · let j : Block I d := ⟨⟨t,hxs ht⟩⟩
    have hn : j ≠ c := by
      intro h
      have heq : t = y := congrArg (fun i : Block I d => i.down.val) h
      exact hnot (heq ▸ ht)
    exact hcmp c j (hwfirst j hn)
  · let i : Block I d := ⟨⟨y,hxs hbefore.members.1⟩⟩
    let j : Block I d := ⟨⟨t,hxs hbefore.members.2⟩⟩
    have hi : i ≠ c := by
      intro h
      have heq : y = x := congrArg (fun b : Block I d => b.down.val) h
      exact hnot (heq ▸ hbefore.members.1)
    have hj : j ≠ c := by
      intro h
      have heq : t = x := congrArg (fun b : Block I d => b.down.val) h
      exact hnot (heq ▸ hbefore.members.2)
    exact hcmp i j ((hwrest i j hi hj).mpr ((cmp g g hjg hgdom (fun _ _ => rfl) i j).mp (horder _ _ hbefore)))

open StandardProtectedLevelMotion (config)
open StandardWindowAudit (Protected ProtectedRel)
open StandardNativeStarRowCompleteness (SpokeLists)

variable (done : List (Level (A := A))) (hb : ∀ q ∈ done, StandardHierarchyPrefix.Before q p)
variable (hprefix : ∀ i, ls i ∈ done)
variable (hP : Protected (done.map (config H)) P)
variable (hE : ∀ b ∈ extra.map Cslib.Logic.PL.Constraint.rel, ProtectedRel ((p :: done).map (config H)) b)

include hv hc he hs hI hb hprefix hP hE in
/-- For the actual oriented strict assembly, the raw product rule now
    suffices. The common base, tested row placement and first-element rule
    are supplied by the native finite network and its charts. -/
theorem assemble_of_product (o : Nat → List Nat) (ho : (assembly H p ls I).Valid o)
    (hbase : ∃ g, (assembly H p ls I).base g)
    (hproduct : (StandardNativeRowFamily.assembly H p ls I).ProductRule (rawOrders H p I o))
    (hrows : ∀ d ∈ (assembly H p ls I).displays, ((assembly H p ls I).family d).StrictRows (o d)) :
    ∃ g, (assembly H p ls I).Full g ∧ (assembly H p ls I).Realizes g o := by
  have place_base : (assembly H p ls I).BasePlacement := by
    intro os hv' h
    obtain ⟨g,hg,hr⟩ := StandardNativeRowOrderPlacement.base_placement
      H p ls I P hv extra hc he hs done hb hprefix hP hE _ ((valid_iff H p ls I os).mp hv') h
    exact ⟨g,hg,(realizes_iff H p ls I os g).mpr hr⟩
  have place_row : (assembly H p ls I).RowPlacement := by
    intro os hv' d hd x hx T hT hn
    obtain ⟨g,hg,hsp⟩ := hn
    change ∀ y ∈ T, SpokeLists I d x y g ∧ sign H p I g d x y = .lt at hsp
    obtain ⟨z,hz,hr,hlist⟩ := StandardNativeRowOrderPlacement.place_tested_row
      H p ls I P hv extra hc he hs done hb hprefix hP hE _
      ((valid_iff H p ls I os).mp hv') d hd x hx T g hg (fun y hy => (hsp y hy).1) (by
        intro y hy
        cases e : displayDirection H p I d
        · exact Or.inr ⟨by simpa [rawOrders,e,RowSearch.Before.reverse_iff] using hT y hy,
            by simpa [sign,e] using (hsp y hy).2⟩
        · exact Or.inl ⟨by simpa [rawOrders,e] using hT y hy,
            by simpa [sign,e] using (hsp y hy).2⟩)
    exact ⟨z,hz,(realizes_iff H p ls I os z).mpr hr,hlist⟩
  exact (assembly H p ls I).assemble o ho hbase place_base place_row
    (prepend_rule H p ls I P hv extra hc he hs hI o) ((product_rule_iff H p ls I o).mpr hproduct) hrows

end NspFormalization.StandardNativePrepend
