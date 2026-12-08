import NspFormalization.HierarchicalProjectionReadout

namespace NspFormalization.HierarchicalDescendantAlignment
open ActualCutForest CutGeometry CoordinateForest OrbitAvoidance BinaryExtraction TopCuts
open SafeBandCharts SafeBandGeometry SafeBandCorrespondence SafeBandProjectedAP
open HierarchicalProjectionReadout HierarchicalCoordinateStatus
open TopSlice OrderPlacement OrderPlacement.LocalOrder Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
attribute [local instance] Atlas.order

/-- Parent order, with the singleton root strictly above every proper kind. -/
def level : H.Rank → WithTop (CutIndex.Kind A)
  | .inl _ => ⊤
  | .inr ⟨p,_⟩ => (p : WithTop (CutIndex.Kind A))

/-- A pair in one actual child at a selected rank, without choosing its
    orientation or requiring it to be hidden. -/
def TiedAt {Y T : Type v} {C : Chart A Y} (B : Atlas C T) (r : T)
    {s t : S} (x : X s) (y : X t) : Prop :=
  ∃ q, (B.chart r q).Domain s x ∧ (B.chart r q).Domain t y ∧
    (B.chart r q).value s x = (B.chart r q).value t y

def Tied (k : H.Rank) {s t : S} (x : X s) (y : X t) : Prop :=
  match k with
  | .inl r => TiedAt H.rootAtlas r x y
  | .inr ⟨p,r⟩ => TiedAt (H.properAtlas p) r x y

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
 theorem strict_not_tied_at {Y T : Type v} {C : Chart A Y} (B : Atlas C T)
    {r u : T} {s t : S} {x : X s} {y : X t}
    (hs : StrictAt B r x y) (ht : TiedAt B u x y) : False := by
  obtain ⟨q,hq⟩ := hs
  obtain ⟨p,hx,hy,he⟩ := ht
  obtain ⟨rfl,rfl⟩ := B.same_chart hq.1 hx
  exact hq.2.2.1 he

/-- An actual pair in a proper chart has equal parent readings under
    actual real-to-parent equivariant maps. -/
theorem common_parent (p : CutIndex.Kind A) (r : H.ProperType p)
    (q : (H.rep p).Point) {s t : S} {x : X s} {y : X t}
    (hx : ((H.properAtlas p).chart r q).Domain s x)
    (hy : ((H.properAtlas p).chart r q).Domain t y) :
    ∃ (f : SafeParentChart.ParentMap (H.rep p).invariant s)
      (g : SafeParentChart.ParentMap (H.rep p).invariant t), f x = g y := by
  let d := H.rep p
  have hpx := (H.properAtlas p).parent r q s x hx
  have hpy := (H.properAtlas p).parent r q t y hy
  let f := (HierarchicalRankReadout.parent_map_exists d s x q hpx).some
  let g := (HierarchicalRankReadout.parent_map_exists d t y q hpy).some
  have hf := SafeParentChart.chart_value d.invariant (full_edge_transitive hom)
    (StandardNonhard.obstructionFree nonhard hom) d.floor f x
  have hg := SafeParentChart.chart_value d.invariant (full_edge_transitive hom)
    (StandardNonhard.obstructionFree nonhard hom) d.floor g y
  exact ⟨f,g,Option.some.inj (hf.symm.trans (hpx.trans (hpy.symm.trans hg)))⟩

/-- Inside a child of a selected rank, every strict pair is at a strictly
    lower parent kind. This is derived from actual coordinate status. -/
theorem strict_below_tied {k j : H.Rank} {s t : S} {x : X s} {y : X t}
    (hs : H.Strict k x y) (ht : Tied H j x y) : level H k < level H j := by
  cases j with
  | inl r =>
    cases k with
    | inl u => exact (strict_not_tied_at H.rootAtlas hs ht).elim
    | inr k => exact WithTop.coe_lt_top k.1
  | inr j =>
    obtain ⟨p,r⟩ := j
    obtain ⟨q,hx,hy,he⟩ := ht
    obtain ⟨f,g,hfg⟩ := common_parent H p r q hx hy
    cases k with
    | inl u =>
      obtain ⟨q',hq'⟩ := hs
      exact (root_status hom normal nonhard (H.rootRanks u) q' s t x y
        hq'.1 hq'.2.1 hq'.2.2.1 (H.rep p) f g hfg).elim
    | inr k =>
      obtain ⟨d,u⟩ := k
      have hd : d ≠ p := by
        intro h
        subst d
        exact strict_not_tied_at (H.properAtlas p) hs ⟨q,hx,hy,he⟩
      obtain ⟨q',hq'⟩ := hs
      have hle := (canonical_status hom normal nonhard (H.rep d) (H.properRanks d u)
        q' s t x y hq'.1 hq'.2.1 hq'.2.2.1 (H.rep p) f g).mp hfg
      change (H.rep d).kind ≤ (H.rep p).kind at hle
      rw [H.repKind,H.repKind] at hle
      exact WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hle hd)

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
/-- Coherent orientation does not change the child partition. -/
theorem coherent_tied {Y T : Type v} {C : Chart A Y} (B : Atlas C T)
    (q₀ : Y) (trans : Hom.Transitive C.action) (r : T) (q : Y)
    {s t : S} {x : X s} {y : X t}
    (hx : ((coherentAtlas B q₀ trans).chart r q).Domain s x)
    (hy : ((coherentAtlas B q₀ trans).chart r q).Domain t y)
    (he : ((coherentAtlas B q₀ trans).chart r q).value s x =
          ((coherentAtlas B q₀ trans).chart r q).value t y) : TiedAt B r x y := by
  refine ⟨q,(coherent_domain B q₀ trans r q s x).mp hx,
    (coherent_domain B q₀ trans r q t y).mp hy,?_⟩
  by_contra hn
  have hh : B.HiddenAt (r,q) (fun _ => 0) (fun _ => 0) x y :=
    ⟨(coherent_domain B q₀ trans r q s x).mp hx,
     (coherent_domain B q₀ trans r q t y).mp hy,hn,rfl⟩
  exact ((coherent_hidden B q₀ trans (r,q) (fun _ => 0) (fun _ => 0) x y).mpr hh).2.2.1 he

end NspFormalization.HierarchicalDescendantAlignment
