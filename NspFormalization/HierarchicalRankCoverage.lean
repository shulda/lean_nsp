import NspFormalization.HierarchicalSelfRecurrence
import NspFormalization.HierarchicalListReduction

namespace NspFormalization.HierarchicalRankCoverage
open CutGeometry TopCuts ActualCutForest CoordinateForest OrbitAvoidance BinaryExtraction
open TopSlice SafeBandGeometry SafeBandCharts SafeBandCorrespondence HierarchicalProjectionReadout
open HierarchicalRankReadout SafeBandSelfRefinement OrderPlacement OrderPlacement.LocalOrder
open RankOrdered RankTransversal TransversalRecurrence DirectedWalks PacketSwaps Cslib.Complexity

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Cuts
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] in
include hom in
/-- An edge in a matching class has a two-step return. -/
theorem matching_return {s : S} {E : Setoid (X s)}
    (hE : ColourInvariant (A.colour s s) E) (hm : TwoPointClasses E)
    {x y : X s} (he : E.r x y) :
    Returns (fun a b : X s => A.colour s s a b = A.colour s s x y) := by
  by_cases hxy : x = y
  · subst y
    exact ⟨x,1,by decide,Directed.edge rfl⟩
  · let P := Packet.ofCut hm hE (full_edge_transitive hom) x
    have hy : y = P.mate x := by
      exact ((Packet.ofCut_domain_iff hm hE (full_edge_transitive hom) x x y).mpr he).resolve_left (Ne.symm hxy)
    have hc := (P.reads x y).mpr hy
    have hc' := (P.reads y x).mpr (by rw [hy,P.involutive])
    exact ⟨x,2,by decide,Directed.cons rfl (Directed.edge (hc'.trans hc.symm))⟩

include hom nonhard in
/-- Every realized acyclic fine self edge determines a genuine adjacent rank
    above every two-point matching cut. -/
theorem acyclic_rank {s : S} (x y : X s)
    (ha : ¬ Returns (fun a b : X s => A.colour s s a b = A.colour s s x y)) :
    ∃ B : RankSpec A, ∃ e : B.ref = s,
      B.upper.r (e.symm ▸ x) (e.symm ▸ y) ∧ ¬ B.lower.r (e.symm ▸ x) (e.symm ▸ y) := by
  have hne : x ≠ y := by
    rintro rfl
    exact ha ⟨x,1,by decide,Directed.edge rfl⟩
  let D := Setoid.ker (@id (X s))
  have hD : ColourInvariant (A.colour s s) D := by
    intro a b c d he
    change a = b ↔ c = d
    rw [← A.identity_iff s a b,← A.identity_iff s c d,he]
  obtain ⟨E,F,h,_,hF,hE⟩ := ExteriorRankMenu.adjacent_of_pair
    (fun G H hG hH => StandardNonhard.comparable nonhard hom G H hG hH) hD hne
  have floor : AboveFloor A s E := by
    intro G hG htwo
    have hnot : ¬ Refines F G := fun hFG => ha (matching_return hom hG htwo (hFG x y hF))
    exact h.maximal G hG ((StandardNonhard.comparable nonhard hom G F hG h.upper).resolve_right hnot) hnot
  exact ⟨⟨s,E,F,h,floor,A.colour s s x y,⟨x,y,rfl,hF,hE⟩,ha⟩,rfl,hF,hE⟩

end Cuts

section Selection
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {Y : Type v} {C : Chart A Y} (q₀ : Y) (trans : Hom.Transitive C.action)

/-- The actual domain at the chosen parent; two different components
    cannot have the same nonempty domain. -/
def domainKey (R : SelectedRank C q₀) : ∀ s, X s → Prop :=
  (R.localChart hom trans normal nonhard q₀).Domain

def ComponentType := Set.range (domainKey hom normal nonhard q₀ trans)

noncomputable def componentRank (k : ComponentType hom normal nonhard q₀ trans) : SelectedRank C q₀ :=
  Classical.choose k.property

theorem component_key (k : ComponentType hom normal nonhard q₀ trans) :
    domainKey hom normal nonhard q₀ trans (componentRank hom normal nonhard q₀ trans k) = k.val :=
  Classical.choose_spec k.property

/-- Two selected ranks of the same reference sort have intersecting
    reference fibres, so their whole domains agree. -/
theorem domain_same_ref (R B : SelectedRank C q₀) (h : R.ref = B.ref) :
    domainKey hom normal nonhard q₀ trans R = domainKey hom normal nonhard q₀ trans B := by
  rcases R.equal_or_disjoint hom trans normal nonhard B q₀ with he | hd
  · funext s x
    exact propext (he s x)
  · let a := R.representative trans q₀
    have hb (s : S) (b : X s) (e : B.ref = s) (hv : C.value s b = some q₀) :
        (B.localChart hom trans normal nonhard q₀).Domain s b := by
      subst s
      exact (SafeNativeMenu.reference_domain C q₀ B.adjacent (B.representative trans q₀).val
        (B.representative_fibre hom trans q₀) hom (B.sliceData hom trans normal nonhard q₀) b).mpr
        ((B.representative_fibre hom trans q₀ b).mp hv)
    exact (hd R.ref a.val (R.reference_in_domain hom trans normal nonhard q₀)
      (hb R.ref a.val h.symm a.property)).elim

/-- There are at most as many component types as real sorts. This does
    not require any inhabitedness of the entire selected family. -/
theorem component_finite : Finite (ComponentType hom normal nonhard q₀ trans) := by
  classical
  let T := {s : S // ∃ R : SelectedRank C q₀, R.ref = s}
  let R (s : T) : SelectedRank C q₀ := Classical.choose s.property
  let f (s : T) : ComponentType hom normal nonhard q₀ trans :=
    ⟨domainKey hom normal nonhard q₀ trans (R s),⟨R s,rfl⟩⟩
  apply Finite.of_surjective f
  intro k
  obtain ⟨B,hB⟩ := k.property
  let s : T := ⟨B.ref,⟨B,rfl⟩⟩
  refine ⟨s,Subtype.ext ?_⟩
  exact (domain_same_ref hom normal nonhard q₀ trans (R s) B (Classical.choose_spec s.property)).trans hB

theorem component_distinct : DistinctTypes (componentRank hom normal nonhard q₀ trans)
    hom trans normal nonhard := by
  intro k l hkl hx
  let R := componentRank hom normal nonhard q₀ trans k
  let B := componentRank hom normal nonhard q₀ trans l
  rcases R.equal_or_disjoint hom trans normal nonhard B q₀ with he | hd
  · apply hkl
    apply Subtype.ext
    rw [← component_key hom normal nonhard q₀ trans k,← component_key hom normal nonhard q₀ trans l]
    funext s x
    exact propext (he s x)
  · exact hd R.ref (R.representative trans q₀).val (R.reference_in_domain hom trans normal nonhard q₀) hx

/-- Every actual strict reference pair is strict in the selected component
    representative, even when the representative names a different sort. -/
theorem component_covers (R : SelectedRank C q₀) (x y : X R.ref)
    (hF : R.upper.r x y) (hE : ¬ R.lower.r x y) :
    ∃ k : ComponentType hom normal nonhard q₀ trans,
      StrictAt (nativeAtlas (componentRank hom normal nonhard q₀ trans) hom trans normal nonhard
        (component_distinct hom normal nonhard q₀ trans)) k x y := by
  let k : ComponentType hom normal nonhard q₀ trans :=
    ⟨domainKey hom normal nonhard q₀ trans R,⟨R,rfl⟩⟩
  let B := componentRank hom normal nonhard q₀ trans k
  have hkey : domainKey hom normal nonhard q₀ trans B = domainKey hom normal nonhard q₀ trans R :=
    component_key hom normal nonhard q₀ trans k
  obtain ⟨q,hq⟩ := reference_total R hom x
  have hyq : C.value R.ref y = some q := by
    have he : (C.kernel R.ref).r x y := by rw [R.kernel hom]; exact hF
    exact he.symm.trans hq
  have hx : (R.localChart hom trans normal nonhard q).Domain R.ref x :=
    (SafeNativeMenu.reference_domain C q R.adjacent (R.representative trans q).val
      (R.representative_fibre hom trans q) hom (R.sliceData hom trans normal nonhard q) x).mpr
      ((R.representative_fibre hom trans q x).mp hq)
  have hy : (R.localChart hom trans normal nonhard q).Domain R.ref y :=
    (SafeNativeMenu.reference_domain C q R.adjacent (R.representative trans q).val
      (R.representative_fibre hom trans q) hom (R.sliceData hom trans normal nonhard q) y).mpr
      ((R.representative_fibre hom trans q y).mp hyq)
  obtain ⟨a,ha⟩ := trans q q₀
  have dom (z : X R.ref) (hz : (R.localChart hom trans normal nonhard q).Domain R.ref z) :
      (B.localChart hom trans normal nonhard q).Domain R.ref z := by
    apply ((B.motion hom trans normal nonhard q q₀ a ha).domain R.ref z).mp
    have hr := ((R.motion hom trans normal nonhard q q₀ a ha).domain R.ref z).mpr hz
    change domainKey hom normal nonhard q₀ trans B R.ref (a.forward R.ref z)
    rw [hkey]
    exact hr
  have hx' := dom x hx
  have hy' := dom y hy
  obtain ⟨E,hAdj,_,hread⟩ := participating_rank B hom normal nonhard trans q R.ref x hx'
  have heq : E = R.lower := by
    apply lower_unique hAdj
    rw [R.kernel hom]
    exact R.adjacent
  refine ⟨k,q,hx',hy',?_,rfl⟩
  intro he
  exact hE (heq ▸ (hread q x y hx' hy').mp he)

end Selection
section Native
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

noncomputable def cutRep (k : CutIndex.Kind A) : CutIndex A :=
  Classical.choose (Quotient.mk_surjective k)

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem cutRep_kind (k : CutIndex.Kind A) : (cutRep k).kind = k :=
  Classical.choose_spec (Quotient.mk_surjective k)

noncomputable def cutBase (k : CutIndex.Kind A) : (cutRep k).Point :=
  Classical.choice (cutRep k).nonempty

/-- Select all actual ordered components at every actual parent kind,
    including the genuine root. -/
noncomputable def allHierarchy : Hierarchy hom normal nonhard where
  RootType := ComponentType hom normal nonhard (⟨()⟩ : ULift.{v} Unit) (root_trans A)
  rootBase := ⟨()⟩
  rootRanks := componentRank hom normal nonhard ⟨()⟩ (root_trans A)
  rootDistinct := component_distinct hom normal nonhard ⟨()⟩ (root_trans A)
  rep := cutRep
  repKind := cutRep_kind
  ProperType := fun k => ComponentType hom normal nonhard (cutBase k) (parentTrans (cutRep k) hom)
  properBase := cutBase
  properRanks := fun k => componentRank hom normal nonhard (cutBase k) (parentTrans (cutRep k) hom)
  properDistinct := fun k => component_distinct hom normal nonhard (cutBase k) (parentTrans (cutRep k) hom)

theorem all_root_finite : Finite (allHierarchy hom normal nonhard).RootType :=
  component_finite hom normal nonhard (⟨()⟩ : ULift.{v} Unit) (root_trans A)

theorem all_proper_finite (k : CutIndex.Kind A) : Finite ((allHierarchy hom normal nonhard).ProperType k) :=
  component_finite hom normal nonhard (cutBase k) (parentTrans (cutRep k) hom)

theorem all_rank_finite : Finite (allHierarchy hom normal nonhard).Rank :=
  HierarchicalCopiedAge.rank_finite (allHierarchy hom normal nonhard)
    (all_root_finite hom normal nonhard) (all_proper_finite hom normal nonhard)

/-- Every realized acyclic fine self edge is selected by the actual finite
    hierarchy, with no external rank coverage premise. -/
theorem all_coverage (s : S) (x y : X s)
    (ha : ¬ Returns (fun a b : X s => A.colour s s a b = A.colour s s x y)) :
    ∃ k, (allHierarchy hom normal nonhard).Strict k x y := by
  obtain ⟨B,e,hF,hE⟩ := acyclic_rank hom nonhard x y ha
  subst s
  by_cases hp : Proper B.upper
  · let k := (B.parentIndex hp).kind
    let R := B.select (cutRep k) hp (full_edge_transitive hom)
      (StandardNonhard.obstructionFree nonhard hom) (cutRep_kind k).symm (cutBase k)
    obtain ⟨r,hr⟩ := component_covers hom normal nonhard (cutBase k) (parentTrans (cutRep k) hom) R x y hF hE
    exact ⟨Sum.inr ⟨k,r⟩,hr⟩
  · have hall (a b : X B.ref) : B.upper.r a b := by
      by_contra hn
      exact hp ⟨a,b,hn⟩
    let R := B.selectRoot hall
    obtain ⟨r,hr⟩ := component_covers hom normal nonhard ⟨()⟩ (root_trans A) R x y hF hE
    exact ⟨Sum.inl r,hr⟩

open AgeExtensionSchedule HierarchicalCopiedAge
open SafeBandProjectedAge (Scheme Copy copyLanguage copy_finite projected_finite)

/-- The selected hierarchy removes the coverage hypothesis from recurrence
    for every exact projected age. -/
theorem all_recurrent {n : (allHierarchy hom normal nonhard).Rank → Nat} (P : Scheme S n)
    (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge (allHierarchy hom normal nonhard) P M) :
    ∀ c (p : M.palette.Colour c c), (∃ x y : M.Point c, M.colour c c x y = p) →
      Returns (fun x y : M.Point c => M.colour c c x y = p) :=
  HierarchicalSelfRecurrence.all_self_returns (allHierarchy hom normal nonhard) P M ha
    (all_coverage hom normal nonhard)

/-- For any band scheme on the full hierarchy, the actual homogeneous
    limit is nonhard and all its realized self colours are recurrent. -/
theorem all_limit_reducible_recurrent {n : (allHierarchy hom normal nonhard).Rank → Nat} (P : Scheme S n) :
    letI : Finite (Copy P) := copy_finite P
    ∃ B : Model.{0,v,0} (copyLanguage P A),
      Countable (Sigma B.Point) ∧ B.FiniteExtension ∧
      (∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms B.palette J) ∧
      ExactAge (allHierarchy hom normal nonhard) P B ∧
      (letI : ∀ c d, Finite (B.palette.Colour c d) := fun c d => projected_finite c.1 d.1
       PolyTimeReducible (StandardNetwork.encoding B.palette) (StandardNetwork.encoding A)
        (StandardNetwork.problem B.palette) (StandardNetwork.problem A) ∧
       ¬ NPHard (StandardNetwork.encoding B.palette) (StandardNetwork.problem B.palette)) ∧
      (∀ c (p : B.palette.Colour c c), (∃ x y : B.Point c, B.colour c c x y = p) →
        Returns (fun x y : B.Point c => B.colour c c x y = p)) := by
  let : Finite (Copy P) := copy_finite P
  obtain ⟨B,hcount,hext,hhom,ha,hred,hno⟩ := HierarchicalListReduction.limit_reducible
    (allHierarchy hom normal nonhard) P (all_root_finite hom normal nonhard) (all_proper_finite hom normal nonhard)
  exact ⟨B,hcount,hext,hhom,ha,⟨hred,hno⟩,all_recurrent hom normal nonhard P B ha⟩

end Native
end NspFormalization.HierarchicalRankCoverage
