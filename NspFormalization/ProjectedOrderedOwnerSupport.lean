import NspFormalization.ProjectedOwnerOnlySupport
import NspFormalization.ProjectedParentInjection

set_option maxHeartbeats 1500000

namespace NspFormalization.ProjectedOrderedOwnerSupport

open ActualCutForest CoordinateForest OrbitAvoidance BinaryExtraction CutGeometry
open AgeExtensionSchedule HierarchicalProjectionReadout HierarchicalCopiedAge
open ProjectedOwnerReadout ProjectedMixedAlgebraicity ProjectedSupportDescent
open ProjectedSupportOwnerAncestry ProjectedCanonicalSupport ProjectedOwnerOnlySupport
open ProjectedProductFixer ProjectedSupportProduct ProjectedPacketRefinement
open SiteCyclicDiagram DirectedWalks TransversalRecurrence Cslib.Complexity
open SafeBandProjectedAge (Scheme Copy copyLanguage copy_finite projected_finite)
open CoordinateCharts

universe v z
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)

/-- A single actual coordinate family across all original cut indices and
    participating copied sorts. -/
abbrev AllCoordinates := Sigma fun d : CutIndex A => ProjectedParentInjection.Participating H P M d

variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)
variable (hroot : Finite H.RootType) (hproper : ∀ p, Finite (H.ProperType p))

noncomputable def allFamily : CoordinateCharts.Family M.palette (AllCoordinates H P M) where
  sort j := (ProjectedParentInjection.family H P M ha j.1 homM hroot hproper).sort j.2
  carrier j := (ProjectedParentInjection.family H P M ha j.1 homM hroot hproper).carrier j.2
  palette j := (ProjectedParentInjection.family H P M ha j.1 homM hroot hproper).palette j.2
  coord j := (ProjectedParentInjection.family H P M ha j.1 homM hroot hproper).coord j.2

section Injection
open CanonicalCutOperations
local instance copiedSortFinite : Finite (Copy P) := copy_finite P
local instance copiedColourFinite (c e : Copy P) : Finite (M.palette.Colour c e) :=
  projected_finite c.1 e.1

variable [∀ e, Countable (M.Point e)]
variable (hnoM : ¬ NPHard (StandardNetwork.encoding M.palette) (StandardNetwork.problem M.palette))

include hnoM in
/-- The operation is shared across different original owner indices, not
    merely across copies of one fixed index. -/
theorem all_common_injection
    (hret : ∀ c (p : M.palette.Colour c c), (∃ x y : M.Point c, M.colour c c x y = p) →
      Returns (fun x y : M.Point c => M.colour c c x y = p)) :
    ∃ f : Operation M.Point 2, ListPreserving M.palette f ∧ Canonical M.palette f ∧
      ∀ j : AllCoordinates H P M, Function.Injective (((allFamily H P M ha homM hroot hproper).coord j).induced f ()) := by
  classical
  let ht := full_edge_transitive homM
  let F := allFamily H P M ha homM hroot hproper
  let : Finite (CutIndex A) := CutIndex.finite
  let : ∀ d : CutIndex A, Finite (ProjectedParentInjection.Participating H P M d) :=
    fun _ => Finite.of_injective Subtype.val Subtype.val_injective
  let : Finite (AllCoordinates H P M) := inferInstance
  let : Fintype (AllCoordinates H P M) := Fintype.ofFinite _
  let : ∀ j, Finite ((F.palette j).Colour () ()) := fun j =>
    finite_colours (ProjectedParentInjection.cut H P M ha j.1 j.2 homM hroot hproper) ht
  have hn (j : AllCoordinates H P M) : ∃ a b : F.carrier j, a ≠ b := by
    obtain ⟨a,b,hab⟩ := (ProjectedParentInjection.cut H P M ha j.1 j.2 homM hroot hproper).proper
    exact ⟨Quotient.mk _ a,Quotient.mk _ b,fun h => hab (Quotient.exact h)⟩
  let hfree := StandardNonhard.obstructionFree hnoM homM
  have hs (j : AllCoordinates H P M) : Coordinate.NoFiniteSections (F.palette j) :=
    noFiniteSections (ProjectedParentInjection.cut H P M ha j.1 j.2 homM hroot hproper) ht hfree
      (BinarySections.pointAlign_of_homogeneous homM j.2.val)
  rcases F.recurrent_common_or_obstruction homM (Finset.univ.toList)
      (fun j _ => hn j) (fun j _ => hs j)
      (fun j _ => ProjectedParentInjection.recurrent H P M ha j.1 j.2 homM hroot hproper
        (fun a b _ => hret _ _ ⟨a,b,rfl⟩)) with h | h
  · obtain ⟨f,hf,hcan,hi⟩ := h
    exact ⟨f,hf,hcan,fun j => hi j (by simp)⟩
  · exact (hfree.noNAE h).elim

end Injection

/-- Injection read on the actual owner images of each copied sort. -/
def OwnerInjective (f : Operation M.Point 2) : Prop :=
  ∀ (d : CutIndex A) (c : Copy P) (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1))
    (x y u v : M.Point c),
    copyOwner H P M ha d c hc (f c (two x y)) = copyOwner H P M ha d c hc (f c (two u v)) →
    copyOwner H P M ha d c hc x = copyOwner H P M ha d c hc u ∧
    copyOwner H P M ha d c hc y = copyOwner H P M ha d c hc v

theorem ownerInjective_of_all {f : Operation M.Point 2} (hf : ListPreserving M.palette f)
    (hi : ∀ j : AllCoordinates H P M, Function.Injective (((allFamily H P M ha homM hroot hproper).coord j).induced f ())) :
    OwnerInjective H P M ha f := by
  intro d c hc x y u v he
  let j : AllCoordinates H P M := ⟨d,⟨c,hc,⟨x⟩⟩⟩
  let Q := (allFamily H P M ha homM hroot hproper).coord j
  let E := ProjectedParentInjection.embed H P M ha d j.2 homM hroot hproper
  have hE (a : M.Point c) : E (Q.value a) = copyOwner H P M ha d c hc a := rfl
  have hinj := ProjectedParentInjection.embed_injective H P M ha d j.2 homM hroot hproper
  have he' : Q.value (f c (two x y)) = Q.value (f c (two u v)) :=
    hinj ((hE _).trans (he.trans (hE _).symm))
  have hq : Q.induced f () (two (Q.value x) (Q.value y)) = Q.induced f () (two (Q.value u) (Q.value v)) :=
    (Q.induced_two hf x y).trans (he'.trans (Q.induced_two hf u v).symm)
  have h := hi j hq
  have h0 : Q.value x = Q.value u := by simpa using congrFun h 0
  have h1 : Q.value y = Q.value v := by simpa using congrFun h 1
  exact ⟨(hE x).symm.trans ((congrArg E h0).trans (hE u)),
    (hE y).symm.trans ((congrArg E h1).trans (hE v))⟩


section ReadOperations
variable (f : Operation M.Point 2)
variable {d e : CutIndex A}

/-- Cross-copy equality of actual owner values is preserved by the same
    ambient list polymorphism. -/
theorem copyOwner_preserved (hf : ListPreserving M.palette f)
    (d : CutIndex A) (c e : Copy P)
    (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1))
    (he : Nonempty (SafeParentChart.ParentMap d.invariant e.1))
    (x y : M.Point c) (u v : M.Point e)
    (h0 : copyOwner H P M ha d c hc x = copyOwner H P M ha d e he u)
    (h1 : copyOwner H P M ha d c hc y = copyOwner H P M ha d e he v) :
    copyOwner H P M ha d c hc (f c (two x y)) = copyOwner H P M ha d e he (f e (two u v)) := by
  apply (owner_eq H P M ha d _ _).mpr
  have h0' := (owner_eq H P M ha d (⟨⟨c,x⟩,hc⟩ : Part H P M d) ⟨⟨e,u⟩,he⟩).mp h0
  have h1' := (owner_eq H P M ha d (⟨⟨c,y⟩,hc⟩ : Part H P M d) ⟨⟨e,v⟩,he⟩).mp h1
  obtain ⟨i,hi⟩ := hf (⟨c,two x y⟩,⟨e,two u v⟩)
  change M.colour c e (f c (two x y)) (f e (two u v)) = M.colour c e (two x y i) (two u v i) at hi
  unfold ProjectedOwnerReadout.Read at *
  rw [hi]
  rcases fin2_cases i with rfl | rfl
  · simpa using h0'
  · simpa using h1'

/-- The descended binary operation is partial only in its domain: its two
    arguments must admit representatives in a common copied sort. -/
def Combines (d : CutIndex A) (a b z : Owner H P M ha d) : Prop :=
  ∃ (c : Copy P) (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1))
    (x y : M.Point c),
    copyOwner H P M ha d c hc x = a ∧
    copyOwner H P M ha d c hc y = b ∧
    copyOwner H P M ha d c hc (f c (two x y)) = z

theorem combines_unique (hf : ListPreserving M.palette f)
    {a b z w : Owner H P M ha d}
    (h : Combines H P M ha f d a b z) (h' : Combines H P M ha f d a b w) : z = w := by
  obtain ⟨c,hc,x,y,hx,hy,hz⟩ := h
  obtain ⟨e,he,u,v,hu,hv,hw⟩ := h'
  exact hz.symm.trans ((copyOwner_preserved H P M ha f hf d c e hc he x y u v
    (hx.trans hu.symm) (hy.trans hv.symm)).trans hw)

include homM in
theorem combines_cancel (hf : ListPreserving M.palette f) (hi : OwnerInjective H P M ha f)
    {a b a' b' z : Owner H P M ha d}
    (h : Combines H P M ha f d a b z) (h' : Combines H P M ha f d a' b' z) :
    a = a' ∧ b = b' := by
  obtain ⟨c,hc,x,y,hx,hy,hz⟩ := h
  obtain ⟨e,he,u,v,hu,hv,hw⟩ := h'
  have hr := copy_images H P M ha d c e hc he homM _ _ (hz.trans hw.symm)
  obtain ⟨u',hu'⟩ : copyOwner H P M ha d e he u ∈ Set.range (copyOwner H P M ha d c hc) := by
    rw [hr]; exact ⟨u,rfl⟩
  obtain ⟨v',hv'⟩ : copyOwner H P M ha d e he v ∈ Set.range (copyOwner H P M ha d c hc) := by
    rw [hr]; exact ⟨v,rfl⟩
  have hout := copyOwner_preserved H P M ha f hf d c e hc he u' v' u v hu' hv'
  have heq := hi d c hc x y u' v' (hz.trans (hw.symm.trans hout.symm))
  exact ⟨hx.symm.trans (heq.1.trans (hu'.trans hu)),hy.symm.trans (heq.2.trans (hv'.trans hv))⟩

/-- Descending to an ancestor and performing the operation commute on
    every genuinely represented pair. -/
theorem combines_ancestor (k : CutIndex.Map d e) {a b z : Owner H P M ha d}
    (h : Combines H P M ha f d a b z) :
    Combines H P M ha f e (ownerAncestor H P M ha k a)
      (ownerAncestor H P M ha k b) (ownerAncestor H P M ha k z) := by
  obtain ⟨c,hc,x,y,rfl,rfl,rfl⟩ := h
  let he : Nonempty (SafeParentChart.ParentMap e.invariant c.1) := ⟨k.comp hc.some⟩
  exact ⟨c,he,x,y,rfl,rfl,rfl⟩

include homM in
/-- Matching mutually determining outputs matches the inputs up to the
    same actual ancestor maps. -/
theorem combines_determines (hf : ListPreserving M.palette f) (hi : OwnerInjective H P M ha f)
    {a b z : Owner H P M ha d} {a' b' z' : Owner H P M ha e}
    (h : Combines H P M ha f d a b z) (h' : Combines H P M ha f e a' b' z')
    (hd : Determines H P M ha (.inr ⟨d,z⟩) (.inr ⟨e,z'⟩)) :
    Determines H P M ha (.inr ⟨d,a⟩) (.inr ⟨e,a'⟩) ∧
    Determines H P M ha (.inr ⟨d,b⟩) (.inr ⟨e,b'⟩) := by
  obtain ⟨k,hk⟩ := determines_ancestor H P M ha homM hd
  have hh := combines_ancestor H P M ha f k h
  rw [hk] at hh
  have he := combines_cancel H P M ha homM f hf hi hh h'
  exact ⟨he.1 ▸ ancestor_determines H P M ha k a,he.2 ▸ ancestor_determines H P M ha k b⟩

end ReadOperations

section SiteOperations
open ProjectedSupportComparisonWitness
variable {I : Type z} {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles H P (c i) (e i)))
variable (f : Operation M.Point 2) (hf : ListPreserving M.palette f)
variable (i : I)
local notation "σ" => roles H P (c i) (e i)
local notation "D" => Sites H P M ref i

/-- Coordinatewise application stays on the actual two-role orbit. -/
def siteCombine (x y : D) : D :=
  ⟨fun j => f (σ j) (two (x.val j) (y.val j)),by
    intro j k
    obtain ⟨t,ht⟩ := hf (⟨σ j,two (x.val j) (y.val j)⟩,⟨σ k,two (x.val k) (y.val k)⟩)
    change M.colour (σ j) (σ k) (f (σ j) (two (x.val j) (y.val j))) (f (σ k) (two (x.val k) (y.val k))) =
      M.colour (σ j) (σ k) (two (x.val j) (y.val j) t) (two (x.val k) (y.val k) t) at ht
    rcases fin2_cases t with rfl | rfl
    · simp only [two_zero] at ht
      exact ht.trans (x.property j k)
    · simp only [two_one] at ht
      exact ht.trans (y.property j k)⟩

variable (r : Reads H P (roles H P (c i) (e i)))

theorem generator_mem_owner (x : D) (j : Bool) (d : CutIndex A)
    (hd : Nonempty (SafeParentChart.ParentMap d.invariant (σ j).1))
    (hj : generatorSlot H P (r j) = .owner d hd) :
    (Sum.inr ⟨d,copyOwner H P M ha d (σ j) hd (x.val j)⟩ : Entry H P M ha) ∈
      generatorEntries H P M ha ref i r x j := by
  simp [generatorEntries,hj,entries]

theorem generator_combines (x y : D) (j : Bool) (d : CutIndex A)
    (hd : Nonempty (SafeParentChart.ParentMap d.invariant (σ j).1)) :
    Combines H P M ha f d (copyOwner H P M ha d (σ j) hd (x.val j))
      (copyOwner H P M ha d (σ j) hd (y.val j))
      (copyOwner H P M ha d (σ j) hd ((siteCombine H P M ref f hf i x y).val j)) :=
  ⟨σ j,hd,x.val j,y.val j,rfl,rfl,rfl⟩

include homM in
/-- A fixed first site distinguishes the irredundant generator positions,
    even if two different original cuts have mutually determining values. -/
theorem ordered_same (hi : OwnerInjective H P M ha f)
    (hr : ∀ j, r j ≠ .real)
    (hir : ∀ x : D, Irredundant H P M ha ref i r x)
    (s x y : D)
    (hc : ∀ t, Covered H P M ha (generatorFrame H P M ha ref i r (siteCombine H P M ref f hf i s x)) t ↔
      Covered H P M ha (generatorFrame H P M ha ref i r (siteCombine H P M ref f hf i s y)) t) :
    same H P M ha r x.val y.val := by
  intro j
  cases hj : r j with
  | omitted => simp [agrees]
  | real => exact (hr j hj).elim
  | owner d hd =>
    let sx := siteCombine H P M ref f hf i s x
    let sy := siteCombine H P M ref f hf i s y
    have hg : generatorSlot H P (r j) = .owner d hd := by rw [hj]; rfl
    let a : Entry H P M ha := .inr ⟨d,copyOwner H P M ha d (σ j) hd (sx.val j)⟩
    have ha' : a ∈ generatorEntries H P M ha ref i r sx j :=
      generator_mem_owner H P M ha ref i r sx j d hd hg
    obtain ⟨b,⟨hb,hba,hab⟩,_⟩ := generator_match H P M ha ref i r sy sx (hir sy) (hir sx)
      (fun t => (hc t).symm) a (generator_mem_frame H P M ha ref i r sx j a ha')
    obtain ⟨k,hk⟩ := (mem_generatorFrame H P M ha ref i r sy b).mp hb
    obtain ⟨d',hd',hg',hb'⟩ := generator_entry_owner H P M ha (r k) (sy.val k) b hk
    have haCombine := generator_combines H P M ha ref f hf i s x j d hd
    have hbCombine := generator_combines H P M ha ref f hf i s y k d' hd'
    change Determines H P M ha (.inr ⟨d,copyOwner H P M ha d (σ j) hd (sx.val j)⟩) b at hab
    rw [hb'] at hab
    have hin := combines_determines H P M ha homM f hf hi haCombine hbCombine hab
    have hs0 := generator_mem_owner H P M ha ref i r s j d hd hg
    have hs1 := generator_mem_owner H P M ha ref i r s k d' hd' hg'
    have hkj : k = j := by
      by_contra hn
      exact hir s k j hn _ hs0 _ hs1 hin.1
    have hy1 := generator_mem_owner H P M ha ref i r y k d' hd' hg'
    subst k
    have hy0 := generator_mem_owner H P M ha ref i r y j d hd hg
    have he := generator_unique H P M ha ref i r y j _ _ hy1 hy0
    have hdet : Determines H P M ha
        (.inr ⟨d,copyOwner H P M ha d (σ j) hd (x.val j)⟩)
        (.inr ⟨d,copyOwner H P M ha d (σ j) hd (y.val j)⟩) := he ▸ hin.2
    simp only [agrees]
    exact determined_unique H P M ha _ d _ _ (fun _ h => h) hdet

end SiteOperations

section Product
open ProjectedSupportComparisonWitness
variable {I : Type z} [Finite I] [DecidableEq I] {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles H P (c i) (e i)))
variable (E : Setoid (ProductSites H P M ref))
variable (f : Operation M.Point 2) (hf : ListPreserving M.palette f)
variable (r : ∀ i, Reads H P (roles H P (c i) (e i)))

def productCombine (x y : ProductSites H P M ref) : ProductSites H P M ref :=
  fun i => siteCombine H P M ref f hf i (x i) (y i)

include homM in
/-- Exact ordered kernel from saturated irredundant owner readouts and
    preservation by the common actual injection. -/
theorem ordered_kernel (hi : OwnerInjective H P M ha f)
    (hr : ∀ i j, r i j ≠ .real)
    (hir : ∀ i x, Irredundant H P M ha ref i (r i) x)
    (hs : ∀ i b u w, same H P M ha (r i) u.val w.val → (slice E i b).r u w)
    (hc : ∀ i a b, E.r a b → ∀ t,
      Covered H P M ha (generatorFrame H P M ha ref i (r i) (b i)) t →
      Covered H P M ha (generatorFrame H P M ha ref i (r i) (a i)) t)
    (hp : ∀ a b x y, E.r a b → E.r x y →
      E.r (productCombine H P M ref f hf a x) (productCombine H P M ref f hf b y))
    (x y : ProductSites H P M ref) :
    E.r x y ↔ ∀ i, same H P M ha (r i) (x i).val (y i).val := by
  constructor
  · intro h i
    have hxy := hp x x x y (E.refl x) h
    exact ordered_same H P M ha homM ref f hf i (r i) hi (hr i) (hir i) (x i) (x i) (y i)
      (fun t => equivalent_coverage H P M ha ref E r hc _ _ hxy i t)
  · exact owner_kernel_subset H P M ha ref E r hs x y

end Product

section Full
open HierarchicalRankCoverage ProjectedSupportComparisonWitness NativeInactiveSites NativeBottomFamily
variable {n' : (allHierarchy hom normal nonhard).Rank → Nat} (P' : Scheme S n')
variable (M' : Model.{0,v,0} (copyLanguage P' A))
variable (ha' : ExactAge (allHierarchy hom normal nonhard) P' M')
local notation "H'" => allHierarchy hom normal nonhard
local instance copiedSortFinite' : Finite (Copy P') := copy_finite P'
local instance copiedColourFinite' (c e : Copy P') : Finite (M'.palette.Colour c e) :=
  projected_finite c.1 e.1

/-- On the full selected hierarchy the actual recurrence premise for
    common owner injection is a theorem. -/
theorem full_common_owner_injection [∀ e, Countable (M'.Point e)]
    (homM' : ∀ J : Copy P' → Type v, ExtendsFiniteIsomorphisms M'.palette J)
    (hnoM' : ¬ NPHard (StandardNetwork.encoding M'.palette) (StandardNetwork.problem M'.palette)) :
    ∃ f : Operation M'.Point 2, ListPreserving M'.palette f ∧ Canonical M'.palette f ∧
      OwnerInjective H' P' M' ha' f := by
  obtain ⟨f,hf,hcan,hi⟩ := all_common_injection H' P' M' ha' homM'
    (all_root_finite hom normal nonhard) (all_proper_finite hom normal nonhard) hnoM'
    (all_recurrent hom normal nonhard P' M' ha')
  exact ⟨f,hf,hcan,ownerInjective_of_all H' P' M' ha' homM'
    (all_root_finite hom normal nonhard) (all_proper_finite hom normal nonhard) hf hi⟩

variable {I : Type z} [Finite I] [DecidableEq I] {c' e' : I → Copy P'}
variable (ref' : (i : I) → Site M'.Point (roles (allHierarchy hom normal nonhard) P' (c' i) (e' i)))

/-- The actual ordered ancestor kernel on products of inactive visible
    distinct-copy sites, for an equivalence pulled back from bottom sites
    and preserved by the common owner-injective operation. -/
theorem full_ordered_owner_kernel
    (E' : Setoid (ProductSites H' P' M' ref'))
    (homM' : ∀ J : Copy P' → Type v, ExtendsFiniteIsomorphisms M'.palette J)
    (hE' : FineTableAffineFibres.Invariant (productSiteAction H' P' M' ref').act E')
    (p : ∀ i, ProjectedComparisonMasks.Site H' P' (c' i) (e' i))
    (hp : ∀ i, SiteCyclicDiagram.Read M'.palette (ref' i) (ref' i) false true = (p i).label)
    (hne : ∀ i, c' i ≠ e' i)
    (hinactive : ∀ i, Inactive (fun s => chooseData s hom nonhard) (A.colour (c' i).1 (e' i).1 (p i).left (p i).right))
    (hbottom : ∀ i b u w, same H' P' M' ha' (bottomReads H' P' (roles H' P' (c' i) (e' i))) u.val w.val → (slice E' i b).r u w)
    (f : Operation M'.Point 2) (hf : ListPreserving M'.palette f) (hi : OwnerInjective H' P' M' ha' f)
    (hpres : ∀ a b x y, E'.r a b → E'.r x y →
      E'.r (productCombine H' P' M' ref' f hf a x) (productCombine H' P' M' ref' f hf b y)) :
    ∃ r : ∀ i, Reads H' P' (roles H' P' (c' i) (e' i)),
      (∀ i j, r i j ≠ .real) ∧
      (∀ i x, Irredundant H' P' M' ha' ref' i (r i) x) ∧
      (∀ x y : ProductSites H' P' M' ref', E'.r x y ↔
        ∀ i, same H' P' M' ha' (r i) (x i).val (y i).val) := by
  have hex (i : I) := full_owner_only_reads P' M' ha' ref' E' homM' hE' i (p i) (hp i) (hne i)
    (hinactive i) (hbottom i)
  let r (i : I) := Classical.choose (hex i)
  have hr (i : I) := (Classical.choose_spec (hex i)).1
  have hir (i : I) := (Classical.choose_spec (hex i)).2.1
  have hs (i : I) := (Classical.choose_spec (hex i)).2.2.1
  have hc (i : I) := (Classical.choose_spec (hex i)).2.2.2
  exact ⟨r,hr,hir,ordered_kernel H' P' M' ha' homM' ref' E' f hf r hi hr hir hs hc hpres⟩

end Full

end NspFormalization.ProjectedOrderedOwnerSupport
