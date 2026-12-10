import NspFormalization.ProjectedProductFixer

set_option maxHeartbeats 160000

namespace NspFormalization.ProjectedCanonicalStabilizer
open OrbitAvoidance FineEdgeAlgebraicSupport
universe g u w v z
noncomputable section

section Family
variable {G : Type g} [Group G] {J : Type u} {Y : J → Type w}
variable (T : (j : J) → Action G (Y j)) (H : Subgroup G)

abbrev Fibre (j : J) := AlgValues (T j) H

def familyHom : H →* (∀ j, Equiv.Perm (Fibre T H j)) where
  toFun a j := algHom (T j) H a
  map_one' := funext (fun j => (algHom (T j) H).map_one)
  map_mul' a b := funext (fun j => (algHom (T j) H).map_mul a b)

/-- The kernel fixes the original values, in each indexed action. -/
theorem family_kernel_iff (a : H) : a ∈ (familyHom T H).ker ↔
    ∀ j (y : Fibre T H j), (T j).act a.val y.val = y.val := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h j y
    exact congrArg (fun f : (∀ j, Equiv.Perm (Fibre T H j)) => (f j y).val) h
  · intro h
    funext j
    apply Equiv.ext
    intro y
    exact Subtype.ext (h j y)

variable [Finite J]
variable (hb : ∀ j, Finite (Fibre T H j) ∧ Nat.card (Fibre T H j) ≤ 2)
include hb

theorem family_support_finite : Finite (Sigma (Fibre T H)) := by
  let (j : J) : Finite (Fibre T H j) := (hb j).1
  infer_instance

/-- Every indexed fibre contributes either the trivial group or a group of order two. -/
theorem family_target_power :
    ∃ n : Nat, Nat.card (∀ j, Equiv.Perm (Fibre T H j)) = 2 ^ n := by
  classical
  let : Fintype J := Fintype.ofFinite _
  let (j : J) : Finite (Fibre T H j) := (hb j).1
  let e (j : J) : Nat := if Nat.card (Fibre T H j) = 2 then 1 else 0
  have hcard (j : J) : Nat.card (Equiv.Perm (Fibre T H j)) = 2 ^ e j := by
    rw [Nat.card_perm]
    have hle := (hb j).2
    by_cases h : Nat.card (Fibre T H j) = 2
    · simp [e,h]
    · have h' : Nat.card (Fibre T H j) = 0 ∨ Nat.card (Fibre T H j) = 1 := by omega
      rcases h' with h' | h' <;> simp [e,h']
  refine ⟨∑ j, e j,?_⟩
  rw [Nat.card_pi]
  calc
    _ = ∏ j, 2 ^ e j := Finset.prod_congr rfl (fun j _ => hcard j)
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

theorem family_image_power : ∃ n : Nat, Nat.card (familyHom T H).range = 2 ^ n := by
  obtain ⟨m,hm⟩ := family_target_power T H hb
  have hd := Subgroup.card_subgroup_dvd_card (familyHom T H).range
  rw [hm] at hd
  obtain ⟨n,_,hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨n,hn⟩

theorem family_kernel_index_power : ∃ n : Nat, (familyHom T H).ker.index = 2 ^ n := by
  rw [Subgroup.index_ker]
  exact family_image_power T H hb

/-- The odd part of any finite relative index is entirely inside the pointwise fixer. -/
theorem relative_index_family_factor (K : Subgroup G) :
    ∃ n : Nat, K.relIndex H = 2 ^ n * (K.subgroupOf H).relIndex (familyHom T H).ker := by
  let f := familyHom T H
  let K0 := K.subgroupOf H
  have he : K0.relIndex ⊤ = K.relIndex H := by
    simpa only [K0,Subgroup.subgroupOf_self] using
      (Subgroup.relIndex_subgroupOf (H := K) (K := H) (L := H) le_rfl)
  have fac := FineOrbitIndex.relIndex_factor f K0 ⊤ le_top
  rw [he,Subgroup.map_top,top_inf_eq] at fac
  have hle : K0.map f ≤ f.range := by
    rw [MonoidHom.range_eq_map]
    exact Subgroup.map_mono le_top
  have hc := Subgroup.relIndex_mul_card (K0.map f) f.range
  rw [inf_of_le_left hle] at hc
  obtain ⟨m,hm⟩ := family_image_power T H hb
  change Nat.card f.range = 2 ^ m at hm
  rw [hm] at hc
  have hd : (K0.map f).relIndex f.range ∣ 2 ^ m := ⟨_,hc.symm⟩
  obtain ⟨n,_,hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨n,fac.trans (congrArg (fun z => z * K0.relIndex f.ker) hn)⟩

end Family

section Refinement
variable {G : Type g} [Group G] {J : Type u} {Y : J → Type w}
variable (T : (j : J) → Action G (Y j)) {K H : Subgroup G}
variable (hKH : K ≤ H) (hf : K.relIndex H ≠ 0)
include hf

/-- Finite-index refinements preserve the full algebraic support, literally
    in each indexed fibre. -/
def refinementEquiv (j : J) : Fibre T K j ≃ Fibre T H j :=
  algEquiv (T j) hKH hf

@[simp] theorem refinementEquiv_val (j : J) (y : Fibre T K j) :
    (refinementEquiv T hKH hf j y).val = y.val := rfl

/-- An element of the smaller subgroup fixes its support iff it fixes the
    support of the larger one. -/
theorem refinement_kernel_iff (a : K) : a ∈ (familyHom T K).ker ↔
    (⟨a.val,hKH a.property⟩ : H) ∈ (familyHom T H).ker := by
  rw [family_kernel_iff, family_kernel_iff]
  constructor
  · intro h j y
    exact h j ((refinementEquiv T hKH hf j).symm y)
  · intro h j y
    exact h j (refinementEquiv T hKH hf j y)

end Refinement

section Actual
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge ProjectedOwnerReadout ProjectedMixedAlgebraicity
open ProjectedSupportComparisonWitness ProjectedSupportDescent ProjectedSupportProduct
open SafeBandCorrespondence SiteCyclicDiagram NativeSiteRecurrence
open CutGeometry TopCuts CoordinateForest OrbitalRecurrenceTransfer
open FineOrbitIndex ProjectedCanonicalSupport ProjectedProductFixer
open SafeBandProjectedAge (Scheme Copy copyLanguage copy_finite projected_finite)
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J}
variable {normal : ∀ J : S → Type v, TriangleNormal A J}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)
variable {I : Type z} {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles H P (c i) (e i)))

/-- The indexed actions are the literal independent-factor owner actions. -/
abbrev ownerFamily (j : I × CutIndex A) := factorOwnerAction H P M ha (I := I) j.1 j.2

variable (E : Setoid (ProductSites H P M ref))
variable (hE : FineTableAffineFibres.Invariant (productSiteAction H P M ref).act E)
variable (x : ProductSites H P M ref)

abbrev imaginarySubgroup := classSubgroup (productSiteAction H P M ref) E hE x

/-- The actual imaginary stabilizer acts on its full algebraic owner support. -/
abbrev actualHom := familyHom (ownerFamily H P M ha (I := I)) (imaginarySubgroup H P M ref E hE x)

/-- All original owner values are fixed pointwise by exactly this kernel. -/
theorem actual_kernel_iff (a : imaginarySubgroup H P M ref E hE x) :
    a ∈ (actualHom H P M ha ref E hE x).ker ↔
    ∀ j (y : AlgebraicFibre H P M ha ref E hE x j),
      (factorOwnerAction H P M ha (I := I) j.1 j.2).act a.val y.val = y.val :=
  family_kernel_iff _ _ a

variable [Finite I]
variable (hb : ∀ j, Finite (AlgebraicFibre H P M ha ref E hE x j) ∧
  Nat.card (AlgebraicFibre H P M ha ref E hE x j) ≤ 2)
include hb

theorem actual_support_finite : Finite (Sigma (AlgebraicFibre H P M ha ref E hE x)) := by
  let : Finite (CutIndex A) := CutIndex.finite
  exact family_support_finite _ _ hb

theorem actual_kernel_index_power : ∃ n : Nat, (actualHom H P M ha ref E hE x).ker.index = 2 ^ n := by
  let : Finite (CutIndex A) := CutIndex.finite
  exact family_kernel_index_power _ _ hb

theorem actual_relative_factor (K : Subgroup (I → Relabelling M.palette)) :
    ∃ n : Nat, K.relIndex (imaginarySubgroup H P M ref E hE x) =
      2 ^ n * (K.subgroupOf (imaginarySubgroup H P M ref E hE x)).relIndex
        (actualHom H P M ha ref E hE x).ker := by
  let : Finite (CutIndex A) := CutIndex.finite
  exact relative_index_family_factor _ _ hb K

end Actual


set_option maxHeartbeats 600000

section Full
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge ProjectedOwnerReadout ProjectedMixedAlgebraicity
open ProjectedSupportComparisonWitness ProjectedSupportDescent ProjectedSupportProduct
open SafeBandCorrespondence SiteCyclicDiagram NativeSiteRecurrence
open CutGeometry TopCuts CoordinateForest OrbitalRecurrenceTransfer
open FineOrbitIndex ProjectedCanonicalSupport ProjectedProductFixer HierarchicalRankCoverage ProjectedSupportClosure
open SafeBandProjectedAge (Scheme Copy copyLanguage copy_finite projected_finite)
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J}
variable {normal : ∀ J : S → Type v, TriangleNormal A J}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable {n : (allHierarchy hom normal nonhard).Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge (allHierarchy hom normal nonhard) P M)
variable {I : Type z} {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles (allHierarchy hom normal nonhard) P (c i) (e i)))
local notation "H'" => allHierarchy hom normal nonhard
variable [DecidableEq I]

/-- No additional algebraicity bound is assumed for actual distinct-copy
    sites of the full hierarchy: it follows from the saturated-read theorem. -/
theorem full_owner_bounds (E : Setoid (ProductSites H' P M ref))
    (hE : FineTableAffineFibres.Invariant (productSiteAction H' P M ref).act E)
    (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (p : (i : I) → ProjectedComparisonMasks.Site H' P (c i) (e i))
    (hp : ∀ i, SiteCyclicDiagram.Read M.palette (ref i) (ref i) false true = (p i).label)
    (hne : ∀ i, c i ≠ e i) (x : ProductSites H' P M ref) (j : I × CutIndex A) :
    Finite (AlgebraicFibre H' P M ha ref E hE x j) ∧
      Nat.card (AlgebraicFibre H' P M ha ref E hE x j) ≤ 2 := by
  obtain ⟨r,hs,hc⟩ := full_generator_closure P M ha ref E homM hE j.1 (p j.1) (hp j.1) (hne j.1)
  exact algebraic_bound H' P M ha ref E hE j.1 r hs
    (all_root_finite hom normal nonhard) (all_proper_finite hom normal nonhard) homM x j.2

variable [Finite I]

/-- The actual pointwise owner stabilizer has 2-power index for visible
    distinct-copy factors of the full hierarchy. -/
theorem full_kernel_index_power (E : Setoid (ProductSites H' P M ref))
    (hE : FineTableAffineFibres.Invariant (productSiteAction H' P M ref).act E)
    (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (p : (i : I) → ProjectedComparisonMasks.Site H' P (c i) (e i))
    (hp : ∀ i, SiteCyclicDiagram.Read M.palette (ref i) (ref i) false true = (p i).label)
    (hne : ∀ i, c i ≠ e i) (x : ProductSites H' P M ref) :
    ∃ n : Nat, (actualHom H' P M ha ref E hE x).ker.index = 2 ^ n :=
  actual_kernel_index_power H' P M ha ref E hE x (full_owner_bounds P M ha ref E hE homM p hp hne x)

end Full
end
end NspFormalization.ProjectedCanonicalStabilizer

