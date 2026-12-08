import NspFormalization.FineRootedRefinementIndex
import NspFormalization.OwnerSupportStabilizers
import NspFormalization.HierarchicalBottomAlgebraicity

namespace NspFormalization.FineEdgeAlgebraicSupport
noncomputable section
open OrbitAvoidance CoordinateForest CutGeometry BinaryExtraction ActualCutForest
open HierarchicalBracketAvoidance OwnerFrameAlgebraicity Cslib.Complexity
open OwnerSupportStabilizers
universe g u v

section Abstract
variable {G : Type g} [Group G] {Y : Type u}

def asData (H : Subgroup G) : SubgroupData G :=
  ⟨(· ∈ H),H.one_mem,H.mul_mem,H.inv_mem⟩

variable (T : Action G Y) (H : Subgroup G)

/-- The actual algebraic values of this action over H. -/
abbrev AlgValues := {y : Y // Finite (T.Orbit (asData H) y)}

theorem alg_move (a : H) (y : Y) (hy : Finite (T.Orbit (asData H) y)) :
    Finite (T.Orbit (asData H) (T.act a.val y)) := by
  let := hy
  let f (z : T.Orbit (asData H) (T.act a.val y)) : T.Orbit (asData H) y :=
    ⟨z.val,by
      obtain ⟨b,hb,he⟩ := z.property
      exact ⟨b*a.val,H.mul_mem hb a.property,(T.mul_act _ _ _).trans he⟩⟩
  exact Finite.of_injective f (fun x z h => Subtype.ext (congrArg (fun z : T.Orbit (asData H) y => z.val) h))

/-- The permutation action really is the original action restricted to
    the algebraic values, not an arbitrary permutation representation. -/
def algPerm (a : H) : Equiv.Perm (AlgValues T H) where
  toFun y := ⟨T.act a.val y.val,alg_move T H a y.val y.property⟩
  invFun y := ⟨T.act a⁻¹.val y.val,alg_move T H a⁻¹ y.val y.property⟩
  left_inv y := Subtype.ext (T.inv_act a.val y.val)
  right_inv y := Subtype.ext (T.act_inv a.val y.val)

def algHom : H →* Equiv.Perm (AlgValues T H) where
  toFun := algPerm T H
  map_one' := by
    apply Equiv.ext
    intro y
    exact Subtype.ext (T.one_act y.val)
  map_mul' a b := by
    apply Equiv.ext
    intro y
    exact Subtype.ext (T.mul_act a.val b.val y.val)

/-- A finite relative index in Mathlib gives the actual finite coset cover
    used by the orbit-avoidance API. -/
theorem finite_cover {K H : Subgroup G} (hf : K.relIndex H ≠ 0) :
    (asData H).FiniteIndexIn (asData K) := by
  classical
  let Q := H ⧸ K.subgroupOf H
  let : Finite Q := (Nat.card_ne_zero.mp hf).2
  let : Fintype Q := Fintype.ofFinite Q
  let rep (q : Q) : H := Classical.choose (QuotientGroup.mk_surjective q)
  have hrep (q : Q) : (QuotientGroup.mk (rep q) : Q) = q := Classical.choose_spec (QuotientGroup.mk_surjective q)
  refine ⟨(Finset.univ : Finset Q).toList.map (fun q => (rep q).val),?_⟩
  intro x hx
  let q : Q := QuotientGroup.mk (⟨x,hx⟩ : H)
  refine ⟨(rep q).val,List.mem_map.mpr ⟨q,by simp,rfl⟩,?_⟩
  have he : (QuotientGroup.mk (rep q) : Q) = QuotientGroup.mk (⟨x,hx⟩ : H) := hrep q
  have hk : (rep q)⁻¹ * (⟨x,hx⟩ : H) ∈ K.subgroupOf H := QuotientGroup.eq.mp he
  exact hk

theorem alg_iff_finite_index {K H : Subgroup G} (hKH : K ≤ H) (hf : K.relIndex H ≠ 0) (y : Y) :
    Finite (T.Orbit (asData K) y) ↔ Finite (T.Orbit (asData H) y) := by
  constructor
  · intro h
    by_contra hn
    exact (T.infinite_orbit_of_relative_index _ _ (finite_cover hf) y
      (not_finite_iff_infinite.mp hn)).not_finite h
  · exact orbit_finite_mono T (fun _ h => hKH h) y

/-- The actual support comparison is equality on values, including the
    case of an empty support. -/
def algEquiv {K H : Subgroup G} (hKH : K ≤ H) (hf : K.relIndex H ≠ 0) :
    AlgValues T K ≃ AlgValues T H where
  toFun y := ⟨y.val,(alg_iff_finite_index T hKH hf y.val).mp y.property⟩
  invFun y := ⟨y.val,(alg_iff_finite_index T hKH hf y.val).mpr y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Abstract

section Actual
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (normal : ∀ J : S → Type v, TriangleNormal A J)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

variable (F : Fin 2 → FramePoint A) (H : Subgroup (Relabelling A))
variable (hH : ∀ a, (FramePoint.stabilizer F).mem a → a ∈ H)

include hom nonhard in
omit [∀ s, Countable (X s)] in
/-- A frame entry, even if it is an owner rather than a real point,
    determines at most one value of any fixed above-floor cut. -/
theorem frame_map_unique (z : FramePoint A) (d : CutIndex A) (f k : Hom z.action d.action) : f = k := by
  obtain ⟨b,hb⟩ := Quotient.mk_surjective z.val
  let q := TopCuts.toCut z.cut z.invariant
  have he : f.comp q = k.comp q := real_map_unique (full_edge_transitive hom)
    (StandardNonhard.obstructionFree nonhard hom) d.cut d.invariant d.floor b _ _
  apply Hom.ext
  intro x
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  exact congrArg (fun m : Hom (sortAction A z.sort) d.action => m a) he

include hom normal nonhard hH in
/-- Every algebraic value of a fixed infinite owner cut over H is read
    from one of the original two frame entries. Uniqueness gives a
    two-element bound on the whole support, not only on individual orbits. -/
theorem alg_cut_bound (d : CutIndex A) (hd : Infinite d.Point) :
    Finite (AlgValues d.action H) ∧ Nat.card (AlgValues d.action H) ≤ 2 := by
  classical
  let Y := AlgValues d.action H
  have read (y : Y) : ∃ j : Fin 2, ∃ f : Hom (F j).action d.action, f (F j).val = y.val :=
    (HierarchicalBottomAlgebraicity.owner_frame_iff hom normal nonhard F d hd y.val).mp
      (orbit_finite_mono d.action hH y.val y.property)
  let code (y : Y) : Fin 2 := Classical.choose (read y)
  have inj : Function.Injective code := by
    intro y z he
    obtain ⟨f,hf⟩ := Classical.choose_spec (read y)
    obtain ⟨k,hk⟩ := Classical.choose_spec (read z)
    change code y = code z at he
    change f (F (code y)).val = y.val at hf
    change k (F (code z)).val = z.val at hk
    have ex : ∀ (i j : Fin 2) (f : Hom (F i).action d.action) (k : Hom (F j).action d.action),
        i = j → f (F i).val = k (F j).val := by
      intro i j f k hij
      subst j
      rw [frame_map_unique hom nonhard (F i) d f k]
    exact Subtype.ext (hf.symm.trans ((ex _ _ f k he).trans hk))
  exact ⟨Finite.of_injective code inj,by simpa using Nat.card_le_card_of_injective code inj⟩

/-- A single representative per infinite cut kind is enough. -/
abbrev SupportFibre (k : InfiniteKind A) := AlgValues (pick k.val).action H

include hom normal nonhard hH in
theorem support_fibre_bound (k : InfiniteKind A) :
    Finite (SupportFibre H k) ∧ Nat.card (SupportFibre H k) ≤ 2 :=
  alg_cut_bound hom normal nonhard F H hH (pick k.val) k.property

def supportHom : H →* (∀ k : InfiniteKind A, Equiv.Perm (SupportFibre H k)) where
  toFun a k := algHom (pick k.val).action H a
  map_one' := funext (fun k => (algHom (pick k.val).action H).map_one)
  map_mul' a b := funext (fun k => (algHom (pick k.val).action H).map_mul a b)

include hom normal nonhard hH in
theorem support_finite : Finite (Sigma (SupportFibre H)) := by
  let : Finite (CutIndex.Kind A) := CutIndex.kind_finite
  let : Finite (InfiniteKind A) := Finite.of_injective Subtype.val Subtype.val_injective
  let (k : InfiniteKind A) : Finite (SupportFibre H k) := (support_fibre_bound hom normal nonhard F H hH k).1
  infer_instance

include hom normal nonhard hH in
/-- The product of the actual per-kind permutation groups has 2-power
    cardinality. Empty and singleton support fibres contribute one. -/
theorem support_target_power :
    ∃ n : Nat, Nat.card (∀ k : InfiniteKind A, Equiv.Perm (SupportFibre H k)) = 2 ^ n := by
  classical
  let : Finite (CutIndex.Kind A) := CutIndex.kind_finite
  let : Finite (InfiniteKind A) := Finite.of_injective Subtype.val Subtype.val_injective
  let : Fintype (InfiniteKind A) := Fintype.ofFinite _
  let (k : InfiniteKind A) : Finite (SupportFibre H k) := (support_fibre_bound hom normal nonhard F H hH k).1
  let e (k : InfiniteKind A) : Nat := if Nat.card (SupportFibre H k) = 2 then 1 else 0
  have hcard (k : InfiniteKind A) : Nat.card (Equiv.Perm (SupportFibre H k)) = 2 ^ e k := by
    rw [Nat.card_perm]
    have hb := (support_fibre_bound hom normal nonhard F H hH k).2
    by_cases h : Nat.card (SupportFibre H k) = 2
    · simp [e,h]
    · have h' : Nat.card (SupportFibre H k) = 0 ∨ Nat.card (SupportFibre H k) = 1 := by omega
      rcases h' with h' | h' <;> simp [e,h']
  refine ⟨∑ k, e k,?_⟩
  rw [Nat.card_pi]
  calc
    _ = ∏ k, 2 ^ e k := Finset.prod_congr rfl (fun k _ => hcard k)
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

include hom normal nonhard hH in
/-- The image on the full algebraic owner support is a finite 2-group
    in cardinality. This does not claim that its kernel has no odd index. -/
theorem support_image_power : ∃ n : Nat, Nat.card (supportHom H).range = 2 ^ n := by
  obtain ⟨m,hm⟩ := support_target_power hom normal nonhard F H hH
  have hd := Subgroup.card_subgroup_dvd_card (supportHom H).range
  rw [hm] at hd
  obtain ⟨n,_,hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨n,hn⟩

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
/-- The kernel fixes every algebraic owner value, with no quotient of
    the support by unordered sets or by further owner identifications. -/
theorem support_kernel_iff (a : H) : a ∈ (supportHom H).ker ↔
    ∀ (k : InfiniteKind A) (y : SupportFibre H k), (pick k.val).action.act a.val y.val = y.val := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h k y
    exact congrArg (fun f : (∀ k : InfiniteKind A, Equiv.Perm (SupportFibre H k)) => (f k y).val) h
  · intro h
    funext k
    apply Equiv.ext
    intro y
    exact Subtype.ext (h k y)

include hom normal nonhard hH in
theorem support_kernel_index_power : ∃ n : Nat, (supportHom H).ker.index = 2 ^ n := by
  rw [Subgroup.index_ker]
  exact support_image_power hom normal nonhard F H hH

include hom normal nonhard hH in
/-- The actual original frame fixer is inside the support kernel. -/
theorem frame_in_kernel (a : H) (ha : (FramePoint.stabilizer F).mem a.val) :
    a ∈ (supportHom H).ker := by
  apply (support_kernel_iff H a).mpr
  intro k y
  obtain ⟨j,f,hf⟩ := (HierarchicalBottomAlgebraicity.owner_frame_iff hom normal nonhard F
    (pick k.val) k.property y.val).mp
      (orbit_finite_mono (pick k.val).action hH y.val y.property)
  rw [← hf,← f.equivariant,ha j]

include hom normal nonhard hH in
/-- All the odd part of any finite relative index is in the residual
    index inside the pointwise support fixer. The equality holds also
    with Mathlib's zero convention for infinite index. -/
theorem relative_index_support_factor (K : Subgroup (Relabelling A)) :
    ∃ n : Nat, K.relIndex H = 2 ^ n * (K.subgroupOf H).relIndex (supportHom H).ker := by
  let f := supportHom H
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
  obtain ⟨m,hm⟩ := support_image_power hom normal nonhard F H hH
  change Nat.card f.range = 2 ^ m at hm
  rw [hm] at hc
  have hd : (K0.map f).relIndex f.range ∣ 2 ^ m := ⟨_,hc.symm⟩
  obtain ⟨n,_,hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨n,fac.trans (congrArg (fun z => z * K0.relIndex f.ker) hn)⟩

end Actual
end
end NspFormalization.FineEdgeAlgebraicSupport
