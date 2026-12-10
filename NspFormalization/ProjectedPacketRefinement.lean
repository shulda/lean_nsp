import NspFormalization.ProjectedCanonicalStabilizer

set_option maxHeartbeats 300000

namespace NspFormalization.ProjectedPacketRefinement
open OrbitAvoidance FineEdgeAlgebraicSupport ProjectedCanonicalStabilizer
noncomputable section
universe g u w v z

section Abstract
variable {G : Type g} [Group G] {J : Type u} {Y : J → Type w}

/-- The actual action on a preserved subtype. -/
def restrictAction {Z : Type w} (T : Action G Z) (P : Z → Prop)
    (stable : ∀ a x, P x → P (T.act a x)) : Action G {x : Z // P x} where
  act a x := ⟨T.act a x.val,stable a x.val x.property⟩
  one_act x := Subtype.ext (T.one_act x.val)
  mul_act a b x := Subtype.ext (T.mul_act a b x.val)

/-- The actual permutation of a finite phase fibre. -/
def actionPerm {Z : Type w} (T : Action G Z) (a : G) : Equiv.Perm Z where
  toFun := T.act a
  invFun := T.act a⁻¹
  left_inv := T.inv_act a
  right_inv := T.act_inv a

def phaseHom (T : (j : J) → Action G (Y j)) : G →* (∀ j, Equiv.Perm (Y j)) where
  toFun a j := actionPerm (T j) a
  map_one' := funext (fun j => Equiv.ext (fun x => (T j).one_act x))
  map_mul' a b := funext (fun j => Equiv.ext (fun x => (T j).mul_act a b x))

theorem phase_kernel_iff (T : (j : J) → Action G (Y j)) (a : G) :
    a ∈ (phaseHom T).ker ↔ ∀ j (y : Y j), (T j).act a y = y := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h j y
    exact congrArg (fun f : (∀ j, Equiv.Perm (Y j)) => f j y) h
  · intro h
    funext j
    apply Equiv.ext
    exact h j

/-- The at-most-two property works also for an empty fibre. -/
theorem small_of_no_three {Z : Type w} (h : ∀ a b c : Z, a = b ∨ a = c ∨ b = c) :
    Finite Z ∧ Nat.card Z ≤ 2 := by
  classical
  by_cases hn : Nonempty Z
  · obtain ⟨a⟩ := hn
    let f (z : Z) := decide (z = a)
    have hinj : Function.Injective f := by
      intro b c he
      by_cases hb : b = a
      · have hc : c = a := by simpa [f,hb] using he.symm
        exact hb.trans hc.symm
      · have hc : c ≠ a := by simpa [f,hb] using he.symm
        exact ((h a b c).resolve_left (Ne.symm hb)).resolve_left (Ne.symm hc)
    exact ⟨Finite.of_injective f hinj,by simpa using Nat.card_le_card_of_injective f hinj⟩
  · let : IsEmpty Z := ⟨fun x => hn ⟨x⟩⟩
    exact ⟨Finite.of_subsingleton,by simp⟩

variable [Finite J]
variable (T : (j : J) → Action G (Y j))
variable (hb : ∀ j, Finite (Y j) ∧ Nat.card (Y j) ≤ 2)
include hb

theorem phase_target_power : ∃ n : Nat, Nat.card (∀ j, Equiv.Perm (Y j)) = 2 ^ n := by
  classical
  let : Fintype J := Fintype.ofFinite _
  let (j : J) : Finite (Y j) := (hb j).1
  let e (j : J) : Nat := if Nat.card (Y j) = 2 then 1 else 0
  have hcard (j : J) : Nat.card (Equiv.Perm (Y j)) = 2 ^ e j := by
    rw [Nat.card_perm]
    have hle := (hb j).2
    by_cases h : Nat.card (Y j) = 2
    · simp [e,h]
    · have h' : Nat.card (Y j) = 0 ∨ Nat.card (Y j) = 1 := by omega
      rcases h' with h' | h' <;> simp [e,h']
  refine ⟨∑ j, e j,?_⟩
  rw [Nat.card_pi]
  calc
    _ = ∏ j, 2 ^ e j := Finset.prod_congr rfl (fun j _ => hcard j)
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

theorem phase_index_power : ∃ n : Nat, (phaseHom T).ker.index = 2 ^ n := by
  rw [Subgroup.index_ker]
  obtain ⟨m,hm⟩ := phase_target_power (Y := Y) hb
  have hd := Subgroup.card_subgroup_dvd_card (phaseHom T).range
  rw [hm] at hd
  obtain ⟨n,_,hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨n,hn⟩

/-- Every subgroup containing the literal phase fixer has 2-power index. -/
theorem phase_overgroup_index (K : Subgroup G) (hK : (phaseHom T).ker ≤ K) :
    ∃ n : Nat, K.index = 2 ^ n := by
  obtain ⟨m,hm⟩ := phase_index_power T hb
  have hd : K.index ∣ (phaseHom T).ker.index := Subgroup.index_dvd_of_le hK
  rw [hm] at hd
  obtain ⟨n,_,hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨n,hn⟩

end Abstract
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge ProjectedOwnerReadout ProjectedMixedAlgebraicity
open ProjectedSupportComparisonWitness ProjectedSupportDescent ProjectedSupportProduct ProjectedSupportOwnerAncestry
open ProjectedSupportEffectiveOwners ProjectedSupportFreshParent
open SafeBandCorrespondence SiteCyclicDiagram NativeSiteRecurrence
open CutGeometry TopCuts CoordinateForest OrbitalRecurrenceTransfer
open FineOrbitIndex ProjectedCanonicalSupport ProjectedProductFixer
open SafeBandProjectedAge (Scheme Copy copyLanguage copy_finite projected_finite)

section Actual
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J}
variable {normal : ∀ J : S → Type v, TriangleNormal A J}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)

include ha in
/-- The nonhard finite-sort bound transfers to the projected copy by a
    simultaneous lift of the three real points. -/
theorem finite_copy_no_three (c : Copy P) (hs : Finite (X c.1)) (x y z : M.Point c) :
    x = y ∨ x = z ∨ y = z := by
  let L : List (Sigma M.Point) := [⟨c,x⟩,⟨c,y⟩,⟨c,z⟩]
  obtain ⟨f,_,_,hf⟩ := lift_frame H P M ha L
  let a : Frame H P M L c := ⟨x,by simp [L]⟩
  let b : Frame H P M L c := ⟨y,by simp [L]⟩
  let d : Frame H P M L c := ⟨z,by simp [L]⟩
  have inj (i j : Frame H P M L c) (h : f c i = f c j) : i.val = j.val := by
    apply (M.identity_iff c _ _).mp
    exact (hf c c i j).symm.trans ((pairProject_identity H _ _ _ _).mpr h)
  let _ := hs
  rcases StandardNonhard.finite_no_three nonhard hom c.1 (f c a) (f c b) (f c d) with h | h | h
  · exact Or.inl (inj a b h)
  · exact Or.inr (Or.inl (inj a d h))
  · exact Or.inr (Or.inr (inj b d h))

/-- Real read equality has a finite residue over its selected owner read,
    including the case of a finite original sort with omitted owner. -/
abbrev RealPhase (c : Copy P) (x : M.Point c) :=
  {y : M.Point c // agrees H P M ha (generatorSlot H P (.real : Slot H P c)) y x}

theorem real_phase_small (c : Copy P) (x : M.Point c) :
    Finite (RealPhase H P M ha c x) ∧ Nat.card (RealPhase H P M ha c x) ≤ 2 := by
  classical
  apply small_of_no_three
  intro a b d
  have lift (h : a.val = b.val ∨ a.val = d.val ∨ b.val = d.val) : a = b ∨ a = d ∨ b = d := by
    rcases h with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  apply lift
  by_cases hi : Infinite (X c.1)
  · let D := NativeBottomFamily.chooseData c.1 hom nonhard
    have read (u : RealPhase H P M ha c x) : bottomOwner H P M ha c D hi u.val = bottomOwner H P M ha c D hi x := by
      simpa [RealPhase,generatorSlot,bottomSlot,hi,agrees,bottomOwner,D] using u.property
    exact bottom_no_three H P M ha c D hi a.val b.val d.val
      ((read a).trans (read b).symm) ((read a).trans (read d).symm)
  · exact finite_copy_no_three H P M ha c (not_infinite_iff_finite.mp hi) a.val b.val d.val

/-- Equality of an actual literal read is invariant under every relabelling. -/
theorem read_move {c : Copy P} (r : Slot H P c) (g : Relabelling M.palette) {x y : M.Point c}
    (he : agrees H P M ha r x y) : agrees H P M ha r (g.forward c x) (g.forward c y) := by
  cases r with
  | omitted => trivial
  | real => exact congrArg (g.forward c) he
  | owner d hc =>
    change copyOwner H P M ha d c hc ((sortAction M.palette c).act g x) =
      copyOwner H P M ha d c hc ((sortAction M.palette c).act g y)
    rw [(copyOwner H P M ha d c hc).equivariant,(copyOwner H P M ha d c hc).equivariant]
    exact congrArg ((ownerAction H P M ha d).act g) he

end Actual

section Product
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
variable (D E : Setoid (ProductSites H P M ref))
variable (hD : FineTableAffineFibres.Invariant (productSiteAction H P M ref).act D)
variable (hE : FineTableAffineFibres.Invariant (productSiteAction H P M ref).act E)
variable (r : (i : I) → Reads H P (roles H P (c i) (e i)))
variable (x : ProductSites H P M ref)
variable (hc : ∀ i a b, D.r a b → ∀ t,
  Covered H P M ha (generatorFrame H P M ha ref i (r i) (b i)) t →
  Covered H P M ha (generatorFrame H P M ha ref i (r i) (a i)) t)

include hc in
/-- The selected owner read of a retained slot is algebraic over the
    imaginary of the refined equivalence. -/
theorem generator_algebraic (i : I) (j : Bool) (d : CutIndex A)
    (hd : Nonempty (SafeParentChart.ParentMap d.invariant (roles H P (c i) (e i) j).1))
    (he : generatorSlot H P (r i j) = .owner d hd) :
    Finite ((factorOwnerAction H P M ha (I := I) i d).Orbit
      (asData (imaginarySubgroup H P M ref D hD x))
      (copyOwner H P M ha d _ hd ((x i).val j))) := by
  let y := copyOwner H P M ha d _ hd ((x i).val j)
  apply covered_algebraic H P M ha ref D hD i (r i) (hc i) x d y
  refine ⟨.inr ⟨d,y⟩,generator_mem_frame H P M ha ref i (r i) (x i) j _ ?_,fun _ h => h⟩
  unfold generatorEntries
  rw [he]
  simp [entries,y]

include hc in
/-- The pointwise fixer of the coarser imaginary's algebraic owner
    support fixes every generator of a finite-index refinement. -/
theorem generator_fixed (hKH : imaginarySubgroup H P M ref D hD x ≤ imaginarySubgroup H P M ref E hE x)
    (hf : (imaginarySubgroup H P M ref D hD x).relIndex (imaginarySubgroup H P M ref E hE x) ≠ 0)
    (a : (actualHom H P M ha ref E hE x).ker) (i : I) (j : Bool) :
    agrees H P M ha (generatorSlot H P (r i j))
      (a.val.val i |>.forward _ ((x i).val j)) ((x i).val j) := by
  cases he : generatorSlot H P (r i j) with
  | omitted => trivial
  | real => exact (generator_not_real H P (r i j) he).elim
  | owner d hd =>
    let y := copyOwner H P M ha d _ hd ((x i).val j)
    have hy := generator_algebraic H P M ha ref D hD r x hc i j d hd he
    let z : AlgebraicFibre H P M ha ref E hE x (i,d) :=
      ⟨y,(alg_iff_finite_index (factorOwnerAction H P M ha i d) hKH hf y).mp hy⟩
    have hz := (actual_kernel_iff H P M ha ref E hE x a.val).mp a.property (i,d) z
    change (ownerAction H P M ha d).act (a.val.val i) y = y at hz
    change copyOwner H P M ha d _ hd ((sortAction M.palette _).act (a.val.val i) ((x i).val j)) = y
    rw [(copyOwner H P M ha d _ hd).equivariant]
    exact hz

/-- The only residual slots are those still retaining literal real points. -/
abbrev RealSlots := {q : I × Bool // r q.1 q.2 = .real}

include hc in
/-- The pointwise owner kernel acts on the actual finite packet above each
    real read of the refined imaginary. No independent phase choices are
    presumed to be realizable: only the actual action is restricted. -/
noncomputable def phaseActions
    (hKH : imaginarySubgroup H P M ref D hD x ≤ imaginarySubgroup H P M ref E hE x)
    (hf : (imaginarySubgroup H P M ref D hD x).relIndex (imaginarySubgroup H P M ref E hE x) ≠ 0)
    (q : RealSlots H P r) : Action (actualHom H P M ha ref E hE x).ker
      (RealPhase H P M ha (roles H P (c q.val.1) (e q.val.1) q.val.2) ((x q.val.1).val q.val.2)) := by
  let d := roles H P (c q.val.1) (e q.val.1) q.val.2
  let T := sortAction M.palette d
  let U : Action (actualHom H P M ha ref E hE x).ker (M.Point d) :=
    ⟨fun a y => T.act (a.val.val q.val.1) y, T.one_act,
      fun a b y => T.mul_act (a.val.val q.val.1) (b.val.val q.val.1) y⟩
  let s : Slot H P d := generatorSlot H P (.real : Slot H P d)
  let y := (x q.val.1).val q.val.2
  apply restrictAction U (fun p => agrees H P M ha s p y)
  intro a p hp
  have hfix := generator_fixed H P M ha ref D E hD hE r x hc hKH hf a q.val.1 q.val.2
  rw [q.property] at hfix
  exact agrees_trans H P M ha s (read_move H P M ha s (a.val.val q.val.1) hp) hfix

/-- Equality of the actual retained readouts, including omitted slots. -/
def literalReadSetoid (i : I) : Setoid (Sites H P M ref i) where
  r a b := same H P M ha (r i) a.val b.val
  iseqv := ⟨fun a j => by cases r i j <;> trivial,
    fun {a b} h j => agrees_symm H P M ha (r i j) _ _ (h j),
    fun {a b d} h k j => agrees_trans H P M ha (r i j) (h j) (k j)⟩

variable [Finite I] [DecidableEq I]
variable (hs : ∀ i b u w, same H P M ha (r i) u.val w.val → (slice D i b).r u w)

include hc hs in
/-- Fixing all these literal real phases and the common algebraic owner
    support suffices to stabilize the refined class. -/
theorem phase_fixer_subset
    (hKH : imaginarySubgroup H P M ref D hD x ≤ imaginarySubgroup H P M ref E hE x)
    (hf : (imaginarySubgroup H P M ref D hD x).relIndex (imaginarySubgroup H P M ref E hE x) ≠ 0)
    (a : (actualHom H P M ha ref E hE x).ker)
    (ha' : a ∈ (phaseHom (phaseActions H P M ha ref D E hD hE r x hc hKH hf)).ker) :
    a.val.val ∈ imaginarySubgroup H P M ref D hD x := by
  change D.r x ((productSiteAction H P M ref).act a.val.val x)
  apply kernel_product D (literalReadSetoid H P M ha ref r) hs
  intro i j
  change agrees H P M ha (r i j) ((x i).val j) ((a.val.val i).forward _ ((x i).val j))
  cases hr : r i j with
  | omitted => trivial
  | owner d hd =>
    have he := generator_fixed H P M ha ref D E hD hE r x hc hKH hf a i j
    rw [hr] at he
    exact agrees_symm H P M ha (.owner d hd) _ _ he
  | real =>
    let q : RealSlots H P r := ⟨(i,j),hr⟩
    let y : RealPhase H P M ha (roles H P (c i) (e i) j) ((x i).val j) :=
      ⟨(x i).val j,by cases generatorSlot H P (.real : Slot H P (roles H P (c i) (e i) j)) <;> trivial⟩
    have he := (phase_kernel_iff (phaseActions H P M ha ref D E hD hE r x hc hKH hf) a).mp ha' q y
    have hv := congrArg Subtype.val he
    change (a.val.val i).forward _ ((x i).val j) = (x i).val j at hv
    exact hv.symm

include hc hs in
/-- A finite refinement of two actual product imaginaries has 2-power
    index when the coarser owner fibres have the bound and the refined
    reads have the checked saturation and closure properties. -/
theorem refinement_index_power
    (hKH : imaginarySubgroup H P M ref D hD x ≤ imaginarySubgroup H P M ref E hE x)
    (hf : (imaginarySubgroup H P M ref D hD x).relIndex (imaginarySubgroup H P M ref E hE x) ≠ 0)
    (hb : ∀ q, Finite (AlgebraicFibre H P M ha ref E hE x q) ∧
      Nat.card (AlgebraicFibre H P M ha ref E hE x q) ≤ 2) :
    ∃ n : Nat, (imaginarySubgroup H P M ref D hD x).relIndex (imaginarySubgroup H P M ref E hE x) = 2 ^ n := by
  let R := (actualHom H P M ha ref E hE x).ker
  let K := imaginarySubgroup H P M ref D hD x
  let L := imaginarySubgroup H P M ref E hE x
  let Q := (K.subgroupOf L).subgroupOf R
  let T := phaseActions H P M ha ref D E hD hE r x hc hKH hf
  let : Finite (RealSlots H P r) := Finite.of_injective Subtype.val Subtype.val_injective
  have hle : (phaseHom T).ker ≤ Q := fun a ha' =>
    phase_fixer_subset H P M ha ref D E hD hE r x hc hs hKH hf a ha'
  obtain ⟨m,hm⟩ := phase_overgroup_index T (fun q => real_phase_small H P M ha _ _) Q hle
  obtain ⟨k,hk⟩ := actual_relative_factor H P M ha ref E hE x hb K
  refine ⟨k+m,?_⟩
  rw [hk]
  change 2 ^ k * Q.index = 2 ^ (k + m)
  rw [hm,Nat.pow_add]

end Product
set_option maxHeartbeats 600000

section Full
open HierarchicalRankCoverage ProjectedSupportClosure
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
variable [Finite I] [DecidableEq I]

include ha in
/-- Actual finite refinements of visible distinct-copy sites have 2-power
    index, including both the owner action and the residual real phases. -/
theorem full_refinement_index_power (D E : Setoid (ProductSites H' P M ref))
    (hD : FineTableAffineFibres.Invariant (productSiteAction H' P M ref).act D)
    (hE : FineTableAffineFibres.Invariant (productSiteAction H' P M ref).act E)
    (href : ∀ a b, D.r a b → E.r a b)
    (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (p : (i : I) → ProjectedComparisonMasks.Site H' P (c i) (e i))
    (hp : ∀ i, SiteCyclicDiagram.Read M.palette (ref i) (ref i) false true = (p i).label)
    (hne : ∀ i, c i ≠ e i) (x : ProductSites H' P M ref)
    (hf : (imaginarySubgroup H' P M ref D hD x).relIndex (imaginarySubgroup H' P M ref E hE x) ≠ 0) :
    ∃ n : Nat, (imaginarySubgroup H' P M ref D hD x).relIndex (imaginarySubgroup H' P M ref E hE x) = 2 ^ n := by
  classical
  have data (i : I) := full_generator_closure P M ha ref D homM hD i (p i) (hp i) (hne i)
  let r (i : I) := Classical.choose (data i)
  have hs (i : I) := (Classical.choose_spec (data i)).1
  have hc (i : I) := (Classical.choose_spec (data i)).2
  exact refinement_index_power H' P M ha ref D E hD hE r x hc hs
    (classSubgroup_mono (productSiteAction H' P M ref) href x) hf
    (full_owner_bounds P M ha ref E hE homM p hp hne x)

omit [Finite I] [DecidableEq I] in
/-- The independent product of genuine site orbits is transitive. -/
theorem product_transitive (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (x y : ProductSites H' P M ref) : ∃ g, (productSiteAction H' P M ref).act g x = y := by
  classical
  have move (i : I) := (pair_data homM (ref i)).transitive (x i) (y i)
  let g (i : I) := Classical.choose (move i)
  exact ⟨g,funext (fun i => Classical.choose_spec (move i))⟩

include ha in
/-- The actual number of refined classes in each class is a power of two.
    Finiteness is the only index hypothesis on the refinement. -/
theorem full_finite_refinement (D E : Setoid (ProductSites H' P M ref))
    (hD : FineTableAffineFibres.Invariant (productSiteAction H' P M ref).act D)
    (hE : FineTableAffineFibres.Invariant (productSiteAction H' P M ref).act E)
    (href : ∀ a b, D.r a b → E.r a b)
    (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (p : (i : I) → ProjectedComparisonMasks.Site H' P (c i) (e i))
    (hp : ∀ i, SiteCyclicDiagram.Read M.palette (ref i) (ref i) false true = (p i).label)
    (hne : ∀ i, c i ≠ e i) (x : ProductSites H' P M ref)
    (hf : Finite (Quotient (refinement D E x))) :
    ∃ n : Nat, Nat.card (Quotient (refinement D E x)) = 2 ^ n := by
  let _ := hf
  let : Nonempty (Quotient (refinement D E x)) := ⟨Quotient.mk _ ⟨x,E.refl x⟩⟩
  have he := refinement_index (productSiteAction H' P M ref)
    (product_transitive P M ref homM) D E hD hE x
  have hn : (imaginarySubgroup H' P M ref D hD x).relIndex
      (imaginarySubgroup H' P M ref E hE x) ≠ 0 := by
    change (classSubgroup (productSiteAction H' P M ref) D hD x).relIndex
      (classSubgroup (productSiteAction H' P M ref) E hE x) ≠ 0
    rw [he]
    exact Nat.ne_of_gt Nat.card_pos
  obtain ⟨n,hn'⟩ := full_refinement_index_power P M ha ref D E hD hE href homM p hp hne x hn
  exact ⟨n,he.symm.trans hn'⟩

end Full

end
end NspFormalization.ProjectedPacketRefinement
