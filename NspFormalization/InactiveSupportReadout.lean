import NspFormalization.NativeInactiveSites
import NspFormalization.RelativePatternPackaging

namespace NspFormalization.InactiveSupportReadout
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerSiteOrbit OwnerRootedSlices
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open CanonicalCutOperations RelativeLowerSlices Cslib.Complexity
open SiteCoarseningWitness OwnerBoundedCoarsening
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {p : Word A} (Q : Projection p) (D : Cuts Q)

/-- The two source indices may have different sorts. Each readout retains
    the actual target kind and map, and is defined on the whole projection. -/
inductive SlotRead where
  | left (k : InfiniteKind A) (m : CutIndex.Map (leftIndex Q D) (pick k.val))
  | right (k : InfiniteKind A) (m : CutIndex.Map (rightIndex Q D) (pick k.val))

variable {Q D}

def SlotRead.kind : SlotRead Q D → InfiniteKind A
  | .left k _ => k
  | .right k _ => k

def SlotRead.slot : SlotRead Q D → Fin 2
  | .left _ _ => 0
  | .right _ _ => 1

def SlotRead.read (R : SlotRead Q D) (x : Q.Sites) : (pick R.kind.val).Point :=
  match R with
  | .left _ m => m (Q.readPair x).1
  | .right _ m => m (Q.readPair x).2

variable (R : SlotRead Q D)

def SlotRead.value (x : Q.Sites) : Value A := ⟨R.kind,R.read x⟩

variable (htrans : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
local notation "P" => Point A htrans hfree
local notation "W" => OwnerSiteCoarsening.action htrans hfree

def SlotRead.point (x : Q.Sites) : P := Point.value (R.value x)

omit htrans hfree in
theorem SlotRead.read_move (g : Relabelling A) (x : Q.Sites) :
    R.read (move Q g x) = (pick R.kind.val).action.act g (R.read x) := by
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  cases R with
  | left k m => exact m.equivariant g (Quotient.mk Q.left a.val.1)
  | right k m => exact m.equivariant g (Quotient.mk Q.right a.val.2)

theorem SlotRead.point_move (g : Relabelling A) (x : Q.Sites) :
    R.point htrans hfree (move Q g x) = (W).act g (R.point htrans hfree x) :=
  congrArg (fun q => (Point.value ⟨R.kind,q⟩ : P)) (R.read_move g x)

include htrans in
/-- The typed readout is natural for every arity of actual list operation,
    including operations applied to inputs in different colour states. -/
theorem SlotRead.read_op {n : Nat} {f : Operation X n} (h : ListPreserving A f)
    (xs : Fin n → Q.Sites) :
    R.read (siteOp Q f h xs) = induced (pick R.kind.val) f (fun i => R.read (xs i)) := by
  let r (i : Fin n) : Domain p := (xs i).out
  have hr : (fun i => Q.project (r i)) = xs := funext (fun i => Quotient.out_eq (xs i))
  rw [← hr,siteOp_project]
  cases R with
  | left k m =>
    change m (Quotient.mk (leftIndex Q D).cut (f (leftIndex Q D).sort (fun i => (r i).val.1))) =
      induced (pick k.val) f (fun i => m (Quotient.mk (leftIndex Q D).cut (r i).val.1))
    rw [← induced_eq (leftIndex Q D) h (fun i => (r i).val.1),map_commutes _ htrans m h]
  | right k m =>
    change m (Quotient.mk (rightIndex Q D).cut (f (rightIndex Q D).sort (fun i => (r i).val.2))) =
      induced (pick k.val) f (fun i => m (Quotient.mk (rightIndex Q D).cut (r i).val.2))
    rw [← induced_eq (rightIndex Q D) h (fun i => (r i).val.2),map_commutes _ htrans m h]

variable [∀ t r, Finite (A.Colour t r)]
variable {b : Bool} (o : StateFibre Q b)
local notation "Z" => NativeSite Q D htrans hfree o
local notation "T" => siteAction htrans hfree (OwnerSiteOrbit.readPair Q D htrans hfree o.val)
local notation "slot" => siteSlot htrans hfree (OwnerSiteOrbit.readPair Q D htrans hfree o.val)
local notation "orig" => Equiv.symm (siteEquiv Q D htrans hfree o)
local notation "K" => nativeKernel Q D htrans hfree o

/-- Restrict a global ancestor map to the actual transitive state orbit. -/
def nativeHom : Hom T W where
  toFun z := R.point htrans hfree (orig z).val
  equivariant g z := by
    rw [siteEquiv_symm_move]
    exact R.point_move htrans hfree g (orig z).val

theorem original_slots (z : Z) :
    OwnerSiteOrbit.readPair Q D htrans hfree (orig z).val = z.val :=
  congrArg Subtype.val ((siteEquiv Q D htrans hfree o).apply_symm_apply z)

/-- Extend a nonroot equivariant ancestor readout to both colour states,
    using the actual map out of the selected original slot. -/
theorem extend_readout (z : Z) (i : Fin 2) (U : Hom T W) (ha : slot i z ≤ U z)
    (hroot : U z ≠ Point.root) :
    ∃ R : SlotRead Q D, R.slot = i ∧ nativeHom R htrans hfree o = U := by
  cases he : U z with
  | root => exact (hroot he).elim
  | value v =>
    rw [he] at ha
    rcases fin2_cases i with rfl | rfl
    · let a : (leftIndex Q D).Point := (Q.readPair (orig z).val).1
      have hb : encode htrans hfree (leftIndex Q D) a ≤ Point.value v := by
        change (OwnerSiteOrbit.readPair Q D htrans hfree (orig z).val) 0 ≤ Point.value v
        rw [original_slots htrans hfree o z]
        exact ha
      obtain ⟨m,hm⟩ := ancestorRead_value htrans hfree (leftIndex Q D) a v hb
      refine ⟨.left v.1 m,rfl,Hom.ext_at (site_transitive htrans hfree _) z ?_⟩
      have hbase := ancestorRead_base htrans hfree (leftIndex Q D) a (Point.value v) hb
      change Point.value ⟨v.1,m a⟩ = U z
      exact (hm a).symm.trans (hbase.trans he.symm)
    · let a : (rightIndex Q D).Point := (Q.readPair (orig z).val).2
      have hb : encode htrans hfree (rightIndex Q D) a ≤ Point.value v := by
        have hs := congrFun (original_slots htrans hfree o z) 1
        simp only [OwnerSiteOrbit.readPair,two_one] at hs
        rw [hs]
        exact ha
      obtain ⟨m,hm⟩ := ancestorRead_value htrans hfree (rightIndex Q D) a v hb
      refine ⟨.right v.1 m,rfl,Hom.ext_at (site_transitive htrans hfree _) z ?_⟩
      have hbase := ancestorRead_base htrans hfree (rightIndex Q D) a (Point.value v) hb
      change Point.value ⟨v.1,m a⟩ = U z
      exact (hm a).symm.trans (hbase.trans he.symm)

end
end NspFormalization.InactiveSupportReadout

namespace NspFormalization.InactiveSupportReadout
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerSiteOrbit OwnerRootedSlices
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open CanonicalCutOperations RelativeLowerSlices Cslib.Complexity
open SiteCoarseningWitness OwnerBoundedCoarsening RelativeReducedReadouts
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {p : Word A} {Q : Projection p} {D : Cuts Q}
variable (htrans : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
variable [∀ t r, Finite (A.Colour t r)]
local notation "P" => Point A htrans hfree
local notation "W" => OwnerSiteCoarsening.action htrans hfree
variable {b : Bool} (o : StateFibre Q b)
local notation "Z" => NativeSite Q D htrans hfree o
local notation "T" => siteAction htrans hfree (OwnerSiteOrbit.readPair Q D htrans hfree o.val)
local notation "slot" => siteSlot htrans hfree (OwnerSiteOrbit.readPair Q D htrans hfree o.val)
local notation "K" => nativeKernel Q D htrans hfree o

def rootHom : Hom T W := ⟨fun _ => Point.root,fun _ _ => rfl⟩

variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)]
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
local notation "geom" => siteGeometry htrans hfree hn hh hno (OwnerSiteOrbit.readPair Q D htrans hfree o.val)

include hn hh hno in
/-- The single-readout case uses unary algebraicity on the actual two
    slots; it cannot introduce a new coordinate outside their ancestors. -/
theorem single_ancestor (z : Z) (U : Hom T W) : ∃ i : Fin 2, slot i z ≤ U z := by
  obtain ⟨a,ha,hle⟩ := RelativePatternPackaging.ancestor_of_fixed_frame htrans hfree hn hh hno
    [slot 0 z,slot 1 z] (by simp) (U z) (by
      intro g hg
      apply U.fixed z g
      apply Subtype.ext
      funext i
      rcases fin2_cases i with rfl | rfl
      · exact hg (slot 0 z) (by simp)
      · exact hg (slot 1 z) (by simp))
  simp at ha
  rcases ha with rfl | rfl
  · exact ⟨0,hle⟩
  · exact ⟨1,hle⟩

include hn hh hno in
/-- The top parent is the constant root. Reuse the reduced-pattern
    classification with this parent, including the universal kernel. -/
theorem parent_ordered_at_root (z : Z) (h : OwnerOrderedKernel.Ordered Q D htrans hfree o z) :
    ParentOrdered htrans hfree T geom K z (rootHom htrans hfree o) := by
  rcases h with ⟨U,hU⟩ | ⟨B,hB,hinj,hnroot,hker⟩
  · by_cases hr : U z = Point.root
    · left
      have all (x : Z) : U x = Point.root := by
        obtain ⟨g,rfl⟩ := site_transitive htrans hfree _ z x
        rw [U.equivariant,hr,act_root]
      intro x y
      exact ⟨fun _ => rfl,fun _ => (hU x y).mpr ((all x).trans (all y).symm)⟩
    · obtain ⟨i,hi⟩ := single_ancestor htrans hfree o hn hh hno z U
      exact Or.inr (Or.inl ⟨i,U,hi,lt_of_le_of_ne (by trivial) hr,hU⟩)
  · exact Or.inr (Or.inr ⟨B,fun i => ⟨hB i,lt_of_le_of_ne (by trivial) (hnroot z i)⟩,hinj,hnroot,hker⟩)

include hn hh hno in
/-- Every reduced coordinate is an actual map out of its original slot;
    comparable coordinates have already been eliminated. -/
theorem reduced_of_ordered (z : Z) (h : OwnerOrderedKernel.Ordered Q D htrans hfree o z) :
    ReducedSpec (fun R : SlotRead Q D => nativeHom R htrans hfree o) K (rootHom htrans hfree o) z := by
  apply reduce_ordered htrans hfree T (site_transitive htrans hfree _) geom _ K (rootHom htrans hfree o) z
  · intro i U ha hb
    have hnroot : U z ≠ Point.root := fun he => (not_le_of_gt hb) (by rw [he]; trivial)
    obtain ⟨R,_,hR⟩ := extend_readout htrans hfree o z i U ha hnroot
    exact ⟨R,hR⟩
  · exact parent_ordered_at_root htrans hfree o hn hh hno z h

end
end NspFormalization.InactiveSupportReadout

namespace NspFormalization.InactiveSupportReadout
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerSiteOrbit OwnerRootedSlices
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open CanonicalCutOperations RelativeReducedReadouts Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {p : Word A} {Q : Projection p} {D : Cuts Q}

/-- An irredundant pattern has at most two ordered actual cut maps. -/
structure Pattern (Q : Projection p) (D : Cuts Q) where
  size : Nat
  small : size ≤ 2
  read : Fin size → SlotRead Q D

variable (L : Pattern Q D)

def Agrees (x y : Q.Sites) : Prop := ∀ i, (L.read i).read x = (L.read i).read y

variable (htrans : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
local notation "P" => Point A htrans hfree
local notation "W" => OwnerSiteCoarsening.action htrans hfree

def supportPoint (x : Q.Sites) (i : Fin L.size) : P := (L.read i).point htrans hfree x

theorem agrees_iff_points (x y : Q.Sites) : Agrees L x y ↔
    ∀ i, supportPoint L htrans hfree x i = supportPoint L htrans hfree y i := by
  constructor
  · intro h i
    exact congrArg (fun q => (Point.value ⟨(L.read i).kind,q⟩ : P)) (h i)
  · intro h i
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Point.value.inj (h i))).2

theorem supportPoint_move (g : Relabelling A) (x : Q.Sites) (i : Fin L.size) :
    supportPoint L htrans hfree (move Q g x) i = (W).act g (supportPoint L htrans hfree x i) :=
  (L.read i).point_move htrans hfree g x

theorem supportPoint_nonroot (x : Q.Sites) (i : Fin L.size) :
    supportPoint L htrans hfree x i ≠ Point.root := by
  intro h; cases h

/-- The state restriction of the real largest congruence, on the whole
    projected domain. The readouts also make sense on the opposite state. -/
def HasPattern (b : Bool) : Prop :=
  ∀ x y : Q.Sites, Q.siteState (unrestrictedClone A) x = b → Q.siteState (unrestrictedClone A) y = b →
    ((Q.siteKernel (unrestrictedClone A)).r x y ↔ Agrees L x y)

variable [∀ t r, Finite (A.Colour t r)]
variable {b : Bool} (o : StateFibre Q b)
local notation "Z" => NativeSite Q D htrans hfree o
local notation "T" => siteAction htrans hfree (OwnerSiteOrbit.readPair Q D htrans hfree o.val)
local notation "K" => nativeKernel Q D htrans hfree o

theorem nativeHom_toSite (R : SlotRead Q D) (x : StateFibre Q b) :
    nativeHom R htrans hfree o (siteEquiv Q D htrans hfree o x) = R.point htrans hfree x.val := by
  change R.point htrans hfree (((siteEquiv Q D htrans hfree o).symm (siteEquiv Q D htrans hfree o x)).val) = _
  rw [Equiv.symm_apply_apply]

/-- Convert the native reduced readout classification into one finite
    typed pattern, with its exact kernel on the original state fibre. -/
theorem pattern_of_reduced (z : Z)
    (h : ReducedSpec (fun R : SlotRead Q D => nativeHom R htrans hfree o) K (rootHom htrans hfree o) z) :
    ∃ L : Pattern Q D, HasPattern L b ∧
      ∀ x : Q.Sites, Q.siteState (unrestrictedClone A) x = b →
        ∀ i j : Fin L.size, i ≠ j →
          ¬ supportPoint L htrans hfree x i ≤ supportPoint L htrans hfree x j := by
  have transfer (L : Pattern Q D)
      (hk : ∀ x y : Z, (K).r x y ↔ ∀ i, nativeHom (L.read i) htrans hfree o x = nativeHom (L.read i) htrans hfree o y)
      (hind : ∀ i j, i ≠ j → ¬ nativeHom (L.read i) htrans hfree o z ≤ nativeHom (L.read j) htrans hfree o z) :
      HasPattern L b ∧ ∀ x : Q.Sites, Q.siteState (unrestrictedClone A) x = b →
        ∀ i j : Fin L.size, i ≠ j →
          ¬ supportPoint L htrans hfree x i ≤ supportPoint L htrans hfree x j := by
    constructor
    · intro x y hx hy
      let a := siteEquiv Q D htrans hfree o ⟨x,hx⟩
      let d := siteEquiv Q D htrans hfree o ⟨y,hy⟩
      have he := hk a d
      change ((Q.siteKernel (unrestrictedClone A)).r ((siteEquiv Q D htrans hfree o).symm a).val
        ((siteEquiv Q D htrans hfree o).symm d).val) ↔ _ at he
      rw [agrees_iff_points L htrans hfree]
      simpa only [a,d,Equiv.symm_apply_apply,nativeHom_toSite,supportPoint] using he
    · intro x hx i j hne hle
      let a := siteEquiv Q D htrans hfree o ⟨x,hx⟩
      obtain ⟨g,hg⟩ := site_transitive htrans hfree _ z a
      have he (k : Fin L.size) : supportPoint L htrans hfree x k = nativeHom (L.read k) htrans hfree o a :=
        (nativeHom_toSite htrans hfree o (L.read k) ⟨x,hx⟩).symm
      rw [he i,he j,← hg,(nativeHom (L.read i) htrans hfree o).equivariant,(nativeHom (L.read j) htrans hfree o).equivariant] at hle
      exact hind i j hne ((order_move htrans hfree g _ _).mp hle)
  cases h with
  | empty hk =>
    let L : Pattern Q D := ⟨0,by decide,Fin.elim0⟩
    refine ⟨L,transfer L ?_ (fun i => Fin.elim0 i)⟩
    intro x y
    exact ⟨fun _ i => Fin.elim0 i,fun _ => (hk x y).mpr rfl⟩
  | single R _ hk =>
    let L : Pattern Q D := ⟨1,by decide,fun _ => R⟩
    refine ⟨L,transfer L ?_ (fun i j hne => (hne (Subsingleton.elim i j)).elim)⟩
    intro x y
    exact ⟨fun h _ => (hk x y).mp h,fun h => (hk x y).mpr (h (0 : Fin 1))⟩
  | pair R U _ _ hRU hUR hk =>
    let L : Pattern Q D := ⟨2,by decide,two R U⟩
    refine ⟨L,transfer L ?_ ?_⟩
    · intro x y
      rw [hk]
      constructor
      · rintro ⟨h0,h1⟩ i
        rcases fin2_cases i with rfl | rfl
        · exact h0
        · simpa only [L,two_one] using h1
      · intro h
        exact ⟨h 0,by simpa only [L,two_one] using h 1⟩
    · intro i j hne
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · exact (hne rfl).elim
      · simpa only [L,two_zero,two_one] using hRU
      · simpa only [L,two_zero,two_one] using hUR
      · exact (hne rfl).elim

end
end NspFormalization.InactiveSupportReadout

namespace NspFormalization.InactiveSupportReadout
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open NativeBottomFamily NativeInactiveSites NativeSiteRecurrence OwnerSiteOrbit OwnerSiteCoarsening
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : RecurrentRanks A)
variable (p : Word A)
variable (hfirst : Inactive (fun t => chooseData t hh hno) p.first)
variable (hsecond : Inactive (fun t => chooseData t hh hno) p.second)
variable (hs : Infinite (X p.s)) (ht : Infinite (X p.t))
local notation "Q" => selectedProjection hh hno p hfirst hsecond
local notation "D" => selectedCuts hh hno p hfirst hsecond hs ht
local notation "htrans" => full_edge_transitive hh
local notation "hfree" => StandardNonhard.obstructionFree hno hh

include hn hre in
/-- In the native recurrent nonhard setting either state has an actual
    irredundant support pattern on both original owner sorts. -/
theorem selected_pattern {b : Bool} (o : StateFibre Q b) :
    ∃ L : Pattern Q D, HasPattern L b ∧
      ∀ x : (Q).Sites, (Q).siteState (unrestrictedClone A) x = b →
        ∀ i j : Fin L.size, i ≠ j →
          ¬ supportPoint L htrans hfree x i ≤ supportPoint L htrans hfree x j := by
  let z := siteEquiv Q D htrans hfree o o
  exact pattern_of_reduced htrans hfree o z
    (reduced_of_ordered htrans hfree o hn hh hno z
      (selected_ordered hh hno p hfirst hsecond hs ht hn hre o z))

end
end NspFormalization.InactiveSupportReadout
