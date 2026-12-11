import NspFormalization.ProjectedDuplicatedCopies
import NspFormalization.ProjectedOwnerReadout

set_option maxHeartbeats 600000

namespace NspFormalization.ProjectedDuplicatedOwners
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge ProjectedOwnerReadout
open CoordinateForest OrbitAvoidance CutGeometry
open ProjectedDuplicatedCopies
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable {m : S → Nat} (f : ∀ s, Fin (m s) → Fin (P.count s))
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)
local notation "Q" => scheme P f
local notation "N" => ProjectedDuplicatedCopies.model P f M
local notation "hn" => exact_age H P f M ha

/-- Forget only the formal copy name, retaining the actual point. -/
def forgetPoint (p : Sigma (N).Point) : Sigma M.Point := ⟨forget P f p.1,p.2⟩

/-- Owner participation and the equality test are literally unchanged. -/
theorem read_forget (d : CutIndex A) (p q : Sigma (N).Point) :
    Read H Q N d p q ↔ Read H P M d (forgetPoint H P f M p) (forgetPoint H P f M q) := Iff.rfl

def partForget (d : CutIndex A) (p : Part H Q N d) : Part H P M d :=
  ⟨forgetPoint H P f M p.val,p.property⟩

/-- A section of the copy map supplies every original participating point. -/
theorem partForget_surjective (sec : Copy P → Copy (scheme P f))
    (hs : ∀ c, forget P f (sec c) = c) (d : CutIndex A) : Function.Surjective (partForget H P f M d) := by
  rintro ⟨⟨c,x⟩,hp⟩
  let q : Copy Q := sec c
  have he : forget P f q = c := hs c
  have hsort : q.1 = c.1 := congrArg Sigma.fst he
  let y : M.Point (forget P f q) := cast (congrArg M.Point he.symm) x
  refine ⟨⟨⟨q,y⟩,hsort.symm ▸ hp⟩,Subtype.ext ?_⟩
  exact Sigma.ext he (cast_heq _ _)

/-- Owner values descend to the original owner quotient, with no arbitrary
    identification of different original owners. -/
def ownerForget (d : CutIndex A) : Owner H Q N hn d → Owner H P M ha d :=
  Quotient.map (partForget H P f M d) (fun p q h => (read_forget H P f M d p.val q.val).mp h)

@[simp] theorem ownerForget_owner (d : CutIndex A) (p : Part H Q N d) :
    ownerForget H P f M ha d (owner H Q N hn d p) = owner H P M ha d (partForget H P f M d p) := rfl

theorem ownerForget_injective (d : CutIndex A) : Function.Injective (ownerForget H P f M ha d) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro p q he
  apply (owner_eq H Q N hn d p q).mpr
  exact (read_forget H P f M d p.val q.val).mpr
    ((owner_eq H P M ha d (partForget H P f M d p) (partForget H P f M d q)).mp he)

theorem ownerForget_surjective (sec : Copy P → Copy (scheme P f))
    (hs : ∀ c, forget P f (sec c) = c) (d : CutIndex A) : Function.Surjective (ownerForget H P f M ha d) := by
  intro y
  refine Quotient.inductionOn y ?_
  intro p
  obtain ⟨q,hq⟩ := partForget_surjective H P f M sec hs d p
  exact ⟨owner H Q N hn d q,congrArg (owner H P M ha d) hq⟩

/-- Every actual owner carrier is unchanged up to canonical equivalence. -/
noncomputable def ownerEquiv (sec : Copy P → Copy (scheme P f))
    (hs : ∀ c, forget P f (sec c) = c) (d : CutIndex A) : Owner H Q N hn d ≃ Owner H P M ha d :=
  Equiv.ofBijective (ownerForget H P f M ha d)
    ⟨ownerForget_injective H P f M ha d,ownerForget_surjective H P f M ha sec hs d⟩

@[simp] theorem copyOwner_forget (d : CutIndex A) (c : Copy Q)
    (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1)) (x : (N).Point c) :
    ownerForget H P f M ha d (copyOwner H Q N hn d c hc x) =
      copyOwner H P M ha d (forget P f c) hc x := rfl

/-- Equality of literal owner reads is preserved and reflected, including
    across the two different aliases of a single original copy. -/
theorem copyOwner_eq_iff (d : CutIndex A) (c e : Copy Q)
    (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1))
    (he : Nonempty (SafeParentChart.ParentMap d.invariant e.1)) (x : (N).Point c) (y : (N).Point e) :
    copyOwner H Q N hn d c hc x = copyOwner H Q N hn d e he y ↔
    copyOwner H P M ha d (forget P f c) hc x = copyOwner H P M ha d (forget P f e) he y :=
  by
    constructor
    · intro heq
      exact congrArg (ownerForget H P f M ha d) heq
    · intro heq
      apply ownerForget_injective H P f M ha d
      simpa only [copyOwner_forget] using heq

/-- Owner transport commutes with the genuine descended ancestor map. -/
theorem ancestor_forget {d e : CutIndex A} (k : CutIndex.Map d e) (x : Owner H Q N hn d) :
    ownerForget H P f M ha e (ownerAncestor H Q N hn k x) =
    ownerAncestor H P M ha k (ownerForget H P f M ha d x) := by
  refine Quotient.inductionOn x ?_
  intro p
  rfl

/-- Simultaneous actions on actual owners commute with transport. -/
theorem owner_move (d : CutIndex A) (g : Relabelling M.palette) (x : Owner H Q N hn d) :
    ownerForget H P f M ha d ((ownerAction H Q N hn d).act (liftAction P f M g) x) =
      (ownerAction H P M ha d).act g (ownerForget H P f M ha d x) := by
  refine Quotient.inductionOn x ?_
  intro p
  rfl

/-- An arbitrary action on the aliases induces precisely the original action
    on the actual owner carriers. -/
theorem owner_restrict_move (sec : Copy P → Copy (scheme P f))
    (hs : ∀ c, forget P f (sec c) = c) (d : CutIndex A) (g : Relabelling (N).palette) (x : Owner H Q N hn d) :
    ownerForget H P f M ha d ((ownerAction H Q N hn d).act g x) =
      (ownerAction H P M ha d).act (restrictAction P f M g sec hs) (ownerForget H P f M ha d x) := by
  refine Quotient.inductionOn x ?_
  intro p
  rcases p with ⟨⟨c,y⟩,hp⟩
  change copyOwner H P M ha d (forget P f c) hp (g.forward c y) = copyOwner H P M ha d (forget P f c) hp ((restrictAction P f M g sec hs).forward (forget P f c) y)
  exact congrArg (fun z : M.Point (forget P f c) => copyOwner H P M ha d (forget P f c) hp z)
    (lift_restrict_forward P f M g sec hs c y).symm

end NspFormalization.ProjectedDuplicatedOwners
