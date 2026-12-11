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

section Sites
open SiteCyclicDiagram NativeSiteRecurrence

variable {σ : Bool → Copy P} {τ : Bool → Copy (scheme P f)}

/-- Rename the two roles without changing either actual representative. -/
def siteUp (h : ∀ b, forget P f (τ b) = σ b) (x : Site M.Point σ) : Site (N).Point τ :=
  fun b => cast (congrArg M.Point (h b).symm) (x b)

def siteDown (h : ∀ b, forget P f (τ b) = σ b) (x : Site (N).Point τ) : Site M.Point σ :=
  fun b => cast (congrArg M.Point (h b)) (x b)

@[simp] theorem siteDown_up (h : ∀ b, forget P f (τ b) = σ b) (x : Site M.Point σ) :
    siteDown H P f M h (siteUp H P f M h x) = x := by
  funext b
  simp [siteDown,siteUp,cast_cast]

@[simp] theorem siteUp_down (h : ∀ b, forget P f (τ b) = σ b) (x : Site (N).Point τ) :
    siteUp H P f M h (siteDown H P f M h x) = x := by
  funext b
  simp [siteDown,siteUp,cast_cast]

private theorem colour_cast_iff {c d c' d' : Copy P} (hc : c = c') (hd : d = d')
    (x u : M.Point c) (y w : M.Point d) :
    M.colour c' d' (cast (congrArg M.Point hc) x) (cast (congrArg M.Point hd) y) =
      M.colour c' d' (cast (congrArg M.Point hc) u) (cast (congrArg M.Point hd) w) ↔
    M.colour c d x y = M.colour c d u w := by
  subst c'
  subst d'
  rfl

/-- All two-site records, not just each separate site colour, are preserved. -/
theorem site_record_iff (h : ∀ b, forget P f (τ b) = σ b)
    (x y u w : Site M.Point σ) (a b : Bool) :
    SiteCyclicDiagram.Read (N).palette (siteUp H P f M h x) (siteUp H P f M h y) a b =
      SiteCyclicDiagram.Read (N).palette (siteUp H P f M h u) (siteUp H P f M h w) a b ↔
    SiteCyclicDiagram.Read M.palette x y a b = SiteCyclicDiagram.Read M.palette u w a b :=
  colour_cast_iff H P M (h a).symm (h b).symm (x a) (u a) (y b) (w b)

/-- Exact bijection of the realized site orbits, with no choice of new
    representatives in the duplicated structure. -/
def siteEquiv (h : ∀ b, forget P f (τ b) = σ b) (u : Site M.Point σ) :
    FixedSite M.palette u ≃ FixedSite (N).palette (siteUp H P f M h u) where
  toFun x := ⟨siteUp H P f M h x.val,fun a b =>
    (site_record_iff H P f M h x.val x.val u u a b).mpr (x.property a b)⟩
  invFun y := ⟨siteDown H P f M h y.val,fun a b => by
    apply (site_record_iff H P f M h _ _ u u a b).mp
    simpa only [siteUp_down] using y.property a b⟩
  left_inv x := Subtype.ext (siteDown_up H P f M h x.val)
  right_inv y := Subtype.ext (siteUp_down H P f M h y.val)

private theorem forward_cast (g : Relabelling M.palette) {c d : Copy P} (h : c = d) (x : M.Point c) :
    cast (congrArg M.Point h) (g.forward c x) = g.forward d (cast (congrArg M.Point h) x) := by
  subst d
  rfl

/-- The bijection respects each actual original automorphism. -/
theorem siteEquiv_move (h : ∀ b, forget P f (τ b) = σ b) (u : Site M.Point σ)
    (g : Relabelling M.palette) (x : FixedSite M.palette u) :
    siteEquiv H P f M h u (NativeSiteRecurrence.act g x) =
      NativeSiteRecurrence.act (liftAction P f M g) (siteEquiv H P f M h u x) := by
  apply Subtype.ext
  funext b
  exact forward_cast H P M g (h b).symm (x.val b)

/-- Conversely no additional site motion is supplied by the aliases. -/
theorem siteEquiv_restrict_move (sec : Copy P → Copy (scheme P f))
    (hs : ∀ c, forget P f (sec c) = c) (h : ∀ b, forget P f (τ b) = σ b) (u : Site M.Point σ)
    (g : Relabelling (N).palette) (x : FixedSite M.palette u) :
    siteEquiv H P f M h u (NativeSiteRecurrence.act (restrictAction P f M g sec hs) x) =
      NativeSiteRecurrence.act g (siteEquiv H P f M h u x) := by
  rw [siteEquiv_move H P f M]
  apply Subtype.ext
  funext b
  exact lift_restrict_forward P f M g sec hs (τ b) (siteUp H P f M h x.val b)

end Sites

/-- Give the two roles separate formal names, even if they were originally
    the very same copied sort. -/
def doubleRole (σ : Bool → Copy P) (b : Bool) : Copy (doubled P) :=
  if b then right P (σ b) else left P (σ b)

@[simp] theorem forget_doubleRole (σ : Bool → Copy P) (b : Bool) :
    forget P (fold P) (doubleRole H P σ b) = σ b := by
  cases b <;> simp [doubleRole]

theorem doubleRole_distinct (σ : Bool → Copy P) : doubleRole H P σ false ≠ doubleRole H P σ true := by
  intro he
  have h := congrArg (forget P (fold P)) he
  rw [forget_doubleRole H P,forget_doubleRole H P] at h
  exact left_ne_right P (σ false) (by simpa only [doubleRole,Bool.false_eq_true,ite_false,ite_true,← h] using he)

end NspFormalization.ProjectedDuplicatedOwners
