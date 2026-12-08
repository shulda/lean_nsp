import NspFormalization.HierarchicalAgeLimit
import NspFormalization.StandardPairLiftCompiler

set_option maxHeartbeats 1500000

namespace NspFormalization.HierarchicalListReduction
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Lift copy_finite projected_finite)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))

/-- The hierarchy supplies the exact pair mask of the general compiler. -/
noncomputable def spec : StandardPairLiftCompiler.Spec A M.palette where
  sort c := c.1
  good c d := PairGood H (copyLabels P c) (copyLabels P d)
  project c d := pairProject H (copyLabels P c) (copyLabels P d)
  mask c d := fineMask H (copyLabels P c) (copyLabels P d)
  mask_iff c d L x y := fineMask_iff H (copyLabels P c) (copyLabels P d) L x y

/-- The all-pairs test is exactly validity and normalization of the real lift. -/
theorem fineSat_iff (N : FiniteListNetwork M.palette) :
    StandardPairLiftCompiler.FineSat (spec H P M) N ↔ FineSat H P M N := by
  constructor
  · rintro ⟨f,hp,hf⟩
    obtain ⟨hv,hm⟩ := (good_iff H P f).mpr hp
    exact ⟨f,hv,hm,hf⟩
  · rintro ⟨f,hv,hm,hf⟩
    exact ⟨f,(good_iff H P f).mp ⟨hv,hm⟩,hf⟩

/-- An exact projected age with an actual point has a nonempty fine carrier. -/
theorem real_nonempty (ha : ExactAge H P M) (h : Nonempty (Sigma M.Point)) : Nonempty (Sigma X) := by
  obtain ⟨z⟩ := h
  let V (c : Copy P) := {x : M.Point c // (⟨c,x⟩ : Sigma M.Point) = z}
  let : Subsingleton {x : Sigma M.Point // x = z} := ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
  let : Finite (Sigma V) := Finite.of_injective
    (fun i : Sigma V => (⟨⟨i.1,i.2.val⟩,i.2.property⟩ : {x : Sigma M.Point // x = z})) (by
      rintro ⟨c,x⟩ ⟨d,y⟩ h
      have he := congrArg Subtype.val h
      obtain ⟨hd,hxy⟩ := Sigma.mk.inj he
      change c = d at hd
      subst d
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq hxy))))
  obtain ⟨f,_,_,_⟩ := lift_assignment H P M ha (V := V) FiniteFamily.of_finite (fun _ x => x.val)
  exact ⟨⟨z.1.1,f z.1 ⟨z.2,rfl⟩⟩⟩

local instance copySortFinite : Finite (Copy P) := copy_finite P
local instance copyColourFinite (c d : Copy P) : Finite (M.palette.Colour c d) :=
  projected_finite c.1 d.1

/-- The actual hierarchy projection reduces to the original NSP using
    the standard machine polynomial-time encoding. -/
theorem polyTimeReducible (ha : ExactAge H P M) :
    PolyTimeReducible (StandardNetwork.encoding M.palette) (StandardNetwork.encoding A)
      (StandardNetwork.problem M.palette) (StandardNetwork.problem A) :=
  StandardPairLiftCompiler.polyTimeReducible (spec H P M)
    (fun N => (sat_iff_fine H P M N ha).trans (fineSat_iff H P M N).symm)
    (real_nonempty H P M ha)

theorem projected_nonhard (ha : ExactAge H P M) :
    ¬ NPHard (StandardNetwork.encoding M.palette) (StandardNetwork.problem M.palette) :=
  fun h => nonhard (h.trans (polyTimeReducible H P M ha))

variable (hroot : Finite H.RootType) (hproper : ∀ p, Finite (H.ProperType p))

include hroot hproper in
/-- Existence of the actual homogeneous limit together with the native
    polynomial-time reduction and nonhardness. -/
theorem limit_reducible : ∃ B : Model.{0,v,0} (copyLanguage P A),
    Countable (Sigma B.Point) ∧ B.FiniteExtension ∧
      (∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms B.palette J) ∧ ExactAge H P B ∧
      PolyTimeReducible (StandardNetwork.encoding B.palette) (StandardNetwork.encoding A)
        (StandardNetwork.problem B.palette) (StandardNetwork.problem A) ∧
      ¬ NPHard (StandardNetwork.encoding B.palette) (StandardNetwork.problem B.palette) := by
  obtain ⟨B,hcount,hext,hhom,ha⟩ := HierarchicalAgeLimit.exists_limit H P hroot hproper
  exact ⟨B,hcount,hext,hhom,ha,polyTimeReducible H P B ha,projected_nonhard H P B ha⟩

/-- In particular, take every native vector of participating band choices. -/
theorem native_limit_reducible (n : H.Rank → Nat) :
    letI : Finite H.Rank := rank_finite H hroot hproper
    let P' := nativeScheme H n
    ∃ B : Model.{0,v,0} (copyLanguage P' A),
      Countable (Sigma B.Point) ∧ B.FiniteExtension ∧
      (∀ J : Copy P' → Type v, ExtendsFiniteIsomorphisms B.palette J) ∧ ExactAge H P' B ∧
      PolyTimeReducible (StandardNetwork.encoding B.palette) (StandardNetwork.encoding A)
        (StandardNetwork.problem B.palette) (StandardNetwork.problem A) ∧
      ¬ NPHard (StandardNetwork.encoding B.palette) (StandardNetwork.problem B.palette) := by
  let : Finite H.Rank := rank_finite H hroot hproper
  exact limit_reducible H (nativeScheme H n) hroot hproper

end NspFormalization.HierarchicalListReduction
