import NspFormalization.HierarchicalCopiedAge
import NspFormalization.HierarchicalProjectedAmalgamation

set_option maxHeartbeats 2000000

namespace NspFormalization.HierarchicalAgeLimit
open AgeExtensionSchedule TopSlice BinaryExtraction ProfileNormalization ActualCutForest
open HierarchicalProjectionReadout HierarchicalNormalization HierarchicalProjectionMatch
open HierarchicalCopiedAge HierarchicalProjectedAmalgamation Cslib.Complexity
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Grouped Lift groupAssign grouped_finite
  Point read imagePoint embOfColours)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) {n : H.Rank → Nat} (P : Scheme S n)
variable (hroot : Finite H.RootType) (hproper : ∀ p, Finite (H.ProperType p))

include hroot hproper in
/-- The actual hierarchy amalgamation yields AP for the finite copied-sort
    representatives. The final image quotients repeated real points only
    within their own copy; preservation of identity gives embeddings. -/
theorem amalgam (a b c : Index H P) (f : Emb (model H P a) (model H P b))
    (g : Emb (model H P a) (model H P c)) :
    ∃ d : Index H P, ∃ i : Emb (model H P b) (model H P d),
      ∃ j : Emb (model H P c) (model H P d), f.trans i = g.trans j := by
  let K := ULift.{v} Bool
  let d₀ : K := ⟨false⟩
  let d₁ : K := ⟨true⟩
  let F : K → Index H P := fun d => Bool.rec b c d.down
  let V (d : K) := Point P (F d).val
  let e : ∀ d : K, Emb (model H P a) (model H P (F d)) :=
    fun d => Bool.rec (motive := fun q => Emb (model H P a) (model H P (Bool.rec b c q))) f g d.down
  let W (d : K) := Grouped P (V d)
  let I := Grouped P (Point P a.val)
  let lab (k : H.Rank) (d : K) (i : Sigma (W d)) := groupLabel H P k i
  let w (d : K) := groupAssign P (read P (F d).val)
  let idx (d : K) (s : S) (i : I s) : W d s := ⟨i.1,(e d).map ⟨s,i.1⟩ i.2⟩
  let : Finite K := inferInstanceAs (Finite (ULift.{v} Bool))
  have hW (d : K) : FiniteFamily (W d) := grouped_finite P (model_finite H P (F d))
  have hI : FiniteFamily I := grouped_finite P (model_finite H P a)
  have hv (d : K) : H.EligibleDiagram (fun k => lab k d) (w d) := (F d).property.1
  have hm (d : K) : Normalized H (fun k => lab k d) (w d) := (F d).property.2
  have hl (k : H.Rank) (d : K) (i : Sigma I) :
      lab k d ⟨i.1,idx d i.1 i.2⟩ = lab k d₀ ⟨i.1,idx d₀ i.1 i.2⟩ := rfl
  have he (d : K) : Match H (HierarchicalBaseAlignment.restrictLabels H (fun k => lab k d) (idx d))
      (HierarchicalBaseAlignment.restrict (idx d) (w d)) (HierarchicalBaseAlignment.restrict (idx d₀) (w d₀)) := by
    rintro ⟨⟨s,⟨k,x⟩⟩,⟨t,⟨l,y⟩⟩⟩
    rw [project_pair H,project_pair H]
    exact ((e d).preserves ⟨s,k⟩ ⟨t,l⟩ x y).trans ((e d₀).preserves ⟨s,k⟩ ⟨t,l⟩ x y).symm
  obtain ⟨z,hzv,hzm,hshared,hmatch⟩ := amalgamate_indexed H lab idx w d₀ hW hI hroot hproper hv hm hl he
  let U (c : Copy P) := Σ d : K, V d c
  let zf : Lift (X := X) P U := fun c i => z c.1 ⟨i.1,⟨c.2,i.2⟩⟩
  have hU : FiniteFamily U := by
    let : ∀ d, Finite (Sigma (V d)) := fun d => (model_finite H P (F d)).to_finite
    let : Finite (Sigma U) := Finite.of_injective
      (fun i : Sigma U => (⟨i.2.1,⟨i.1,i.2.2⟩⟩ : Σ d : K, Sigma (V d)))
      (by intro i j h; exact congrArg (fun x : Σ d : K, Sigma (V d) =>
        (⟨x.2.1,⟨x.1,x.2.2⟩⟩ : Sigma U)) h)
    exact FiniteFamily.of_finite
  have huv : Valid H P zf := by
    rintro ⟨s,⟨i,⟨d,x⟩⟩⟩ ⟨t,⟨j,⟨d',y⟩⟩⟩
    exact hzv ⟨s,⟨d,⟨i,x⟩⟩⟩ ⟨t,⟨d',⟨j,y⟩⟩⟩
  have hum : Maximal H P zf := by
    rintro k ⟨⟨s,⟨i,⟨d,x⟩⟩⟩,⟨t,⟨j,⟨d',y⟩⟩⟩⟩
    exact hzm k (⟨s,⟨d,⟨i,x⟩⟩⟩,⟨t,⟨d',⟨j,y⟩⟩⟩)
  let D := imageIndex H P zf hU huv hum
  let incl (d : K) (c : Copy P) (x : V d c) := imagePoint P zf hU c ⟨d,x⟩
  have hp (d : K) (c c' : Copy P) (x : V d c) (y : V d c') :
      (model H P D).colour c c' (incl d c x) (incl d c' y) = (model H P (F d)).colour c c' x y := by
    have h := hmatch d (⟨c.1,⟨c.2,x⟩⟩,⟨c'.1,⟨c'.2,y⟩⟩)
    rw [project_pair H,project_pair H] at h
    exact h.symm
  let i : Emb (model H P b) (model H P D) := embOfColours P (incl d₀) (hp d₀)
  let j : Emb (model H P c) (model H P D) := embOfColours P (incl d₁) (hp d₁)
  exact ⟨D,i,j,Emb.ext (fun c x => Subtype.ext (hshared d₁ c.1 ⟨c.2,x⟩).symm)⟩

/-- No AP input remains: this is the actual finite age of all normalized
    eligible representatives of the hierarchy and its band scheme. -/
noncomputable def age : Age.{0,v,0,v} (copyLanguage P A) (Index H P) where
  model := model H P
  finite := model_finite H P
  inhabited := ⟨empty H P⟩
  joint b c := by
    obtain ⟨d,i,j,_⟩ := amalgam H P hroot hproper (empty H P) b c (emptyEmb H P b) (emptyEmb H P c)
    exact ⟨d,⟨i,j⟩⟩
  amalgam := amalgam H P hroot hproper

theorem hereditary : (age H P hroot hproper).Hereditary := by
  rintro M hM ⟨F,⟨e⟩⟩
  exact hereditary_image H P M hM F e

include hroot hproper in
/-- The actual hierarchy-wide projected age has a countable homogeneous
    limit with precisely that age, with no premise of projected normality. -/
theorem exists_limit : ∃ M : Model.{0,v,0} (copyLanguage P A),
    Countable (Sigma M.Point) ∧ M.FiniteExtension ∧
    (∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J) ∧ ExactAge H P M := by
  let : Countable (Index H P) := index_countable H P
  exact HomogeneousLimit.exists_homogeneous_limit (age H P hroot hproper) (hereditary H P hroot hproper)

/-- The same result for precisely all participating band vectors rather than
    an arbitrary finite copy scheme. -/
theorem native_limit (n : H.Rank → Nat) :
    letI : Finite H.Rank := rank_finite H hroot hproper
    let P := nativeScheme H n
    ∃ M : Model.{0,v,0} (copyLanguage P A),
      Countable (Sigma M.Point) ∧ M.FiniteExtension ∧
      (∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J) ∧ ExactAge H P M := by
  let : Finite H.Rank := rank_finite H hroot hproper
  exact exists_limit H (nativeScheme H n) hroot hproper

end NspFormalization.HierarchicalAgeLimit
