import NspFormalization.ProjectedCanonicalSupport
import NspFormalization.FineEdgeAlgebraicSupport

set_option maxHeartbeats 600000

namespace NspFormalization.ProjectedProductFixer
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge ProjectedOwnerReadout ProjectedMixedAlgebraicity
open ProjectedSupportComparisonWitness ProjectedSupportDescent ProjectedSupportProduct ProjectedSupportOwnerAncestry ProjectedSupportEffectiveOwners
open SafeBandCorrespondence SiteCyclicDiagram NativeSiteRecurrence
open CutGeometry TopCuts CoordinateForest OrbitAvoidance OrbitalRecurrenceTransfer
open FineOrbitIndex ProjectedCanonicalSupport
open SafeBandProjectedAge (Scheme Copy copyLanguage copy_finite projected_finite)

universe v z
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)
variable {I : Type z} {c e : I → Copy P}
variable (ref : (i : I) → Site M.Point (roles H P (c i) (e i)))

abbrev ProductSites := (i : I) → Sites H P M ref i

/-- Independent factors act by their own actual relabellings. -/
def productSiteAction : Action (I → Relabelling M.palette) (ProductSites H P M ref) where
  act := piAct (siteAct H P M ref)
  one_act _ := funext (fun _ => Subtype.ext rfl)
  mul_act _ _ _ := funext (fun _ => Subtype.ext rfl)

/-- The owner action is read at the selected independent factor. -/
noncomputable def factorOwnerAction (i : I) (d : CutIndex A) : Action (I → Relabelling M.palette) (Owner H P M ha d) where
  act g := (ownerAction H P M ha d).act (g i)
  one_act x := (ownerAction H P M ha d).one_act x
  mul_act g h x := (ownerAction H P M ha d).mul_act (g i) (h i) x

variable [DecidableEq I]

/-- A move supported at one factor changes precisely that factor of the product. -/
theorem single_move (i : I) (g : Relabelling M.palette) (x : ProductSites H P M ref) :
    (productSiteAction H P M ref).act (Function.update (fun _ : I => (1 : Relabelling M.palette)) i g) x =
      Function.update x i (siteAct H P M ref i g (x i)) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [productSiteAction,piAct,Function.update_self]
  · simp only [productSiteAction,piAct,Function.update_of_ne hj]
    exact siteAct_id H P M ref j (x j)

/-- Saturation puts each literal factor fixer inside the product imaginary's
    stabilizer, acting as the identity on the other factors. -/
theorem single_fixer_related (E : Setoid (ProductSites H P M ref))
    (i : I) (r : Reads H P (roles H P (c i) (e i)))
    (hsat : ∀ b u w, same H P M ha r u.val w.val → (slice E i b).r u w)
    (x : ProductSites H P M ref) (g : Relabelling M.palette)
    (hg : (fixMixed H P M ha (siteFrame H P M ha ref i r (x i))).mem g) :
    E.r x ((productSiteAction H P M ref).act (Function.update (fun _ : I => (1 : Relabelling M.palette)) i g) x) := by
  have he : same H P M ha r (x i).val (siteAct H P M ref i g (x i)).val := by
    intro j
    apply agrees_symm H P M ha (r j)
    exact agrees_fixed H P M ha (r j) ((x i).val j) _ g hg
      (fun a h => mem_siteFrame H P M ha ref i r (x i) j a h)
  have hs := hsat x (x i) (siteAct H P M ref i g (x i)) he
  change E.r (Function.update x i (x i)) (Function.update x i (siteAct H P M ref i g (x i))) at hs
  rw [Function.update_eq_self] at hs
  rw [single_move H P M ref]
  exact hs

/-- Subgroup formulation of the same actual fixer inclusion. -/
theorem single_fixer_mem (E : Setoid (ProductSites H P M ref))
    (hE : FineTableAffineFibres.Invariant (productSiteAction H P M ref).act E)
    (i : I) (r : Reads H P (roles H P (c i) (e i)))
    (hsat : ∀ b u w, same H P M ha r u.val w.val → (slice E i b).r u w)
    (x : ProductSites H P M ref) (g : Relabelling M.palette)
    (hg : (fixMixed H P M ha (siteFrame H P M ha ref i r (x i))).mem g) :
    Function.update (fun _ : I => (1 : Relabelling M.palette)) i g ∈ classSubgroup (productSiteAction H P M ref) E hE x :=
  single_fixer_related H P M ha ref E i r hsat x g hg

/-- Finite algebraic owner orbit over the product imaginary implies a
    finite orbit over the actual literal mixed frame in its selected factor. -/
theorem factor_finite (E : Setoid (ProductSites H P M ref))
    (hE : FineTableAffineFibres.Invariant (productSiteAction H P M ref).act E)
    (i : I) (r : Reads H P (roles H P (c i) (e i)))
    (hsat : ∀ b u w, same H P M ha r u.val w.val → (slice E i b).r u w)
    (x : ProductSites H P M ref) (d : CutIndex A) (y : Owner H P M ha d)
    (hf : Finite ((factorOwnerAction H P M ha (I := I) i d).Orbit
      (FineEdgeAlgebraicSupport.asData (classSubgroup (productSiteAction H P M ref) E hE x)) y)) :
    Finite ((ownerAction H P M ha d).Orbit (fixMixed H P M ha (siteFrame H P M ha ref i r (x i))) y) := by
  let V := factorOwnerAction H P M ha (I := I) i d
  let W := ownerAction H P M ha d
  let K := FineEdgeAlgebraicSupport.asData (classSubgroup (productSiteAction H P M ref) E hE x)
  let F := fixMixed H P M ha (siteFrame H P M ha ref i r (x i))
  let : Finite (V.Orbit K y) := hf
  let lift (u : W.Orbit F y) : V.Orbit K y := ⟨u.val,by
    obtain ⟨g,hg,hgu⟩ := u.property
    refine ⟨Function.update (fun _ : I => (1 : Relabelling M.palette)) i g,?_,?_⟩
    · exact single_fixer_mem H P M ha ref E hE i r hsat x g hg
    · change W.act (Function.update (fun _ : I => (1 : Relabelling M.palette)) i g i) y = u.val
      rw [Function.update_self]
      exact hgu⟩
  exact Finite.of_injective lift (fun u w he => Subtype.ext (congrArg (fun q : V.Orbit K y => q.val) he))

/-- Every algebraic owner of the actual product imaginary is determined by
    a retained owner generator in the selected factor. -/
theorem algebraic_covered (E : Setoid (ProductSites H P M ref))
    (hE : FineTableAffineFibres.Invariant (productSiteAction H P M ref).act E)
    (i : I) (r : Reads H P (roles H P (c i) (e i)))
    (hsat : ∀ b u w, same H P M ha r u.val w.val → (slice E i b).r u w)
    (hroot : Finite H.RootType) (hproper : ∀ b, Finite (H.ProperType b))
    (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (x : ProductSites H P M ref) (d : CutIndex A) (y : Owner H P M ha d)
    (hf : Finite ((factorOwnerAction H P M ha (I := I) i d).Orbit
      (FineEdgeAlgebraicSupport.asData (classSubgroup (productSiteAction H P M ref) E hE x)) y)) :
    Covered H P M ha (generatorFrame H P M ha ref i r (x i)) (.inr ⟨d,y⟩) := by
  have hfin := factor_finite H P M ha ref E hE i r hsat x d y hf
  obtain ⟨a,ha',hdet⟩ := (mixed_frame_iff H P M ha hroot hproper homM d
      (ProjectedComparisonAmalgamation.cut_infinite (hom := hom) (nonhard := nonhard) d)
      (siteFrame H P M ha ref i r (x i)) y).mp hfin
  rcases List.mem_append.mp ha' with hf' | ht'
  · obtain ⟨b,hb,hb'⟩ := determining_entry_generator H P M ha (r false) ((x i).val false) a hf' d y hdet
    exact ⟨b,generator_mem_frame H P M ha ref i r (x i) false b hb,hb'⟩
  · obtain ⟨b,hb,hb'⟩ := determining_entry_generator H P M ha (r true) ((x i).val true) a ht' d y hdet
    exact ⟨b,generator_mem_frame H P M ha ref i r (x i) true b hb,hb'⟩

omit [DecidableEq I] in
/-- Conversely, every covered owner has finite orbit under the actual
    product imaginary's stabilizer, by the global closure property. -/
theorem covered_algebraic (E : Setoid (ProductSites H P M ref))
    (hE : FineTableAffineFibres.Invariant (productSiteAction H P M ref).act E)
    (i : I) (r : Reads H P (roles H P (c i) (e i)))
    (hclosure : ∀ a b : ProductSites H P M ref, E.r a b → ∀ t,
      Covered H P M ha (generatorFrame H P M ha ref i r (b i)) t →
      Covered H P M ha (generatorFrame H P M ha ref i r (a i)) t)
    (x : ProductSites H P M ref) (d : CutIndex A) (y : Owner H P M ha d)
    (hy : Covered H P M ha (generatorFrame H P M ha ref i r (x i)) (.inr ⟨d,y⟩)) :
    Finite ((factorOwnerAction H P M ha (I := I) i d).Orbit
      (FineEdgeAlgebraicSupport.asData (classSubgroup (productSiteAction H P M ref) E hE x)) y) := by
  let V := factorOwnerAction H P M ha (I := I) i d
  let T := productSiteAction H P M ref
  let K := FineEdgeAlgebraicSupport.asData (classSubgroup T E hE x)
  let C := CoveredOwner H P M ha ref i r (x i) d
  let : Finite C := (covered_bound H P M ha ref i r (x i) d).1
  let f (u : V.Orbit K y) : C := ⟨u.val,by
    obtain ⟨g,hg,hgu⟩ := u.property
    have hg' : E.r x (T.act g x) := hg
    have h := covered_move H P M ha ref i r (g i) (x i) (.inr ⟨d,y⟩) hy
    have h' := hclosure x (T.act g x) hg' _ h
    change Covered H P M ha (generatorFrame H P M ha ref i r (x i)) (.inr ⟨d,V.act g y⟩) at h'
    rwa [hgu] at h'⟩
  exact Finite.of_injective f (fun u w he => Subtype.ext (congrArg (fun q : C => q.val) he))

/-- The algebraic owner values of the product imaginary are precisely the
    globally invariant closure of the retained owner generators. -/
theorem algebraic_iff_covered (E : Setoid (ProductSites H P M ref))
    (hE : FineTableAffineFibres.Invariant (productSiteAction H P M ref).act E)
    (i : I) (r : Reads H P (roles H P (c i) (e i)))
    (hsat : ∀ b u w, same H P M ha r u.val w.val → (slice E i b).r u w)
    (hclosure : ∀ a b : ProductSites H P M ref, E.r a b → ∀ t,
      Covered H P M ha (generatorFrame H P M ha ref i r (b i)) t →
      Covered H P M ha (generatorFrame H P M ha ref i r (a i)) t)
    (hroot : Finite H.RootType) (hproper : ∀ b, Finite (H.ProperType b))
    (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (x : ProductSites H P M ref) (d : CutIndex A) (y : Owner H P M ha d) :
    Finite ((factorOwnerAction H P M ha (I := I) i d).Orbit
      (FineEdgeAlgebraicSupport.asData (classSubgroup (productSiteAction H P M ref) E hE x)) y) ↔
    Covered H P M ha (generatorFrame H P M ha ref i r (x i)) (.inr ⟨d,y⟩) :=
  ⟨algebraic_covered H P M ha ref E hE i r hsat hroot hproper homM x d y,
    covered_algebraic H P M ha ref E hE i r hclosure x d y⟩

/-- Actual algebraic support in an indexed independent factor. -/
abbrev AlgebraicFibre (E : Setoid (ProductSites H P M ref))
    (hE : FineTableAffineFibres.Invariant (productSiteAction H P M ref).act E)
    (x : ProductSites H P M ref) (j : I × CutIndex A) :=
  FineEdgeAlgebraicSupport.AlgValues (factorOwnerAction H P M ha j.1 j.2)
    (classSubgroup (productSiteAction H P M ref) E hE x)

/-- The algebraic support bound needs only saturation, not the stronger
    global ancestry-closure property. -/
theorem algebraic_bound (E : Setoid (ProductSites H P M ref))
    (hE : FineTableAffineFibres.Invariant (productSiteAction H P M ref).act E)
    (i : I) (r : Reads H P (roles H P (c i) (e i)))
    (hsat : ∀ b u w, same H P M ha r u.val w.val → (slice E i b).r u w)
    (hroot : Finite H.RootType) (hproper : ∀ b, Finite (H.ProperType b))
    (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (x : ProductSites H P M ref) (d : CutIndex A) :
    Finite (AlgebraicFibre H P M ha ref E hE x (i,d)) ∧
      Nat.card (AlgebraicFibre H P M ha ref E hE x (i,d)) ≤ 2 := by
  let B := AlgebraicFibre H P M ha ref E hE x (i,d)
  let C := CoveredOwner H P M ha ref i r (x i) d
  let f (y : B) : C := ⟨y.val,algebraic_covered H P M ha ref E hE i r hsat hroot hproper homM x d y.val y.property⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun q : C => q.val) he)
  let h := covered_bound H P M ha ref i r (x i) d
  let : Finite C := h.1
  exact ⟨Finite.of_injective f hf,(Nat.card_le_card_of_injective f hf).trans h.2⟩

/-- The covered support is independent of the choice of saturated reads
    having the global ancestry-closure property. -/
theorem covered_read_independent (E : Setoid (ProductSites H P M ref))
    (hE : FineTableAffineFibres.Invariant (productSiteAction H P M ref).act E)
    (i : I) (r s : Reads H P (roles H P (c i) (e i)))
    (hr : ∀ b u w, same H P M ha r u.val w.val → (slice E i b).r u w)
    (hs : ∀ b u w, same H P M ha s u.val w.val → (slice E i b).r u w)
    (hcr : ∀ a b : ProductSites H P M ref, E.r a b → ∀ t,
      Covered H P M ha (generatorFrame H P M ha ref i r (b i)) t →
      Covered H P M ha (generatorFrame H P M ha ref i r (a i)) t)
    (hcs : ∀ a b : ProductSites H P M ref, E.r a b → ∀ t,
      Covered H P M ha (generatorFrame H P M ha ref i s (b i)) t →
      Covered H P M ha (generatorFrame H P M ha ref i s (a i)) t)
    (hroot : Finite H.RootType) (hproper : ∀ b, Finite (H.ProperType b))
    (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (x : ProductSites H P M ref) (d : CutIndex A) (y : Owner H P M ha d) :
    Covered H P M ha (generatorFrame H P M ha ref i r (x i)) (.inr ⟨d,y⟩) ↔
      Covered H P M ha (generatorFrame H P M ha ref i s (x i)) (.inr ⟨d,y⟩) :=
  (algebraic_iff_covered H P M ha ref E hE i r hr hcr hroot hproper homM x d y).symm.trans
    (algebraic_iff_covered H P M ha ref E hE i s hs hcs hroot hproper homM x d y)

section Full
open HierarchicalRankCoverage ProjectedSupportClosure
variable {n' : (allHierarchy hom normal nonhard).Rank → Nat} (P' : Scheme S n')
variable (M' : Model.{0,v,0} (copyLanguage P' A))
variable (ha' : ExactAge (allHierarchy hom normal nonhard) P' M')
variable {c' e' : I → Copy P'}
variable (ref' : (i : I) → Site M'.Point (roles (allHierarchy hom normal nonhard) P' (c' i) (e' i)))
local notation "H'" => allHierarchy hom normal nonhard

/-- On an actual visible distinct-copy factor, the saturated reads giving
    the canonical algebraic support exist by the checked descent theorem. -/
theorem full_algebraic_read
    (E' : Setoid (ProductSites H' P' M' ref'))
    (hE' : FineTableAffineFibres.Invariant (productSiteAction H' P' M' ref').act E')
    (homM : ∀ J : Copy P' → Type v, ExtendsFiniteIsomorphisms M'.palette J)
    (i : I) (p : ProjectedComparisonMasks.Site H' P' (c' i) (e' i))
    (hp : SiteCyclicDiagram.Read M'.palette (ref' i) (ref' i) false true = p.label) (hne : c' i ≠ e' i) :
    ∃ r : Reads H' P' (roles H' P' (c' i) (e' i)),
      (∀ b u w, same H' P' M' ha' r u.val w.val → (slice E' i b).r u w) ∧
      (∀ a b, E'.r a b → ∀ t, Covered H' P' M' ha' (generatorFrame H' P' M' ha' ref' i r (b i)) t →
        Covered H' P' M' ha' (generatorFrame H' P' M' ha' ref' i r (a i)) t) ∧
      (∀ (x : ProductSites H' P' M' ref') (d : CutIndex A) (y : Owner H' P' M' ha' d),
        Finite ((factorOwnerAction H' P' M' ha' (I := I) i d).Orbit
          (FineEdgeAlgebraicSupport.asData (classSubgroup (productSiteAction H' P' M' ref') E' hE' x)) y) ↔
        Covered H' P' M' ha' (generatorFrame H' P' M' ha' ref' i r (x i)) (.inr ⟨d,y⟩)) := by
  obtain ⟨r,hs,hc⟩ := full_generator_closure P' M' ha' ref' E' homM hE' i p hp hne
  exact ⟨r,hs,hc,fun x d y => algebraic_iff_covered H' P' M' ha' ref' E' hE' i r hs hc
    (all_root_finite hom normal nonhard) (all_proper_finite hom normal nonhard) homM x d y⟩

end Full
end NspFormalization.ProjectedProductFixer
