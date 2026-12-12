import NspFormalization.PrefixProjectedAge

namespace NspFormalization.PrefixParentOrbitalReturn

open ActualCutForest AlternatingWalks AgeExtensionSchedule BinaryExtraction DirectedWalks
open HierarchicalCopiedAge HierarchicalRankCoverage PrefixProjectedAge
open ProjectedOwnerReadout Cslib.Complexity OrbitAvoidance CoordinateForest
open SafeBandProjectedAge (Scheme Copy copyLanguage)

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (keep : Option (CutIndex.Kind A) → Prop)
variable {n : (restrict (allHierarchy hom normal nonhard) keep).Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable (ha : ExactAge (restrict (allHierarchy hom normal nonhard) keep) P M)
variable (d : CutIndex A)
variable (c : Copy P) (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1))

local notation "H" => allHierarchy hom normal nonhard
local notation "K" => restrict H keep
local notation "read" => copyOwner K P M ha d c hc

/-- Only parent values realized by this copied sort are in the action. -/
noncomputable abbrev ParentImage := Set.range read

noncomputable def ofPoint (x : M.Point c) : ParentImage keep P M ha d c hc := ⟨read x,⟨x,rfl⟩⟩

/-- The action uses the same ambient relabelling on every copied parent image. -/
noncomputable def parentMove (g : Relabelling M.palette) (a : ParentImage keep P M ha d c hc) :
    ParentImage keep P M ha d c hc :=
  ⟨(ownerAction K P M ha d).act g a.val,by
    obtain ⟨x,hx⟩ := a.property
    exact ⟨g.forward c x,((read).equivariant g x).trans (congrArg ((ownerAction K P M ha d).act g) hx)⟩⟩

private theorem move_point (g : Relabelling M.palette) (x : M.Point c) :
    parentMove keep P M ha d c hc g (ofPoint keep P M ha d c hc x) =
      ofPoint keep P M ha d c hc (g.forward c x) :=
  Subtype.ext ((read).equivariant g x).symm

variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)

include homM in
theorem parent_transitive : ∀ a b, ∃ g, parentMove keep P M ha d c hc g a = b := by
  rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
  obtain ⟨g,hg⟩ := copy_owner_transitive K P M ha d c hc homM x y
  exact ⟨g,Subtype.ext hg⟩

include homM in
/-- Each pair orbital of the actual copied parent action has a returning
    walk. For distinct parents its representing colour crosses the
    current coordinate, so its return follows from the selected ancestors. -/
theorem parent_recurrence (hk : KeepsAncestors H keep d) :
    PointRecurrence (parentMove keep P M ha d c hc) := by
  intro a b
  by_cases he : a = b
  · subst b
    exact ⟨0,.nil _⟩
  obtain ⟨x,hx⟩ := a.property
  obtain ⟨y,hy⟩ := b.property
  have ha' : ofPoint keep P M ha d c hc x = a := Subtype.ext hx
  have hb' : ofPoint keep P M ha d c hc y = b := Subtype.ext hy
  subst a b
  have hn : ¬ Read K P M d ⟨c,x⟩ ⟨c,y⟩ := fun hr =>
    he (Subtype.ext ((owner_eq K P M ha d _ _).mpr hr))
  let tr := full_edge_transitive homM
  let D : SiteReturnRamsey.PairData (fun (g : Relabelling M.palette) (u : M.Point c) => g.forward c u)
      (M.colour c c) := {
    transitive := sort_transitive tr c
    invariant := fun g u w => g.preserves c c u w
    align := fun u w u' w' h => by
      obtain ⟨g,_,hg⟩ := tr c c (u,w) (u',w') h
      exact ⟨g,congrArg Prod.fst hg,congrArg Prod.snd hg⟩ }
  have hr := actual_crossing_returns keep P M ha d hk c hc x y hn
  obtain ⟨m,hm⟩ := SiteReturnRamsey.back_of_return D hr (x := x) (y := y) rfl
  refine ⟨m,hm.map (ofPoint keep P M ha d c hc) ?_⟩
  intro u w hw
  obtain ⟨g,hgu,hgw⟩ := (SiteReturnRamsey.orbital_iff D x y u w).mp hw
  exact ⟨g,(move_point keep P M ha d c hc g x).trans (congrArg (ofPoint keep P M ha d c hc) hgu),
    (move_point keep P M ha d c hc g y).trans (congrArg (ofPoint keep P M ha d c hc) hgw)⟩

variable (e : Copy P) (he : Nonempty (SafeParentChart.ParentMap d.invariant e.1))

include homM in
/-- Both guard-copying paths can use the actual processed projection,
    without requiring recurrence of colours inside the current parent. -/
theorem alternating_return (hk : KeepsAncestors H keep d)
    {rho sigma : ParentImage keep P M ha d c hc → ParentImage keep P M ha d e he → Prop}
    (hrho : ∀ g a b, rho a b → rho (parentMove keep P M ha d c hc g a) (parentMove keep P M ha d e he g b))
    (hsigma : ∀ g a b, sigma a b → sigma (parentMove keep P M ha d c hc g a) (parentMove keep P M ha d e he g b))
    (hρ : ∃ a b, rho a b) (hσ : ∃ a b, sigma a b) (x : ParentImage keep P M ha d c hc) :
    ∃ m, 0 < m ∧ Walk rho sigma x m x ∧ Walk sigma rho x m x :=
  positive_both_directions (parentMove keep P M ha d c hc) (parentMove keep P M ha d e he)
    (parent_transitive keep P M ha d c hc homM) (parent_transitive keep P M ha d e he homM)
    (parent_recurrence keep P M ha d c hc homM hk) hrho hsigma hρ hσ x

end NspFormalization.PrefixParentOrbitalReturn
