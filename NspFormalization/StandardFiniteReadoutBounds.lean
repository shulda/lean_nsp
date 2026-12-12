import NspFormalization.StandardHierarchyPrefix

namespace NspFormalization.StandardFiniteReadoutBounds
open ActualCutForest CoordinateForest CutGeometry TopSlice SafeBandGeometry
open HierarchicalRankCoverage StandardHierarchyPrefix Cslib.Complexity
universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

private theorem cutMask_card {Y K : Type*} [Finite K] (colour : Y → Y → K) :
    Nat.card {E : Setoid Y // ColourInvariant colour E} ≤ Nat.card (K → Bool) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let mask (E : {E : Setoid Y // ColourInvariant colour E}) (c : K) :=
    decide (∃ x y, E.val.r x y ∧ colour x y = c)
  apply Nat.card_le_card_of_injective mask
  intro E F eq
  apply Subtype.ext
  apply Setoid.ext
  intro x y
  have reads (G : {E : Setoid Y // ColourInvariant colour E}) :
      mask G (colour x y) = true ↔ G.val.r x y := by
    simp only [mask,decide_eq_true_eq]
    exact ⟨fun ⟨a,b,hab,hc⟩ => (G.property _ _ _ _ hc).mp hab,fun h => ⟨x,y,h,rfl⟩⟩
  rw [← reads E,← reads F,eq]

/-- Every proper coordinate kind is represented by a cut whose mask is
    among the finitely many Boolean masks of a self palette. -/
theorem cutKind_card :
    Nat.card (CutIndex.Kind A) ≤ Nat.card (Σ s : S, A.Colour s s → Bool) := by
  classical
  let B (s : S) := {E : Setoid (X s) // ColourInvariant (A.colour s s) E}
  let : Finite (CutIndex A) := CutIndex.finite
  let : ∀ s, Finite (B s) := fun s => CutChain.finite_cuts _
  let : Fintype S := Fintype.ofFinite S
  let (s : S) : Fintype (B s) := Fintype.ofFinite _
  let (s : S) : Fintype (A.Colour s s) := Fintype.ofFinite _
  calc
    Nat.card (CutIndex.Kind A) ≤ Nat.card (CutIndex A) :=
      Nat.card_le_card_of_surjective CutIndex.kind Quotient.mk_surjective
    _ ≤ Nat.card (Σ s : S, B s) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ ≤ Nat.card (Σ s : S, A.Colour s s → Bool) := by
      simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]
      apply Finset.sum_le_sum
      intro s _
      simpa only [Nat.card_eq_fintype_card] using cutMask_card (A.colour s s)

/-- A schedule visits the root and at most one level for each proper kind. -/
theorem schedule_length (L : List (Level (A := A))) (h : L.Nodup) :
    L.length ≤ 1 + Nat.card (Σ s : S, A.Colour s s → Bool) := by
  classical
  let : Finite (CutIndex.Kind A) := CutIndex.kind_finite
  have hi : Function.Injective L.get := by
    intro i j he
    apply Fin.ext
    change L[i.val] = L[j.val] at he
    exact (List.Nodup.getElem_inj_iff h).mp he
  have hc : L.length ≤ Nat.card (Level (A := A)) := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective L.get hi
  apply hc.trans
  change Nat.card (Option (CutIndex.Kind A)) ≤ _
  let : Fintype (CutIndex.Kind A) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  have hb := cutKind_card (A := A)
  omega

variable [DecidableEq S] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

private theorem componentType_card {Y : Type v} {C : Chart A Y} (q : Y)
    (tr : Hom.Transitive C.action) :
    Nat.card (ComponentType hom normal nonhard q tr) ≤ Nat.card S := by
  let ref (k : ComponentType hom normal nonhard q tr) :=
    (componentRank hom normal nonhard q tr k).ref
  apply Nat.card_le_card_of_injective ref
  intro k l he
  apply Subtype.ext
  rw [← component_key hom normal nonhard q tr k,← component_key hom normal nonhard q tr l]
  exact domain_same_ref hom normal nonhard q tr _ _ he

private theorem component_card (p : Level (A := A)) :
    Nat.card (Component (allHierarchy hom normal nonhard) p) ≤ Nat.card S := by
  cases p with
  | none => exact componentType_card hom normal nonhard (⟨()⟩ : ULift.{v} Unit) (root_trans A)
  | some k => exact componentType_card hom normal nonhard (cutBase k) (parentTrans (cutRep k) hom)

local instance : Finite (allHierarchy hom normal nonhard).RootType :=
  all_root_finite hom normal nonhard
local instance (k : CutIndex.Kind A) : Finite ((allHierarchy hom normal nonhard).ProperType k) :=
  all_proper_finite hom normal nonhard k

/-- Each ordered component label fits in the number of named real sorts. -/
theorem levelComponent_le (p : Level (A := A)) (s : S) :
    levelComponent (allHierarchy hom normal nonhard) p s ≤ Nat.card S := by
  classical
  let T := Component (allHierarchy hom normal nonhard) p
  let : Fintype T := Fintype.ofFinite T
  have bound (t : T) : StandardHierarchyPrefix.code t ≤ Nat.card T := by
    unfold StandardHierarchyPrefix.code
    rw [Nat.card_eq_fintype_card]
    exact Nat.succ_le_of_lt (Fintype.equivFin T t).isLt
  unfold levelComponent component
  split
  · exact (bound _).trans (component_card hom normal nonhard p)
  · exact Nat.zero_le _


/-- The rank count is bounded in terms of just the finite table sizes. -/
theorem rank_card : Nat.card (allHierarchy hom normal nonhard).Rank ≤
    (1 + Nat.card (Σ s : S, A.Colour s s → Bool)) * Nat.card S := by
  classical
  let H := allHierarchy hom normal nonhard
  let : Finite (CutIndex.Kind A) := CutIndex.kind_finite
  let : Fintype (CutIndex.Kind A) := Fintype.ofFinite _
  let : Fintype S := Fintype.ofFinite S
  let f : H.Rank → Level (A := A) × S := fun r => match r with
    | .inl k => (none,(componentRank hom normal nonhard (⟨()⟩ : ULift.{v} Unit) (root_trans A) k).ref)
    | .inr ⟨p,k⟩ => (some p,(componentRank hom normal nonhard (cutBase p) (parentTrans (cutRep p) hom) k).ref)
  have ref_inj {Y : Type v} {C : Chart A Y} (q : Y) (tr : Hom.Transitive C.action) :
      Function.Injective (fun k : ComponentType hom normal nonhard q tr =>
        (componentRank hom normal nonhard q tr k).ref) := by
    intro k l he
    apply Subtype.ext
    rw [← component_key hom normal nonhard q tr k,← component_key hom normal nonhard q tr l]
    exact domain_same_ref hom normal nonhard q tr _ _ he
  have hf : Function.Injective f := by
    intro a b hab
    rcases a with a | ⟨p,a⟩ <;> rcases b with b | ⟨q,b⟩
    · exact congrArg Sum.inl (ref_inj (⟨()⟩ : ULift.{v} Unit) (root_trans A) (congrArg Prod.snd hab))
    · have h : (none : Level (A := A)) = some q := congrArg Prod.fst hab
      cases h
    · have h : (some p : Level (A := A)) = none := congrArg Prod.fst hab
      cases h
    · have hp : p = q := Option.some.inj (congrArg Prod.fst hab)
      subst q
      exact congrArg (fun c : H.ProperType p => (Sum.inr ⟨p,c⟩ : H.Rank))
        (ref_inj (cutBase p) (parentTrans (cutRep p) hom) (congrArg Prod.snd hab))
  have h := Nat.card_le_card_of_injective f hf
  apply h.trans
  change Nat.card (Option (CutIndex.Kind A) × S) ≤ _
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_option,
    ← Nat.card_eq_fintype_card (α := CutIndex.Kind A), ← Nat.card_eq_fintype_card (α := S)]
  exact Nat.mul_le_mul_right _ (by have := cutKind_card (A := A); omega)

end NspFormalization.StandardFiniteReadoutBounds
