import NspFormalization.IncomparableCuts
import NspFormalization.PacketSwaps
import Mathlib.Data.Fintype.Pi

namespace NspFormalization.CutChain
open CutGeometry
open CoordinateCharts.Coordinate (restrictedSetoid HasNAEObstruction)
open LargeSections (HasColouringObstruction)
open PacketSwaps (TwoPointClasses)
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X} {s : S}

/-- The excluded obstructions are actual finite networks, not an assumed
    classification of the polymorphisms of a quotient. -/
structure ObstructionFree (A : Palette S X) : Prop where
  noNAE : ¬ HasNAEObstruction A
  noColouring : ¬ HasColouringObstruction A


theorem comparable (h : ObstructionFree A) (E F : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (hF : ColourInvariant (A.colour s s) F) (ha : PointAlign (A.colour s s)) : Refines E F ∨ Refines F E :=
  IncomparableCuts.comparable E F hE hF ha h.noNAE h.noColouring

/-- A proper refinement has a witness over every possible anchor. -/
theorem strict_witness (E F : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (hF : ColourInvariant (A.colour s s) F) (ha : PointAlign (A.colour s s))
    (hn : ¬ Refines F E) (o : X s) : ∃ a, F.r o a ∧ ¬ E.r o a := by
  classical
  have hw : ∃ a b, F.r a b ∧ ¬ E.r a b := by
    by_contra hn'; apply hn; intro a b hab; by_contra hnE; exact hn' ⟨a,b,hab,hnE⟩
  obtain ⟨a,b,hab,hnab⟩ := hw
  obtain ⟨e,he,hcol⟩ := ha a o
  refine ⟨e b,?_⟩
  rw [← he]
  exact ⟨(hF _ _ _ _ (hcol a b)).mpr hab,fun he => hnab ((hE _ _ _ _ (hcol a b)).mp he)⟩

/-- Any finite proper section has at most two classes in the absence of
    the finite colouring obstruction. -/
theorem finite_cover (h : ObstructionFree A) (E F : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (hF : ColourInvariant (A.colour s s) F) (o a : X s)
    (hFa : F.r o a) (hnEa : ¬ E.r o a) [Finite (Quotient (restrictedSetoid E F o))] :
    ∀ x, F.r o x → E.r o x ∨ E.r a x := by
  classical
  intro x hx
  by_contra hn
  apply h.noColouring
  exact LargeSections.obstruction_of_three_classes E F hE hF o ⟨o,F.iseqv.refl o⟩ ⟨a,hFa⟩ ⟨x,hx⟩
    hnEa (fun he => hn (Or.inr he)) (fun he => hn (Or.inl he))

/-- A strict invariant refinement of finite relative index is possible
    only when its finer cut is equality and its coarser cut is a matching. -/
theorem finite_section (h : ObstructionFree A) (E F : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (hF : ColourInvariant (A.colour s s) F) (ha : PointAlign (A.colour s s))
    (href : Refines E F) (hn : ¬ Refines F E) (o : X s)
    [Finite (Quotient (restrictedSetoid E F o))] :
    (∀ x y, E.r x y ↔ x = y) ∧ TwoPointClasses F := by
  classical
  obtain ⟨a,hFa,hnEa⟩ := strict_witness E F hE hF ha hn o
  have hcover := finite_cover h E F hE hF o a hFa hnEa
  have heq : ∀ x y, E.r x y ↔ x = y := by
    intro x y
    constructor
    · intro he
      by_contra hne
      exact h.noNAE (BinarySections.obstruction_of_cuts E F hE hF href o a hFa hnEa hcover ha ⟨x,y,he,hne⟩)
    · rintro rfl; exact E.iseqv.refl _
  have hne : a ≠ o := by intro he; exact hnEa ((heq o a).mpr he.symm)
  have two_at (z : X s) (hz : F.r o z) : z = o ∨ z = a :=
    (hcover z hz).elim (fun he => Or.inl ((heq _ _).mp he).symm) (fun he => Or.inr ((heq _ _).mp he).symm)
  refine ⟨heq,?_⟩
  intro x
  obtain ⟨e,he,hcol⟩ := ha o x
  refine ⟨e a,?_,?_,?_⟩
  · rw [← he]; exact (hF _ _ _ _ (hcol o a)).mpr hFa
  · intro hn'; exact hne (e.injective (hn'.trans he.symm))
  · intro z hz
    have hz' : F.r o (e.symm z) := by
      apply (hF _ _ _ _ (hcol o (e.symm z))).mp
      rwa [he,e.apply_symm_apply]
    rcases two_at _ hz' with hz' | hz'
    · left; rw [← he,← hz',e.apply_symm_apply]
    · right; rw [← hz',e.apply_symm_apply]

/-- A matching cannot properly refine another matching. -/
theorem matching_refines {E F : Setoid (X s)} (hE : TwoPointClasses E) (hF : TwoPointClasses F)
    (href : Refines E F) : Refines F E := by
  intro x y hy
  obtain ⟨a,ha,hne,hcover⟩ := hE x
  obtain ⟨b,hb,hnb,hcover'⟩ := hF x
  have he : a = b := (hcover' a (href x a ha)).resolve_left hne
  rcases hcover' y hy with rfl | rfl
  · exact E.iseqv.refl _
  · rwa [← he]

theorem matching_unique (h : ObstructionFree A) (E F : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (hF : ColourInvariant (A.colour s s) F) (ha : PointAlign (A.colour s s))
    (hEm : TwoPointClasses E) (hFm : TwoPointClasses F) : E = F := by
  rcases comparable h E F hE hF ha with he | hf
  · exact Setoid.ext (fun x y => ⟨he x y,matching_refines hEm hFm he x y⟩)
  · exact Setoid.ext (fun x y => ⟨matching_refines hFm hEm hf x y,hf x y⟩)

/-- A proper nontrivial matching is the least nontrivial cut. -/
theorem matching_least (h : ObstructionFree A) (E F : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (hF : ColourInvariant (A.colour s s) F) (ha : PointAlign (A.colour s s))
    (hEm : TwoPointClasses E) (hnF : ∃ x y, F.r x y ∧ x ≠ y) : Refines E F := by
  rcases comparable h E F hE hF ha with he | hf
  · exact he
  · intro x y hxy
    obtain ⟨a,ha',hne,hcover⟩ := hEm x
    obtain ⟨b,hb,hbne⟩ := BinarySections.other_of_nontrivial F hF ha hnF x
    have hba := (hcover b (hf x b hb)).resolve_left (Ne.symm hbne)
    rcases hcover y hxy with rfl | rfl
    · exact F.iseqv.refl _
    · rwa [← hba]

/-- Every colour-invariant setoid is determined by the list of its colours,
    so the set of all invariant cuts of a finite palette is finite. -/
theorem finite_cuts {α : Type u} {K : Type w} [Finite K] (col : α → α → K) :
    Finite {E : Setoid α // ColourInvariant col E} := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let f (E : {E : Setoid α // ColourInvariant col E}) : K → Bool := fun c =>
    decide (∃ x y, E.val.r x y ∧ col x y = c)
  apply Finite.of_injective f
  intro E F he
  apply Subtype.ext
  apply Setoid.ext
  intro x y
  have hread (G : {E : Setoid α // ColourInvariant col E}) : f G (col x y) = true ↔ G.val.r x y := by
    simp only [f,decide_eq_true_eq]
    constructor
    · rintro ⟨a,b,hab,hc⟩; exact (G.property _ _ _ _ hc).mp hab
    · intro h; exact ⟨x,y,h,rfl⟩
  rw [← hread E,← hread F,he]

/-- The finite cut set is a chain under refinement, and each strict finite
    section in that chain has the stated bottom-matching form. -/
theorem cut_structure (h : ObstructionFree A) [Finite (A.Colour s s)] (ha : PointAlign (A.colour s s)) :
    Finite {E : Setoid (X s) // ColourInvariant (A.colour s s) E} ∧
    (∀ E F : {E : Setoid (X s) // ColourInvariant (A.colour s s) E}, Refines E.val F.val ∨ Refines F.val E.val) ∧
    (∀ (E F : {E : Setoid (X s) // ColourInvariant (A.colour s s) E}) (o : X s),
      Refines E.val F.val → ¬ Refines F.val E.val → Finite (Quotient (restrictedSetoid E.val F.val o)) →
      (∀ x y, E.val.r x y ↔ x = y) ∧ TwoPointClasses F.val) := by
  refine ⟨finite_cuts _,fun E F => comparable h E.val F.val E.property F.property ha,?_⟩
  intro E F o href hn hf
  exact finite_section h E.val F.val E.property F.property ha href hn o

end NspFormalization.CutChain
