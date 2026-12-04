import NspFormalization.CoordinateInjection
import NspFormalization.PPGadgets

namespace NspFormalization.CoordinateCharts
open BinaryExtraction RelativeOperations CutGeometry ArityReduction RecurrentSeparation DirectedWalks
universe u v w y k t
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {α : Type y} {B : Palette Unit (fun _ => α)} {s : S}

namespace Coordinate
variable (Q : Coordinate A s B)

/-- The quotient sees an actual pair of real inputs as a separated edge. -/
def Separated (e : Edge X s s) : Prop := Q.read (colour A e) ≠ B.identity ()

theorem separated_iff (e : Edge X s s) : Q.Separated e ↔ Q.value e.1 ≠ Q.value e.2 := by
  unfold Separated colour
  rw [← Q.reads]
  exact not_congr (B.identity_iff () _ _)

theorem induced_two {f : Operation X 2} (hf : ListPreserving A f) (a b : X s) :
    Q.induced f () (two (Q.value a) (Q.value b)) = Q.value (f s (two a b)) := by
  have he : (fun r => Q.value (two a b r)) = two (Q.value a) (Q.value b) := by
    funext r; rcases fin2_cases r with rfl | rfl <;> simp
  rw [← he]; exact Q.induced_eq hf _

/-- An operation injective on the quotient preserves the union of the
    two input separations, not just their intersection. -/
theorem separated_output {f : Operation X 2} (hf : ListPreserving A f)
    (hi : Function.Injective (Q.induced f ())) (e d : Edge X s s)
    (hne : Q.Separated e ∨ Q.Separated d) : Q.Separated (applyEdge f e d) := by
  intro h
  have he : Q.value (f s (two e.1 d.1)) = Q.value (f s (two e.2 d.2)) := by
    by_contra hn
    exact ((Q.separated_iff (applyEdge f e d)).mpr hn) h
  rw [← Q.induced_two hf,← Q.induced_two hf] at he
  have ht := hi he
  rcases hne with hne | hne
  · exact (Q.separated_iff e).mp hne (congrFun ht 0)
  · exact (Q.separated_iff d).mp hne (by simpa using congrFun ht 1)

theorem injective_of_separated {f : Operation X 2} (hf : ListPreserving A f)
    (h : ∀ e d : Edge X s s, Q.Separated e ∨ Q.Separated d → Q.Separated (applyEdge f e d)) :
    Function.Injective (Q.induced f ()) := by
  intro x y he
  by_contra hne
  have hdiff : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
    by_contra hn; push Not at hn
    apply hne; funext r; rcases fin2_cases r with rfl | rfl <;> tauto
  let e : Edge X s s := (Q.rep (x 0),Q.rep (y 0))
  let d : Edge X s s := (Q.rep (x 1),Q.rep (y 1))
  have hs : Q.Separated e ∨ Q.Separated d := by
    rcases hdiff with hdiff | hdiff
    · exact Or.inl ((Q.separated_iff e).mpr (by simpa [e] using hdiff))
    · exact Or.inr ((Q.separated_iff d).mpr (by simpa [d] using hdiff))
  have hout := (Q.separated_iff _).mp (h e d hs)
  change Q.value (f s (two (Q.rep (x 0)) (Q.rep (x 1)))) ≠
    Q.value (f s (two (Q.rep (y 0)) (Q.rep (y 1)))) at hout
  rw [← Q.induced_two hf,← Q.induced_two hf,Q.value_rep,Q.value_rep,Q.value_rep,Q.value_rep,two_eta,two_eta] at hout
  exact hout he

/-- If a canonical replacement preserves all uniform fine choices of an
    operation, it preserves injection on every quotient on which the old
    operation was injective. No canonicity on the coarse orbital palette
    is required. -/
theorem injection_survives_uniform {f g : Operation X 2} (hf : ListPreserving A f) (hg : ListPreserving A g)
    (hu : ∀ (p : Word A) r, Context.Uniform f p r → ∀ test : Test p, test.chooses g r)
    (hi : Function.Injective (Q.induced f ())) : Function.Injective (Q.induced g ()) := by
  apply Q.injective_of_separated hg
  intro e d hsep
  by_cases he : colour A e = colour A d
  · have h : Q.Separated e := hsep.elim id (fun hd => by unfold Separated at *; rwa [he])
    have heq : colour A (applyEdge g e d) = colour A e := (output_choice hg e d).elim id (fun he' => he'.trans he.symm)
    change Q.read (colour A (applyEdge g e d)) ≠ B.identity ()
    rwa [heq]
  · let p : Word A := ⟨s,s,colour A e,colour A d,he⟩
    let t : Test p := ⟨e,d,rfl,rfl⟩
    by_cases h0 : Q.Separated e
    · by_cases h1 : Q.Separated d
      · change Q.read (colour A (applyEdge g e d)) ≠ B.identity ()
        rcases output_choice hg e d with h | h <;> rw [h] <;> assumption
      · have un : Context.Uniform f p 0 := by
          refine ⟨⟨t⟩,?_⟩
          intro z
          have hz : Q.Separated z.first := by
            unfold Separated at *; rwa [z.first_colour]
          have hnd : ¬ Q.Separated z.second := by
            unfold Separated at *; rwa [z.second_colour]
          have hout := Q.separated_output hf hi z.first z.second (Or.inl hz)
          rcases z.chooses_some hf with h | h
          · exact h
          · change colour A (applyEdge f z.first z.second) = p.pick 1 at h
            rw [Word.at_one] at h
            exact (hnd (by unfold Separated at *; rw [h] at hout; rw [z.second_colour]; exact hout)).elim
        have h := hu p 0 un t
        change colour A (applyEdge g e d) = p.pick 0 at h
        rw [Word.at_zero] at h
        change Q.read (colour A (applyEdge g e d)) ≠ B.identity ()
        rwa [h]
    · have h1 : Q.Separated d := hsep.resolve_left h0
      have un : Context.Uniform f p 1 := by
        refine ⟨⟨t⟩,?_⟩
        intro z
        have hz : Q.Separated z.second := by unfold Separated at *; rwa [z.second_colour]
        have hnd : ¬ Q.Separated z.first := by unfold Separated at *; rwa [z.first_colour]
        have hout := Q.separated_output hf hi z.first z.second (Or.inr hz)
        rcases z.chooses_some hf with h | h
        · change colour A (applyEdge f z.first z.second) = p.pick 0 at h
          rw [Word.at_zero] at h
          exact (hnd (by unfold Separated at *; rw [h] at hout; rw [z.first_colour]; exact hout)).elim
        · exact h
      have h := hu p 1 un t
      change colour A (applyEdge g e d) = p.pick 1 at h
      rw [Word.at_one] at h
      change Q.read (colour A (applyEdge g e d)) ≠ B.identity ()
      rwa [h]

end Coordinate

/-- Canonicalize on the fine real palette, retaining every uniform choice.
    This variant does not need an additional witnessed choice. -/
theorem canonicalize_uniform [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) {f : Operation X 2} (hf : ListPreserving A f) :
    ∃ g : Operation X 2, ListPreserving A g ∧ Canonical A g ∧
      ∀ (p : Word A) r, Context.Uniform f p r → ∀ test : Test p, test.chooses g r := by
  let C := full A
  have hsep (p q : Word A) (hp : Context.Uniform f p 0) (hq : Context.Uniform f q 1) : ¬ C.Reach p q := by
    intro h
    exact Context.uniform_ne (C.reach_first (full_edge_transitive hh) h ((full_allowed f).mpr hf) hp) hq
  obtain ⟨choice,g,hg,ht,h0,h1⟩ := C.extend_choices (full_compact hh) (fun p => Context.Uniform f p 0) (fun p => Context.Uniform f p 1) hsep
  have hg' := (full_allowed g).mp hg
  refine ⟨g,hg',canonical_of_table (reads_table hg' choice ht),?_⟩
  intro p r hu test
  rcases fin2_cases r with rfl | rfl
  · simpa only [h0 p hu] using ht p test
  · simpa only [h1 p hu] using ht p test

namespace Coordinate
variable (Q : Coordinate A s B)

/-- A fine canonical operation and its swap jointly separate quotient values.
    Equal quotient values are represented by the same real point, so the
    fine identity colour can be used along the diagonal corner path. -/
theorem induced_joint_line {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)
    (a b c : α) (hab : a ≠ b)
    (h0 : Q.induced f () (two a c) = Q.induced f () (two b c))
    (h1 : Q.induced f () (two c a) = Q.induced f () (two c b)) : False := by
  let x := Q.rep a
  let y := Q.rep b
  let z := Q.rep c
  have diag (x y : X s) : colour A (x,x) = colour A (y,y) :=
    ((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm
  have h0' : Q.value (f s (two x z)) = Q.value (f s (two y z)) := by
    rw [← Q.induced_two hf,← Q.induced_two hf]; simpa [x,y,z] using h0
  have h1' : Q.value (f s (two z x)) = Q.value (f s (two z y)) := by
    rw [← Q.induced_two hf,← Q.induced_two hf]; simpa [x,y,z] using h1
  have he := hc s s (x,y) (z,z) (x,y) (x,x) rfl (diag z x)
  have hd := hc s s (z,z) (x,y) (y,y) (x,y) (diag z y) rfl
  have hl : Q.value (f s (two x x)) = Q.value (f s (two y x)) := by
    apply (B.identity_iff () _ _).mp
    rw [Q.reads]
    change Q.read (colour A (applyEdge f (x,y) (x,x))) = B.identity ()
    rw [← he]
    change Q.read (A.colour s s (f s (two x z)) (f s (two y z))) = B.identity ()
    rw [← Q.reads]; exact (B.identity_iff () _ _).mpr h0'
  have hr : Q.value (f s (two y x)) = Q.value (f s (two y y)) := by
    apply (B.identity_iff () _ _).mp
    rw [Q.reads]
    change Q.read (colour A (applyEdge f (y,y) (x,y))) = B.identity ()
    rw [← hd]
    change Q.read (A.colour s s (f s (two z x)) (f s (two z y))) = B.identity ()
    rw [← Q.reads]; exact (B.identity_iff () _ _).mpr h1'
  have heq := hl.trans hr
  rw [← Q.induced_two hf,← Q.induced_two hf] at heq
  have heq' : Q.induced f () (two a a) = Q.induced f () (two b b) := by simpa [x,y] using heq
  exact separates_of_both (Q.induced_preserves hf) () (two a a) (two b b) (by simpa using hab) (by simpa using hab) heq'

theorem induced_jointly_injective {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f) :
    Function.Injective (fun x : Fin 2 → α => (Q.induced f () x,Q.induced f () (two (x 1) (x 0)))) := by
  intro x y h
  have h0 : Q.induced f () x = Q.induced f () y := congrArg Prod.fst h
  have h1 : Q.induced f () (two (x 1) (x 0)) = Q.induced f () (two (y 1) (y 0)) := congrArg Prod.snd h
  by_contra hne
  have hdiff : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
    by_contra hn; push Not at hn
    apply hne; funext r; rcases fin2_cases r with rfl | rfl <;> tauto
  have h0' : Q.induced f () (two (x 0) (x 1)) = Q.induced f () (two (y 0) (y 1)) := by simpa only [two_eta] using h0
  rcases hdiff with d0 | d1
  · by_cases d1 : x 1 = y 1
    · rw [← d1] at h0' h1
      exact Q.induced_joint_line hf hc _ _ _ d0 h0' h1
    · exact separates_of_both (Q.induced_preserves hf) () x y d0 d1 h0
  · by_cases d0 : x 0 = y 0
    · rw [← d0] at h0' h1
      exact Q.induced_joint_line hf hc _ _ _ d1 h1 h0'
    · exact separates_of_both (Q.induced_preserves hf) () x y d0 d1 h0

/-- Reading a composition on a quotient commutes with the combining term. -/
theorem induced_combine {j g : Operation X 2} (hj : ListPreserving A j) (hg : ListPreserving A g)
    (x : Fin 2 → α) : Q.induced (combineInjections j g) () x =
      Q.induced j () (two (Q.induced g () x) (Q.induced g () (two (x 1) (x 0)))) := by
  let r : Fin 2 → X s := fun i => Q.rep (x i)
  have hr : (fun i => Q.value (r i)) = x := funext (fun i => Q.value_rep _)
  have e : combineInjections j g s r = j s (two (g s r) (g s (two (r 1) (r 0)))) := by
    unfold combineInjections compose
    congr 1; funext i; rcases fin2_cases i with rfl | rfl <;> rfl
  change Q.value (combineInjections j g s r) = _
  rw [e,← Q.induced_two hj,← Q.induced_eq hg r,← Q.induced_two hg,hr,Q.value_rep,Q.value_rep]

theorem induced_combine_injective {j g : Operation X 2} (hj : ListPreserving A j) (hg : ListPreserving A g)
    (hc : Canonical A g) (hi : Function.Injective (Q.induced j ()) ∨ Function.Injective (Q.induced g ())) :
    Function.Injective (Q.induced (combineInjections j g) ()) := by
  intro x y he
  rw [Q.induced_combine hj hg x,Q.induced_combine hj hg y] at he
  rcases hi with hj' | hg'
  · have h := hj' he
    apply Q.induced_jointly_injective hg hc
    exact Prod.ext (congrFun h 0) (by simpa using congrFun h 1)
  · by_contra hn
    have h0 : Q.induced g () x ≠ Q.induced g () y := fun h => hn (hg' h)
    have h1 : Q.induced g () (two (x 1) (x 0)) ≠ Q.induced g () (two (y 1) (y 0)) := by
      intro h; apply hn
      have he := hg' h
      funext i; rcases fin2_cases i with rfl | rfl
      · simpa using congrFun he 1
      · simpa using congrFun he 0
    exact separates_of_both (Q.induced_preserves hj) () _ _ (by simpa using h0) (by simpa using h1) he

end Coordinate

/-- A finite family of actual quotients, allowed to share their real sort. -/
structure Family (A : Palette S X) (T : Type t) where
  sort : T → S
  carrier : T → Type y
  palette : (c : T) → Palette.{0,y,k} Unit (fun _ => carrier c)
  coord : (c : T) → Coordinate A (sort c) (palette c)

namespace Family
variable {T : Type t} (F : Family A T)

/-- Individual quotient injections can be combined in one actual ambient
    operation canonical on the real palette. -/
theorem common_injection [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (cs : List T)
    (hi : ∀ c ∈ cs, ∃ f : Operation X 2, ListPreserving A f ∧ Function.Injective ((F.coord c).induced f ())) :
    ∃ f : Operation X 2, ListPreserving A f ∧ Canonical A f ∧
      ∀ c ∈ cs, Function.Injective ((F.coord c).induced f ()) := by
  induction cs with
  | nil => exact ⟨projection 0,projection_preserves 0,projection_canonical 0,by simp⟩
  | cons c cs ih =>
    obtain ⟨f,hf,hfi⟩ := hi c (by simp)
    obtain ⟨j,hj,hjc,hju⟩ := canonicalize_uniform hh hf
    have hji := (F.coord c).injection_survives_uniform hf hj hju hfi
    obtain ⟨g,hg,hgc,hgi⟩ := ih (fun d hd => hi d (List.mem_cons_of_mem _ hd))
    let C := full A
    have hpoly := (full_allowed (combineInjections j g)).mp (combine_allowed C ((full_allowed j).mpr hj) ((full_allowed g).mpr hg))
    refine ⟨combineInjections j g,hpoly,combine_canonical hjc hgc,?_⟩
    intro d hd
    apply (F.coord d).induced_combine_injective hj hg hgc
    rcases List.mem_cons.mp hd with rfl | hd
    · exact Or.inl hji
    · exact Or.inr (hgi d hd)

/-- PINJ for a finite collection of recurrent point coordinates, or a
    single ambient pp-NAE obstruction. -/
theorem recurrent_common_or_obstruction [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    [∀ c, Finite ((F.palette c).Colour () ())]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (cs : List T)
    (hn : ∀ c ∈ cs, ∃ a b : F.carrier c, a ≠ b)
    (hs : ∀ c ∈ cs, Coordinate.NoFiniteSections (F.palette c))
    (hr : ∀ c ∈ cs, ∀ x y : F.carrier c, ∃ n, Directed (fun a b => (F.palette c).colour () () a b =
      (F.palette c).colour () () x y) y n x) :
    (∃ f : Operation X 2, ListPreserving A f ∧ Canonical A f ∧
      ∀ c ∈ cs, Function.Injective ((F.coord c).induced f ())) ∨ Coordinate.HasNAEObstruction A := by
  classical
  by_cases hobs : Coordinate.HasNAEObstruction A
  · exact Or.inr hobs
  · apply Or.inl
    apply F.common_injection hh cs
    intro c hc
    rcases (F.coord c).recurrent_injection_or_obstruction hh (hn c hc) (hs c hc) (hr c hc) with hi | hpp
    · obtain ⟨f,hf,_,hi⟩ := hi; exact ⟨f,hf,hi⟩
    · exact (hobs hpp).elim

end Family
end NspFormalization.CoordinateCharts
