import NspFormalization.OppositeTests

namespace NspFormalization.BinaryExtraction

universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette S X}

/-- Canonicality on actual ordered pairs, with no arbitrary values on
    unrealized colour words required. -/
def Canonical (A : Palette S X) (f : Operation X 2) : Prop :=
  ∀ s t (e d e' d' : Edge X s t), colour A e = colour A e' → colour A d = colour A d' →
    colour A (applyEdge f e d) = colour A (applyEdge f e' d')

theorem canonical_of_table {f : Operation X 2} {choice : Word A → Fin 2}
    (h : ∀ s t (e d : Edge X s t), colour A (applyEdge f e d) = readTable choice s t (colour A e) (colour A d)) :
    Canonical A f := by
  intro s t e d e' d' he hd
  rw [h,h,he,hd]

theorem canonical_table {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f) :
    ∃ choice : Word A → Fin 2, ∀ s t (e d : Edge X s t),
      colour A (applyEdge f e d) = readTable choice s t (colour A e) (colour A d) := by
  classical
  let choice (p : Word A) : Fin 2 := if h : Nonempty (Test p) then
    if (Classical.choice h).chooses f 0 then 0 else 1
    else 0
  refine ⟨choice,reads_table hf choice ?_⟩
  intro p test
  let h : Nonempty (Test p) := ⟨test⟩
  let other : Test p := Classical.choice h
  have he : colour A (test.output f) = colour A (other.output f) := hc p.s p.t _ _ _ _
    (test.first_colour.trans other.first_colour.symm) (test.second_colour.trans other.second_colour.symm)
  change colour A (test.output f) = p.pick (choice p)
  rw [he]
  change other.chooses f (choice p)
  unfold choice
  rw [dite_eq_left h]
  by_cases h0 : other.chooses f 0
  · rwa [ite_eq_left h0]
  · rw [ite_eq_right h0]
    exact (other.chooses_some hf).resolve_left h0

def swapTuple {s : S} (x : Power X 2 s) : Power X 2 s := two (x 1) (x 0)

@[simp] theorem swapTuple_zero {s : S} (x : Power X 2 s) : swapTuple x 0 = x 1 := rfl
@[simp] theorem swapTuple_one {s : S} (x : Power X 2 s) : swapTuple x 1 = x 0 := by simp [swapTuple]
@[simp] theorem swapTuple_swapTuple {s : S} (x : Power X 2 s) : swapTuple (swapTuple x) = x := by
  unfold swapTuple; simp only [two_zero,two_one,two_eta]

theorem swapTuple_injective (s : S) : Function.Injective (swapTuple (X := X) (s := s)) := by
  intro x y he
  have h := congrArg swapTuple he
  simpa only [swapTuple_swapTuple] using h

def swapped (f : Operation X 2) : Operation X 2 := fun s x => f s (swapTuple x)

theorem swapped_eq_compose (f : Operation X 2) : swapped f = compose f (two (projection 1) (projection 0)) := by
  funext s x
  apply congrArg (f s)
  funext r
  rcases fin2_cases r with rfl | rfl <;> simp [swapTuple,projection]

@[simp] theorem applyEdge_swapped (f : Operation X 2) {s t : S} (e d : Edge X s t) :
    applyEdge (swapped f) e d = applyEdge f d e := by simp [applyEdge,swapped,swapTuple]

theorem swapped_canonical {f : Operation X 2} (hc : Canonical A f) : Canonical A (swapped f) := by
  intro s t e d e' d' he hd
  simp only [applyEdge_swapped]
  exact hc s t d e d' e' hd he

theorem compose_canonical {f g h : Operation X 2} (hf : Canonical A f) (hg : Canonical A g) (hh : Canonical A h) :
    Canonical A (compose f (two g h)) := by
  intro s t e d e' d' he hd
  simp only [applyEdge_compose]
  exact hf s t _ _ _ _ (hg s t _ _ _ _ he hd) (hh s t _ _ _ _ he hd)

theorem projection_canonical (r : Fin 2) : Canonical A (projection r) := by
  intro s t e d e' d' he hd
  rcases fin2_cases r with rfl | rfl
  · simpa using he
  · simpa using hd

/-- If both argument orders collapsed a horizontal line test, canonicity
    would make the two edges along the diagonal corner path collapse. -/
theorem joint_line_contradiction {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)
    (s : S) (a b c : X s) (hab : a ≠ b)
    (h0 : f s (two a c) = f s (two b c)) (h1 : f s (two c a) = f s (two c b)) : False := by
  have diag (x y : X s) : colour A (x,x) = colour A (y,y) :=
    ((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm
  have he := hc s s (a,b) (c,c) (a,b) (a,a) rfl (diag c a)
  have hd := hc s s (c,c) (a,b) (b,b) (a,b) (diag c b) rfl
  have e0 : colour A (applyEdge f (a,b) (c,c)) = A.identity s := (A.identity_iff _ _ _).mpr h0
  have e1 : colour A (applyEdge f (c,c) (a,b)) = A.identity s := (A.identity_iff _ _ _).mpr h1
  have hleft : f s (two a a) = f s (two b a) := (A.identity_iff _ _ _).mp (he.symm.trans e0)
  have hright : f s (two b a) = f s (two b b) := (A.identity_iff _ _ _).mp (hd.symm.trans e1)
  exact separates_of_both hf s (two a a) (two b b) (by simpa using hab) (by simpa using hab) (hleft.trans hright)

/-- A canonical binary list polymorphism and its argument reversal jointly
    separate every two distinct pairs of coordinate values. -/
theorem jointly_injective {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f) (s : S) :
    Function.Injective (fun x : Power X 2 s => (f s x,swapped f s x)) := by
  intro x y h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  change f s x = f s y at h0
  change f s (two (x 1) (x 0)) = f s (two (y 1) (y 0)) at h1
  by_contra hne
  have hdiff : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
    by_contra h
    push Not at h
    apply hne
    funext r; rcases fin2_cases r with rfl | rfl <;> tauto
  have h0' : f s (two (x 0) (x 1)) = f s (two (y 0) (y 1)) := by simpa only [two_eta] using h0
  rcases hdiff with d0 | d1
  · by_cases d1 : x 1 = y 1
    · rw [← d1] at h0' h1
      exact joint_line_contradiction hf hc s (x 0) (y 0) (x 1) d0 h0' h1
    · exact separates_of_both hf s x y d0 d1 h0
  · by_cases d0 : x 0 = y 0
    · rw [← d0] at h0' h1
      exact joint_line_contradiction hf hc s (x 1) (y 1) (x 0) d1 h1 h0'
    · exact separates_of_both hf s x y d0 d1 h0

/-- The standard composition combining the injection coordinates of two
    canonical binary polymorphisms. -/
def combineInjections (j g : Operation X 2) : Operation X 2 := compose j (two g (swapped g))

theorem combine_canonical {j g : Operation X 2} (hj : Canonical A j) (hg : Canonical A g) :
    Canonical A (combineInjections j g) := compose_canonical hj hg (swapped_canonical hg)

theorem combine_allowed (C : Context A) {j g : Operation X 2} (hj : C.allowed j) (hg : C.allowed g) :
    C.allowed (combineInjections j g) := by
  apply C.mix _ _ _ hj hg
  rw [swapped_eq_compose]
  exact C.mix _ _ _ hg (C.projections 1) (C.projections 0)

theorem combine_injective {j g : Operation X 2} (hj : ListPreserving A j) (hg : ListPreserving A g)
    (hc : Canonical A g) (s : S) (hinj : Function.Injective (j s) ∨ Function.Injective (g s)) :
    Function.Injective (combineInjections j g s) := by
  intro x y he
  have eq (z : Power X 2 s) : combineInjections j g s z = j s (two (g s z) (swapped g s z)) := by
    unfold combineInjections compose
    congr 1
    funext r; rcases fin2_cases r with rfl | rfl <;> simp
  rw [eq,eq] at he
  rcases hinj with h | h
  · have hh := h he
    apply jointly_injective hg hc s
    exact Prod.ext (by simpa using congrFun hh 0) (by simpa using congrFun hh 1)
  · by_contra hn
    have h0 : g s x ≠ g s y := fun he => hn (h he)
    have h1 : swapped g s x ≠ swapped g s y := fun he => hn (swapTuple_injective s (h he))
    exact separates_of_both hj s (two (g s x) (swapped g s x)) (two (g s y) (swapped g s y))
      (by simpa using h0) (by simpa using h1) he

/-- Finite families of canonical injections can be combined in one clone. -/
theorem finite_common_injection (C : Context A) (sorts : List S)
    (h : ∀ s ∈ sorts, ∃ f, C.allowed f ∧ Canonical A f ∧ Function.Injective (f s)) :
    ∃ f, C.allowed f ∧ Canonical A f ∧ ∀ s ∈ sorts, Function.Injective (f s) := by
  induction sorts with
  | nil => exact ⟨projection 0,C.projections 0,projection_canonical 0,by simp⟩
  | cons s sorts ih =>
    obtain ⟨j,hj,hjc,hji⟩ := h s (by simp)
    obtain ⟨g,hg,hgc,hgi⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    refine ⟨combineInjections j g,combine_allowed C hj hg,combine_canonical hjc hgc,?_⟩
    intro t ht
    apply combine_injective (C.preserves _ hj) (C.preserves _ hg) hgc t
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Or.inl hji
    · exact Or.inr (hgi t ht)

end NspFormalization.BinaryExtraction

namespace NspFormalization.RelativeOperations.Chart

open BinaryExtraction

universe u v w t y z
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {T : Type t} {Y : T → Type y} {B : Palette T Y} {J : S → Type v}
variable (Q : Chart X T Y)
variable (read : ∀ t u, A.Colour (Q.sort t) (Q.sort u) → B.Colour t u)

/-- Canonical locally realized injections on finitely many coordinates
    can be combined and realized by one ambient pinned polymorphism. -/
theorem relative_common_injection [Countable S] [∀ s, Countable (X s)] [Countable T] [∀ s t, Finite (A.Colour s t)]
    (hr : Q.Reads B read) (g : Assignment J X) (hJ : FiniteFamily J)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (hinv : Q.FrameDomainInvariant (A := A) g)
    (sorts : List T) (hi : ∀ t ∈ sorts, ∃ h : Operation Y 2, Q.Local (pinnedClone A g) h ∧ Canonical B h ∧ Function.Injective (h t)) :
    ∃ f : Operation X 2, Pins g f ∧ ListPreserving A f ∧ ∃ h : Operation Y 2,
      (∀ p, Q.Agrees p f h) ∧ Canonical B h ∧ ∀ t ∈ sorts, Function.Injective (h t) := by
  let C := Q.binaryContext (pinnedClone A g) B read hr
  obtain ⟨k,hk,hcanon,hinj⟩ := finite_common_injection C sorts hi
  obtain ⟨choice,htable⟩ := canonical_table (C.preserves k hk) hcanon
  have hsat (tests : Finset (AnyTest B)) : C.Feasible choice tests := by
    refine ⟨k,hk,?_⟩
    intro test _
    rcases test with ⟨p,test⟩
    change colour B (applyEdge k test.first test.second) = p.pick (choice p)
    rw [htable,test.first_colour,test.second_colour]
    simp only [readTable,dite_eq_right p.distinct]
  obtain ⟨f,hpin,hpoly,hvalid⟩ := Q.global_witness read hr g hJ hh hinv choice hsat
  obtain ⟨h,ha,ht⟩ := Q.readout read hr choice hvalid
  have hlocal := Q.local_of_global (pinnedClone A g) (f := f) (h := h) ⟨hpin,hpoly⟩ ha
  have hread := reads_table (Q.local_preserves _ B read hr hlocal) choice ht
  refine ⟨f,hpin,hpoly,h,ha,canonical_of_table hread,?_⟩
  intro t hm x y he
  have eq : colour B (applyEdge h (x 0,y 0) (x 1,y 1)) = colour B (applyEdge k (x 0,y 0) (x 1,y 1)) := by
    rw [hread,htable]
  have he' : h t (two (x 0) (x 1)) = h t (two (y 0) (y 1)) := by simpa only [two_eta] using he
  have hid : colour B (applyEdge h (x 0,y 0) (x 1,y 1)) = B.identity t := (B.identity_iff _ _ _).mpr he'
  have hk' : k t (two (x 0) (x 1)) = k t (two (y 0) (y 1)) := (B.identity_iff _ _ _).mp (eq.symm.trans hid)
  exact hinj t hm (by simpa only [two_eta] using hk')

end NspFormalization.RelativeOperations.Chart
