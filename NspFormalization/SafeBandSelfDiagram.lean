import NspFormalization.SafeBandSelfComparison
import NspFormalization.SafeBandDisjointAge

set_option maxHeartbeats 1500000

namespace NspFormalization.SafeBandSelfDiagram
open AgeExtensionSchedule SafeBandCorrespondence SafeBandProjectedAP SafeBandProjectedAge
open SafeBandListReduction SafeBandRecurrence SafeBandComparisonAges SafeBandSelfRefinement
open SafeBandSelfComparison SafeBandProfiles SafeBandUniform ExteriorProfiles
open OrderPlacement OrderPlacement.LocalOrder TopSlice SafeBandCharts
open BinaryExtraction CoordinateForest Cslib.Complexity

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y T : Type v} {C : Chart A Y} {n : T → Nat}
attribute [local instance] Atlas.order

section Ties
variable (H : Atlas C T)

/-- Read the actual child equivalence, retaining equality on sorts outside
    all selected components. -/
def RealTie {s : S} (x y : X s) : Prop := x = y ∨ ∃ k : T × Y,
  (H.chart k.1 k.2).Domain s x ∧ (H.chart k.1 k.2).Domain s y ∧
  (H.chart k.1 k.2).value s x = (H.chart k.1 k.2).value s y

theorem realTie_equivalence (s : S) : Equivalence (RealTie H (s := s)) := by
  constructor
  · intro x; exact Or.inl rfl
  · intro x y h
    rcases h with he | ⟨k,hx,hy,h⟩
    · exact Or.inl he.symm
    · exact Or.inr ⟨k,hy,hx,h.symm⟩
  · intro x y z h g
    rcases h with rfl | ⟨k,hx,hy,he⟩
    · exact g
    rcases g with rfl | ⟨j,hy',hz,hf⟩
    · exact Or.inr ⟨k,hx,hy,he⟩
    have hj : k = j := let e := H.same_chart hy hy'; Prod.ext e.1 e.2
    subst j
    exact Or.inr ⟨k,hx,hz,he.trans hf⟩

theorem realTie_at {s : S} {k : T × Y} {x y : X s}
    (hx : (H.chart k.1 k.2).Domain s x) (hy : (H.chart k.1 k.2).Domain s y) :
    RealTie H x y ↔ (H.chart k.1 k.2).value s x = (H.chart k.1 k.2).value s y := by
  constructor
  · rintro (rfl | ⟨j,hx',_,he⟩)
    · rfl
    · have hkj : k = j := let e := H.same_chart hx hx'; Prod.ext e.1 e.2
      subst j; exact he
  · exact fun he => Or.inr ⟨k,hx,hy,he⟩

theorem realTie_visible {s : S} {x y : X s} (h : RealTie H x y) (l m : T → Nat) :
    ¬ ∃ k, H.HiddenAt k l m x y := by
  rintro ⟨k,hk⟩
  exact hk.2.2.1 ((realTie_at H hk.1 hk.2.1).mp h)

theorem realTie_move {s : S} (a : Relabelling A) {x y : X s}
    (h : RealTie H x y) : RealTie H (a.forward s x) (a.forward s y) := by
  rcases h with rfl | ⟨⟨t,q⟩,hx,hy,he⟩
  · exact Or.inl rfl
  let r := C.action.act a q
  let M := H.motion t q r a rfl
  refine Or.inr ⟨(t,r),(M.domain s x).mpr hx,(M.domain s y).mpr hy,?_⟩
  exact not_ne_iff.mp (fun h => ((M.distinct s s x y hx hy).mp h) he)

theorem realTie_match (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {s : S} {x y x' y' : X s} {l m : T → Nat}
    (he : H.project l m x y = H.project l m x' y') :
    RealTie H x y ↔ RealTie H x' y' := by
  have move {a b c d : X s} (e : H.project l m a b = H.project l m c d)
      (h : RealTie H a b) : RealTie H c d := by
    obtain ⟨g,_,hg⟩ := full_edge_transitive hom s s (a,b) (c,d)
      (H.match_visible e (realTie_visible H h l m)).2
    have h₁ : g.forward s a = c := congrArg Prod.fst hg
    have h₂ : g.forward s b = d := congrArg Prod.snd hg
    simpa only [h₁,h₂] using realTie_move H g h
  exact ⟨move he,move he.symm⟩

end Ties

section Diagram
variable (P : Scheme S n) (H : Atlas C T)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable {V : Copy P → Type v} (l : Labels M.palette V)

/-- The actual local witnesses for the proposed projected labels, including
    their maximality and band validity. -/
def LocalLifts : Prop := ∀ (c d e : Copy P) (i : V c) (j : V d) (k : V e),
  ∃ (x : X c.1) (y : X d.1) (z : X e.1),
    H.project (copyLabels P c) (copyLabels P d) x y = l c d i j ∧
    H.project (copyLabels P d) (copyLabels P e) y z = l d e j k ∧
    H.project (copyLabels P c) (copyLabels P e) x z = l c e i k ∧
    PairGood H (copyLabels P c) (copyLabels P d) x y ∧
    PairGood H (copyLabels P d) (copyLabels P e) y z ∧
    PairGood H (copyLabels P c) (copyLabels P e) x z ∧
    PairGood H (copyLabels P d) (copyLabels P c) y x ∧
    PairGood H (copyLabels P e) (copyLabels P d) z y ∧
    PairGood H (copyLabels P e) (copyLabels P c) z x

theorem localLifts_of_admissible (ha : ExactAge P H M) (hl : Admissible M.palette l) :
    LocalLifts P H M l := by
  classical
  intro c d e i j k
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := hl.triangles c d e i j k
  let F : RealAlgebraicity.Frame M.Point := {⟨c,x⟩,⟨d,y⟩,⟨e,z⟩}
  let a : RealAlgebraicity.Family F c := ⟨x,by simp [F]⟩
  let b : RealAlgebraicity.Family F d := ⟨y,by simp [F]⟩
  let w : RealAlgebraicity.Family F e := ⟨z,by simp [F]⟩
  obtain ⟨f,hv,hm,hf⟩ := lift_assignment P H M ha (RealAlgebraicity.family_finite F) (RealAlgebraicity.assignment F)
  have hg := (good_iff P H f).mp ⟨hv,hm⟩
  exact ⟨f c a,f d b,f e w,(hf c d a b).trans hxy,(hf d e b w).trans hyz,
    (hf c e a w).trans hxz,hg c d a b,hg d e b w,hg c e a w,hg d c b a,hg e d w b,hg e c w a⟩

/-- Only self edges may have a hidden label. -/
def SelfOnly : Prop := ∀ c d i j (p : Set (Entry A c.1 d.1)), l c d i j = (Sum.inr p : Atlas.ProjectedColour (A := A) c.1 d.1) → c = d

def Tied (c : Copy P) (i j : V c) : Prop := ∃ x y : X c.1,
  H.project (copyLabels P c) (copyLabels P c) x y = l c c i j ∧ RealTie H x y

theorem tied_read (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {c : Copy P} {i j : V c} {x y : X c.1}
    (he : H.project (copyLabels P c) (copyLabels P c) x y = l c c i j) :
    Tied P H M l c i j ↔ RealTie H x y := by
  constructor
  · rintro ⟨a,b,hab,h⟩; exact (realTie_match H hom (hab.trans he.symm)).mp h
  · exact fun h => ⟨x,y,he,h⟩

theorem tied_equivalence (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (hl : Admissible M.palette l) (hL : LocalLifts P H M l) (c : Copy P) :
    Equivalence (Tied P H M l c) := by
  constructor
  · intro i
    obtain ⟨x,y,_,he,_,_,_,_,_⟩ := hL c c c i i i
    have heq : x = y := (project_identity H _ _ x y).mp (he.trans (hl.diagonal c i))
    exact ⟨x,y,he,Or.inl heq⟩
  · intro i j h
    obtain ⟨x,y,_,he,_,_,_,_,_⟩ := hL c c c i j j
    have ht := (tied_read P H M l hom he).mp h
    refine ⟨y,x,?_,(realTie_equivalence H c.1).symm ht⟩
    rw [project_converse,he]
    exact (hl.converse c c i j).symm
  · intro i j k h h'
    obtain ⟨x,y,z,he,hf,hg,_,_,_⟩ := hL c c c i j k
    exact (tied_read P H M l hom hg).mpr ((realTie_equivalence H c.1).trans
      ((tied_read P H M l hom he).mp h) ((tied_read P H M l hom hf).mp h'))

/-- Choose one common order of the tied classes of every copied sort. -/
theorem exists_ranks (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (hl : Admissible M.palette l) (hL : LocalLifts P H M l) (hV : FiniteFamily V) :
    ∃ r : ∀ c, V c → Nat, ∀ c i j, r c i = r c j ↔ Tied P H M l c i j := by
  classical
  let E (c : Copy P) : Setoid (V c) := ⟨Tied P H M l c,tied_equivalence P H M l hom hl hL c⟩
  let : Finite (Sigma V) := hV.to_finite
  have ex (c : Copy P) : ∃ f : Quotient (E c) → Nat, Function.Injective f := by
    let : Finite (V c) := Finite.of_injective (fun i : V c => (⟨c,i⟩ : Sigma V)) sigma_mk_injective
    let : Finite (Quotient (E c)) := Finite.of_surjective _ Quotient.mk_surjective
    exact Countable.exists_injective_nat _
  choose f hf using ex
  exact ⟨fun c i => f c (Quotient.mk (E c) i),fun c i j =>
    ⟨fun h => Quotient.exact (hf c h),fun h => congrArg (f c) (Quotient.sound h)⟩⟩

end Diagram

section Uniform
variable (H : Atlas C T)

/-- The same fine safe colour works at every parent of a participating
    sort, and both its tied squares and its local triangle freedom hold. -/
def UniformInputs (d : ∀ s, A.Colour s s) : Prop :=
  ∀ t q s (x : X s), (H.chart t q).Domain s x →
    (H.chart t q).Forward (d s) ∧ (H.chart t q).SafeMenu (d s) ∧
      TiedSquares (H.chart t q) (d s) ∧ (H.chart t q).TriangleFreedom s

/-- A single choice in the source chart suffices for the coherently moved
    atlas; all moves preserve fine labels, ties, and the chosen orientation. -/
theorem coherent_selfInputs (q₀ : Y) (trans : Hom.Transitive C.action)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (native : ∀ t s (x : X s), (H.chart t q₀).Domain s x →
      (H.chart t q₀).TriangleFreedom s ∧ ∃ d : A.Colour s s,
        (H.chart t q₀).Forward d ∧ (H.chart t q₀).SafeMenu d ∧ TiedSquares (H.chart t q₀) d) :
    ∃ d : ∀ s, A.Colour s s, UniformInputs (coherentAtlas H q₀ trans) d := by
  classical
  have atBase (s : S) (h : ∃ (t : T) (x : X s), (H.chart t q₀).Domain s x) :
      ∃ d : A.Colour s s, ∀ t (x : X s), (H.chart t q₀).Domain s x →
        (H.chart t q₀).Forward d ∧ (H.chart t q₀).SafeMenu d ∧
          TiedSquares (H.chart t q₀) d ∧ (H.chart t q₀).TriangleFreedom s := by
    obtain ⟨t,x,hx⟩ := h
    obtain ⟨htri,d,hd,hs,hq⟩ := native t s x hx
    refine ⟨d,fun u y hy => ?_⟩
    have he := H.type_of_sort (full_edge_transitive hom) hx hy
    subst u
    exact ⟨hd,hs,hq,htri⟩
  let d (s : S) : A.Colour s s := if h : ∃ (t : T) (x : X s), (H.chart t q₀).Domain s x
    then Classical.choose (atBase s h) else A.identity s
  refine ⟨d,?_⟩
  intro t q s x hx
  let a := toParent q₀ trans q
  let L := H.chart t q₀
  let K := movedChart L a
  change K.Domain s x at hx
  have hdom := (moved_domain L a s x).mp hx
  have hex : ∃ (t : T) (x : X s), (H.chart t q₀).Domain s x := ⟨t,a.backward s x,hdom⟩
  have hd : d s = Classical.choose (atBase s hex) := by simp [d,hex]
  have h := Classical.choose_spec (atBase s hex) t (a.backward s x) hdom
  rw [← hd] at h
  change K.Forward (d s) ∧ K.SafeMenu (d s) ∧ TiedSquares K (d s) ∧ K.TriangleFreedom s
  refine ⟨(moved_forward_iff L a _).mpr h.1,?_,?_,?_⟩
  · intro u z y w hy hw hs
    have he := h.2.1 u (a.backward u z) (a.backward s y) (a.backward s w)
      ((moved_domain L a s y).mp hy) ((moved_domain L a s w).mp hw)
      ((moved_sameSide L a u z y w).mp hs)
    simpa only [backward_colour] using he
  · intro y w hy hw he
    have hs := h.2.2.1 (a.backward s y) (a.backward s w)
      ((moved_domain L a s y).mp hy) ((moved_domain L a s w).mp hw) he
    simpa only [backward_colour] using hs
  · intro p r e hp hr he
    exact h.2.2.2 p r e ((moved_forward_iff L a p).mp hp)
      ((moved_forward_iff L a r).mp hr) ((moved_forward_iff L a e).mp he)

end Uniform

section Native
open ActualCutForest SafeBandGeometry
variable [Finite S] [DecidableEq S] [∀ i j, Finite (A.Colour i j)] [∀ i, Countable (X i)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hom normal nonhard in
theorem canonical_uniform (c : CutIndex A) (q₀ : c.Point)
    (R : T → SelectedRank (SafeParentChart.chart c.invariant) q₀)
    (hd : DistinctTypes R hom (parentTrans c hom) normal nonhard) :
    ∃ d : ∀ s, A.Colour s s, UniformInputs (canonicalAtlas hom normal nonhard c q₀ R hd) d :=
  coherent_selfInputs _ q₀ (parentTrans c hom) hom
    (fun t s x hx => canonical_selfInputs hom normal nonhard c (R t) q₀ s x hx)

include hom normal nonhard in
theorem root_uniform (q₀ : ULift.{v} Unit)
    (R : T → SelectedRank (rootChart A) q₀)
    (hd : DistinctTypes R hom (root_trans A) normal nonhard) :
    ∃ d : ∀ s, A.Colour s s, UniformInputs (rootAtlas hom normal nonhard q₀ R hd) d :=
  coherent_selfInputs _ q₀ (root_trans A) hom
    (fun t s x hx => root_selfInputs hom normal nonhard (R t) q₀ s x hx)

end Native

section RankColours
variable {s : S}

/-- The selected orientation in the finite order of tied classes. -/
def oriented (d : A.Colour s s) (a b : Nat) : A.Colour s s :=
  if a < b then d else A.converse s s d

theorem oriented_converse {d : A.Colour s s} (hd : ∃ x y, A.colour s s x y = d)
    {a b : Nat} (hne : a ≠ b) : oriented d b a = A.converse s s (oriented d a b) := by
  rcases lt_or_gt_of_ne hne with h | h
  · simp [oriented,h,not_lt_of_ge (le_of_lt h)]
  · simp [oriented,h,not_lt_of_ge (le_of_lt h),DiagramGlue.converse_twice hd]

theorem oriented_triangle {d : A.Colour s s}
    (ht : Triangle A s s s d d d) {a b c : Nat} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Triangle A s s s (oriented d a b) (oriented d b c) (oriented d a c) := by
  rcases lt_or_gt_of_ne hab with h₁ | h₁
  · rcases lt_or_gt_of_ne hbc with h₂ | h₂
    · simpa [oriented,h₁,h₂,lt_trans h₁ h₂] using ht
    · rcases lt_or_gt_of_ne hac with h₃ | h₃
      · simpa [oriented,h₁,h₃,not_lt_of_ge (le_of_lt h₂)] using ht.swap23
      · simpa [oriented,h₁,not_lt_of_ge (le_of_lt h₂),not_lt_of_ge (le_of_lt h₃)] using ht.swap12.swap23
  · rcases lt_or_gt_of_ne hac with h₃ | h₃
    · simpa [oriented,h₃,lt_trans h₁ h₃,not_lt_of_ge (le_of_lt h₁)] using ht.swap12
    · rcases lt_or_gt_of_ne hbc with h₂ | h₂
      · simpa [oriented,h₂,not_lt_of_ge (le_of_lt h₁),not_lt_of_ge (le_of_lt h₃)] using ht.swap23.swap12
      · simpa [oriented,not_lt_of_ge (le_of_lt h₁),not_lt_of_ge (le_of_lt h₂),not_lt_of_ge (le_of_lt h₃)] using ht.swap12.swap23.swap12

/-- Triangle preservation with the target order in Nat rather than the
    ambient completion. -/
theorem rank_triangle {J : S → Type v} {g : Assignment J X} {Q : Type v} [LinearOrder Q]
    (L : LocalOrder A g Q) {d : A.Colour s s} (hd : L.Forward d)
    (hs : TiedSquares L d) (ht : L.TriangleFreedom s)
    {x y z : X s} (hx : L.Domain s x) (hy : L.Domain s y) (hz : L.Domain s z)
    {a b c : Nat} (hxy : a = b ↔ L.value s x = L.value s y)
    (hyz : b = c ↔ L.value s y = L.value s z) (hxz : a = c ↔ L.value s x = L.value s z) :
    Triangle A s s s (if a = b then A.colour s s x y else oriented d a b)
      (if b = c then A.colour s s y z else oriented d b c)
      (if a = c then A.colour s s x z else oriented d a c) := by
  classical
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c
    · subst c; simpa using (show Triangle A s s s (A.colour s s x y) (A.colour s s y z) (A.colour s s x z) from ⟨x,y,z,rfl,rfl,rfl⟩)
    · have h := hs x y hx hy (hxy.mp rfl)
      by_cases hlt : a < c
      · simpa [hac,oriented,hlt] using h.1
      · simpa [hac,oriented,hlt] using h.2
  · by_cases hbc : b = c
    · subst c
      have h := hs y z hy hz (hyz.mp rfl)
      by_cases hlt : a < b
      · -- rotate the tied pair (y,z,x) to (x,y,z)
        simpa [hab,oriented,hlt,DiagramGlue.converse_twice (hd.realized L)] using h.2.swap23.swap12
      · simpa [hab,oriented,hlt] using h.1.swap23.swap12
    · by_cases hac : a = c
      · subst c
        have h := hs x z hx hz (hxz.mp rfl)
        by_cases hlt : a < b
        · simpa [hab,Ne.symm hab,oriented,hlt,not_lt_of_ge (le_of_lt hlt)] using h.1.swap23
        · have hb : b < a := by omega
          simpa [hab,Ne.symm hab,oriented,hlt,hb,DiagramGlue.converse_twice (hd.realized L)] using h.2.swap23
      · simpa [hab,hbc,hac] using oriented_triangle (ht d d d hd hd hd) hab hbc hac

end RankColours

section Refinement
variable (P : Scheme S n) (H : Atlas C T)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable {V : Copy P → Type v} (l : Labels M.palette V)
variable (d : ∀ s, A.Colour s s) (r : ∀ c, V c → Nat)
variable (hS : SelfOnly P M l)

/-- Fine labels on copied indices. Hidden labels are refined only on their
    own copied sort; visible labels are left literally unchanged. -/
noncomputable def refined (c e : Copy P) (i : V c) (j : V e) : A.Colour c.1 e.1 :=
  match h : (l c e i j : Atlas.ProjectedColour (A := A) c.1 e.1) with
  | .inl p => p
  | .inr p => by
    have he := hS c e i j p h
    subst e
    exact oriented (d c.1) (r c i) (r c j)

theorem refined_visible {c e : Copy P} {i : V c} {j : V e} {p : A.Colour c.1 e.1}
    (h : l c e i j = (Sum.inl p : Atlas.ProjectedColour (A := A) c.1 e.1)) :
    refined P M l d r hS c e i j = p := by
  unfold refined
  split
  · rename_i p' h'
    exact Sum.inl.inj (h'.symm.trans h)
  · rename_i p' h'
    rw [h] at h'
    cases h'

theorem refined_hidden {c : Copy P} {i j : V c} {p : Set (Entry A c.1 c.1)}
    (h : l c c i j = (Sum.inr p : Atlas.ProjectedColour (A := A) c.1 c.1)) :
    refined P M l d r hS c c i j = oriented (d c.1) (r c i) (r c j) := by
  unfold refined
  split
  · rename_i p' h'
    rw [h] at h'
    cases h'
  · rfl

theorem refined_of_visible {c e : Copy P} {i : V c} {j : V e} {x : X c.1} {y : X e.1}
    (he : H.project (copyLabels P c) (copyLabels P e) x y = l c e i j)
    (hv : ¬ ∃ k, H.HiddenAt k (copyLabels P c) (copyLabels P e) x y) :
    refined P M l d r hS c e i j = A.colour c.1 e.1 x y :=
  refined_visible P M l d r hS (he.symm.trans (H.project_visible hv))

theorem refined_of_hidden {c : Copy P} {i j : V c} {x y : X c.1} {k : T × Y}
    (he : H.project (copyLabels P c) (copyLabels P c) x y = l c c i j)
    (hk : H.HiddenAt k (copyLabels P c) (copyLabels P c) x y) :
    refined P M l d r hS c c i j = oriented (d c.1) (r c i) (r c j) :=
  refined_hidden P M l d r hS (he.symm.trans (H.project_hidden hk))

include hS in
theorem same_of_hidden {c e : Copy P} {i : V c} {j : V e} {x : X c.1} {y : X e.1} {k : T × Y}
    (he : H.project (copyLabels P c) (copyLabels P e) x y = l c e i j)
    (hk : H.HiddenAt k (copyLabels P c) (copyLabels P e) x y) : c = e :=
  hS c e i j _ (he.symm.trans (H.project_hidden hk))

variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (hR : ∀ c i j, r c i = r c j ↔ Tied P H M l c i j)
variable (hD : UniformInputs H d)

include hom hR in
theorem rank_read {c : Copy P} {i j : V c} {x y : X c.1} {k : T × Y}
    (he : H.project (copyLabels P c) (copyLabels P c) x y = l c c i j)
    (hx : (H.chart k.1 k.2).Domain c.1 x) (hy : (H.chart k.1 k.2).Domain c.1 y) :
    r c i = r c j ↔ (H.chart k.1 k.2).value c.1 x = (H.chart k.1 k.2).value c.1 y :=
  (hR c i j).trans ((tied_read P H M l hom he).trans (realTie_at H hx hy))

include hom hR in
theorem refined_at {c : Copy P} {i j : V c} {x y : X c.1} {k : T × Y}
    (he : H.project (copyLabels P c) (copyLabels P c) x y = l c c i j)
    (hx : (H.chart k.1 k.2).Domain c.1 x) (hy : (H.chart k.1 k.2).Domain c.1 y) :
    refined P M l d r hS c c i j =
      if r c i = r c j then A.colour c.1 c.1 x y else oriented (d c.1) (r c i) (r c j) := by
  classical
  have hr := rank_read P H M l r hom hR he hx hy
  by_cases h : r c i = r c j
  · rw [ite_eq_left h]
    exact refined_of_visible P H M l d r hS he (realTie_visible H ((realTie_at H hx hy).mpr (hr.mp h)) _ _)
  · rw [ite_eq_right h]
    exact refined_of_hidden P H M l d r hS he ⟨hx,hy,fun h' => h (hr.mpr h'),rfl⟩

include hom hR hD in
/-- Every local triangle with three vertices of one copied sort in the same
    component has a safe refinement in the chosen order. -/
theorem refined_internal {c : Copy P} {i j k : V c} {x y z : X c.1} {a : T × Y}
    (hx : (H.chart a.1 a.2).Domain c.1 x) (hy : (H.chart a.1 a.2).Domain c.1 y)
    (hz : (H.chart a.1 a.2).Domain c.1 z)
    (hxy : H.project (copyLabels P c) (copyLabels P c) x y = l c c i j)
    (hyz : H.project (copyLabels P c) (copyLabels P c) y z = l c c j k)
    (hxz : H.project (copyLabels P c) (copyLabels P c) x z = l c c i k) :
    Triangle A c.1 c.1 c.1 (refined P M l d r hS c c i j)
      (refined P M l d r hS c c j k) (refined P M l d r hS c c i k) := by
  classical
  have hi := hD a.1 a.2 c.1 x hx
  rw [refined_at P H M l d r hS hom hR hxy hx hy,refined_at P H M l d r hS hom hR hyz hy hz,
    refined_at P H M l d r hS hom hR hxz hx hz]
  exact rank_triangle (H.chart a.1 a.2) hi.1 hi.2.2.1 hi.2.2.2 hx hy hz
    (rank_read P H M l r hom hR hxy hx hy) (rank_read P H M l r hom hR hyz hy hz)
    (rank_read P H M l r hom hR hxz hx hz)

end Refinement

section Assembly
variable (P : Scheme S n) (H : Atlas C T)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable {V : Copy P → Type v} (l : Labels M.palette V)
variable (d : ∀ s, A.Colour s s) (r : ∀ c, V c → Nat)
variable (hS : SelfOnly P M l)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (hl : Admissible M.palette l) (hL : LocalLifts P H M l)
variable (hR : ∀ c i j, r c i = r c j ↔ Tied P H M l c i j)
variable (hD : UniformInputs H d)

include hl in
theorem reverse_read {c e : Copy P} {i : V c} {j : V e} {x : X c.1} {y : X e.1}
    (he : H.project (copyLabels P c) (copyLabels P e) x y = l c e i j) :
    H.project (copyLabels P e) (copyLabels P c) y x = l e c j i := by
  rw [project_converse,he]
  exact (hl.converse c e i j).symm

include hom hl hL hR hD in
theorem refined_converse (c e : Copy P) (i : V c) (j : V e) :
    refined P M l d r hS e c j i = A.converse c.1 e.1 (refined P M l d r hS c e i j) := by
  classical
  obtain ⟨x,y,z,he,_,_,_,_,_⟩ := hL c e e i j j
  have hre := reverse_read P H M l hl he
  by_cases hh : ∃ k, H.HiddenAt k (copyLabels P c) (copyLabels P e) x y
  · obtain ⟨k,hk⟩ := hh
    have heq := same_of_hidden P H M l hS he hk
    subst e
    rw [refined_of_hidden P H M l d r hS he hk,
      refined_of_hidden P H M l d r hS hre ((hidden_swap H).mp hk)]
    have hd := (hD k.1 k.2 c.1 x hk.1).1
    exact oriented_converse (hd.realized (H.chart k.1 k.2))
      (fun h => hk.2.2.1 ((rank_read P H M l r hom hR he hk.1 hk.2.1).mp h))
  · have hh' : ¬ ∃ k, H.HiddenAt k (copyLabels P e) (copyLabels P c) y x := by
      rintro ⟨k,hk⟩; exact hh ⟨k,(hidden_swap H).mpr hk⟩
    rw [refined_of_visible P H M l d r hS he hh,refined_of_visible P H M l d r hS hre hh',A.colour_converse]

include hom hR hD in
/-- Handle a hidden middle edge. Either all three vertices lie in one
    copied sort and component, or the anchor is exterior or strictly
    outside the band of the two hidden endpoints. -/
theorem refined_middle {c e f : Copy P} {i : V c} {j : V e} {k : V f}
    {x : X c.1} {y : X e.1} {z : X f.1} {a : T × Y}
    (hxy : H.project (copyLabels P c) (copyLabels P e) x y = l c e i j)
    (hyz : H.project (copyLabels P e) (copyLabels P f) y z = l e f j k)
    (hxz : H.project (copyLabels P c) (copyLabels P f) x z = l c f i k)
    (hh : H.HiddenAt a (copyLabels P e) (copyLabels P f) y z)
    (vxy : PairValid H (copyLabels P c) (copyLabels P e) x y)
    (vyx : PairValid H (copyLabels P e) (copyLabels P c) y x)
    (vxz : PairValid H (copyLabels P c) (copyLabels P f) x z)
    (vzx : PairValid H (copyLabels P f) (copyLabels P c) z x) :
    Triangle A c.1 e.1 f.1 (refined P M l d r hS c e i j)
      (refined P M l d r hS e f j k) (refined P M l d r hS c f i k) := by
  classical
  have hef := same_of_hidden P H M l hS hyz hh
  subst f
  by_cases hin : c = e ∧ (H.chart a.1 a.2).Domain c.1 x
  · obtain ⟨he,hx⟩ := hin; subst c
    exact refined_internal P H M l d r hS hom hR hD hx hh.1 hh.2.1 hxy hyz hxz
  have hvxy : ¬ ∃ b, H.HiddenAt b (copyLabels P c) (copyLabels P e) x y := by
    rintro ⟨b,hb⟩
    have hba : b = a := let he := H.same_chart hb.2.1 hh.1; Prod.ext he.1 he.2
    subst b
    exact hin ⟨same_of_hidden P H M l hS hxy hb,hb.1⟩
  have hvxz : ¬ ∃ b, H.HiddenAt b (copyLabels P c) (copyLabels P e) x z := by
    rintro ⟨b,hb⟩
    have hba : b = a := let he := H.same_chart hb.2.1 hh.2.1; Prod.ext he.1 he.2
    subst b
    exact hin ⟨same_of_hidden P H M l hS hxz hb,hb.1⟩
  let L := H.chart a.1 a.2
  have hside : L.SameSide c.1 x y z := by
    by_cases hdom : L.Domain c.1 x
    · have hband : copyLabels P c a.1 ≠ copyLabels P e a.1 := by
        intro he
        have h₁ : L.value c.1 x = L.value e.1 y := by
          by_contra hn; exact hvxy ⟨a,hdom,hh.1,hn,he⟩
        have h₂ : L.value c.1 x = L.value e.1 z := by
          by_contra hn; exact hvxz ⟨a,hdom,hh.2.1,hn,he⟩
        exact hh.2.2.1 (h₁.symm.trans h₂)
      rcases lt_or_gt_of_ne hband with hlt | hgt
      · exact Or.inr (Or.inl ⟨vxy a hdom hh.1 hlt,vxz a hdom hh.2.1 hlt⟩)
      · exact Or.inr (Or.inr ⟨vyx a hh.1 hdom hgt,vzx a hh.2.1 hdom hgt⟩)
    · exact Or.inl hdom
  have hm := (hD a.1 a.2 e.1 y hh.1).2.1 c.1 x y z hh.1 hh.2.1 hside
  rw [refined_of_visible P H M l d r hS hxy hvxy,
    refined_of_hidden P H M l d r hS hyz hh,
    refined_of_visible P H M l d r hS hxz hvxz]
  by_cases hlt : r e j < r e k
  · simpa [oriented,hlt] using hm.1
  · simpa [oriented,hlt] using hm.2

include hom hl hL hR hD in
theorem refined_triangle (c e f : Copy P) (i : V c) (j : V e) (k : V f) :
    Triangle A c.1 e.1 f.1 (refined P M l d r hS c e i j)
      (refined P M l d r hS e f j k) (refined P M l d r hS c f i k) := by
  classical
  obtain ⟨x,y,z,hxy,hyz,hxz,gxy,gyz,gxz,gyx,gzy,gzx⟩ := hL c e f i j k
  by_cases h₁ : ∃ a, H.HiddenAt a (copyLabels P e) (copyLabels P f) y z
  · obtain ⟨a,ha⟩ := h₁
    exact refined_middle P H M l d r hS hom hR hD hxy hyz hxz ha gxy.1 gyx.1 gxz.1 gzx.1
  · by_cases h₂ : ∃ a, H.HiddenAt a (copyLabels P c) (copyLabels P e) x y
    · obtain ⟨a,ha⟩ := h₂
      have ht := refined_middle P H M l d r hS hom hR hD
        (reverse_read P H M l hl hxz) hxy (reverse_read P H M l hl hyz) ha gzx.1 gxz.1 gzy.1 gyz.1
      have h := ht.swap12.swap23
      rw [← refined_converse P H M l d r hS hom hl hL hR hD f c k i,
        ← refined_converse P H M l d r hS hom hl hL hR hD f e k j] at h
      exact h
    · by_cases h₃ : ∃ a, H.HiddenAt a (copyLabels P c) (copyLabels P f) x z
      · obtain ⟨a,ha⟩ := h₃
        have ht := refined_middle P H M l d r hS hom hR hD
          (reverse_read P H M l hl hxy) hxz hyz ha gyx.1 gxy.1 gyz.1 gzy.1
        have h := ht.swap12
        rw [← refined_converse P H M l d r hS hom hl hL hR hD e c j i] at h
        exact h
      · rw [refined_of_visible P H M l d r hS hxy h₂,
          refined_of_visible P H M l d r hS hyz h₁,refined_of_visible P H M l d r hS hxz h₃]
        exact ⟨x,y,z,rfl,rfl,rfl⟩

include hom hL hD in
theorem refined_pair (c e : Copy P) (i : V c) (j : V e) :
    fineMask H (copyLabels P c) (copyLabels P e) (fun p => p = l c e i j)
      (refined P M l d r hS c e i j) := by
  classical
  obtain ⟨x,y,_,he,_,_,hg,_,_⟩ := hL c e e i j j
  by_cases hh : ∃ a, H.HiddenAt a (copyLabels P c) (copyLabels P e) x y
  · obtain ⟨a,ha⟩ := hh
    have hce := same_of_hidden P H M l hS he ha
    subst e
    have hi := hD a.1 a.2 c.1 x ha.1
    have hp := safe_pair_profile H hom a hi.1 hi.2.1 (copyLabels P c) ha hg.2
    rw [refined_of_hidden P H M l d r hS he ha]
    obtain ⟨b,w,hbw⟩ := hi.1.realized (H.chart a.1 a.2)
    by_cases hlt : r c i < r c j
    · have h := safe_pair_good H hom a hi.1 hi.2.1 (copyLabels P c) (Or.inl hbw)
      exact ⟨b,w,by simpa [oriented,hlt] using hbw,h.1,h.2.trans (hp.1.symm.trans he)⟩
    · have he' : A.colour c.1 c.1 w b = A.converse c.1 c.1 (d c.1) :=
        (A.colour_converse _ _ _ _).trans (congrArg (A.converse c.1 c.1) hbw)
      have h := safe_pair_good H hom a hi.1 hi.2.1 (copyLabels P c) (Or.inr he')
      exact ⟨w,b,by simpa [oriented,hlt] using he',h.1,h.2.trans (hp.1.symm.trans he)⟩
  · exact ⟨x,y,(refined_of_visible P H M l d r hS he hh).symm,hg,he⟩

include hom hl hL hR hD in
theorem refined_admissible : Admissible A (fun s t (x : Grouped P V s) (y : Grouped P V t) =>
    refined P M l d r hS ⟨s,x.1⟩ ⟨t,y.1⟩ x.2 y.2) := by
  constructor
  · rintro s ⟨b,i⟩
    exact refined_visible P M l d r hS (hl.diagonal ⟨s,b⟩ i)
  · rintro s t ⟨b,i⟩ ⟨c,j⟩
    exact refined_converse P H M l d r hS hom hl hL hR hD ⟨s,b⟩ ⟨t,c⟩ i j
  · rintro s t u ⟨b,i⟩ ⟨c,j⟩ ⟨e,k⟩
    exact refined_triangle P H M l d r hS hom hl hL hR hD ⟨s,b⟩ ⟨t,c⟩ ⟨u,e⟩ i j k

include hom in
/-- The full locally realizable self-hidden diagram has an actual fine lift,
    with the original exact projected labels and maximality. -/
theorem self_lift (hc : OrderCoherent H) (normal : ∀ F : S → Type v, TriangleNormal A F)
    (hV : FiniteFamily V) (hs : SelfOnly P M l) (hl' : Admissible M.palette l)
    (hL' : LocalLifts P H M l) (hD' : ∃ d : ∀ s, A.Colour s s, UniformInputs H d) :
    ∃ f : Lift (X := X) P V, Valid P H f ∧ Maximal P H f ∧
      ∀ c e i j, H.project (copyLabels P c) (copyLabels P e) (f c i) (f e j) = l c e i j := by
  obtain ⟨dd,hdd⟩ := hD'
  obtain ⟨rr,hrr⟩ := exists_ranks P H M l hom hl' hL' hV
  have h := refined_admissible P H M l dd rr hs hom hl' hL' hrr hdd
  obtain ⟨z,hz⟩ := h.realize (grouped_finite P hV) (normal _)
  let f : Lift (X := X) P V := fun c i => z c.1 ⟨c.2,i⟩
  have hg (c e : Copy P) (i : V c) (j : V e) : PairGood H (copyLabels P c) (copyLabels P e) (f c i) (f e j) ∧
      H.project (copyLabels P c) (copyLabels P e) (f c i) (f e j) = l c e i j := by
    apply (fineMask_iff H hc hom (copyLabels P c) (copyLabels P e) (fun p => p = l c e i j) (f c i) (f e j)).mp
    have he : A.colour c.1 e.1 (f c i) (f e j) = refined P M l dd rr hs c e i j := hz _ _ _ _
    rw [he]
    exact refined_pair P H M l dd rr hs hom hL' hdd c e i j
  have hv := (good_iff P H f).mpr (fun c e i j => (hg c e i j).1)
  exact ⟨f,hv.1,hv.2,fun c e i j => (hg c e i j).2⟩

end Assembly

section Selected
variable (P : Scheme S n) (H : Atlas C T)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable (keep : Copy P → Prop)

/-- The selected copies contain at most one type in every band of a
    participating component; inactive real sorts are unrestricted. -/
def OnePerBand : Prop := ∀ c e t, keep c → keep e → Participates H c.1 t →
  Participates H e.1 t → copyLabels P c t = copyLabels P e t → c = e


/-- In the actual copy scheme, selecting at most one real type per band
    implies selecting at most one copied type per band. -/
theorem native_onePerBand (positive : ∀ t, 0 < n t) (hh : (full A).EdgeTransitive)
    (keep' : Copy (nativeScheme H positive) → Prop)
    (hreal : ∀ c e t, keep' c → keep' e → Participates H c.1 t → Participates H e.1 t →
      copyLabels (nativeScheme H positive) c t = copyLabels (nativeScheme H positive) e t → c.1 = e.1) :
    OnePerBand (nativeScheme H positive) H keep' := by
  intro c e t hc he hp hq heq
  have hs := hreal c e t hc he hp hq heq
  rcases c with ⟨s,i⟩
  rcases e with ⟨u,j⟩
  change s = u at hs
  subst u
  apply congrArg (Sigma.mk s)
  apply Fin.ext
  exact (native_tag H hh positive hp i).symm.trans (heq.trans (native_tag H hh positive hq j))

def selectedModel : Model.{0,v,0} (copyLanguage P A) :=
  M.induced (fun c => Subtype (fun _ : M.Point c => keep c)) (fun _ x => x.val) (fun _ => Subtype.val_injective)

theorem selected_homogeneous (hom : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette F) :
    ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms (selectedModel P M keep).palette F := by
  intro F hF f g hf hg he
  let ff : Assignment F M.Point := fun c i => (f c i).val
  let gg : Assignment F M.Point := fun c i => (g c i).val
  obtain ⟨a,ha⟩ := hom F hF ff gg (fun c i j h => hf c i j (Subtype.ext h))
    (fun c i j h => hg c i j (Subtype.ext h)) he
  let b : Relabelling (selectedModel P M keep).palette := {
    forward := fun c x => ⟨a.forward c x.val,x.property⟩
    backward := fun c x => ⟨a.backward c x.val,x.property⟩
    backward_forward := fun c x => Subtype.ext (a.backward_forward c x.val)
    forward_backward := fun c x => Subtype.ext (a.forward_backward c x.val)
    preserves := fun c e x y => a.preserves c e x.val y.val }
  exact ⟨b,fun c i => Subtype.ext (ha c i)⟩

theorem selected_countable [Countable (Sigma M.Point)] : Countable (Sigma (selectedModel P M keep).Point) :=
  Function.Injective.countable (f := fun z : Sigma (selectedModel P M keep).Point => (⟨z.1,z.2.val⟩ : Sigma M.Point)) (by
    rintro ⟨c,x⟩ ⟨e,y⟩ he
    change (⟨c,x.val⟩ : Sigma M.Point) = ⟨e,y.val⟩ at he
    obtain ⟨h,h'⟩ := Sigma.mk.inj he
    change c = e at h
    subst e
    exact congrArg (Sigma.mk c) (Subtype.ext (eq_of_heq h')))

variable {V : Copy P → Type v} (l : Labels M.palette V)

theorem selfOnly_of_selection (hsel : OnePerBand P H keep) (hL : LocalLifts P H M l)
    (hs : ∀ c, Nonempty (V c) → keep c) : SelfOnly P M l := by
  intro c e i j p hp
  obtain ⟨x,y,_,he,_,_,_,_,_⟩ := hL c e e i j j
  have hh : ∃ k, H.HiddenAt k (copyLabels P c) (copyLabels P e) x y := by
    by_contra hv
    rw [H.project_visible hv,hp] at he
    cases he
  obtain ⟨k,hk⟩ := hh
  exact hsel c e k.1 (hs c ⟨i⟩) (hs e ⟨j⟩) ⟨k.2,x,hk.1⟩ ⟨k.2,y,hk.2.1⟩ hk.2.2.2

/-- A restriction to at most one copied type per band is actually normal;
    it is not necessary to assume the unrestricted projection normal. -/
theorem selected_normal (ha : ExactAge P H M) (hc : OrderCoherent H)
    (normal : ∀ F : S → Type v, TriangleNormal A F)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (hD : ∃ d : ∀ s, A.Colour s s, UniformInputs H d)
    (hsel : OnePerBand P H keep) : TriangleNormal (selectedModel P M keep).palette V := by
  intro l' hV hl _
  have hs : ∀ c, Nonempty (V c) → keep c := by
    intro c ⟨i⟩
    obtain ⟨x,_,_,_,_,_⟩ := hl.triangles c c c i i i
    exact x.property
  have hm : Admissible M.palette l' := by
    constructor
    · exact hl.diagonal
    · exact hl.converse
    · intro c e f i j k
      obtain ⟨x,y,z,hxy,hyz,hxz⟩ := hl.triangles c e f i j k
      exact ⟨x.val,y.val,z.val,hxy,hyz,hxz⟩
  have hL := localLifts_of_admissible P H M l' ha hm
  have hS := selfOnly_of_selection P H M keep l' hsel hL hs
  obtain ⟨f,hv,hmax,hf⟩ := self_lift P H M l' hom hc normal hV hS hm hL hD
  obtain ⟨g,hg⟩ := realize_assignment P H M ha hV f hv hmax
  exact ⟨fun c i => ⟨g c i,hs c ⟨i⟩⟩,fun c e i j => (hg c e i j).trans (hf c e i j)⟩

end Selected

section DisjointNormal
open SafeBandDisjointAge
variable (P : Scheme S n) (H : Atlas C T) (B : OneBand P H)
variable (N : Model.{0,v,0} (copyLanguage P A))

/-- Actual restricted local witnesses, with both directions of all pair
    checks and the disjoint-parent restriction. -/
theorem disjoint_triangle_lift (ha : ExactDisjointAge P H B N) {c e f : Copy P}
    {p : N.palette.Colour c e} {q : N.palette.Colour e f} {r : N.palette.Colour c f}
    (ht : Triangle N.palette c e f p q r) :
    ∃ (x : X c.1) (y : X e.1) (z : X f.1),
      H.project (copyLabels P c) (copyLabels P e) x y = p ∧
      H.project (copyLabels P e) (copyLabels P f) y z = q ∧
      H.project (copyLabels P c) (copyLabels P f) x z = r ∧
      PairGood H (copyLabels P c) (copyLabels P e) x y ∧
      PairGood H (copyLabels P e) (copyLabels P f) y z ∧
      PairGood H (copyLabels P c) (copyLabels P f) x z ∧
      PairGood H (copyLabels P e) (copyLabels P c) y x ∧
      PairGood H (copyLabels P f) (copyLabels P e) z y ∧
      PairGood H (copyLabels P f) (copyLabels P c) z x ∧
      B.active c ∧ B.active e ∧ B.active f ∧ (SameParent C x y → c = e) := by
  classical
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := ht
  let F : RealAlgebraicity.Frame N.Point := {⟨c,x⟩,⟨e,y⟩,⟨f,z⟩}
  let a : RealAlgebraicity.Family F c := ⟨x,by simp [F]⟩
  let b : RealAlgebraicity.Family F e := ⟨y,by simp [F]⟩
  let w : RealAlgebraicity.Family F f := ⟨z,by simp [F]⟩
  obtain ⟨g,hs,hv,hm,hd,hg⟩ := disjoint_lift P H B N ha (RealAlgebraicity.family_finite F) (RealAlgebraicity.assignment F)
  have hgood := (good_iff P H g).mp ⟨hv,hm⟩
  exact ⟨g c a,g e b,g f w,(hg c e a b).trans hxy,(hg e f b w).trans hyz,(hg c f a w).trans hxz,
    hgood c e a b,hgood e f b w,hgood c f a w,hgood e c b a,hgood f e w b,hgood f c w a,
    hs c ⟨a⟩,hs e ⟨b⟩,hs f ⟨w⟩,hd c e a b⟩

/-- Normality of the actual disjoint-parent comparison. Parent separation
    is tested in the local witnesses and retained by every exact projected
    pair label of the fine realization. -/
theorem disjoint_normal {V : Copy P → Type v} (ha : ExactDisjointAge P H B N) (hc : OrderCoherent H)
    (normal : ∀ F : S → Type v, TriangleNormal A F)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (hD : ∃ d : ∀ s, A.Colour s s, UniformInputs H d) : TriangleNormal N.palette V := by
  intro l hV hl _
  have hW (c e f : Copy P) (i : V c) (j : V e) (k : V f) :=
    disjoint_triangle_lift P H B N ha (hl.triangles c e f i j k)
  have hL : LocalLifts P H N l := by
    intro c e f i j k
    obtain ⟨x,y,z,hxy,hyz,hxz,gxy,gyz,gxz,gyx,gzy,gzx,_,_,_,_⟩ := hW c e f i j k
    exact ⟨x,y,z,hxy,hyz,hxz,gxy,gyz,gxz,gyx,gzy,gzx⟩
  have hs : Supported P H B (V := V) := by
    intro c ⟨i⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ha,_,_,_⟩ := hW c c c i i i
    exact ha
  have hd (c e : Copy P) (i : V c) (j : V e) (x : X c.1) (y : X e.1)
      (he : H.project (copyLabels P c) (copyLabels P e) x y = l c e i j)
      (hp : SameParent C x y) : c = e := by
    obtain ⟨a,b,_,hab,_,_,_,_,_,_,_,_,_,_,_,h⟩ := hW c e e i j j
    exact h ((H.match_parent (full_edge_transitive hom) (he.trans hab.symm)).mp hp)
  have hS : SelfOnly P N l := by
    intro c e i j p hp
    obtain ⟨x,y,_,he,_,_,_,_,_⟩ := hL c e e i j j
    have hh : ∃ k, H.HiddenAt k (copyLabels P c) (copyLabels P e) x y := by
      by_contra hv
      rw [H.project_visible hv,hp] at he
      cases he
    obtain ⟨k,hk⟩ := hh
    exact hd c e i j x y he (H.hidden_parent hk)
  obtain ⟨f,hv,hm,hf⟩ := self_lift P H N l hom hc normal hV hS hl hL hD
  have hdis : DisjointParents (C := C) P f := fun c e i j h => hd c e i j _ _ (hf c e i j) h
  obtain ⟨g,hg⟩ := disjoint_realize P H B N ha hV f hs hv hm hdis
  exact ⟨g,fun c e i j => (hg c e i j).trans (hf c e i j)⟩

end DisjointNormal

section NativeComparisons
open ActualCutForest SafeBandGeometry SafeBandDisjointAge
variable [Finite T] [Finite S] [DecidableEq S] [∀ i j, Finite (A.Colour i j)] [∀ i, Countable (X i)]
variable (P : Scheme S n)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hom normal nonhard in
theorem canonical_disjointNormalLimit (c : CutIndex A) [Infinite c.Point] (q₀ : c.Point)
    (R : T → SelectedRank (SafeParentChart.chart c.invariant) q₀)
    (hd : DistinctTypes R hom (parentTrans c hom) normal nonhard) :
    let H := canonicalAtlas hom normal nonhard c q₀ R hd
    ∀ B : OneBand P H,
    ∃ N : Model.{0,v,0} (copyLanguage P A), Countable (Sigma N.Point) ∧ N.FiniteExtension ∧
      (∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette J) ∧ ExactDisjointAge P H B N ∧
      (∀ J : Copy P → Type v, TriangleNormal N.palette J) := by
  intro H B
  obtain ⟨N,hc,hE,hh,ha⟩ := canonical_disjointLimit P normal hom nonhard c q₀ R hd B
  have ho : OrderCoherent H := coherent_order _ q₀ (parentTrans c hom)
  have hD : ∃ d : ∀ s, A.Colour s s, UniformInputs H d := canonical_uniform hom normal nonhard c q₀ R hd
  exact ⟨N,hc,hE,hh,ha,fun _ => disjoint_normal P H B N ha ho normal hom hD⟩

omit [Finite T] in
include hom normal nonhard in
theorem canonical_selectedNormal (c : CutIndex A) (q₀ : c.Point)
    (R : T → SelectedRank (SafeParentChart.chart c.invariant) q₀)
    (hd : DistinctTypes R hom (parentTrans c hom) normal nonhard)
    (M : Model.{0,v,0} (copyLanguage P A)) (keep : Copy P → Prop)
    (ha : ExactAge P (canonicalAtlas hom normal nonhard c q₀ R hd) M)
    (hs : OnePerBand P (canonicalAtlas hom normal nonhard c q₀ R hd) keep) :
    ∀ J : Copy P → Type v, TriangleNormal (selectedModel P M keep).palette J := by
  intro J
  exact selected_normal P _ M keep ha (coherent_order _ q₀ (parentTrans c hom)) normal hom
    (canonical_uniform hom normal nonhard c q₀ R hd) hs

omit [Finite T] in
include hom normal nonhard in
theorem root_selectedNormal (q₀ : ULift.{v} Unit)
    (R : T → SelectedRank (rootChart A) q₀)
    (hd : DistinctTypes R hom (root_trans A) normal nonhard)
    (M : Model.{0,v,0} (copyLanguage P A)) (keep : Copy P → Prop)
    (ha : ExactAge P (rootAtlas hom normal nonhard q₀ R hd) M)
    (hs : OnePerBand P (rootAtlas hom normal nonhard q₀ R hd) keep) :
    ∀ J : Copy P → Type v, TriangleNormal (selectedModel P M keep).palette J := by
  intro J
  exact selected_normal P _ M keep ha (coherent_order _ q₀ (root_trans A)) normal hom
    (root_uniform hom normal nonhard q₀ R hd) hs

end NativeComparisons

end NspFormalization.SafeBandSelfDiagram
