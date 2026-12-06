import NspFormalization.CutMapFactorization

namespace NspFormalization.TopSpokeCutMaps
open CutRigidity
universe u v w

section Fibres
variable {Y : Type u} {Q : Type v} {G : Type w} [LinearOrder Q]
variable (a : G → Y ≃ Y) (b : Action G Q) (V : Y → Set Q)

/-- Actual transport of the entire fibre under the two actions. -/
def FibreEquivariant : Prop := ∀ g y q, b g q ∈ V (a g y) ↔ q ∈ V y

def UpperBounded (y : Y) : Prop := ∃ q, ∀ t ∈ V y, t ≤ q
def LowerBounded (y : Y) : Prop := ∃ q, ∀ t ∈ V y, q ≤ t

variable (he : FibreEquivariant a b V)
include he

theorem nonempty_all (ht : ∀ y z, ∃ g, a g y = z) {y : Y}
    (hne : ∃ q, q ∈ V y) : ∀ z, ∃ q, q ∈ V z := by
  intro z
  obtain ⟨q,hq⟩ := hne
  obtain ⟨g,hg⟩ := ht y z
  exact ⟨b g q,hg ▸ (he g y q).mpr hq⟩

theorem upper_all (ht : ∀ y z, ∃ g, a g y = z) {y : Y}
    (hb : UpperBounded V y) : ∀ z, UpperBounded V z := by
  intro z
  obtain ⟨q,hq⟩ := hb
  obtain ⟨g,hg⟩ := ht y z
  subst z
  refine ⟨b g q,?_⟩
  intro t ht
  obtain ⟨r,rfl⟩ := (b g).surjective t
  exact (b g).monotone (hq r ((he g y r).mp ht))

theorem lower_all (ht : ∀ y z, ∃ g, a g y = z) {y : Y}
    (hb : LowerBounded V y) : ∀ z, LowerBounded V z := by
  intro z
  obtain ⟨q,hq⟩ := hb
  obtain ⟨g,hg⟩ := ht y z
  subst z
  refine ⟨b g q,?_⟩
  intro t ht
  obtain ⟨r,rfl⟩ := (b g).surjective t
  exact (b g).monotone (hq r ((he g y r).mp ht))

variable [DenselyOrdered Q] [NoMinOrder Q]

/-- The finite supremum of a fibre gives a globally equivariant real map. -/
theorem sup_map (ht : ∀ y z, ∃ g, a g y = z) {y : Y}
    (hne : ∃ q, q ∈ V y) (hb : UpperBounded V y) :
    ∃ f : Y → OpenCut Q, (∀ g z, f (a g z) = OpenCut.map (b g) (f z)) ∧
      ∀ z L, f z ≤ L ↔ ∀ q ∈ V z, OpenCut.principal q ≤ L := by
  have hn := nonempty_all a b V he ht hne
  have hb' := upper_all a b V he ht hb
  let f z := OpenCut.supPoints (V z) (hn z) (hb' z)
  refine ⟨f,?_,fun z L => OpenCut.supPoints_le_iff (V z) (hn z) (hb' z) L⟩
  intro g z
  apply OpenCut.ext
  intro t
  change (∃ r ∈ V (a g z), t < r) ↔ ∃ r ∈ V z, (b g).symm t < r
  constructor
  · rintro ⟨r,hr,htr⟩
    obtain ⟨c,rfl⟩ := (b g).surjective r
    exact ⟨c,(he g z c).mp hr,by simpa using (b g).symm.strictMono htr⟩
  · rintro ⟨r,hr,htr⟩
    exact ⟨b g r,(he g z r).mpr hr,by simpa using (b g).strictMono htr⟩

/-- The finite infimum is the proper open lower cut of the lower bounds. -/
theorem inf_map (ht : ∀ y z, ∃ g, a g y = z) {y : Y}
    (hne : ∃ q, q ∈ V y) (hb : LowerBounded V y) :
    ∃ f : Y → OpenCut Q, (∀ g z, f (a g z) = OpenCut.map (b g) (f z)) ∧
      ∀ z L, L ≤ f z ↔ ∀ q ∈ V z, L ≤ OpenCut.principal q := by
  have hn := nonempty_all a b V he ht hne
  have hb' := lower_all a b V he ht hb
  let f z := OpenCut.infPoints (V z) (hn z) (hb' z)
  refine ⟨f,?_,fun z L => OpenCut.le_infPoints_iff (V z) (hn z) (hb' z) L⟩
  intro g z
  apply OpenCut.ext
  intro t
  change (∃ r, t < r ∧ ∀ q ∈ V (a g z), r ≤ q) ↔
    ∃ r, (b g).symm t < r ∧ ∀ q ∈ V z, r ≤ q
  constructor
  · rintro ⟨r,htr,hr⟩
    refine ⟨(b g).symm r,(b g).symm.strictMono htr,?_⟩
    intro q hq
    simpa using (b g).symm.monotone (hr (b g q) ((he g z q).mpr hq))
  · rintro ⟨r,htr,hr⟩
    refine ⟨b g r,by simpa using (b g).strictMono htr,?_⟩
    intro q hq
    obtain ⟨c,rfl⟩ := (b g).surjective q
    exact (b g).monotone (hr c ((he g z c).mp hq))

end Fibres

section Native
open CutGeometry TopCuts RankTransversal RankOrdered ReferenceRankPlacement
open OrderedRankActions CutMapFactorization BinaryExtraction
open Cslib.Complexity
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s t : S} {E F : Setoid (X s)} {h : Adjacent (A := A) E F} {o : X s}
variable (D : Data h o) (hall : ∀ a b, F.r a b)

/-- The owner values of one exact fine spoke, in a full ordered top. -/
def SpokeValues (p : A.Colour s t) (y : X t) : Set (Owner h o) :=
  {q | ∃ x, A.colour s t x y = p ∧ value h o x = q}

def realAction (g : Relabelling A) (t : S) : X t ≃ X t :=
  ⟨g.forward t,g.backward t,g.backward_forward t,g.forward_backward t⟩

theorem value_move (g : Relabelling A) (x : X s) :
    let _ := D.ownerOrder
    globalAction D hall g (value h o x) = value h o (g.forward s x) := by
  let _ := D.ownerOrder
  rw [value_of_class (hall o x),value_of_class (hall o (g.forward s x))]
  rfl

theorem spoke_equivariant (p : A.Colour s t) :
    let _ := D.ownerOrder
    FibreEquivariant (fun g => realAction g t) (globalAction D hall) (SpokeValues (h := h) (o := o) p) := by
  let _ := D.ownerOrder
  dsimp only
  intro g y q
  change (∃ x, A.colour s t x (g.forward t y) = p ∧ value h o x = globalAction D hall g q) ↔
    ∃ x, A.colour s t x y = p ∧ value h o x = q
  constructor
  · rintro ⟨x,hx,hq⟩
    let z := g.backward s x
    have hz : g.forward s z = x := g.forward_backward s x
    refine ⟨z,?_,?_⟩
    · rw [← g.preserves s t z y,hz]; exact hx
    · apply (globalAction D hall g).injective
      rw [value_move D hall g z,hz]; exact hq
  · rintro ⟨x,hx,rfl⟩
    exact ⟨g.forward s x,(g.preserves s t x y).trans hx,(value_move D hall g x).symm⟩

theorem real_transitive (hh : (full A).EdgeTransitive) (t : S) (y z : X t) :
    ∃ g : Relabelling A, realAction g t y = z := by
  have he : A.colour t t y y = A.colour t t z z := by
    rw [(A.identity_iff t y y).mpr rfl,(A.identity_iff t z z).mpr rfl]
  obtain ⟨g,_,hg⟩ := hh t t (y,y) (z,z) he
  exact ⟨g,congrArg Prod.fst hg⟩

/-- One finite upper bound yields the actual equivariant supremum map on
    the whole anchor sort, with its precise supremum property. -/
theorem upper_map (hh : (full A).EdgeTransitive) {p : A.Colour s t} {y : X t}
    (hne : ∃ q, q ∈ SpokeValues (h := h) (o := o) p y)
    (hb : let _ := D.ownerOrder; UpperBounded (SpokeValues (h := h) (o := o) p) y) :
    let _ := D.ownerOrder
    let _ := D.dense
    let _ := D.noMin
    ∃ f : X t → OpenCut (Owner h o), RealEquivariant (globalAction D hall) f ∧
      ∀ z L, f z ≤ L ↔ ∀ q ∈ SpokeValues (h := h) (o := o) p z, OpenCut.principal q ≤ L := by
  let _ := D.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  exact sup_map (fun g => realAction g t) (globalAction D hall) _ (spoke_equivariant D hall p)
    (real_transitive hh t) hne hb

/-- The corresponding statement for a finite lower bound. -/
theorem lower_map (hh : (full A).EdgeTransitive) {p : A.Colour s t} {y : X t}
    (hne : ∃ q, q ∈ SpokeValues (h := h) (o := o) p y)
    (hb : let _ := D.ownerOrder; LowerBounded (SpokeValues (h := h) (o := o) p) y) :
    let _ := D.ownerOrder
    let _ := D.dense
    let _ := D.noMin
    ∃ f : X t → OpenCut (Owner h o), RealEquivariant (globalAction D hall) f ∧
      ∀ z L, L ≤ f z ↔ ∀ q ∈ SpokeValues (h := h) (o := o) p z, L ≤ OpenCut.principal q := by
  let _ := D.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  exact inf_map (fun g => realAction g t) (globalAction D hall) _ (spoke_equivariant D hall p)
    (real_transitive hh t) hne hb

/-- For an exterior sort (no equivariant map into this reference
    completion), every nonempty spoke has both open ends. -/
theorem exterior_ends (hh : (full A).EdgeTransitive) {p : A.Colour s t} {y : X t}
    (hne : ∃ q, q ∈ SpokeValues (h := h) (o := o) p y)
    (outside : let _ := D.ownerOrder; ¬ ∃ f : X t → OpenCut (Owner h o), RealEquivariant (globalAction D hall) f) :
    let _ := D.ownerOrder
    ∀ q : Owner h o, (∃ x, A.colour s t x y = p ∧ q < value h o x) ∧
      (∃ x, A.colour s t x y = p ∧ value h o x < q) := by
  let _ := D.ownerOrder
  dsimp only
  intro q
  constructor
  · by_contra hn
    have hb : UpperBounded (SpokeValues (h := h) (o := o) p) y := by
      refine ⟨q,?_⟩
      rintro r ⟨x,hx,rfl⟩
      exact le_of_not_gt (fun h => hn ⟨x,hx,h⟩)
    obtain ⟨f,he,_⟩ := upper_map D hall hh hne hb
    exact outside ⟨f,he⟩
  · by_contra hn
    have hb : LowerBounded (SpokeValues (h := h) (o := o) p) y := by
      refine ⟨q,?_⟩
      rintro r ⟨x,hx,rfl⟩
      exact le_of_not_gt (fun h => hn ⟨x,hx,h⟩)
    obtain ⟨f,he,_⟩ := lower_map D hall hh hne hb
    exact outside ⟨f,he⟩

section TopFactor
variable [Finite S] [DecidableEq S] [∀ r u, Finite (A.Colour r u)]
variable [∀ r, Countable (X r)] [Infinite (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {T : Setoid (X t)} (hT : IsTop A t T) (z : X t)
include hn hh hno

/-- The anchor's actual top coordinate belongs to the reference component:
    there is an ordered rank certificate and an equivariant cut reading. -/
def TopConnected : Prop :=
  let _ := D.ownerOrder
  ∃ U : Data (topAdjacent hT) z, ∃ k : Owner (topAdjacent hT) z → OpenCut (Owner h o),
    let _ := U.ownerOrder
    Equivariant (globalAction U (fun _ _ => trivial)) (cutAction (globalAction D hall)) k

/-- Real cut maps exist exactly on the sorts with a synchronized ordered
    top quotient. In particular the latter is not a separate hypothesis
    about the order on real representatives. -/
theorem real_map_iff_top :
    (let _ := D.ownerOrder; ∃ f : X t → OpenCut (Owner h o), RealEquivariant (globalAction D hall) f) ↔
      TopConnected D hall hT z := by
  let _ := D.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  let _ := D.noMax
  constructor
  · rintro ⟨f,ef⟩
    obtain ⟨ht,hp,_,_⟩ := OrderedRankActions.global_inputs D hh hall
    obtain ⟨U,k,_,_,_,hk⟩ := CutMapFactorization.factor_top
      (globalAction D hall) f hn hh hno ht hp ef hT z
    exact ⟨U,k,hk.1⟩
  · rintro ⟨U,k,hk⟩
    let _ := U.ownerOrder
    refine ⟨fun y => k (topValue hT z y),?_⟩
    intro g y
    change k (globalAction U (fun _ _ => trivial) g (topValue hT z y)) = _
    exact hk g (topValue hT z y)

/-- Exterior open ends, with exterior meaning nonmembership in the ordered
    synchronization component of the actual top quotient. -/
theorem exterior_ends_of_top {p : A.Colour s t} {y : X t}
    (hne : ∃ q, q ∈ SpokeValues (h := h) (o := o) p y)
    (outside : ¬ TopConnected D hall hT z) :
    let _ := D.ownerOrder
    ∀ q : Owner h o, (∃ x, A.colour s t x y = p ∧ q < value h o x) ∧
      (∃ x, A.colour s t x y = p ∧ value h o x < q) :=
  exterior_ends D hall (full_edge_transitive hh) hne
    (fun hf => outside ((real_map_iff_top D hall hn hh hno hT z).mp hf))

end TopFactor
end Native
end NspFormalization.TopSpokeCutMaps
