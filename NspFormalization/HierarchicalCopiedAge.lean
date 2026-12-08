import NspFormalization.HierarchicalProjectionMatch
import NspFormalization.SafeBandProjectedAge

set_option maxHeartbeats 2000000

namespace NspFormalization.HierarchicalCopiedAge
open AgeExtensionSchedule TopSlice BinaryExtraction ProfileNormalization ExteriorProfiles ActualCutForest
open HierarchicalProjectionReadout HierarchicalNormalization HierarchicalProjectionMatch
open SafeBandCorrespondence Cslib.Complexity
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Grouped Lift groupAssign grouped_finite
  RealPoint Family Point read point_finite imageFamily mem_image image_surj preimage preimage_eq
  imagePoint imagePoint_surj embOfColours copy_finite projected_finite converseLabel)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)

section Pair

/-- The hierarchy projection depends only on the real pair and its two
    band-label vectors, not on the finite display containing it. -/
noncomputable def pairProject {s t : S} (l m : H.Rank → Nat) (x : X s) (y : X t) :
    Atlas.ProjectedColour (A := A) s t := by
  classical
  exact if h : ∃ k, H.Hidden k l m x y then
    Sum.inr {a | (rankRule H).Profile (Classical.choose h) (A.colour s t x y) a}
  else Sum.inl (A.colour s t x y)

theorem pairProject_hidden {s t : S} {l m : H.Rank → Nat} {x : X s} {y : X t}
    {k : H.Rank} (hk : H.Hidden k l m x y) :
    pairProject H l m x y = Sum.inr {a | (rankRule H).Profile k (A.colour s t x y) a} := by
  classical
  unfold pairProject
  rw [dite_eq_left ⟨k,hk⟩]
  rw [H.hidden_unique (Classical.choose_spec (show ∃ r, H.Hidden r l m x y from ⟨k,hk⟩)) hk]

theorem pairProject_visible {s t : S} {l m : H.Rank → Nat} {x : X s} {y : X t}
    (hh : ¬ ∃ k, H.Hidden k l m x y) :
    pairProject H l m x y = Sum.inl (A.colour s t x y) := by
  classical
  simp [pairProject,hh]

theorem hidden_swap {s t : S} {l m : H.Rank → Nat} {x : X s} {y : X t} (k : H.Rank) :
    H.Hidden k l m x y ↔ H.Hidden k m l y x := by
  cases k with
  | inl r =>
    constructor <;> rintro ⟨⟨q,hx,hy,hne,_⟩,he⟩ <;> exact ⟨⟨q,hy,hx,hne.symm,rfl⟩,he.symm⟩
  | inr r =>
    constructor <;> rintro ⟨⟨q,hx,hy,hne,_⟩,he⟩ <;> exact ⟨⟨q,hy,hx,hne.symm,rfl⟩,he.symm⟩

/-- The projected pair retains real equality, even across copies. -/
theorem pairProject_identity {s : S} (l m : H.Rank → Nat) (x y : X s) :
    pairProject H l m x y = Sum.inl (A.identity s) ↔ x = y := by
  by_cases hh : ∃ k, H.Hidden k l m x y
  · obtain ⟨k,hk⟩ := hh
    rw [pairProject_hidden H hk]
    constructor
    · intro h; cases h
    · rintro rfl
      exact (no_strict_diagonal H k s x hk.1).elim
  · rw [pairProject_visible H hh]
    exact ⟨fun h => (A.identity_iff s x y).mp (Sum.inl.inj h),
      fun h => congrArg Sum.inl ((A.identity_iff s x y).mpr h)⟩

theorem pairProject_converse {s t : S} (l m : H.Rank → Nat) (x : X s) (y : X t) :
    pairProject H m l y x = converseLabel (A := A) s t (pairProject H l m x y) := by
  by_cases hh : ∃ k, H.Hidden k l m x y
  · obtain ⟨k,hk⟩ := hh
    rw [pairProject_hidden H hk,pairProject_hidden H ((hidden_swap H k).mp hk)]
    apply congrArg Sum.inr
    ext e
    change (rankRule H).Profile k (A.colour t s y x) e ↔
      (rankRule H).Profile k (A.colour s t x y) (swap e)
    rw [A.colour_converse]
    simpa only [swap_swap] using (rankRule H).profile_swap_iff k
      (show ∃ a b, A.colour s t a b = A.colour s t x y from ⟨x,y,rfl⟩) (swap e)
  · have hh' : ¬ ∃ k, H.Hidden k m l y x := fun ⟨k,hk⟩ => hh ⟨k,(hidden_swap H k).mpr hk⟩
    rw [pairProject_visible H hh,pairProject_visible H hh',A.colour_converse]
    rfl

/-- The pair and display formulations read the same hidden rank and profile. -/
theorem project_pair {W : S → Type v} {n : H.Rank → Nat}
    (lab : ∀ k, Sigma W → Fin (n k)) (w : Assignment W X) (e : Edge W) :
    project H lab w e = pairProject H (fun k => (lab k e.1).val) (fun k => (lab k e.2).val)
      (w e.1.1 e.1.2) (w e.2.1 e.2.2) := by
  by_cases hh : ∃ k, HiddenEdge H lab k w e
  · obtain ⟨k,hk⟩ := hh
    rw [project_hidden H lab hk,pairProject_hidden H hk]
    rfl
  · rw [project_visible H lab hh,pairProject_visible H hh]
    rfl

/-- The hierarchy's finite pair test is a property of the original fine
    colour and the prescribed band vectors. -/
def PairGood {s t : S} (l m : H.Rank → Nat) (x : X s) (y : X t) : Prop :=
  H.EligiblePair l m x y ∧ ∀ k, H.Hidden k l m x y → RankMaximal H k (A.colour s t x y)

theorem pairProject_fine {s t : S} (l m : H.Rank → Nat) {x a : X s} {y b : X t}
    (he : A.colour s t x y = A.colour s t a b) : pairProject H l m x y = pairProject H l m a b := by
  by_cases hh : ∃ k, H.Hidden k l m x y
  · obtain ⟨k,hk⟩ := hh
    have hk' : H.Hidden k l m a b := ⟨(H.strict_fine he).mp hk.1,hk.2⟩
    rw [pairProject_hidden H hk,pairProject_hidden H hk',he]
  · have hh' : ¬ ∃ k, H.Hidden k l m a b := by
      rintro ⟨k,hk⟩
      exact hh ⟨k,(H.strict_fine he).mpr hk.1,hk.2⟩
    rw [pairProject_visible H hh,pairProject_visible H hh',he]

theorem pairGood_fine {s t : S} (l m : H.Rank → Nat) {x a : X s} {y b : X t}
    (he : A.colour s t x y = A.colour s t a b) : PairGood H l m x y ↔ PairGood H l m a b := by
  have step : ∀ (x a : X s) (y b : X t), A.colour s t x y = A.colour s t a b →
      PairGood H l m x y → PairGood H l m a b := by
    intro x a y b he h
    refine ⟨(H.eligiblePair_fine he).mp h.1,?_⟩
    intro k hk
    rw [← he]
    exact h.2 k ⟨(H.strict_fine he).mpr hk.1,hk.2⟩
  exact ⟨step x a y b he,step a x b y he.symm⟩

/-- Exact preimage in the original palette; unrealized colours are excluded. -/
def fineMask {s t : S} (l m : H.Rank → Nat) (L : Atlas.ProjectedColour (A := A) s t → Prop)
    (p : A.Colour s t) : Prop :=
  ∃ x : X s, ∃ y : X t, A.colour s t x y = p ∧ PairGood H l m x y ∧ L (pairProject H l m x y)

theorem fineMask_iff {s t : S} (l m : H.Rank → Nat)
    (L : Atlas.ProjectedColour (A := A) s t → Prop) (x : X s) (y : X t) :
    fineMask H l m L (A.colour s t x y) ↔ PairGood H l m x y ∧ L (pairProject H l m x y) := by
  constructor
  · rintro ⟨a,b,he,hg,hl⟩
    exact ⟨(pairGood_fine H l m he).mp hg,(pairProject_fine H l m he) ▸ hl⟩
  · rintro ⟨hg,hl⟩
    exact ⟨x,y,rfl,hg,hl⟩

end Pair

section NativeScheme

variable (n : H.Rank → Nat)

/-- A real sort participates in a rank precisely when one of its actual
    points belongs to a chart of that type. -/
def Participates (s : S) (k : H.Rank) : Prop := ∃ x : X s, H.Together k x x

theorem rank_finite (hr : Finite H.RootType) (hp : ∀ p, Finite (H.ProperType p)) : Finite H.Rank := by
  let : Finite (CutIndex.Kind A) := CutIndex.kind_finite
  infer_instance

/-- Independent band choices at all participating ranks, with the unique
    dummy label zero at every nonparticipating rank. -/
def BandChoice (s : S) := {f : ∀ k, Fin (n k) // ∀ k, ¬ Participates H s k → (f k).val = 0}

variable [Finite H.Rank]

@[instance_reducible] noncomputable def bandFintype (s : S) : Fintype (BandChoice H n s) := by
  classical
  let : Fintype H.Rank := Fintype.ofFinite _
  let : Finite (BandChoice H n s) := Finite.of_injective
    (fun f : BandChoice H n s => f.val) Subtype.val_injective
  exact Fintype.ofFinite _

noncomputable def copyCount (s : S) : Nat := @Fintype.card (BandChoice H n s) (bandFintype H n s)

noncomputable def bandEquiv (s : S) : BandChoice H n s ≃ Fin (copyCount H n s) := by
  classical
  let : Fintype (BandChoice H n s) := bandFintype H n s
  exact Fintype.equivFin _

noncomputable def nativeScheme : Scheme S n where
  count := copyCount H n
  tag k s i := ((bandEquiv H n s).symm i).val k

theorem native_tag_inactive {s : S} {k : H.Rank} (hk : ¬ Participates H s k)
    (i : Fin ((nativeScheme H n).count s)) : ((nativeScheme H n).tag k s i).val = 0 :=
  ((bandEquiv H n s).symm i).property k hk

/-- Exactly one copy represents each full admissible band vector. -/
theorem native_tag_vector (s : S) (f : BandChoice H n s) :
    ∃! i : Fin ((nativeScheme H n).count s), ∀ k, (nativeScheme H n).tag k s i = f.val k := by
  refine ⟨bandEquiv H n s f,fun k => ?_,?_⟩
  · change ((bandEquiv H n s).symm (bandEquiv H n s f)).val k = f.val k
    rw [Equiv.symm_apply_apply]
  · intro j hj
    apply (bandEquiv H n s).symm.injective
    apply Subtype.ext
    funext k
    exact (hj k).trans (congrArg (fun a : BandChoice H n s => a.val k)
      ((bandEquiv H n s).symm_apply_apply f)).symm

theorem native_count_pos (positive : ∀ k, 0 < n k) (s : S) : 0 < (nativeScheme H n).count s := by
  let f : BandChoice H n s := ⟨fun k => ⟨0,positive k⟩,fun _ _ => rfl⟩
  exact Nat.zero_lt_of_lt (bandEquiv H n s f).isLt

end NativeScheme

section Copied
variable {n : H.Rank → Nat} (P : Scheme S n)

/-- The same finite-copy scheme and language as for a single parent,
    now with band tags at all selected ranks. -/
def groupLabel {V : Copy P → Type v} (k : H.Rank) (i : Sigma (Grouped P V)) : Fin (n k) :=
  P.tag k i.1 i.2.1

abbrev Valid {V : Copy P → Type v} (f : Lift (X := X) P V) :=
  H.EligibleDiagram (groupLabel H P) (groupAssign P f)

abbrev Maximal {V : Copy P → Type v} (f : Lift (X := X) P V) :=
  Normalized H (groupLabel H P) (groupAssign P f)

/-- Every ordered pair is tested, whether or not its colour is constrained
    by a list in the eventual decision problem. -/
theorem good_iff {V : Copy P → Type v} (f : Lift (X := X) P V) :
    (Valid H P f ∧ Maximal H P f) ↔ ∀ (c d : Copy P) (x : V c) (y : V d),
      PairGood H (copyLabels P c) (copyLabels P d) (f c x) (f d y) := by
  constructor
  · rintro ⟨hv,hm⟩ ⟨s,b⟩ ⟨t,c⟩ x y
    exact ⟨hv ⟨s,⟨b,x⟩⟩ ⟨t,⟨c,y⟩⟩,fun k => hm k (⟨s,⟨b,x⟩⟩,⟨t,⟨c,y⟩⟩)⟩
  · intro h
    constructor
    · rintro ⟨s,⟨b,x⟩⟩ ⟨t,⟨c,y⟩⟩
      exact (h ⟨s,b⟩ ⟨t,c⟩ x y).1
    · rintro k ⟨⟨s,⟨b,x⟩⟩,⟨t,⟨c,y⟩⟩⟩
      exact (h ⟨s,b⟩ ⟨t,c⟩ x y).2 k

/-- All relevant conditions are hereditary under a map preserving the
    copy and its real representative; no injectivity is needed here. -/
theorem valid_pull {V U : Copy P → Type v} (f : Lift (X := X) P V) (g : Lift (X := X) P U)
    (e : ∀ c, U c → V c) (he : ∀ c x, g c x = f c (e c x)) (h : Valid H P f) :
    Valid H P g := by
  rintro ⟨s,⟨b,x⟩⟩ ⟨t,⟨c,y⟩⟩
  simpa only [groupAssign,groupLabel,he] using h ⟨s,⟨b,e ⟨s,b⟩ x⟩⟩ ⟨t,⟨c,e ⟨t,c⟩ y⟩⟩

theorem maximal_pull {V U : Copy P → Type v} (f : Lift (X := X) P V) (g : Lift (X := X) P U)
    (e : ∀ c, U c → V c) (he : ∀ c x, g c x = f c (e c x)) (h : Maximal H P f) :
    Maximal H P g := by
  rintro k ⟨⟨s,⟨b,x⟩⟩,⟨t,⟨c,y⟩⟩⟩ hh
  have hh' : H.Hidden k (copyLabels P ⟨s,b⟩) (copyLabels P ⟨t,c⟩) (g ⟨s,b⟩ x) (g ⟨t,c⟩ y) := hh
  rw [he,he] at hh'
  have hm := h k (⟨s,⟨b,e ⟨s,b⟩ x⟩⟩,⟨t,⟨c,e ⟨t,c⟩ y⟩⟩) hh'
  simpa only [ProfileNormalization.colour,groupAssign,he] using hm

/-- A concrete lift injective on each copy is a genuine coloured model.
    Real points in distinct copies need not be distinct. -/
noncomputable def modelOf {V : Copy P → Type v} (f : Lift (X := X) P V)
    (hf : ∀ c, Function.Injective (f c)) : Model.{0,v,0} (copyLanguage P A) where
  Point := V
  colour c d x y := pairProject H (copyLabels P c) (copyLabels P d) (f c x) (f d y)
  identity_iff c _ _ := (pairProject_identity H _ _ _ _).trans ⟨fun h => hf c h, congrArg (f c)⟩
  converse _ _ _ _ := pairProject_converse H _ _ _ _

/-- Normalized finite real subsets of the copied sorts are actual age
    representatives; validity and maximality are not imposed on the limit. -/
abbrev Index := {F : Family (X := X) P // Valid H P (read P F) ∧ Maximal H P (read P F)}

noncomputable def model (F : Index H P) : Model.{0,v,0} (copyLanguage P A) :=
  modelOf H P (read P F.val) (fun _ _ _ h => Subtype.ext h)

theorem model_finite (F : Index H P) : FiniteFamily (model H P F).Point := point_finite P F.val

def empty : Index H P := ⟨∅,by
  constructor
  · rintro ⟨s,⟨b,x⟩⟩
    exact (Finset.notMem_empty _ x.property).elim
  · rintro k ⟨⟨s,⟨b,x⟩⟩,_⟩
    exact (Finset.notMem_empty _ x.property).elim⟩

theorem index_countable : Countable (Index H P) := by
  let : Finite (Copy P) := copy_finite P
  let : ∀ c : Copy P, Countable (X c.1) := fun c => inferInstance
  infer_instance

/-- Finite image reduction keeps the copy label and all actual pair tests. -/
noncomputable def imageIndex {V : Copy P → Type v} (f : Lift (X := X) P V) (hV : FiniteFamily V)
    (hv : Valid H P f) (hm : Maximal H P f) : Index H P :=
  ⟨imageFamily P f hV,
    valid_pull H P f (read P (imageFamily P f hV)) (preimage P f hV)
      (fun c x => (preimage_eq P f hV c x).symm) hv,
    maximal_pull H P f (read P (imageFamily P f hV)) (preimage P f hV)
      (fun c x => (preimage_eq P f hV c x).symm) hm⟩

def emptyEmb (F : Index H P) : Emb (model H P (empty H P)) (model H P F) where
  map _ x := (Finset.notMem_empty _ x.property).elim
  injective _ x _ _ := (Finset.notMem_empty _ x.property).elim
  preserves _ _ x _ := (Finset.notMem_empty _ x.property).elim

theorem hereditary_image (M : Model.{0,v,0} (copyLanguage P A))
    (hM : FiniteFamily M.Point) (F : Index H P) (e : Emb M (model H P F)) :
    ∃ G : Index H P, Nonempty (Iso M (model H P G)) := by
  let f : Lift (X := X) P M.Point := fun c x => (e.map c x).val
  have hv : Valid H P f := valid_pull H P (read P F.val) f e.map (fun _ _ => rfl) F.property.1
  have hm : Maximal H P f := maximal_pull H P (read P F.val) f e.map (fun _ _ => rfl) F.property.2
  let G := imageIndex H P f hM hv hm
  let i : Emb M (model H P G) :=
    embOfColours P (imagePoint P f hM) (fun c d x y => e.preserves c d x y)
  exact ⟨G,⟨⟨i, imagePoint_surj P f hM⟩⟩⟩


variable (M : Model.{0,v,0} (copyLanguage P A))

/-- The finite age is exact; it is not assumed to be triangle-normal. -/
def ExactAge : Prop := ∀ B : Model.{0,v,0} (copyLanguage P A), FiniteFamily B.Point →
  (Nonempty (Emb B M) ↔ ∃ a : Index H P, Nonempty (Iso B (model H P a)))

/-- Any finite assignment, including one with repeated values, has a valid
    maximal real lift with exactly the same projected pair colours. -/
theorem lift_assignment (ha : ExactAge H P M) {V : Copy P → Type v}
    (hV : FiniteFamily V) (g : Assignment V M.Point) :
    ∃ f : Lift (X := X) P V, Valid H P f ∧ Maximal H P f ∧
      ∀ c d x y, pairProject H (copyLabels P c) (copyLabels P d) (f c x) (f d y) =
        M.colour c d (g c x) (g d y) := by
  let R (c : Copy P) := {y : M.Point c // ∃ x : V c, g c x = y}
  let into (c : Copy P) (x : V c) : R c := ⟨g c x,⟨x,rfl⟩⟩
  have hR : FiniteFamily R := by
    let : Finite (Sigma V) := hV.to_finite
    let : Finite (Sigma R) := Finite.of_surjective (fun i : Sigma V => (⟨i.1,into i.1 i.2⟩ : Sigma R)) (by
      rintro ⟨c,⟨y,⟨x,hx⟩⟩⟩
      exact ⟨⟨c,x⟩,Sigma.ext rfl (heq_of_eq (Subtype.ext hx))⟩)
    exact FiniteFamily.of_finite
  let B := M.induced R (fun _ x => x.val) (fun _ _ _ h => Subtype.ext h)
  obtain ⟨F,⟨e⟩⟩ := (ha B hR).mp ⟨M.inducedEmb R _ _⟩
  let f : Lift (X := X) P V := fun c x => (e.emb.map c (into c x)).val
  have hv := valid_pull H P (read P F.val) f (fun c x => e.emb.map c (into c x)) (fun _ _ => rfl) F.property.1
  have hm := maximal_pull H P (read P F.val) f (fun c x => e.emb.map c (into c x)) (fun _ _ => rfl) F.property.2
  exact ⟨f,hv,hm,fun c d x y => e.emb.preserves c d (into c x) (into d y)⟩

/-- Conversely any actual finite valid maximal lift realizes its projected
    diagram in the limit, with no injectivity restriction on assignments. -/
theorem realize_assignment (ha : ExactAge H P M) {V : Copy P → Type v}
    (hV : FiniteFamily V) (f : Lift (X := X) P V) (hv : Valid H P f) (hm : Maximal H P f) :
    ∃ g : Assignment V M.Point, ∀ c d x y,
      M.colour c d (g c x) (g d y) = pairProject H (copyLabels P c) (copyLabels P d) (f c x) (f d y) := by
  let F := imageIndex H P f hV hv hm
  obtain ⟨e⟩ := (ha (model H P F) (model_finite H P F)).mpr ⟨F,⟨⟨Emb.id _,fun _ => Function.surjective_id⟩⟩⟩
  exact ⟨fun c x => e.map c (imagePoint P f hV c x),fun c d x y => e.preserves c d _ _⟩

variable (N : FiniteListNetwork M.palette)

def FineSat : Prop := ∃ f : Lift (X := X) P N.Var, Valid H P f ∧ Maximal H P f ∧
  ∀ c ∈ N.constraints, c.allowed (pairProject H (copyLabels P c.s) (copyLabels P c.t) (f c.s c.left) (f c.t c.right))

theorem sat_iff_fine (ha : ExactAge H P M) : N.Sat ↔ FineSat H P M N := by
  have hV : FiniteFamily N.Var := ⟨N.varEnum,N.covers⟩
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨f,hv,hm,hcol⟩ := lift_assignment H P M ha hV g
    refine ⟨f,hv,hm,fun c hc => ?_⟩
    rw [hcol]
    exact hg c hc
  · rintro ⟨f,hv,hm,hf⟩
    obtain ⟨g,hg⟩ := realize_assignment H P M ha hV f hv hm
    refine ⟨g,fun c hc => ?_⟩
    change c.allowed (M.colour c.s c.t (g c.s c.left) (g c.t c.right))
    rw [hg]
    exact hf c hc

/-- Pull all input lists back and add the band/maximality mask on every
    pair of occurring variables. The variables are only regrouped. -/
def fineConstraint (c : BinaryConstraint M.palette N.Var) : BinaryConstraint A (Grouped P N.Var) where
  s := c.s.1
  t := c.t.1
  left := ⟨c.s.2,c.left⟩
  right := ⟨c.t.2,c.right⟩
  allowed := fineMask H (copyLabels P c.s) (copyLabels P c.t) c.allowed

def pairConstraint (i j : Sigma N.Var) : BinaryConstraint A (Grouped P N.Var) where
  s := i.1.1
  t := j.1.1
  left := ⟨i.1.2,i.2⟩
  right := ⟨j.1.2,j.2⟩
  allowed := fineMask H (copyLabels P i.1) (copyLabels P j.1) (fun _ => True)

def fineNetwork : FiniteListNetwork A where
  Var := Grouped P N.Var
  varEnum := N.varEnum.map (fun i => ⟨i.1.1,⟨i.1.2,i.2⟩⟩)
  covers := by
    rintro ⟨s,⟨b,x⟩⟩
    exact List.mem_map.mpr ⟨⟨⟨s,b⟩,x⟩,N.covers _,rfl⟩
  constraints := N.constraints.map (fineConstraint H P M N) ++
    N.varEnum.flatMap (fun i => N.varEnum.map (pairConstraint H P M N i))

theorem fineNetwork_correct :
    (fineNetwork H P M N).Sat ↔ FineSat H P M N := by
  constructor
  · rintro ⟨g,hg⟩
    let f : Lift (X := X) P N.Var := fun c x => g c.1 ⟨c.2,x⟩
    have hp : ∀ c d x y, PairGood H (copyLabels P c) (copyLabels P d) (f c x) (f d y) := by
      intro c d x y
      have he := hg (pairConstraint H P M N ⟨c,x⟩ ⟨d,y⟩) (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨⟨c,x⟩,N.covers _,List.mem_map_of_mem (N.covers ⟨d,y⟩)⟩))
      exact ((fineMask_iff H (copyLabels P c) (copyLabels P d) (fun _ => True) (f c x) (f d y)).mp he).1
    obtain ⟨hv,hm⟩ := (good_iff H P f).mpr hp
    refine ⟨f,hv,hm,fun c h => ?_⟩
    have he := hg (fineConstraint H P M N c) (List.mem_append_left _ (List.mem_map_of_mem h))
    exact ((fineMask_iff H _ _ _ (f c.s c.left) (f c.t c.right)).mp he).2
  · rintro ⟨f,hv,hm,hf⟩
    let g := groupAssign P f
    have hp := (good_iff H P f).mp ⟨hv,hm⟩
    refine ⟨g,fun c he => ?_⟩
    rcases List.mem_append.mp he with he|he
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
      exact (fineMask_iff H _ _ _ (f b.s b.left) (f b.t b.right)).mpr
        ⟨hp b.s b.t b.left b.right,hf b hb⟩
    · obtain ⟨i,_,he⟩ := List.mem_flatMap.mp he
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
      exact (fineMask_iff H (copyLabels P i.1) (copyLabels P j.1) (fun _ => True) (f i.1 i.2) (f j.1 j.2)).mpr
        ⟨hp i.1 j.1 i.2 j.2,trivial⟩

theorem network_correct (ha : ExactAge H P M) :
    N.Sat ↔ (fineNetwork H P M N).Sat :=
  (sat_iff_fine H P M N ha).trans (fineNetwork_correct H P M N).symm


end Copied
end NspFormalization.HierarchicalCopiedAge
